import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870486714007580) (lf 90117) (lf 90117)) (node (lf 126456052375686) (lf 16644882552) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436416017) (lf 891795194289242120) (lf 5436416017) (lf 5436416017)) (node (lf 3326235) (lf 828759099599880230) (lf 3326235) (lf 3326235))) (node (node (lf 42334217805837) (lf 8265060173910305767468) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 1130507970007253012) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107521051) (lf 127556502716424) (lf 6107521051) (lf 6107521051)) (lf 3490145)) (node (node (lf 954848893111279762) (lf 1008906378532044854) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 175926223028272) (lf 1103473179177041956) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 6493992585651732906004) (lf 135805324288199) (lf 135805324288199)) (lf 119856096297012)) (node (node (lf 6375612447) (lf 112163071557696) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 138002669437008) (lf 15503843527) (lf 15503843527)) (node (lf 16712130745) (lf 1044949472826228758) (lf 16712130745) (lf 16712130745)) (lf 7822194189957278826520))) (node (node (node (lf 1204359) (lf 8265060165114212745244) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 138000520839176) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 104457765650440) (lf 14698586323) (lf 14698586323)) (node (lf 3309867) (lf 8191291208715307974694) (lf 3309867) (lf 3309867))) (node (node (lf 1187979) (lf 15436447788) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 1103478675795738646) (lf 101717107859607) (lf 101717107859607)) (node (lf 696349) (lf 7010429357724455305228) (lf 696349) (lf 696349)) (lf 3506553)) (node (node (lf 18143619768341) (lf 8412670160794827784246) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 134705745002532) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542600) (lf 891813891221798932) (lf 128108541542600) (lf 128108541542600)) (lf 1138746)) (node (node (lf 53328528777241) (lf 119860189937736) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638012101) (lf 134705745264708) (lf 15638012101) (lf 15638012101)) (node (lf 210014640521278) (lf 936838887815544864) (lf 210014640521278) (lf 210014640521278)) (lf 105563317338136))) (node (node (node (lf 4630618117) (lf 1035951070067294236) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 16846225416) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728711) (lf 792724797103849480) (lf 1728711) (lf 1728711)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 954873077803057204) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184537) (lf 137999044313114) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457250336) (lf 936825693675978764) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 83571943833624)) (node (node (lf 85232590831888008332066826) (lf 1116998268757737530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1103478677137915946) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007267) (lf 101165136347158) (lf 2007267) (lf 2007267)) (lf 981901276328181844)) (node (node (lf 11208532131) (lf 119860458373196) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 747674506507681800) (lf 1679437) (lf 1679437)) (node (lf 3449251) (lf 15570763808) (lf 3449251) (lf 3449251)) (lf 9150593950447406153752))) (node (node (node (lf 1368199) (lf 900814488306401324) (lf 1368199) (lf 1368199)) (node (lf 105564995944592) (lf 1103490769752735756) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843353) (lf 936845484885409800) (lf 1843353) (lf 1843353)) (node (lf 3490121) (lf 7674737355146901635140) (lf 3490121) (lf 3490121))) (node (node (lf 10403111059) (lf 14227767348) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 138000520839200) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542244) (lf 6124994653782087483412) (lf 195719848542244) (lf 195719848542244)) (lf 85771235573788)) (node (node (lf 18143888187405) (lf 1026937269984591930) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 1103490772168654896) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007253) (lf 7674638250666331865110) (lf 2007253) (lf 2007253)) (lf 1884171)) (node (node (lf 6778429477) (lf 125358553464916) (lf 6778429477) (lf 6778429477)) (node (lf 130305886822541) (lf 101165002031112) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260687) (lf 7231916400593078714404) (lf 3260687) (lf 3260687)) (lf 1008892084880834588)))) (node (node (node (node (lf 155659) (lf 1116978477548388380) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 137998641561608) (lf 3288637449) (lf 3288637449)) (node (lf 114912724066449) (lf 127553415331848) (lf 114912724066449) (lf 114912724066449)) (node (lf 3277089) (lf 855785095410728998) (lf 3277089) (lf 3277089))) (node (node (lf 95118293082253) (lf 8043735273822407524396) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 1130514567077117972) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 936859778536783880) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3457381)) (node (node (lf 1237015) (lf 8043645207327418089526) (lf 1237015) (lf 1237015)) (node (lf 106115691421873) (lf 1130500274499485732) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805189808295) (lf 1044925283435839508) (lf 135805189808295) (lf 135805189808295)) (lf 900819990092513334)) (node (node (lf 4228112407) (lf 8265123235300205346880) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1130511271360757822) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056411) (lf 7305649328194964455450) (lf 2056411) (lf 2056411)) (lf 1026904284635496472))) (node (node (node (lf 1335435) (lf 9150503880653881835548) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 138001460477960) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 114354578259976) (lf 1728707) (lf 1728707)) (node (lf 3375413) (lf 7674737340853250474026) (lf 3375413) (lf 3375413))) (node (node (lf 1302667) (lf 1026920777309929524) (lf 1302667) (lf 1302667)) (node (lf 100617327796375) (lf 1103486372377247766) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338079) (lf 7674512144379207122956) (lf 6510338079) (lf 6510338079)) (lf 3416479)) (node (node (lf 1261025489527668744) (lf 1035947773277192246) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 6644359235) (lf 134702523793446) (lf 6644359235) (lf 6644359235)) (node (lf 15906676941) (lf 127555698065428) (lf 15906676941) (lf 15906676941)) (lf 918844284206678088)) (node (node (lf 53330676293657) (lf 125357748158536) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175256454401242972170) (lf 1130525565549002822) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 141303889002688) (lf 882796790993436704) (lf 141303889002688) (lf 141303889002688)) (lf 109961363914776))) (node (node (node (lf 10000375941) (lf 15436316700) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1130488178260787212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1826967) (lf 909818389160312840) (lf 1826967) (lf 1826967)) (node (lf 3522881) (lf 999906881764573252) (lf 3522881) (lf 3522881))) (node (node (lf 5436219409) (lf 126457259556916) (lf 5436219409) (lf 5436219409)) (node (lf 136351858475160) (lf 1130500273828397082) (lf 136351858475160) (lf 136351858475160)) (node (lf 140752589668560) (lf 7305658327697637818380) (lf 140752589668560) (lf 140752589668560)) (lf 918817895927611416)) (node (node (lf 120407060603027) (lf 1008916274136809530) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 1130511270018580522) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023651) (lf 6125057705276382412822) (lf 2023651) (lf 2023651)) (lf 14228217940)) (node (node (lf 11476983971) (lf 125358016593996) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 882782497342062600) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211529) (lf 999906875724562464) (lf 3211529) (lf 3211529)) (lf 7379472334386467536924))) (node (node (node (lf 4899151881) (lf 11543199788) (lf 4899151881) (lf 4899151881)) (node (lf 12886352016) (lf 1130525561656688652) (lf 12886352016) (lf 12886352016)) (node (lf 15101239497) (lf 107764488110088) (lf 15101239497) (lf 15101239497)) (node (lf 3260747) (lf 1044949475913236548) (lf 3260747) (lf 3260747))) (node (node (lf 1220629) (lf 1117012562409111604) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 138001460477984) (lf 4362592311) (lf 4362592311)) (node (lf 130307497681093) (lf 7305586274501646270484) (lf 130307497681093) (lf 130307497681093)) (lf 1008892087498440732)) (node (node (lf 103914386186389) (lf 14630469690) (lf 103914386186389) (lf 103914386186389)) (node (lf 7822338331541218279556) (lf 1103496269726875696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974903) (lf 882806692101259286) (lf 974903) (lf 974903)) (lf 16644137080)) (node (node (lf 94569074278532) (lf 8412724223781565628506) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963875027648652) (lf 909808493555515400) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3195157) (lf 882806693040783396) (lf 3195157) (lf 3195157)) (lf 819740897981153308)))) (node (node (node (node (lf 548883) (lf 105563585773596) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 16441933832) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 891797393312530440) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))) (node (node (lf 112711552835717) (lf 116559775957036) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 134705744871444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794715) (lf 5534689831825006821388) (lf 794715) (lf 794715)) (lf 3482023)) (node (node (lf 10256632915856673923078) (lf 8265042165009354391606) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115557171377) (lf 1130507971080994852) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076843046387410583718) (lf 7674593213570546450452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 12214255623)) (node (node (lf 12819095707) (lf 9150593972437638709312) (lf 12819095707) (lf 12819095707)) (node (lf 1477224663142137864) (lf 1130517868430622782) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2105589) (lf 891813891624452122) (lf 2105589) (lf 2105589)) (lf 100065759117336))) (node (node (node (lf 1597603) (lf 1035944472997429276) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 138001997414408) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 765702099425329160) (lf 46734814781461) (lf 46734814781461)) (node (lf 3522869) (lf 127555698294832) (lf 3522869) (lf 3522869))) (node (node (lf 1695903) (lf 119852807700532) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 1103490770423824406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 6493929530858903093260) (lf 15101321375) (lf 15101321375)) (lf 3441023)) (node (node (lf 12416393365) (lf 9150593966940080570422) (lf 12416393365) (lf 12416393365)) (node (lf 15235326147) (lf 1103490771497566246) (lf 15235326147) (lf 15235326147)) (node (lf 24696717360) (lf 7674737328758622568468) (lf 24696717360) (lf 24696717360)) (lf 126457260073032)) (node (node (lf 87046201075363972919820304) (lf 8043735291414593568844) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410416455883) (lf 1130525566220091472) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227907) (lf 882802288551657504) (lf 3227907) (lf 3227907)) (lf 8043735262827291246616))) (node (node (node (lf 13221666949) (lf 918828887084269612) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1130494775330652172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907031) (lf 882798990016725000) (lf 14966907031) (lf 14966907031)) (node (lf 3342661) (lf 127556637884486) (lf 3342661) (lf 3342661))) (node (node (lf 1204243) (lf 981896874993221684) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1103490770692259866) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 7305703363693911605260) (lf 15504023779) (lf 15504023779)) (lf 1026904286984699928)) (node (node (lf 981870491076804746) (lf 954875276826345530) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840311491) (lf 1130525563669954602) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056403) (lf 7231871356900223533078) (lf 2056403) (lf 2056403)) (lf 14630469639)) (node (node (lf 15235113123) (lf 8265123246295321624660) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 999876089398525960) (lf 114912724082885) (lf 114912724082885)) (node (lf 3178765) (lf 127557308121120) (lf 3178765) (lf 3178765)) (lf 8264916049926136627228))) (node (node (node (lf 221195) (lf 8412580083304722071596) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 137998641659924) (lf 3557187603) (lf 3557187603)) (node (lf 14295834777) (lf 122058139484168) (lf 14295834777) (lf 14295834777)) (lf 3342673)) (node (node (lf 46732801187861) (lf 1117015860944044084) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691372703) (lf 138001997414432) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 7674539170375017906196) (lf 128108474179749) (lf 128108474179749)) (lf 900814492534374444)) (node (node (lf 103364630364308) (lf 1117015860944044090) (lf 103364630364308) (lf 103364630364308)) (node (lf 8412670172896167501956) (lf 138004279984176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577781943) (lf 127555698081814) (lf 16577781943) (lf 16577781943)) (lf 7084252369413516525592)) (node (node (lf 125355869642884) (lf 15436824666) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 693636807732150280) (lf 13893198023) (lf 13893198023)) (node (lf 3227927) (lf 7305766427282834440228) (lf 3227927) (lf 3227927)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1138821) (lf 8412616103305648078876) (lf 1138821) (lf 1138821)) (node (lf 1342104577679573002) (lf 134701314785288) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1728595) (lf 91262015504392) (lf 1728595) (lf 1728595)) (node (lf 3522857) (lf 7674728331454972461094) (lf 3522857) (lf 3522857))) (node (node (lf 7527046280383705464964) (lf 1035951071141036076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957911) (lf 137998775877654) (lf 101717107957911) (lf 101717107957911)) (node (lf 794709) (lf 6124985642184786214924) (lf 794709) (lf 794709)) (lf 3408249)) (node (node (lf 12282159251) (lf 8043699250522946633782) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151792) (lf 1130512369127571492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108608659657) (lf 7305703368091958116372) (lf 128108608659657) (lf 128108608659657)) (lf 116557561364538)) (node (node (lf 14966841503) (lf 9150503904843137646664) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035271) (lf 1130512371275055172) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007229) (lf 7674737332057157451802) (lf 2007229) (lf 2007229)) (lf 1008889885857628184))) (node (node (node (lf 2483101701) (lf 8412697168098940895260) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 138002668584968) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 909817289648668680) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391803) (lf 7674737344151785357360) (lf 3391803) (lf 3391803))) (node (node (lf 2214731789) (lf 1008911876090232884) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 1130517865746268182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (lf 116557292929035)) (node (node (lf 50031738724379) (lf 954868679756480570) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1103496269055787046) (lf 15235375299) (lf 15235375299)) (node (lf 679987) (lf 1044949472692011028) (lf 679987) (lf 679987)) (lf 981896878281670732)) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 675616911396012040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3293443) (lf 107764488110112) (lf 3293443) (lf 3293443)) (lf 9150539907251877609496))) (node (node (node (lf 188423) (lf 1116987273641361452) (lf 188423) (lf 188423)) (node (lf 401453) (lf 134702523580428) (lf 401453) (lf 401453)) (node (lf 2040021) (lf 855780690384781320) (lf 2040021) (lf 2040021)) (node (lf 3260743) (lf 8191237178713918963774) (lf 3260743) (lf 3260743))) (node (node (lf 10134659219) (lf 13690830900) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814563866) (lf 137999715434528) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 7674728317161321299980) (lf 15504007331) (lf 15504007331)) (lf 1116976279532273688)) (node (node (lf 18143888236557) (lf 126457528025146) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 1103486374122078256) (lf 112713432342661) (lf 112713432342661)) (node (lf 1728691) (lf 7305676347593705472022) (lf 1728691) (lf 1728691)) (lf 126458870718560)) (node (node (lf 6778298403) (lf 8412724220483030745172) (lf 6778298403) (lf 6778298403)) (node (lf 112713566560397) (lf 81366008102920) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326221) (lf 7674593222366639472676) (lf 3326221) (lf 3326221)) (lf 900805692213329948))) (node (node (node (lf 1269899) (lf 8412616112101741101100) (lf 1269899) (lf 1269899)) (node (lf 100067571941522) (lf 1130500273425743892) (lf 100067571941522) (lf 100067571941522)) (node (lf 1117015867118911640) (lf 909831583300042760) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3277151)) (node (node (lf 117108525703317) (lf 16643981364) (lf 117108525703317) (lf 117108525703317)) (node (lf 105565935550622) (lf 134705073340448) (lf 105565935550622) (lf 105565935550622)) (node (lf 9003074083391570215076) (lf 891794094777696276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1026915279751708683)) (node (node (lf 1302559) (lf 8412616123096857378880) (lf 1302559) (lf 1302559)) (node (lf 179225227747334) (lf 134703463465030) (lf 179225227747334) (lf 179225227747334)) (node (lf 25233924214) (lf 1044942875756363798) (lf 25233924214) (lf 25233924214)) (lf 8412417942723020161048)) (node (node (lf 127005875298467) (lf 15436873824) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 765694402843820040) (lf 1712209) (lf 1712209)) (node (lf 3424537) (lf 1044946175230820388) (lf 3424537) (lf 3424537)) (lf 9150404801462079504412))))) (node (node (node (node (node (lf 155653) (lf 1008892084880883740) (lf 155653) (lf 155653)) (node (lf 3288653861) (lf 134699569741832) (lf 3288653861) (lf 3288653861)) (node (lf 12396644407632368042000) (lf 909809593067159560) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3178785) (lf 7305703377987562766374) (lf 3178785) (lf 3178785))) (node (node (lf 80999653353768227677749252) (lf 8412634126500250615852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 169328347742228) (lf 1130511268542185492) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 936857579513495560) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 954846693886673028) (lf 12214288438) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028256) (lf 1130494776941264932) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288167) (lf 7305649324896429572116) (lf 135805324288167) (lf 135805324288167)) (lf 125351036878855)) (node (node (lf 2080595991) (lf 8265096213702441074752) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 134705074077790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17249018041) (lf 1044957169407737878) (lf 17249018041) (lf 17249018041)) (lf 8412490000317058220056))) (node (node (node (lf 1335431) (lf 8412634117704157593628) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 16443179016) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 107756703186952) (lf 14295916739) (lf 14295916739)) (node (lf 3391789) (lf 1044949473899970598) (lf 3391789) (lf 3391789))) (node (node (lf 1187975) (lf 136350985551916) (lf 1187975) (lf 1187975)) (node (lf 135802102669463) (lf 1130500273559961622) (lf 135802102669463) (lf 135802102669463)) (node (lf 630813) (lf 7231790286609372577804) (lf 630813) (lf 630813)) (lf 3539321)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 1130496976098770982) (lf 5033730115) (lf 5033730115)) (node (lf 1117020816129425608) (lf 909828289731313684) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 900825487650652224)) (node (node (lf 53330676293661) (lf 9150566955237920948296) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638077641) (lf 1130514570432561222) (lf 15638077641) (lf 15638077641)) (node (lf 17249018081) (lf 127554354970656) (lf 17249018081) (lf 17249018081)) (lf 9150449835259330035736))) (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 1103463281961631756) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728663) (lf 101166210138120) (lf 1728663) (lf 1728663)) (node (lf 3375425) (lf 936853188446388286) (lf 3375425) (lf 3375425))) (node (node (lf 5435957257) (lf 981894675969933364) (lf 5435957257) (lf 5435957257)) (node (lf 105565532897432) (lf 1130493676758532122) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321425) (lf 7305649320498383061004) (lf 15101321425) (lf 15101321425)) (lf 819738704125280280)) (node (node (lf 85232590957989897477251082) (lf 918844280247222330) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 1130500274902138922) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007251) (lf 882787994900365334) (lf 2007251) (lf 2007251)) (lf 1008922874092453972)) (node (node (lf 11476967587) (lf 8412724216084984234060) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 765688905285599240) (lf 44535388921925) (lf 44535388921925)) (node (lf 3482023) (lf 891817184522125344) (lf 3482023) (lf 3482023)) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 918828887084318764) (lf 1630343) (lf 1630343)) (node (lf 12886352044) (lf 1130512367516958732) (lf 12886352044) (lf 12886352044)) (node (lf 2040009) (lf 999895880608120840) (lf 2040009) (lf 2040009)) (node (lf 3162443) (lf 8191246189211708604484) (lf 3162443) (lf 3162443))) (node (node (lf 12013756563) (lf 1117009263874179124) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 16443179040) (lf 1564735) (lf 1564735)) (node (lf 195719848296484) (lf 6493929535256949604372) (lf 195719848296484) (lf 195719848296484)) (lf 918820094950866972)) (node (node (lf 2214830101) (lf 14227767354) (lf 2214830101) (lf 2214830101)) (node (lf 125907840311429) (lf 1130512369932877872) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023543) (lf 8191147084731138834454) (lf 2023543) (lf 2023543)) (lf 136354877988984)) (node (node (lf 55528894341157) (lf 9150611997831264501844) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697860) (lf 855765297221763080) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3293455) (lf 7305703376888051138596) (lf 3293455) (lf 3293455)) (lf 1026906483658752028)))) (node (node (node (node (lf 286731) (lf 7822284264148849655836) (lf 286731) (lf 286731)) (node (lf 162730942447652) (lf 134700240912392) (lf 162730942447652) (lf 162730942447652)) (node (lf 123709085556881) (lf 84664543035400) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326241) (lf 882806693175001126) (lf 3326241) (lf 3326241))) (node (node (lf 112710479126669) (lf 8265096202707324796972) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 1103496267847827476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868826) (lf 999913472794427400) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 8265006136212335362102) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389105) (lf 134702523777060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108013067185963206) (lf 6494001592850987663380) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 954863185621057590)) (node (node (lf 6375596055) (lf 119859653066816) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 1130512370872401982) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105595) (lf 828753601236353050) (lf 2105595) (lf 2105595)) (lf 10200973336))) (node (node (node (lf 1597579) (lf 8043735265026314502172) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458404) (lf 134703328296968) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728659) (lf 122052099178504) (lf 1728659) (lf 1728659)) (node (lf 3391797) (lf 882806693846089776) (lf 3391797) (lf 3391797))) (node (node (lf 1695883) (lf 12214255668) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 1130507970141470742) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576312652513886238) (lf 8191020978444014092300) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3359103)) (node (node (lf 101715094462613) (lf 119858981978166) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277955) (lf 138001058676774) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 7305793440084505690132) (lf 15906676909) (lf 15906676909)) (lf 954873081225707592)) (node (node (lf 87045020344130017658339344) (lf 9150611991234194735176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1486229663507824650) (lf 134705745281094) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3187075) (lf 891803990382395424) (lf 3187075) (lf 3187075)) (lf 8265060162915189489688))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 137998104789004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2023623) (lf 936839987327189000) (lf 2023623) (lf 2023623)) (node (lf 3547567) (lf 127556503666756) (lf 3547567) (lf 3547567))) (node (node (lf 11879456909) (lf 13422362676) (lf 11879456909) (lf 11879456909)) (node (lf 1116998273120780440) (lf 138001058578458) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1859683) (lf 1044928581433901068) (lf 1859683) (lf 1859683)) (lf 954846692946640920)) (node (node (lf 711654513434574986) (lf 1026930672914726970) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681115941660810297348) (lf 1130512369530224682) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023635) (lf 7674584207470803320854) (lf 2023635) (lf 2023635)) (lf 1117009265149542484)) (node (node (lf 12013854883) (lf 9150611993433217990732) (lf 12013854883) (lf 12013854883)) (node (lf 5436448837) (lf 891789696731021320) (lf 5436448837) (lf 5436448837)) (node (lf 3227913) (lf 127556502716448) (lf 3227913) (lf 3227913)) (lf 7527046286976412385308))) (node (node (node (lf 79791760533807327459983364) (lf 7822284272944942678060) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 1103464382010146836) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 108863999754248) (lf 16711950549) (lf 16711950549)) (node (lf 3342667) (lf 1044949476047454278) (lf 3342667) (lf 3342667))) (node (node (lf 29139004497941) (lf 1026943867054456884) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 134703328296992) (lf 4228341815) (lf 4228341815)) (node (lf 125909316706469) (lf 7674521155976508391444) (lf 125909316706469) (lf 125909316706469)) (lf 126454307282972)) (node (node (lf 103914386186381) (lf 1026943867054456890) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 1130517867491098672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712130791) (lf 891813891356016662) (lf 16712130791) (lf 16712130791)) (lf 6346382606463792283672)) (node (node (lf 125355869642914) (lf 123159932829786) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 936830091722391560) (lf 14027448523) (lf 14027448523)) (node (lf 3227925) (lf 891813892295540772) (lf 3227925) (lf 3227925)) (lf 7084369465202851627036)))) (node (node (node (node (lf 548899) (lf 9150449837458353291292) (lf 548899) (lf 548899)) (node (lf 10994520700901422022666) (lf 16844587016) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1008921229322190992) (lf 909811792090447880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260711) (lf 999900283486847014) (lf 3260711) (lf 3260711))) (node (node (lf 112711552966797) (lf 8265123224305089069100) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 138004279754772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745557) (lf 5682263784414951669772) (lf 745557) (lf 745557)) (lf 3359091)) (node (node (lf 10256632915856606773254) (lf 8412616117599299239990) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197695665) (lf 1103489671851704356) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108013067185733798) (lf 8191102047635353419796) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 12214255627)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614661) (lf 1130525565012131902) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105581) (lf 999900282681540634) (lf 2105581) (lf 2105581)) (lf 9150404799263056248856))) (node (node (node (lf 7158066364012550996100) (lf 116558702215196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 134703730999304) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 792723697592205320) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359031) (lf 7305793455477668479024) (lf 3359031) (lf 3359031))) (node (node (lf 927828394321723526) (lf 123151745237044) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651925142) (lf 1130512368188047382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070927) (lf 7231799293808627335180) (lf 14967070927) (lf 14967070927)) (lf 3539327)) (node (node (lf 101165338640532) (lf 125356540198966) (lf 101165338640532) (lf 101165338640532)) (node (lf 13624729795) (lf 1130512369261789222) (lf 13624729795) (lf 13624729795)) (node (lf 974947) (lf 8191246162823429537812) (lf 974947) (lf 974947)) (lf 13422878792)) (node (node (lf 87046201075363972919787536) (lf 8265096220299510841420) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410282221763) (lf 134705745363024) (lf 120410282221763) (lf 120410282221763)) (node (lf 3252619) (lf 891809487940616224) (lf 3252619) (lf 3252619)) (lf 8265096191712208519192))) (node (node (node (lf 13221798021) (lf 954857684640104492) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1130496974353940492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568218308758) (lf 909820588183601160) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162439) (lf 127556906319946) (lf 3162439) (lf 3162439))) (node (node (lf 1543675923) (lf 1008918473160097844) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 1130514567479771162) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 1044931879968833548) (lf 15369789635) (lf 15369789635)) (lf 1026904287253135384)) (node (node (lf 981871590588432522) (lf 981896874993221690) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 138004279935018) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056371) (lf 7305658333195195957270) (lf 2056371) (lf 2056371)) (lf 14630871130)) (node (node (lf 8338730055520019054755) (lf 8412697198885266473044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323595) (lf 127552744161288) (lf 130306155323595) (lf 130306155323595)) (node (lf 3195149) (lf 6494001601647080685604) (lf 3195149) (lf 3195149)) (lf 94568469331996))) (node (node (node (lf 352267) (lf 105564659515436) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1103473178103300116) (lf 3959873587) (lf 3959873587)) (node (lf 16711852185) (lf 15570763784) (lf 16711852185) (lf 16711852185)) (lf 3391829)) (node (node (lf 83418980732527781374738436) (lf 15301640244) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565935550622) (lf 138002265882656) (lf 105565935550622) (lf 105565935550622)) (node (lf 9003074085041039229124) (lf 1044919785877618708) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1008900883591462956)) (node (node (lf 103364630364300) (lf 15301640250) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 134702926594110) (lf 1630279) (lf 1630279)) (node (lf 2023607) (lf 7305793441184017317910) (lf 2023607) (lf 2023607)) (lf 7822122132363240767512)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 82465519747080) (lf 14966972619) (lf 14966972619)) (node (lf 3277079) (lf 7674728330355460833316) (lf 3277079) (lf 3277079)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (node (lf 11544125578) (lf 137999849668616) (lf 11544125578) (lf 11544125578)) (node (lf 6107603027) (lf 93461307195400) (lf 6107603027) (lf 6107603027)) (node (lf 3195179) (lf 8191237165519779430438) (lf 3195179) (lf 3195179))) (node (node (lf 7527046286980976582794) (lf 123156845821996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091751) (lf 1130493676490096662) (lf 105015777091751) (lf 105015777091751)) (node (lf 794701) (lf 6272559594774731063308) (lf 794701) (lf 794701)) (lf 3424633)) (node (node (lf 12282224791) (lf 8265060179407863906358) (lf 12282224791) (lf 12282224791)) (node (lf 1153027620231119024) (lf 1130514568150859812) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835915977) (lf 7674638249566820237332) (lf 136904835915977) (lf 136904835915977)) (lf 119856096297018)) (node (node (lf 999903581552459926) (lf 116561655005256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15638012103) (lf 1103496271069052996) (lf 15638012103) (lf 15638012103)) (node (lf 1941693) (lf 747687700647411744) (lf 1941693) (lf 1941693)) (lf 10201022488))) (node (node (node (lf 4630585349) (lf 119857237147676) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 134705073340424) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295802005) (lf 936838887815544840) (lf 14295802005) (lf 14295802005)) (node (lf 3440955) (lf 1044943977012838448) (lf 3440955) (lf 3440955))) (node (node (lf 3288473613) (lf 1026926274868150324) (lf 3288473613) (lf 3288473613)) (node (lf 106115288719513) (lf 1130525562327777302) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338081) (lf 7674539165976971395084) (lf 6510338081) (lf 6510338081)) (lf 123154362793995)) (node (node (lf 50031738740763) (lf 981890277923356730) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 1130517866820010022) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1666396739890462770) (lf 1044957169273520148) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008918475777507404)) (node (node (lf 2886000675) (lf 9150539935839179931724) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 693631310173929480) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3318163) (lf 108863999754272) (lf 3318163) (lf 3318163)) (lf 8265123213309972791320))) (node (node (node (lf 319495) (lf 7379517379178834346028) (lf 319495) (lf 319495)) (node (lf 4362477613) (lf 138001058463756) (lf 4362477613) (lf 4362477613)) (node (lf 1745049) (lf 882802288551657480) (lf 1745049) (lf 1745049)) (node (lf 3293511) (lf 7674737351848366751806) (lf 3293511) (lf 3293511))) (node (node (lf 10403094675) (lf 981901273039798324) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 134701314785312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1035953273856082082) (lf 7674737324360576057356) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 85765396856839)) (node (node (lf 2214830107) (lf 13690830906) (lf 2214830107) (lf 2214830107)) (node (lf 125908377215173) (lf 1130507971886301232) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224480056518695862450) (lf 828759098526138390) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15033491552)) (node (node (lf 3557138469) (lf 1035951073825390676) (lf 3557138469) (lf 3557138469)) (node (lf 130306155323589) (lf 738671705165299720) (lf 130306155323589) (lf 130306155323589)) (node (lf 3162383) (lf 1044926384021225508) (lf 3162383) (lf 3162383)) (lf 918820090991247388))) (node (node (node (lf 1400971) (lf 109962706092076) (lf 1400971) (lf 1400971)) (node (lf 29140480991253) (lf 134702523645972) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 936853181466918920) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 117108525670533) (lf 900819985864540214) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819284126) (lf 138003608223776) (lf 12819284126) (lf 12819284126)) (node (lf 9003074085041038983332) (lf 936830091722489876) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9060171828)) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (node (lf 179225160597510) (lf 138001998348358) (lf 179225160597510) (lf 179225160597510)) (node (lf 25233924214) (lf 7674737329858134196246) (lf 25233924214) (lf 25233924214)) (lf 1035913686402957336)) (node (node (lf 100066766635142) (lf 136354475212896) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436448841) (lf 792716001010696200) (lf 5436448841) (lf 5436448841)) (node (lf 3195163) (lf 8191291207615796346916) (lf 3195163) (lf 3195163)) (lf 864776894657544220))))) (node (node (node (node (node (lf 548869) (lf 1026906483658801180) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 137998104625160) (lf 2617548809) (lf 2617548809)) (node (lf 114912858317001) (lf 936831191234035720) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211553) (lf 7674638259462424887334) (lf 3211553) (lf 3211553))) (node (node (lf 81000833945388945089052676) (lf 1035940076024594476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1103490770289606676) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 999907975236206600) (lf 122610245001371) (lf 122610245001371)) (lf 3391845)) (node (node (lf 954848892909928580) (lf 1116992771199549494) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926222913568) (lf 1130496975964553252) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608413863) (lf 7674584206371291693076) (lf 128108608413863) (lf 128108608413863)) (lf 1105972)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 138003608961118) (lf 1646665) (lf 1646665)) (node (lf 16712016057) (lf 891797393312579610) (lf 16712016057) (lf 16712016057)) (lf 954846689523826712))) (node (node (node (lf 1597575) (lf 1035940074950852636) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 16845832200) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 108856349032456) (lf 14295916691) (lf 14295916691)) (node (lf 3440941) (lf 1044931881982099498) (lf 3440941) (lf 3440941))) (node (node (lf 1302673) (lf 900819985864507444) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 134702523662358) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 18143619768329) (lf 8265123229802647207990) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 1103478676869480486) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093896) (lf 936849887495585812) (lf 136355080093896) (lf 136355080093896)) (lf 126456723202112)) (node (node (lf 35736342700049) (lf 123158724870216) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 1103496271203270726) (lf 1663051) (lf 1663051)) (node (lf 17249018049) (lf 792724797103849504) (lf 17249018049) (lf 17249018049)) (lf 7527172385566955733016))) (node (node (node (lf 4630683653) (lf 9150593952646429409308) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 1130484879725854732) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827015) (lf 882796790993436680) (lf 1827015) (lf 1827015)) (node (lf 3408193) (lf 891820490707484740) (lf 3408193) (lf 3408193))) (node (node (lf 3288604689) (lf 1008916274136809524) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 1130494776270176282) (lf 136352328261814) (lf 136352328261814)) (node (lf 17248821471) (lf 1044925282898968588) (lf 17248821471) (lf 17248821471)) (lf 83571943882776)) (node (node (lf 85232590957989897410068490) (lf 954873077803057210) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 138001058709546) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007219) (lf 891795194289324054) (lf 2007219) (lf 2007219)) (lf 1026937272333533268)) (node (node (lf 12013838499) (lf 123158993305676) (lf 12013838499) (lf 12013838499)) (node (lf 5436448843) (lf 792710503452475400) (lf 5436448843) (lf 5436448843)) (node (lf 3383707) (lf 891820483057057824) (lf 3383707) (lf 3383707)) (lf 136349643374616))) (node (node (node (lf 4899020805) (lf 954857684640153644) (lf 4899020805) (lf 4899020805)) (node (lf 11879678096) (lf 1130514566540247052) (lf 11879678096) (lf 11879678096)) (node (lf 1646745) (lf 127555160375304) (lf 1646745) (lf 1646745)) (node (lf 3195211) (lf 1044943978355015748) (lf 3195211) (lf 3195211))) (node (node (lf 14161240211) (lf 1008926169741606964) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 16845832224) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425541) (lf 828744804740546580) (lf 128108474425541) (lf 128108474425541)) (lf 954848891969896476)) (node (node (lf 1946329101) (lf 1008926169741606970) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182341) (lf 1103492971191943216) (lf 125908377182341) (lf 125908377182341)) (node (lf 991351) (lf 1044931880639922198) (lf 991351) (lf 991351)) (lf 16643981319)) (node (node (lf 125905692565667) (lf 15436775508) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697804) (lf 882786895388639240) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3326223) (lf 7674638258362913259556) (lf 3326223) (lf 3326223)) (lf 10469408796)))) (node (node (node (node (lf 548875) (lf 8043645193033766928412) (lf 548875) (lf 548875)) (node (lf 162730942447624) (lf 137998775795720) (lf 162730942447624) (lf 162730942447624)) (node (lf 1008921229322191048) (lf 101165404733448) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 95118293049477) (lf 8412670155297269645356) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 1103503964429336596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331803290) (lf 127557308121096) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3408241)) (node (node (lf 10256524826167014998022) (lf 105565330604086) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197744825) (lf 138001058660388) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108013067185963174) (lf 828753600833699860) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 954863185889493046)) (node (node (lf 6375858207) (lf 1035951072483213376) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 1130514569895690302) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056429) (lf 7305658335394219212826) (lf 2056429) (lf 2056429)) (lf 1116976278525083672))) (node (node (node (lf 1335443) (lf 8265096193911231774748) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458380) (lf 138001863180296) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 15569518600) (lf 14698569875) (lf 14698569875)) (node (lf 3424565) (lf 891813893100847152) (lf 3424565) (lf 3424565))) (node (node (lf 1302663) (lf 109955995090996) (lf 1302663) (lf 1302663)) (node (lf 135802505322647) (lf 1103489670912180246) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321435) (lf 1044916486805815308) (lf 15101321435) (lf 15101321435)) (lf 3383707)) (node (node (lf 10268893333) (lf 8412724203990356328502) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 1130507971215212582) (lf 13624713411) (lf 13624713411)) (node (lf 15906480301) (lf 7674728321559367811092) (lf 15906480301) (lf 15906480301)) (lf 1008916276754251848)) (node (node (lf 87046200935750735069642768) (lf 15436677192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1486237360156401674) (lf 1130517869235929162) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 3195139) (lf 936839987327189024) (lf 3195139) (lf 3195139)) (lf 112160387203096))) (node (node (node (lf 13221601413) (lf 819749693805723692) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 1130493675819008012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1630359) (lf 127554489204744) (lf 1630359) (lf 1630359)) (node (lf 3178821) (lf 936857586492899398) (lf 3178821) (lf 3178821))) (node (node (lf 14026940557) (lf 1117002666804314164) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261784) (lf 1130507970409906202) (lf 136352328261784) (lf 136352328261784)) (node (lf 6778806339) (lf 828759097855049740) (lf 6778806339) (lf 6778806339)) (lf 981868290710913048)) (node (node (lf 8043492070650799079562) (lf 13422362682) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111478853827) (lf 1130514568553513002) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023603) (lf 1044925283570057238) (lf 2023603) (lf 2023603)) (lf 1008926172627337306)) (node (node (lf 15235080355) (lf 15436709964) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 909804095508938760) (lf 44535388872717) (lf 44535388872717)) (node (lf 3260681) (lf 936857579513495584) (lf 3260681) (lf 3260681)) (lf 7822194192156302082076))) (node (node (node (lf 1138699) (lf 8043645201829859950636) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 1130485979774369812) (lf 3691421747) (lf 3691421747)) (node (lf 15101239449) (lf 111063023042568) (lf 15101239449) (lf 15101239449)) (node (lf 3178833) (lf 1044949476315889738) (lf 3178833) (lf 3178833))) (node (node (lf 46731190542357) (lf 126458870366260) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 138001863180320) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 1044917586854330388) (lf 130307766132933) (lf 130307766132933)) (lf 10470121500)) (node (node (lf 103914386137229) (lf 126458870366266) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670170696942895236) (lf 1130525564072607792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040055) (lf 936849887629803542) (lf 2040055) (lf 2040055)) (lf 702645108243398680)) (node (node (lf 1026915284114751620) (lf 9150593986731289870426) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 999880487445102600) (lf 14027448519) (lf 14027448519)) (node (lf 3162391) (lf 936849888569327652) (lf 3162391) (lf 3162391)) (lf 7379517370382741323804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527172387765978988572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342096881098178570) (lf 134701180551176) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1008921229322158224) (lf 936833390257324040) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3309863) (lf 127555698212902) (lf 3309863) (lf 3309863))) (node (node (lf 6346382602072256233604) (lf 119858310889516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091763) (lf 1130488178931875862) (lf 105015777091763) (lf 105015777091763)) (node (lf 745549) (lf 666609712812425228) (lf 745549) (lf 745549)) (lf 3252619)) (node (node (lf 12282175639) (lf 9150485880549023481910) (lf 12282175639) (lf 12282175639)) (node (lf 869299194305118384) (lf 1130511269615927332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108012517094375590) (lf 1044926382947483668) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 109960223064122)) (node (node (lf 12819095703) (lf 136352327729216) (lf 12819095703) (lf 12819095703)) (node (lf 128106595147973) (lf 134705745215550) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105533) (lf 8191210137324945391642) (lf 2105533) (lf 2105533)) (lf 900803493190123544))) (node (node (node (lf 872488965) (lf 9150539909450900865052) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 138002265882632) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916741) (lf 101166075904008) (lf 14295916741) (lf 14295916741)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567))) (node (node (lf 1187857) (lf 475188) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1130514567211335702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 7305586270103599759372) (lf 14967070879) (lf 14967070879)) (lf 83571943604235)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1103492970520854566) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 1044943975133790228) (lf 974899) (lf 974899)) (lf 1117002667811340360)) (node (node (lf 1335331) (lf 8412670172889455689804) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 134705745477726) (lf 120410416439491) (lf 120410416439491)) (node (lf 3260675) (lf 127555160375328) (lf 3260675) (lf 3260675)) (lf 8412670144302153367576))) (node (node (node (lf 1105927) (lf 1008900880973856812) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1103478675124649996) (lf 1450033) (lf 1450033)) (node (lf 1843413) (lf 999892582073188360) (lf 1843413) (lf 1843413)) (node (lf 3211591) (lf 127557308973136) (lf 3211591) (lf 3211591))) (node (node (lf 1812111379) (lf 1026932871938015284) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629418) (lf 1130525562596212762) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 891813890684928012) (lf 15369789603) (lf 15369789603)) (lf 126454038847512)) (node (node (lf 1286173) (lf 1008918473160097850) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 134702523875376) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859795) (lf 7674593214670058078230) (lf 1859795) (lf 1859795)) (lf 1117012563684425818)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 675621309442588680) (lf 114912724082829) (lf 114912724082829)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301)) (lf 85765799706652))) (node (node (node (lf 614411) (lf 9150449846254446313516) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 1130494775867523092) (lf 12282388643) (lf 12282388643)) (node (lf 15101141145) (lf 882809985133166600) (lf 15101141145) (lf 15101141145)) (lf 3211615)) (node (node (lf 117108525670547) (lf 1117018059967332404) (lf 117108525670547) (lf 117108525670547)) (node (lf 12886466742) (lf 134704133701664) (lf 12886466742) (lf 12886466742)) (node (lf 9003074085041039229092) (lf 101165002129428) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1026915279751708679)) (node (node (lf 846763051944411276) (lf 1884218) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468213065706651654) (lf 138001461477438) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 2039929) (lf 7674728322658879438870) (lf 2039929) (lf 2039929)) (lf 8043483061248158040088)) (node (node (lf 3691307043) (lf 125359358771296) (lf 3691307043) (lf 3691307043)) (node (lf 14966972615) (lf 738672804676943880) (lf 14966972615) (lf 14966972615)) (node (lf 3293463) (lf 7674737337554715590692) (lf 3293463) (lf 3293463)) (lf 8412535038512355262492)))) (node (node (node (node (lf 1335429) (lf 7822338307344378200092) (lf 1335429) (lf 1335429)) (node (lf 94569476931722) (lf 138000118136840) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 96760244731912) (lf 5704933395) (lf 5704933395)) (node (lf 3244331) (lf 7674737338654227218470) (lf 3244331) (lf 3244331))) (node (node (lf 7527046286980775231620) (lf 125355869110316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 1130494776001740822) (lf 105015777091735) (lf 105015777091735)) (node (lf 794653) (lf 6493920523659648335884) (lf 794653) (lf 794653)) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 8412634131997808754742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1153027620096901296) (lf 1103496268921569316) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1117020816129425608) (lf 1044931880505704468) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1105978)) (node (node (lf 35736342749209) (lf 9150539933640156676168) (lf 35736342749209) (lf 35736342749209)) (node (lf 14027399365) (lf 1130517868833275972) (lf 14027399365) (lf 14027399365)) (node (lf 1153058959936815292) (lf 792723697592205344) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 7822284261949826400280))) (node (node (node (lf 1409392645) (lf 9150566931048665137180) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 138003608223752) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098995421161226388) (lf 127554354970632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522875) (lf 1044949474571059248) (lf 3522875) (lf 3522875))) (node (node (lf 5435957261) (lf 12885426228) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 134705744887830) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332689952801) (lf 101164465258508) (lf 53332689952801) (lf 53332689952801)) (lf 15436144651)) (node (node (lf 50031738707987) (lf 1008911876090232890) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 1130525563401519142) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 747680004065984534) (lf 2023669) (lf 2023669)) (lf 1008918476045942860)) (node (node (lf 3422871587) (lf 8265123241897275113548) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 76967961526280) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3326211) (lf 114361557975072) (lf 3326211) (lf 3326211)) (lf 119856968712216))) (node (node (node (lf 581639) (lf 8412535047308448284716) (lf 581639) (lf 581639)) (node (lf 532529) (lf 1130507969470382092) (lf 532529) (lf 532529)) (node (lf 1843401) (lf 891809487940616200) (lf 1843401) (lf 1843401)) (node (lf 3342663) (lf 1044943977952362558) (lf 3342663) (lf 3342663))) (node (node (lf 12013707411) (lf 1008922871206674484) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 137999849668640) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1044943974596919308) (lf 1876069) (lf 1876069)) (lf 85770967089180)) (node (node (lf 15944730714125) (lf 981901273039798330) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 1103489672657010736) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040053) (lf 7231916392896497319958) (lf 2040053) (lf 2040053)) (lf 1117015861950873696)) (node (node (lf 6778363941) (lf 123159530176596) (lf 6778363941) (lf 6778363941)) (node (lf 114912724033677) (lf 747678904554258440) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211535) (lf 1044928583044513828) (lf 3211535) (lf 3211535)) (lf 954848888547082268))) (node (node (node (lf 1663115) (lf 7822338316140471222316) (lf 1663115) (lf 1663115)) (node (lf 169328347856932) (lf 138001058529300) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376087627) (lf 909834881834975240) (lf 6376087627) (lf 6376087627)) (lf 3342687)) (node (node (lf 702645114753925252) (lf 954863182198292534) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581121) (lf 16443572256) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 127553281196052) (lf 128108608643271) (lf 128108608643271)) (lf 109960223064116)) (node (node (lf 2214846487) (lf 9150485886046581620800) (lf 2214846487) (lf 2214846487)) (node (lf 15503794375) (lf 138002266783818) (lf 15503794375) (lf 15503794375)) (node (lf 3080313) (lf 8191246163922941165590) (lf 3080313) (lf 3080313)) (lf 9150287705672744402968)) (node (node (lf 126455045701766) (lf 15436906596) (lf 126455045701766) (lf 126455045701766)) (node (lf 6510223437) (lf 101165136265224) (lf 6510223437) (lf 6510223437)) (node (lf 3244315) (lf 1044949473765752868) (lf 3244315) (lf 3244315)) (lf 900805692213379100))))) (node (node (node (node (node (lf 548871) (lf 10469457948) (lf 548871) (lf 548871)) (node (lf 3288653833) (lf 134700106678280) (lf 3288653833) (lf 3288653833)) (node (lf 123709085573325) (lf 999881586956746760) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244321) (lf 1044931881713664038) (lf 3244321) (lf 3244321))) (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 1130512368053829652) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 127556636950536) (lf 120410684874907) (lf 120410684874907)) (lf 3424613)) (node (node (lf 954848893111279748) (lf 7379562420672666271798) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 106115691421881) (lf 1103478676735262756) (lf 106115691421881) (lf 106115691421881)) (node (lf 127008828350631) (lf 8191093040436098662420) (lf 127008828350631) (lf 127008828350631)) (lf 1138740)) (node (node (lf 6375596059) (lf 9150539929242110165056) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 16443572408) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445854497302812360888) (lf 936833390257373210) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981868287690702872))) (node (node (node (lf 1204363) (lf 112160655638556) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 134702925594632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 111055640723464) (lf 1794259) (lf 1794259)) (node (lf 3457325) (lf 891813892698193962) (lf 3457325) (lf 3457325))) (node (node (lf 1695889) (lf 1008906378532012084) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 138001058545686) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338139) (lf 7453151215494289850380) (lf 6510338139) (lf 6510338139)) (lf 3219847)) (node (node (lf 18143619751945) (lf 8412697182392592056374) (lf 18143619751945) (lf 18143619751945)) (node (lf 5570617411) (lf 1130500274633703462) (lf 5570617411) (lf 5570617411)) (node (lf 136355080077512) (lf 999900282278887444) (lf 136355080077512) (lf 136355080077512)) (lf 12885426187)) (node (node (lf 53328528744465) (lf 9150593976835685220424) (lf 53328528744465) (lf 53328528744465)) (node (lf 50032947060803) (lf 1130517868967493702) (lf 50032947060803) (lf 50032947060803)) (node (lf 17248821441) (lf 101166210138144) (lf 17248821441) (lf 17248821441)) (lf 8265042148516679974936))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1130485979237498892) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023647) (lf 891803990382395400) (lf 2023647) (lf 2023647)) (node (lf 3440961) (lf 936856486981271620) (lf 3440961) (lf 3440961))) (node (node (lf 5436088337) (lf 1026930672914726964) (lf 5436088337) (lf 5436088337)) (node (lf 1116998273120780440) (lf 1130496975293464602) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17248821457) (lf 828753600296828940) (lf 17248821457) (lf 17248821457)) (lf 900803497418096664)) (node (node (lf 120407194837147) (lf 981894675969933370) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926090784102505085681668) (lf 1130507971483648042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056439) (lf 127553415413782) (lf 2056439) (lf 2056439)) (lf 126458065379412)) (node (node (lf 15235063971) (lf 9150593979034708475980) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 101164465094664) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178761) (lf 936856480001851424) (lf 3178761) (lf 3178761)) (lf 774704901304713244))) (node (node (node (lf 4899086345) (lf 1008900880973905964) (lf 4899086345) (lf 4899086345)) (node (lf 105564995944592) (lf 1130517865075179532) (lf 105564995944592) (lf 105564995944592)) (node (lf 2039961) (lf 104465953177608) (lf 2039961) (lf 2039961)) (node (lf 3244363) (lf 8191291225207982391364) (lf 3244363) (lf 3244363))) (node (node (lf 7748434236364146507923) (lf 14630469684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592315) (lf 134702925594656) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 7231799298206673846292) (lf 128108474425509) (lf 128108474425509)) (lf 981870490002604060)) (node (node (lf 86322065875085) (lf 126458467663930) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 1130514568956166192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121147447) (lf 855785094336987158) (lf 8121147447) (lf 8121147447)) (lf 16643981323)) (node (node (lf 125905692565637) (lf 136353669906516) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 891794094777597960) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178773) (lf 1044931881579446308) (lf 3178773) (lf 3178773)) (lf 1116978477548339228)))) (node (node (node (node (lf 286739) (lf 8265006121918684200988) (lf 286739) (lf 286739)) (node (lf 162730942431240) (lf 137999044263944) (lf 162730942431240) (lf 162730942431240)) (node (lf 8265082710607389065360) (lf 882790193923571720) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 112710479093893) (lf 1035944474071171116) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 1130525562193559572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020317460381850) (lf 127558247759880) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457393)) (node (node (lf 10256632912558071889926) (lf 9150449851752004452406) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 141300197744817) (lf 1103486373316771876) (lf 141300197744817) (lf 141300197744817)) (node (lf 1044962122311188646) (lf 7305658332095684329492) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 981884783653765174)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (node (lf 1477224663142154308) (lf 1103496270666399806) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2056381) (lf 7305703371390492999706) (lf 2056381) (lf 2056381)) (lf 7379517368183718068248))) (node (node (node (lf 1597587) (lf 8412670146501176623132) (lf 1597587) (lf 1597587)) (node (lf 1351106279510409228) (lf 134703462531080) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 747687700647411720) (lf 1744981) (lf 1744981)) (node (lf 3473717) (lf 936849889374634032) (lf 3473717) (lf 3473717))) (node (node (lf 1695879) (lf 116553870164020) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 1130511268676403222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 6124994649384040972300) (lf 123710025195727) (lf 123710025195727)) (lf 3408255)) (node (node (lf 12416393367) (lf 123157516910646) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 1103489671985922086) (lf 14161584323) (lf 14161584323)) (node (lf 663601) (lf 8191237155624174780436) (lf 663601) (lf 663601)) (lf 1026930675263766600)) (node (node (lf 87046201075363972919820312) (lf 136352864600136) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1486237360089219082) (lf 1130525565817438282) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 3219847) (lf 127554489204768) (lf 3219847) (lf 3219847)) (lf 9150503878454858579992))) (node (node (node (lf 11074183301) (lf 864785690750517292) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1103473177566429196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2023575) (lf 792726996127137800) (lf 2023575) (lf 2023575)) (node (lf 3195205) (lf 999907981276201030) (lf 3195205) (lf 3195205))) (node (node (lf 14027202705) (lf 954875276826345524) (lf 14027202705) (lf 14027202705)) (node (lf 34638576115755) (lf 1130511268944838682) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806307) (lf 7231916387398939181068) (lf 6778806307) (lf 6778806307)) (lf 1008889888475185176)) (node (node (lf 981871590655615114) (lf 1117002666804314170) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747289283) (lf 1130517867088445482) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056419) (lf 828753600967917590) (lf 2056419) (lf 2056419)) (lf 126458468065370)) (node (node (lf 12013887651) (lf 136353133035596) (lf 12013887651) (lf 12013887651)) (node (lf 5167947789) (lf 936825693675814920) (lf 5167947789) (lf 5167947789)) (node (lf 3326217) (lf 127556636950560) (lf 3326217) (lf 3326217)) (lf 8043555121041219354652))) (node (node (node (lf 106507) (lf 8265006130714777223212) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1130488178797658132) (lf 3959857203) (lf 3959857203)) (node (lf 16711852233) (lf 114361557975048) (lf 16711852233) (lf 16711852233)) (node (lf 3244369) (lf 1044957173300052048) (lf 3244369) (lf 3244369))) (node (node (lf 46732801155093) (lf 15033172020) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732417495893935570974) (lf 134703462531104) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 130307766132901) (lf 828747003763834900) (lf 130307766132901) (lf 130307766132901)) (lf 94567060111404)) (node (node (lf 86321998758028) (lf 15033172026) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670172895966150788) (lf 134705745100848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023655) (lf 999900282413105174) (lf 2023655) (lf 2023655)) (lf 702645108646051864)) (node (node (lf 125355399856260) (lf 125358956118106) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 127553281097736) (lf 14966989007) (lf 14966989007)) (node (lf 3211543) (lf 127555698196516) (lf 3211543) (lf 3211543)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1106053) (lf 8265042150715703230492) (lf 1106053) (lf 1106053)) (node (lf 1342104577746755594) (lf 137999715434504) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1008921229187940496) (lf 90162369658888) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3457321) (lf 7305793449980110340134) (lf 3457321) (lf 3457321))) (node (node (lf 7526974222789667537028) (lf 8412724198492798189612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 134700240994326) (lf 101717107957927) (lf 101717107957927)) (node (lf 745501) (lf 6051198665889813790732) (lf 745501) (lf 745501)) (lf 3375481)) (node (node (lf 100615985488019) (lf 7822338321638029361206) (lf 100615985488019) (lf 100615985488019)) (node (lf 1153027620231151800) (lf 1103490771363348516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835916005) (lf 828759098391920660) (lf 136904835916005) (lf 136904835916005)) (lf 116557292929082)) (node (node (lf 14966579351) (lf 8265060189303468556360) (lf 14966579351) (lf 14966579351)) (node (lf 14027399367) (lf 138004280098878) (lf 14027399367) (lf 14027399367)) (node (lf 2007277) (lf 7305793443383040573466) (lf 2007277) (lf 2007277)) (lf 954846689523875864))) (node (node (node (lf 1409359877) (lf 8265123215508996046876) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 134704133701640) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916693) (lf 882795691481792520) (lf 14295916693) (lf 14295916693)) (node (lf 3359035) (lf 8191237171017337569328) (lf 3359035) (lf 3359035))) (node (node (lf 1140957193) (lf 954868679756480564) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1103496267982045206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 1044917586317459468) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 112159246352395)) (node (node (lf 50029725442067) (lf 900825483422728250) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 1130514568285077542) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 7674755343157132083220) (lf 811059) (lf 811059)) (lf 954875280248963148)) (node (node (lf 2617548835) (lf 1035944476218654796) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 666609712007053320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3285391) (lf 104465953177632) (lf 3285391) (lf 3285391)) (lf 1035944472728993816))) (node (node (node (lf 73735) (lf 11543150636) (lf 73735) (lf 73735)) (node (lf 4362477613) (lf 1130500272888872972) (lf 4362477613) (lf 4362477613)) (node (lf 1745097) (lf 101166881308680) (lf 1745097) (lf 1745097)) (node (lf 3227975) (lf 7305793463174249873470) (lf 3227975) (lf 3227975))) (node (node (lf 1812127763) (lf 126457528025140) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 138004279803930) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 999900281742016524) (lf 15504007363) (lf 15504007363)) (lf 10200743947)) (node (node (lf 18143888236565) (lf 1026932871938015290) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 138001058758704) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859763) (lf 8191102048734865047574) (lf 1859763) (lf 1859763)) (lf 126458870685792)) (node (node (lf 3557072931) (lf 9150566961834990714964) (lf 3557072931) (lf 3557072931)) (node (lf 130305886871749) (lf 693635708220506120) (lf 130305886871749) (lf 130305886871749)) (node (lf 3260685) (lf 7305658340891777351716) (lf 3260685) (lf 3260685)) (lf 864776894657495068))) (node (node (node (lf 1155211) (lf 8265042159511796252716) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 1130496974890811412) (lf 12282388627) (lf 12282388627)) (node (lf 16711950489) (lf 891817184522125320) (lf 16711950489) (lf 16711950489)) (lf 3244383)) (node (node (lf 86321931657349) (lf 1884212) (lf 86321931657349) (lf 86321931657349)) (node (lf 12886466718) (lf 138002668584992) (lf 12886466718) (lf 12886466718)) (node (lf 9003056068993060733092) (lf 882786895388737556) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 1026915282100977708)) (node (node (lf 103364630315148) (lf 16643981370) (lf 103364630315148) (lf 103364630315148)) (node (lf 1468213065706651654) (lf 134703329247300) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 25233924214) (lf 8191237156723686408214) (lf 25233924214) (lf 25233924214)) (lf 8264843990133075312664)) (node (node (lf 1324087979878400006) (lf 9150612004428334268512) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 999913480378728646) (lf 747680004065902600) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3326231) (lf 1044943976207532068) (lf 3326231) (lf 3326231)) (lf 100066027552796)))) (node (node (node (node (lf 1597573) (lf 8043699236229295472668) (lf 1597573) (lf 1597573)) (node (lf 11476942986) (lf 134701985955848) (lf 11476942986) (lf 11476942986)) (node (lf 1745107) (lf 12348293128) (lf 1745107) (lf 1745107)) (node (lf 3260715) (lf 1044943976341749798) (lf 3260715) (lf 3260715))) (node (node (lf 1215988393138274310) (lf 9150611975841031946284) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 135802505339063) (lf 1130496975025029142) (lf 135802505339063) (lf 135802505339063)) (node (lf 696397) (lf 828743704692031500) (lf 696397) (lf 696397)) (lf 3473785)) (node (node (lf 1253401) (lf 112162400469046) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 1130525563267301412) (lf 1597507) (lf 1597507)) (node (lf 136355080093924) (lf 855785094202769428) (lf 136355080093924) (lf 136355080093924)) (lf 475147)) (node (node (lf 35736342732825) (lf 8412697192288196706376) (lf 35736342732825) (lf 35736342732825)) (node (lf 128107132035269) (lf 1130525565414785092) (lf 128107132035269) (lf 128107132035269)) (node (lf 778303) (lf 891802890870751264) (lf 778303) (lf 778303)) (lf 8265006119719660945432))) (node (node (node (lf 2483134469) (lf 8412724189696705167388) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 16443572232) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827027) (lf 765703198936973320) (lf 1827027) (lf 1827027)) (node (lf 3277119) (lf 882809992917844030) (lf 3277119) (lf 3277119))) (node (node (lf 2214731785) (lf 918844280247222324) (lf 2214731785) (lf 2214731785)) (node (lf 136901614297241) (lf 138004279771158) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510223393) (lf 891789696731185164) (lf 6510223393) (lf 6510223393)) (lf 702645113813434392)) (node (node (lf 85231410240267290920763402) (lf 12885426234) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 134705745018918) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056437) (lf 792716001010778134) (lf 2056437) (lf 2056437)) (lf 1026932874287022156)) (node (node (lf 6644097059) (lf 8412697194487219961932) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 738667307118723080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3350935) (lf 122058139484192) (lf 3350935) (lf 3350935)) (lf 123155503644696))) (node (node (node (lf 1237127) (lf 100067101294636) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 1130511268005314572) (lf 106114751766673) (lf 106114751766673)) (node (lf 2040033) (lf 909823886718533640) (lf 2040033) (lf 2040033)) (node (lf 3457353) (lf 1044949475510583358) (lf 3457353) (lf 3457353))) (node (node (lf 14161191059) (lf 1026937269984591924) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 138000118136864) (lf 12953559197) (lf 12953559197)) (node (lf 195719848542276) (lf 1044949472155140108) (lf 195719848542276) (lf 195719848542276)) (lf 85765396856843)) (node (node (lf 1946378261) (lf 1008922871206674490) (lf 1946378261) (lf 1946378261)) (node (lf 125908377247941) (lf 1130511270421233712) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007269) (lf 7305703369191469744150) (lf 2007269) (lf 2007269)) (lf 1117015862219309152)) (node (node (lf 3557072901) (lf 9150593983432754987092) (lf 3557072901) (lf 3557072901)) (node (lf 130306155323533) (lf 792714901499052040) (lf 130306155323533) (lf 130306155323533)) (node (lf 3244303) (lf 828759099465662500) (lf 3244303) (lf 3244303)) (lf 981870486713958428))) (node (node (node (lf 1155085) (lf 8043699245025388494892) (lf 1155085) (lf 1155085)) (node (lf 169328347856916) (lf 1103486372243030036) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376087579) (lf 999906875724562440) (lf 6376087579) (lf 6376087579)) (lf 3440993)) (node (node (lf 7822122132367603810436) (lf 981884780365168694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738356162593) (lf 16846225440) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 6125057704176870785044) (lf 128108608643239) (lf 128108608643239)) (lf 116557292929076)) (node (node (lf 4228128799) (lf 1035940077366771776) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 134704134553680) (lf 15503777987) (lf 15503777987)) (node (lf 141303956300009) (lf 1044943975268007958) (lf 141303956300009) (lf 141303956300009)) (lf 774702702281457688)) (node (node (lf 1035927981061849222) (lf 136354743648356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223433) (lf 882787994900283400) (lf 6510223433) (lf 6510223433)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083)) (lf 954848888547131420))))))
set_option maxRecDepth 524288 in
private def p29400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81c5124e8d9d1a283a7aac2551eaa3c327c0c20916053dfe06d8ee49db702940548eda9efb3df47bf8a4502ae29227bfc16102b229ba7beca71158205745254f7b85820afc17a4f7985f60aec17b4f7780be065414e811c9eeb09bc7564f558b5e05e47aa8f3f1d9a00b400d81e91eb53cfe79f8a9502f62a627aac5af02f207c47ab817b1ea93dce08580d701a629ba7b8c05b1edf178404f45af84aa16ba7b5c2151ecf027c2db861a8b5f3c347b38207018a016c7b58a1d00e6027c2ee85af0c3609640dd8f6d80e608527b5c07b04363be411b8f5a9ed316245a68ea116953d9e7aa8f0c9ecb16241dd8f4507823d8e01a80849ec31a543084f5f81ae3c927aeca9f14ee2874091810a9eb7080c1038a169eb3181c2e5c6950b953d5e1038a0e9eab081c5094f538b1228d47508a309e1b3c347a4c195053a0bea786c0070b6701b47a48a9d0b6605f456e406d80da01c40398ac5164606447864f498182286a2d9c007153a016404f85df0b6617c47a48adc9ea30a147924f499e92049450d4f499e923d3e02c810c9e9b04940d54f2580b23c927a4c0d101ae3d22756c27d1d5a0b5a7a5c6ad0c6d3d267728ac49e8f02c417d4f458b1201f475083bb14c60f545d34f43818a03045094f4184fa3b0e76185789e7f05f40c18ac09e7b18ac13e45d38d4e174a79dcba708a22ec279cc04b01293cde353861a9e6b05ec0ac8f33813e0214798c5db0d4a174230ac3eb0c2916fe32e809f0b7e1792797c5df013d3ca634a86569e33016c02e8b329e2b06d410f461580ee162430a4f13864a0dea786cecd005a087a768c32509060eba0f8c07903e1001e0038ef91dba3b445a280071da2163c2c580731e1a0c7417a82f7050a0aac0bc81911e313c360038ed116ad3c2e03e83eb01653b4677c8edd00c2163c2c4829b05f607ec05480b102f206640c88031036a07040b983bf1da23c2c5708ac914ae2c245a18b6d16ce056424182270f9d3c2e02c8f0b1e1a3c4c111822514993c3602c8f1516353c2e2c781730b12294c5828ac715be2d345a8822902b2120c3e74ed1832a02a476e8f0b153d001e030800703823c342c7858b1da205e40ca8191063a0bd41428f289e573cac04f4f279e4e027a796c6950be13ca603b8f031e522d5a795c5f10d2a177a794cf1f1e332a9c512805901822b945658f19024a035c793c5e11d32042a768c58f0b163b42792c09f0bbe16cc2f881129e4714bc51c4f219e422b540c58a949e43060c0c38aba9e3f01c40398ac69e3b03240608a389e23012c0f44007800e3c42787cac903062a8a783c6a50bd9001e00380771e0601840bc819503223c1c0398f1d03f60a6c7874f1d96122a6c5618ad9018a3c6c0928a169e3701647754f19954e016404f4f1780c23c3614d81fa9e0f01840fd829b1689001e2c7858d00ee3c0c1258589003a00b40188ee51e22029405881790332026404a83bf0782055400381951e0d001e0168ee5036a163c2c68f03049601cc7868059000e3c545648b6d16ce035c24183ad1de2050278ac209044628d4789c0730b12225410a861b0b5e177404f80c51582120c57d400796122b0c56c8b1f1636035c06280069e230bec14d8b0d1e1f2d5c1048a249e1b163c2c68f0304963c2c17d829b05562a9a785c02d1dca00c42c480b1033206541df8aa315362a5455a8abb0446120c44a4f079e0e2a7a784c58f0b1602947684b15962a285c1c48b189e0f2b7c5a18ac716a22d34062807101ae001e24180069e0b092c781c1c9043d3c06185829b05e93bfe17e828505e93bf60c1810a8b5716ac2f6810c8c1b1a943064efb8d4e17ea77cc58f0b1a3bde12782531deb01ec0e1821e8ca71a943294ef3813e177c2d9865706e919a62fd85b78d4e1772003c1410bf617fc2d785b70bba19a404f800707513bc62ff868b0cd13bbe30181ac9ddb01e40a74ed98aa6151c02f8061056a3b62775c0d71dd3027c2ef8ee78b6617c40864ee583223b32771c5f30d16184a770c5ed0d4a171a2f4c6a70bd13b7603d821a8c2b0f541dd45bb8b7618520f8c5891db907ae0f5801d03e13b7e03c8edd81c2054a76dc04901293b6605682fa9daf029417d4ed580c23b4e0e081fa8d1f10ec08145c38b861a3a768c31d05ed3b3e00f803103d13b362c48ecb80f2054a2e2c2d70b8a18da756cead0c6d3b260e581cd0ab5022e16f808a9d8f3acc2e286aa9d8b15942d04ec38d323b06354862a8b831a6c2e08647060117162e28ebf8d2e15ea75ec0e904fd3aee2b2857a9d73071c0194eb78b8a190a75ac49911193ace2b485a09d6306a41814eaf8d5a18ca316c62d060617043234ead8d5a18a2755c26d04fd3aa62e0863505213a9e34e862c8117022c0b944178a520d7c1f1440d881a029c20b4ea5803600bc1b44ea381ba03f2747c3331d1d3a8603e83f106660efa74fc2dd0b393a76031856f07053a6e32c8e998d1617ca74bc0ab015e00ca0e3c1c5038e156a74ac07d147a0fcc1df4e9387de1052748c4030ca61a943364e8f80fa0fc41db4e8d946a120c51e4e8b8b4e1672744c07d065a0f441f583b69d0f0b842ce4e8585be1672741c57909c23a0634c86858d521a1273fc5510a8639f6296859c9cf7037c07281709cf31ab43554e778ace15ea73ac423084a00ca739c25b0a6139c61fd83ff138d) (q (ReplayFast.packedGroup 6 0x18741584ad78b0a0b32524c1af05422b2a49ac72112562a540928ac08e4324d402b81af050a2b0417b8721017e05e40ca8a95024a01ac2e386a50bda044249ac28714de01a449582f703322b5456581311f6e0b32495c28714de06bc2a98547159a0b04098812d05651c8601a803914922b0c38ec0cb047a0982143cacb035e2b04143817f1e7e0a7456642878e3a2b242c780e902e22b2c0d7828705761c847be86ab1586032c03b811f050a24ac1508a951e06098402c8f73158e3c7c11085f303721e42495cac5040a283a3c8c68b0c3e0852390c7e51022201c13782e71f311c762c780e902e22b040d7828715960aec38e87e51022201c17f8f75159a080c14d8ac48e3b058c56046ab80ee032c11e8f388c673eb4323428795960a1c30ec2cd0b0a2b5a2e2c79b0f420b9c7ba42c18f360b9c3d04287941e06bc56582bd01d20a1c3cd86d70f161f1416086a90d323aea160c26f00ae06bc142862b0c7209f416b82db03ae076c10282ed042a2b1430e82a10d2a2a542f88f72850f049c56041df958a081c56441af8b8a0a1c175858f0e4206bc53785c51f2e3e7c2c582e3062e077c0978a950f22283a0efc5c5126a06bc3908a6f050e1c740938a0e835f162c2c785c51f2e3e7c17183170e420a1c17581df035e0b04355871c85830b047ab41af8c66064c76680d100f216240a781550b8a0a1c390893503be0bac3888f9702fe048408585ed0d4a180c3c881ab035e031c25c84b707de28e2319c5c5050e1c840ef82eb0b3e2a3c3c88f9483bf0bac0f881df0c66162c2c78f971f3e0b8c786831883bf162449587130e2207c403c858b0b1e3e5c7cf82e306322a6c45581d703be076c42f8fc1029e3b340bb8093005e0344119891f077a2a7c55a8215074e16e631080150cf616e27e0c1f10c653efe11e82649f7706ac7d8cee70c0d3ea63178ead8d22185a49ac5c5050e0bac3908ac114e207c454c8a130f23034c2c785c51f2e3e7c2c582e3062e0a1c17687130e22048c3c8810b058217cc45589350d1609bc2b2857b0c3e1a64354862b0c7209f416d81d703b60852390c5c5050e1c840f880db1d9a064c756871d05263e540928f9b8b3e2bea7cac59f14793ab62c78f971f3e162c1718131062d1c862e28f971f3e1c840748acb05820a1c7568f57915624d47aac26f1e0b09fc318c6311d7f192c3518eba9d5b0a1c17585c48e432b2c56b858505911c761758790894f163c2c5812b062d0a1e2538287152a3ea42cf85c4850f07c425385c5050e036c766863383260a4e2cf8aba850f129c143845908b60b247d3428783e2129c53689030ad217147cb8f9f12c60a4c1438fa7116a03bc3cd82c112ee15ec34c8a0d0d52081479e429392c607c42538a6d116a129c48185690b8a3e5c7cf826d01de0a4c7d3879b0c660b043568ebf12ed129e2c48969094e116c31ac49312c5129e3cd85c51f2e3e7c17184a71f2a2b02253c79b0b1225a42c7858b0c6a036c7668193062e0b24231845f129a25bc03484a7147918d631a879b0d5729c40928a088c6b22d43cd812301de258c22c8fc48b8b17143558fab159a2dd438e8a810c6a1e6c0908ae88c6b2dd438e8a8108ce18d4162471d8b1225a406d8ecd03262e4c253896f0262117c164463596ea2ba409086350f351aae2e288b50e3a1c843558f8f1d5918d62c48969058218d44bb4ead8b1e29bc0b8880701d603c43cd845b12c51aae2c7858d1efe2b2c3218ac90d562b0c1018f551e0a2b12355cf7f0c862b247698f571589190e18582f48c6b3aec34b86ad0d563b14253846112dd171631a85c50c863e3c560858912563d2417d8a9503322b54253892f08c23e543c846439f6218d65ba85c51156171429f854f0b1a09bc16b86370d5a18a434b827d03aa078449984f51d76161449a45c58c8609cc31a81d50b8a3ab445e45c59f763e6c2e282fa9f733b9c30e45c59f3606440ca819915822a5456a85c505923e547db45c58ad217127cdc6350ad23eac5668fbf16b62ba4786819317263e6c2e2c2c10b8a3ee27cdcf9b05913c3603c858902a63c340a74f9b83262e4c7cd8fb69e1b163c016801b01b63c340f44fbf8b1e162c12a83189e1b08f40bb463d9e1a2c9a31ac56904e63f047df82d70c6e18ec31e86ad0d3a192c31486350d6609f414781e1040a3f0c2d08fb91f8b0b245124fc39d6614fc2a7858d1f8a3f0c2c489f1094e117c4fc4fc58b1227bc253845f13e93f0e28b84f49f7f3f0447c8fc31d663efc3574fc38b12239c253845f11dd3f062b485790d323efe35486391f153ef61cc84108b8b09cc2e24fbb96ea3ec67c78aca8c873ec413986429f7316244f984a708c227ea7dbc5890f7a129c22f87be9f6b08540858fb39e5a18727d8c8ab04de190e16b86370d5a190c7d7c25d06013eb634e869a8bc7178c04f4fab959a07c45554fa988922b52761cec304fd3e9e55381f1159519ce35486729f4b09bc13f4fa384de0b5a7cdc12514513e5e17e8f9b1f2d3e8643482e710e53e7e7cd893e9f3b0c2c5654f9b85d60b9c4864f9985ae3ade1808eb70c6d3e5e17489029f2b04945074f9384de09f27c8c07904353e3e0c882fa83e3063c0f84f8d80f2162406d816702a13e2e13982eb05ad3e26092812314e13e1e35686ab1d893e1613785c49f0709540038f551656) (ReplayFast.packedGroup 6 0x2e442f68b8907123d8a7e1c38b1ec711145c545ed9f3a2b3406b8071024a02fc0bc80b1014a015c08685ed0d4a17443018fc3035a12e420783c107ba3d8c52e4fc3814a02a40ab8159150229740248fb187ba025a7cccf9d050a0bd41458acd01ae049405f817900ae05547cc8fb103593e662c78f9d02e60a1417a828b159a035c084819b024a05e405880a500ae12e408685ed0d4a171c7cc8385088a2e2c1c4838b17122e441ee840e9f33163c7ce817302aa0a1417a828b159a04240cd84a5024a02fc02b806b0072081c7e18f989dcf0bf47e5828505ea0ba459645fd827e3b9c2fe4fcb85fa049405f8f9d02f2015c7e38ac500e23f2679582929f8b00d47e24fc79f3a02941038fc104d22b227e2c15901053f060388fc09f873cc438e8b1f160a06647cb8b109f8304940bc80571f821a2c2f981109f83178405f817900ae027a7dfc0031e4d3b4e0568ed29f6f0e241bb4fb585fa09a247fc58905ce23fa7d9c057024a04427d5c59f16a13e9e56f862b15b13e8605280bf016e2b647df8a4a9f3b04d40a74f9b840e3e665ad828b15453e5e06b818300e60b44145813f052619ee79685fc8b6f005404f85b70b59188633d86209f23015c0928aa71f4e05ec2268b7b1f13027c7b9c5df1ebb1a5432b837896132c2477a8b428c57070c3154f578386093a79ec0d91eed1976320865c9e730c2c1344f3180ee08cc10d4f179e62027a781c04b046e070c0f44a5b8bba027a334c2d1013e19a409f492b96860b445ad479180f63c0a31cc15502b21aac52d462b80f608c410e461786160ae22f3c29b06310b3e0e08f168583172c2ea429381ae042a13dc2d10425075e31c8eba829f0a1c0d781d705260b0413d82bb03e2154c2a38ebb0d321a7c35486910c56185c3c8814f03220ae40f9825d0415053e14381af05260b040f885530a8e053c7bc82b8829f0b3c2f381af050e075c2c780790b12053c76680db02ee08dc068829305820aec13d8ebb0d321aa431587910d3e1a4430b811f044207c4142805703e60a6c10580c112562a6456f8ae900e60624173810b1f66085a495c2ff1f562d1c0be810b00e63caa3c8c93f1f2622f22f3c1d7050e07c41678079035e163c2a985470b1a0a4c13d82c10aca179c15c81f31e06092c12a857b0c7324ac34f42cf83ae0a1c0d7863904f60a4c16082bb0bce3e445828b111f421e4458482571d7624fc45e8699059e2c563548f3c8f2301e42c7858904c20294065814f0e4f3b3406d81768c730a1c0d7863903d207c42a98547005a070477282b88d37095c182463980f2163c2c4801b009e012c0bb815083af09ec1048287035e3aec34d869d0c8e0a4c0eb82c1057622d445e863785ce0c0213dc287035e0a4c13d82c1057e23e213dc1af05260a1c16082bf057626544bb82e70c6d075e0ed820903aa06bc149828705820aec0f880790b1e154c2a3858d1d76075c34d826f04f61a7449f88690c8e0c0417182b91e061e441288f8d14ed075e0d7828705260b0475d869b0d3a191c34c86a90c7218ac0ed81d70412075415d811f00ae07c403c82850aa6151c13f80e9162a02fc393830105c605fc1738fa105721c7c3c8809f0bbe1a542f88f03153e034c7ae47918b1a163c3c847278b121c9c4c5893f05b60b5c10a817f0c361a9c302849703552c5614381f1035e0a1454c830501a61c9c49f82db162a3ed275fc3051d6f3afc324492b8d22185c10547918422092c12886d7819609a231bc26f1eea0b5c1048eb68bcf06447bc42c183e2154c2a381331efe0aca149c2870bce0b040c881930f2207c40c88193024a0a4a160c2870bce064c0c88179035e0b0431b82bd03e21e2c3e287910dae0a4e1498faa8daf1e6c36b80d31ea91b5e05f86d700ae06bc1428f268f233e6c57445e7835e0b0431b82bd05fa015c1438079050a16240a78ecd02aa034406d892b0f361ef43c587c504de1e445248a71162a179c0854b158316062476282d715ff1abc55fc6a90c71179e01b85ed0d4a179c24980f29493015c05f817d0356042c49acf2d0c0d1e461608637050e24ac3c586d70f3607c42c7858b153202fc3c88aa3063208241718f748f230a1c0f88a9900f216240a78155035e0bf42a9854706163c3415c8fab153605fc0eb81db1e0606ac54f87910c11187e345861e92573b3406d81f1125518de160828703e201e40d7858f0b12154c2a3858b063a0acc7bf8191029e3c340bb863712573e245368127153118de06585530a8e0a1c0f881af05663b6415a8ee5005a07f4017801b00f216240c8814f0a7e0b8c2c5879b0f1609bc16b86370d5a1a5c75d87c50b0e146c28b85050f521f0c13281e101260dac58a42c1850e07c40d785530a8e0b0415985c583220bda160c28712560b043d08935060208242e2878a926b1e6c32286470c921aa434e864b0c721a6c35982d70a6a16847db857b0f8924ae0f884a68c3b029413444a7894e2b5c57f44a7824a2b5c55f4287835e163c2c584a715920a1c5608a0f040e2b2c562829b05422b3418c8a95024a0b02143c28714de04c456544a7941e18747ce861d050e06bc2a98547094e2a5415982bb057a2b04092879b0f8a3d543c544a78c3a0a1c53784a701b2163c5248ac5040a2b0c02780fd02e61c860658fbe8c3b06bc390892b023e24d452485530a8e))) (q (q (ReplayFast.packedGroup 6 0x2b7c56c81b9044e084a567cf9d02aa0b8c0cd8acf02ae056458f859f151d2c7e06c812d01fa297e03287911f3a3c7c0bc805100923b9c52f4acf80ca1e441718f9d1e3e05e405880a90b122b7c57d8ee7152a2bb419683be85df01940bc80a5015a070417741d99f3a01943c88f1f02f2015c04f85df0d2a17c42ed86a50c062b3c0a78f65169a2b7c58f81d9169317f47d541d9864a177435386650b5a176c352864d03be3e7403287911e3e0294054805702aa055c3558a77160a012401c8ed3012e2d241e0838907520d2409b81d900293d960a78f9d00ca1e4478f817900ae027c2ee86a70c360b447b8821304423d927b8c14f05a23e7403287911e3e05e402b809f0bc21a2c31f81df014a02b40da82ef83f60a147da82ee9ecb077c79cc0a504c93bae7ce80650f223c7c0bc80571de53b9e02b809f0bbe1a5432b838906420dda769c0a501523ec22fecf9d00ca1e44563817900ae17f258fc0650f222b7c7ce8ac702f2015c52981590b3e2d442fec197153e049414985fd05ca06aa567c0b1015216241dd83bf07a218541e08f9d00ca1e4478f817900ae027c5648acf14be00d479a8aec96130dcc565c5470aa2114a564c5df0d2a195c18f80571f6d2b0609285fc95473c045c24a579e022a9a0efc06503be295c0038b5a94f30b44009821894af3e7403287911e3e05e402b809f0bbe1a542f88f9d03be2b24032879116860b440bc80570b1e1634570859f16da065c551812501ae042c2fe828502aa055c0ac8a7914ae3b4c1258eda83bf077c032800715d22b2c0328791000e077c7ce858f0b162b0456f831905a224fa565c0571f3a01940ef80070f222b2c5744ad5892e04fa565cf1f050e2b2c56f4acd9ebe2a7a565c17905a23d9c12b8216958b12044b444a780ca1e445a38f9d1e3e06e410a41df84ba0194003858b0b1e0c640ef8f9f1f3a01943c88f1f02f2015c04f85e10d1618fc2ed86a50c06162414282ef050e262c1688139168a06ac150811f094d077e7ce80650f223c7c0bc8057159a077c04f4a49824a29220efc2090bbe2c440ef86951da62aac2f88285158704941494a759726065c55545f38bb6027a0efcb1116ea0a84769406d85a212f449e4065958601b40ca85f31f3a019459e8b9315aa077c5a882d103be2d440dd8f9d15aa01c453a41df8152087c0e18205163d01960368195158a01940ef859f1659077e1038205161101965628f9d00ca077a562c14f00da0654562859f15d12b16561817900ae01c404f80650bb61a942e8806d032a167c03880a9168e086c79882211f8a2972032cac302f2015c038809f0bbe1a5432b85dd0d4e19942fd85db0d4a17440368195016202a42c48ac51d420eec1df83c1063e2b2c19683f90c2a3b9c0328a6302b23d92032c07100ae0ddc03283891e6a297a773c05715e23edc5764acb815202c42c4806d032a05e402b8071013e177435385fb0cca2b141df831f1d42177c34a865715962bdc5788b0387160dda565c06d01521624058819502f2015c038809f0bba1a9c2fd8665158a0eec1e08ea10bb61a94336859f17222e2c25e838b08052b160388179152a167c5c6848315892a562c48a9515d12b0e03681950be63e742c480bf018202dc0618ac115d22bec5708a4b15ee3cc430a8adf152b2bcc168848312d101b603685f315763e7454a807102f2015c5618ab509062a6405f809f0bba1a9c2fd8665158b0ebc008815b02812b0e7ce8a9500e205e405880a900ae162475083bf15660c7c1968aaf07120ddc32b86950bbe027c05f8a988be701b40cb8a9d040e2a8c7ce8a9503322aac1028a9b0c562a7c16885f300e22a6405f8a7582f2015c7b3821891ff1a9c52d45f3815206d40dd821f153d01b603685f311fe29d47ce8ac1040a081c145817900e22b847d08fa705a20bbc31f868b1ee129d60368ae900da17cc052820715ca3ce45704a6f83322ba247fc2fd0be601b447f493b8386094a484c221042523fe052820704d22b822f9c06d15b916ce17488fe8b57162448482eb127501b677385ab0be616cc03682850c862caa036cee70b5617cc0368f9d158a049405f817900ae3f222d9c5ab1dce17cc08485b3164d17ce05f8f9d02f2015c56585f30c121a2c2f08a748be72b2c53785f30d16178405f8f9d02f2015c53ac207159201c404f4a6f82f202fc09281ab02aa08142c58a75050a0bd42c78acb063a3e7402b8b031586043406880d314de013c09880fc960705e406b810c959729d414286431f3a2b2c0388125017e05e402b8eea94eb3e741038fc115922b2c1858fc68b5716ac7e0814e8b5704247ce85530a8e0ae4773812502f2015c2d58ac5165a01c406b8f9914a23eec0aa815714ea3b6c1108f9b16460b447e186ab160606e47dc82129f872cb42c7858b06323e7a7cdcf31046e3e6a7ddcf9914a23e74562812502f202a402b85fd05a22c8c10f8f3103863e6e7c08b269f333e7456280711dce049405f81790152015c0ac81ab0bfa1824168868b1646175c10d8221006a020a2fec0d700e217f22d5cf9d024a02fc0bc805705162b3406b85ab02aa3eea2d5c28b021216aa773c10905fa3f2c14282f51dce0a2c7cc85ab8bda16ac01a803914ba2c443558f9a8b573e7456680d7024a02fc0bc805700d616ac2e345ed82123e740cd83851f86) (ReplayFast.packedGroup 6 0x295c17b4a65850a0bea0a2c07d0b12051252fc0cb07d105161f580cf028a0efa52bc30b1655291e01a80869213029c13448ff8a5e2d9a2f6c0570b730c9458144a780ae2c0a1bbc30b17090bbe5b38207166d04fe03d821f0046163c2c6807b0436087c05981c3027d066e02b801306ed051601280b28287032c784413f819a094a032c065029d020653486151761019604080c1017e0194570813f1e022b9209fc081017e02dc52580c315ee185457980650f222b7c2c48ae9027e0b44191896915da0e9c1ee895a827f020405f80b71496030c57b861500ca1e4456f80c115c23e7478f8ae9152a0b4457d81971532035c09f8ad9038208f4788413f80ae00e40dc85b904310206040814e82130b440a2408181023e7403287911e3e05e402b813f0332065c084819b0286077e47f85fa828705040a180d705a22aaa0cdc0651f3a1e4478f817900ae129c04f410982aa066c0328109027e06640cb808103be3e743c88f1f02f2015c2c4809f0bb6177435286a70b8e17ec30d866505de3a8448480d7028a0b445748b8d0bda04941d7800500d524265558ab514f20eba177cb8b05a20bba0cdc13f032e066a31fcf01168904fe03281df021202047ce87911e3e05e402b809f027e3c040ca8f9d00ca1e4478f817900ae027c2ee86a70cca02042c489091d4218fc00880d7075e2ad231fcae51f3a01943c88f1f02f2015c04f85df0d2a17c431f490982122dea09fc5dd0d4e19942fd8f1f02f2162448481430282004409f82d117163a841d78b8c92130294054858902aa04fc2fe8b8b15d23a840ab8159171a2a0452e8049075a0f0404b45fd8b1217961688968827f3eac5a3410d8bca027a040c081021a3e7403287911e3e05e402b809f0bba1a9c2fd861b094e04fc0868081094e177c34a85f1033212940bc813d05a229d457444a78bbe1a542f885db0d4a180c0cc80650f222d1c2fe8ade810304340cb813902aa04240ef8f9d00ca1e4478f8179014a02a402b8589013e17742ef86a70d2a186c33285f103360bbc75084a714de2bcc53c83ab042e0f0404082210136292a253c137027205540cb81df1f3a01943c88f1f02f2055c0ac8ed314da291c3558a9a85df0554578815702b22a1c53186ab1db6242458c419b9f3a01943c88f1f02f2015c04f85df0d2a17c408480ad16962b7c54f812505260a14100850516a504367ce80650f223c7c0bc8057094e066c04f85db0bbe1a9434a86030be204341778abb15062bea177c0650f223e742538f1f02f216242418a571d422bcc1778ab494af04247ce80650f223c7c0bc8af115660bbe0928f1a821b3e7403287911e3e04240bc8057021a027c2ee86a70c36055409c8a5f027205547ce80650f223c7c084817900ae0434253809f0bbe1a542f885dd0d4e186c2c4848314ae3a84579815702b22a2453282ef1db5295e09b817915e23b4c55944a780ca04243c8810d1f3a3c7c0bc8057032a129c168809f14ae177435385fb0c3604fe09f800f0431295e0aa80650f2204240868195094e0b447ce8f1f02f2015c04f85dd0d4e186c52b8a5f95f6055c0ac8a8f14d23b6c110821694af167c253c58917162e4c7508483171904367b4848316a104260a78589094e25a42538109021a05e402b8a5714be06645378ac11555297e7ce80650f223c7c0bc8057013e29dc52bc13714bd129e2538f9d00ca1e4478f817900ae2abc04f8109021a077c7ce80650f223c7c0bc85dd0d4e17ec0a080d714ae2aaa557c4a71f3a01943c88f1f02f2015c09e809f021a05e42ef86950be229dc252819914de29d67698a7494ef177c34a85f10bb61a94301810903be01947ce817900ae066c7808ae514ee2a0e09281ab1dfe0a4a53bc109016202a42c48abb09062ad41df8ac9065a2aba084c10d1f3a01943c88f1f02f2015c084819514ea027c2ee86a70cca29dc7688b8c94ef3e7403287911e3e05e402b810d013e02c4054858914e30efc564832d1711129e2538199094e06545844a5f894e06540ef80651e023e743c88f1f02f2015c04f85df0d2a17c4572863f9da62a9a253c155021a077c7ce80650f223c7c0bc805715d2055c0ac809f150229742ee86ab1db61a9c58882210c36129a177c2211f3a01943c88f1f042d04360a78f9d00ca1e4478f817900ae027c2ef86950be2176c3528603021a0bbc5a48ade85df04347ce80650f223c7c0bc8057013e1774353861b0bf6077c05282d1027e003c109822104c907661e083ba821b3e7403287911e3e05e402b809f0bba1a9c30d85fb014a02a40aa810d03b23df417782d11dce051400780d504262a0c110804d01290bbe56f815714ed0766086815503b23e7403287911e3e05e402b809f0bc21a2c31f85dd0d4e186c2fd81df014a02a453882d105de051458f8011001e297c1098221012a3bac1c58a6694e305540ec8f9d00ca1e4478f817900ae027c2ed86a50cda171c0ef80a501522d3c56f838b02b2294c3558049012e2c141e0803908060684035410d80ca1e447ce8f1f02f2015c04f85dd0d4e186c09c81df0bbe1a542f0868b0c7e0bbc58f813702aa17c456781971eca3dc454c8a71024604327b8c1571da629b27b2cf9d00ca1e4478f817915363b4c5258adf1eca2b6254dca9f148e2a6c7b2cedb121306e44844ed380ae04940864b1f82b2)) (q (ReplayFast.packedGroup 6 0xbbc09b85890c7e179403180650b3e2ec45a880cf148d18fe09b86118b12153c2a38a5285df066c30882ef07da167c5d846118a9e151c1b985150c7e06140388057013e177c34a8611015604dc2c4896705a20bac2cf8b511e2a07da0cdc975033604dc7b18a578b12153c2a3837314a714544f84a4b8d4e19924bac19b088a25d2523c07b016525d6038818500ae027c2ef86950cae04ec54d8b32877701f41dd419b87f204dc03880570b12066c4ba8b93165a2e2c0c38ea1171a027c2ee86a70bf6199452383ae878b0f141d64a478b123a845c6813700e2163418f8011064605045c4820502aa2e5c588839509e2014c35583e506d525d60cd82ef0c7e084c2cf844d157518fe2cf8b3c85df167c5d4419b871601c402b819b1726061c7c4419b80e2015c0c2813d813e177c34a865702770e2c53b413780ca291c0cd8137016a02fc06080b701862ba45708a4b05ee01dc57b830b07de18fa09bc13d027616245238065026e12dc2618445174d04f60cd8a4700ca04ec1778071027a0bec14282ab14a211147af8ab285df04ec5238065027a0bbc22284a685df154c2a382f705f60c2c22482b4827b04ec523819b1ec504ee523858900ca04dc25b819b027604f44ba800705dd0e9e04f85db0bbe1a9434a85c70cae01ac002837485df130c5c8413d8276066c177813c827716245238065026e12dc0cd807100ae25d452f813b14a2027c1d38a8894a304d40bd8f3f15d20aac17d43a7864a015c1d3413b92ea019409b8a5f033601c409d8b8d05f62bcc14282ab02f63d7c55a413b80ae04dc523858900ca12dc1c58071064a0dd432b86950bbe027c09d845d129925d609b807100ae291c10b86570d2a177c04f813b1505085e2c48065096e015c10b831f064a23fc547837891ff16241dfc07d077d18fe76c80b2842f015c1bd413d80ae0dcc1c58f730a8e153c28a8071027904de52383f5026e2abc10b84a78a5e2d8a10bc0650336291c1fa8a69026f066c52383ef026e2e4410b8b6b000e081c59d421780ca066c52383ef026e2e4417b830b170104de0cd8137042e0bbe003852f16b5085e523813705dd04f6253809e826f066c52383f30c7e04dc5c68f0116f904de09e8137014e01c42f6865504ca1a9c110861b042d04f631f8a4707e6066c0328139027a23fc5c682fb05ee0a1415582fd15e6292455a48ff80e2015c09d85b9813e177c34a86570b7118fe31f8a470a8e0fd42a78a6e8c7f066c523813707e601c403280570276027c2ef86950cae184452b81bb0bda07dc5328b8c826f066c09b863f0f22001c5a3463f948e04dc177c3f307ea153c2a3851505de129e09d897485df294447f4137833604dc3c8863f168d04de52383f50a9e151c28a8975033601c4032813b0272129c17781371e622d1c17b830b168904de52383f3026e294a253ca4707e604dc5a642ef806a0c941e380850baa1a5432b84a68337291c03285530a8e0b8c0cd80b5017e030405b80c315c22a541688a4b00ee0bbc5578aab15e22b7422882b915322b061458902955f0fbc1fa8ba685df066c05f80b7149601dc0608ae1152a0b4405a806505de2a0c555c06101650bbe52383f305dd2a0e1b98a82952b2b7c7988a4a94cf299c7988b4e85df066c0618a4707de12045d6419b8b12291c032819b07e612dc25c807d077e0cb418f83bb07823a84177818500e2015c04f85db0bbe1a9434a85d10cda195c54a8b990076297c5b18aa31e8a08940434aa3871a100a52fc07d0b120efc1968025077616340a28a5f01652a6e109844915652a5602b84a706ea0e242618b9c8337291c0cd8481088a2e8a536cf3b1571084e0c2807114d9066e1778071030a015c04f85df0d2a195c2ee86a705a2291c03285890902066c25b8a8f04260dd2547c38b1513130c5d642138bf601c40088ad483370bbc038818500ae027c2ee86a70c3612042ef86950cae0b4452383ef175a0e2c0cd8213044223fc543c0a704c92a0e2a7854714df14544ba42ef830a291c03882ef0b120fcc03e83bf0062087c2c483f300fa0efc18f83a500ae3da42df8a6e85df0614523807100ae027c2ef86950cae0bbc3c88b4d14ea2a062228b4a94eb1e4402b832514ea29be03280570b1212dc1ba838b14dd29d61f78b03169d0bbe0388185148e29d409b82ef14f212045d1845114da2ad253cc44516650bbe0c282ef14a301c45284a6380f6087c0e18f8094a30c9402b8a4d813e0e9e2ef86950cae0dea09bc07b00e2015c04f8a470c563cc410d821f044206d409b84451746177435385ad0bb61a942e8807100ae2c645318039074d04de0388057013e177435385ad0bb61a942e88a4d0072081459b8a51064a04da526c5dd0d4e16b42ed86a50ba201c402b8b1b149a0c9401a8137826e020a53ac071030a015c04f85df0d2a195c5a68b2314f22d2c2288a7494f3015c7894a7594da2a7a537c4c3169d29b606b828b1e49291e23f8a6d01022e4c523837714e902060408071030a29ba040c0b701860202537c5891d4229bc02b809f0bbe1a5432b8ba914ef015c1bc4a75840e2db2537c5891d422ea41c4838b173e3a245d84a6d88fe12045d74a47967a2a8c003437780ca0ddc17b43a7948e020c1d38137826e00520ecc22503b2291a31ec63d165529a65c582f706162dea52bc065165a) (ReplayFast.packedGroup 6 0x27c2f0868b0cf212aa0a2c287028a0852169c19b00263c8a0a2c013146a0514009819b05a6284c0098a1b030a01c4062805b013e177c34a86570026084c50684511e2628c21d6c19b00263d6c50d419b802628820a2c013141e004c514858f0aa6151c0a282b903363cc40b98013143628345098a05051605643fb419b8aa6151c0a282b90335086e02d8f96828b05140cb82d2842b004c51441d985a22b120cdc013143a0b440cd41458026283c0098a2900e2051403d821f0046086c1108f310c56061410a83770026076451a4377819e0fb405941d98026286c02d81d8842b01c40c28f19028a01ec10f802304360884798862b05a60854177c0cf07de02ca169c0131f2908560098a3503b3004c51c8a17140a00fc1e380bd029f3c5c043414580260514143814f14520b442a985470572066e0098a1b158228320a7c2870aa6151c0a282b9168e2d345918a9f0516053c2228faa829f16242a785470a2a1204494414581020a1c00985890a9e151c51482d112d23a342288a6e827f004c51a41378026284c0638a3881032874009c013029d019e32985c680cb015c03a85b88027004c05f80c115c2019400980bf0c7d019600980c1017e2b840388137002604fc0618065033601844ba8639018202dc0408145171a294c33386950cae0c9402b806706e9066e09b813f0c2204dc00980c1016e030c040858900ce26841cc8b96827f0ddc00980c1017e2b8400980b7017e2a52040c58916d62e442f28a668027020409f8013000e129a04dc0d703063c92009c13f033604dc03880570b120b4c04f85dd0d4e17ec30d866505de07642fe8b9117163a845c68967075e0eb400880130782050410a81550442089452e80cd01350766177819b05a601c402b813f013e177435386650bb61a942e881370b1216ac5c88a53171a01f430a83eb03b229722d5c2ef06ef04dc2fe42ef85de1e445a282ef0f222d1c1698081026e163c2c583770b660c642d543778f2201c414282a115990bbe09f837705de04dc2f8c58912d10dde09f837714c62c8a1bbc207027d0b4e0c2817b15d1085e1e08410827f066c040813700ca16245b58217000e2c9c1bb8b6307da04fc5a1896905a608145b88b570732268403487bd1ef6239c4f983c58c6209f21bbc00714ad085e040837701022d6c0c2807100ae027c2ef86950cae066c5b583c507de085a0cdc52f0335129e103863c8337066c04084a700e204d402b85f1013e061c787845116d917c62ee86a70cca16247508b67026e01c41d783ad06460fec5af8b71072a26821bbcb5b16c611141bb43c596b60dde2cf8b6c85df0b441038b2c833704dc04083770f22001c2978589125625a2040c19b00ca0f14177819b00c204dc038806500ae162404089f105f60a141558a5f013e177c34a85f10ea6294252fc07100ae027c2ef86950be229441f68a6894a3015c57b8ac3157127c604082ef03361e44030813700ca27c44ba859f14d925d65c880cf12e927c655786390b3e27c231ccb9107da2e2a040c07100ca020417d82851ebe18e2084c109013d18e6040819b00ca0bec15582ef026e01c402b8ab9028a2ad404f8a530213292c2ee408185de04dc038806500ae1624528809f0bba1a9c33286390b3e042404084b714be294c5474a5185de01c402b8a51013e29945c883ef172529962ee86a70cca0bbc09b807101020fbc1f98a5317592946177813700e2019402b809f0bba1a9c332859f0c732e440a28a6485df066c03282ef078b061452842ef85de066c03282fb05560a14780863885df066c17783c514da3d8c5c94a6d8f2204dc2c489f10bca2a024f8c5890bca2d421e2c07100ae0bbc04f85dd0d4e199409b85890b3e0f12177c2ef026e01c40328057071629b404f85dd0d4e19940848a5314be2e32084c5df0d2a195c2ee86a70cca17ec0cd813700e2019402b808114be0dd44f880110211020609b80710102294c5d74a6d85de04dc03880570b12027c2ee86a70cca167c5298b8d00fa29c2177c19b00ca0bbc17182fb1e02294414282ab0c7129a65598ac315e118e60388057013e177c34a85f1154e0a4c0928ae485df18e4534818505de0fd45c54a698c7204dc03880570b12027c2ee86a70cca29a41e2cb8b1d420f145c64a6983361e4431c81370b12167c2f28b5107ea2d2a31cc13700e2015c1c58639030a0bbc1f98b8d064a0ebc7ae866694cb2e34529c325075d27c62ef86950cae1e4453a8b4c8c730e2c03880571f110bbe0c281871725066e0cd81370c720bbc03282f706163b642c48b810ea7033c3a980b28c730bbc0cd806505ee0c2c1bb8b7b07da2e021bbc5470a9e0dcc28a81370b1227c2177c2ef0336019417b830b06ee11145bd43778c7e0fe42c584c90c720dda31fc06505ee0c2c5724639826e162425e89ea85df066c03282f706160bbc0bd8ae485df0e2c0cd806505ee0c2c595806503360bdc18582fd00e2015c04f85db040a1a945728b0d0c063e4431c81aa8337066c1778b91019e04dc032863f14ae2e2c03189758166259e2c487528c7f066c1778b91026e16242a7854707da294a177c18500e2015c177863f013e177c34a8657042e29e4177819b0c7e0614038805700ca027c2ef86950cae085c2c484b7094a084c2618a6c8c7f04dc2c4854f0a8e0fd452942ef8336)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3e0ed826d1e811c3624c870f0e192e2e34c8ec11f251c3e5c484910e1d2e2603e80790842123a5c2c2df16b52e0600c802903d12df6134824896f7093c050826896e313442ad4b6d803200a40f74b6b9d521ac25b3c23f04c92d8e03e8079084e123a5afc2df02e52d6e03b807902e52d5e0b0815719752d4e050826496a307240fe4b4f9dc2042a5a6c04d01312d2e2c8858b1693073c0e8855a968f07040fe4ae595ca0b8404b4a5d865629725a2c32506f52d0e05d80c517792cf60c8814a96773e1c34b473f89c63a042bc472996761ca41a1873e96770d1419f872e966f170c34f4b33806a0f1c0424b2d89060ea2593c04f02052c8e0718eca963f01647744b1b80a613c40f74b1980a600ca588c4d70ae2156a586c4f90a5214ac04e437187e20dc2584c17d1e560442582c19105e52c0e22a845d06d12bee1218af781960262323cea70c8d2bce1758ec695e3024c0bb4aed8b4a1672083c0db02950406083801b02010dc6199838286cf0d9c00f837095d3170c2984ae5819a0262570c04d07b20cb41b44adf884210f2116c06f00e608b256ec42115b30d7c21e4ad5822a2b3e2b98452856715cc1594acd86be13e2564c4a509152b1626a8032958703ec21e4ac189aa134c0194abb8842122255cc427091518ce3198302845b096c11642db84de0b6a55ac01b03d128a60d58a2901052ace0268096955f013c0f74aa78ba61952551c0591e263a6c0894a9f9e0e174254ec16101052a6e2af81ee953302ec1e48041029d2a5601d838900cf0dd4033806a951f12cc544c42709112a0e0c780e102952a0629683e694f3020c51481ac94ef0624145810a94eb109c256848894e302f402083cd010d03960a58eed01ca1222349c3a30d2529be067826494db024c0b94a6989b6156a19bc2410b390cd619b83350ab519a6039866894cf0c2c52f4a6586620da2531c3ed070525d6121897494bf033c1344a5d872a0e0a52bc05f032a02ca529c4f10a4d2946188859c948300d41c683cd00d60b0616080848257013c06c812b01f928f67838eee94730654185829d05e528d6067841094630c3c2ce4a2d835a0214514c5d30c090ab615682a70ab528962f585d4944309bc16a4a1d879a021250dc3ed081d285e2c28526848f091c122859c861b0c341664a13861a1672507c03106d524d649a8f4e941b17cc7774a098986105233dcf4f0cf60502502c02303d127c6190837492eb0f7c04c4967832a093606c811c849309342cd824892573d84337492986560e541b6486d8cda100a3dec4f106d91d4e25c84788baf035c0bd85d50bae3cb4304810b03560a1417e82f28d5b03341ee80988d530cac1b646a78baa1a967968f4e86630cc4197855a8d3b012c12383e10131184e3098e9902251a5609286668d27161429242b78ae60ac2157c2af0a9a0ada348c0d70225053e037814e8d17159c7c2468981723cd213dc07304f51a1e0618aa28b5705f42d5437780c60dda341c17d1da51a060098e8c8cfb013c0f446798b123a52035c05700d5021e0378086828301c40a0408380de020a1d5c07507550dd602e837486f701741bd437980ba0de20fbc05b03ed044e02c8112821f0164087411180b20442085c05902150ea603a83a8810b01bc042421980e608622fcc69d0bf1198e34e86868c471aa431145b18d2a16c22f5c6950bd517ce35285f28c971a9433146498c96192230cc64b0c3119c634186808cc31a0c330465f8d22197a335c6910d1114ee356853a8c83190433e46518c8219c2327c6410ca1182634586088b5b1a9c2d645bd8d4e193a29dc6930a7500562de80148b6b16d400a45b18b6200522d6c5ad0029199e06b80591df919960278ea2876f01f41db409d80ee027204cc077013113d62af84f483f701840fd43b980fa0ee21dec07d077907fe03081fe83fb01840fe420180c2080210ec07b0439122e2c4848a891b1624246448f8b12123a244c58909110e0e0318382823b017c08e409780ee025a04ac077012913ce2af84f289f7157c27d44f78abe13da27cc55f09f110f62b0843c8b0f15742c3414d80f205320a5c0790295054603c81508caf0e940a2421f80f6087a31fc0131ea518f60958f3c8c73004c51e4631802628e2313c0131461187e0098a2c8c37004c50d46118026285a2ffc013142517f60098a0c8bf7004c50445e5802628122f0c5290b39177e11081e88bbb0f7420845db8d22189a2dcc52d049516ce2d382dd1cf90a4e0c28293126a06aa149c18500b60a2c149447d896e109c247431b8c3e17fa18ac31b0b2a0c520d7c6410cd50516253809f0616187417b409f802628a40098a35013e06bc3c8858b0b1e0c640a2807503e2004c5108f43141a284c02c818905fe11f450480d302423ba223ec013143a28842c785890b1a3e3406d8a05049e3b34112886d032611f451e45ab81a60484085409f842a06bc0308145002628d404f8f9502a701e40c982ee813f004c3c88a1d03e2283402c8a1302fe01d409b809f0bba1a9c2d6801303e2283402c807500f216242cf8a3d032611140a98f0d1462034406d8a17064a28240dc80430029129e0098a24835f05140f885530a8e0ae40d7448180b2016c54e41af826a06ba0a2c145050d07660e081ee828b085409f81450f22004c2c481d9143911460098a40875f) (ReplayFast.packedGroup 6 0x3e06293852509a213e27b9c0a30a4e14ac1324df380c2080c62546eb87fe0e147b98f810dd637cc1c48f969f3301c43444f9788de3cec05780a300c210541028e189f1b03f4754c2df059937ce05780a300c6018420a82051c391bae7c0838508de3dcc09884790ac21bac1ff8ea9015e028c0318061004637cc1c48f8d155e19f416684ef05ba167418984151f2b38747c8c2071c713e3605780a300c610546fa4df39f020e142378f731e760ffc05780a31be63e041c2846f1ee604c423c85611e761bac1ff8f8c9be710546f94f8d9d5211bc05780a300c2008c557867d059a13bc16e859d0626105471a82071c313e261c2846f015e028c79d8f8d07123e22375c3ff0dd60e147c6c0af0146018c20a8e6a8dd70ffc1c280af01460e243758f89882a39a2375cf811ee60e142378f3a81f31b5424c874701f212743754f8187fe0e1405780a31f023e1e20a8d388a273b04141450f8a2615242874f8187fe0e1405780a300c63e0420a8d309f030ffc1c283891b5e34b47c0846f0a4d3e060308d1109e23e027c2c7bd1f0308146824f7387fe0e1405780a31ee610546924f7387fe0e1423780af0146018c7b98479087610547bece4d1ef70e247234f7387fe0e14030845b1ec60e247b28e111c8e3dc672a87bd1ed308146f64f65870a36ba3dec025002e1ef274fce951d3d3d8e05780a300c610547264f5d8042005c0b481049e6713c46da4d8580de00d47994a2582c2289265cccb91b0a057465f4cb982c2055c65c4f5380c6017c6a2812319f13d1620f8ad89e8309041304f3f85162c2279ec52d01260fa279dc131087611e2762c2e71d893cd619283a89e37060c78d4f2b815a00847654f23815a3c4e18382f89dd30b7c07c82c69d5302bc0568589096e18e2751cb150d313a3622d82cc9cfb07847c94d6d85163c9a636cc6d177a05746054c6d82c2055c5dd4a25810a2894079458180de01d435b8bc707b231b2237cd6d0b023ba42c2846f08b2028c03180611d1a38341348e7c9d1b0e140518061004a005c1c58387188631a41b684f104d23a8a6a0c5850042005c23386cf19ea3aa41c583870d1e31a238ace0318d511be7468ee90b0a1604030805f0042005c08f8cf501d23504157810305c611bc38a87230e5a1bf46dbc62d1f49350623180ad0b02047c774858500c2017c39687091b4e350414582f91b6d3ba62c08d6d1dd2118c22c811f0042005c0818f231e2630b478c812117dd3c8e010811f002e040c396872b0dfa03bc67e4f1980be3022789c06300be0e2c6bf81251b9d3a3623384630d8d16062338e8d0042005c08f85810b0a1164788c10319e92f960318be507160e346954be580c62f9c1c38be499eb017c67a4e0387160e347224aa7954e02122c3c025002e13b41b6458188c616946b68f110b0e017c789838b18120e1c6408581004a005c7018e8106da10ec5f78f15824230b2789c06300d2321a2c3c56d0b0d3c4608f8021002e15b422c872b0dfa040c07786fd002e008c3988e810e5e07bc0f08d089e1f0ffc3674f0d84ba0c12701c3ff0ead2a561908a949baf018c0308c471bae08247014e0580c2312c6ec82091c093c2624c87468e1712643854f0185c60ae277fc5bd068d33d66728cf517c2017c77ec12117f933d602f8c1f19cb33d4092812719c933d667a81231a8135b677484631ad9184e30981f69ddf008400b81029adb35b42c28daf191a374402f81251b0135b605780a3082a35b2775c05f180e30ac0908bec9dd3119c746c6cf08b23a32773c2fd19753b6e1708af08e5b1cb436381a90e453b660698b1e9977028c134475f997630b238bc6c11f261b1236ec6dd0ebd1bde0ed81e10ded1bee38b86fb01de1b12769c0611da33234763ce23040a37f2754c06300be35ac63581251b753a8e61a820318ad3a7e0308c431c0208246ea4e95840e08146ef4d6d80be35b463781251b793a3624c86ca9d03018c03084d10a2137ae0318c6b040a37aa73ec06318d6081c7164db5802e008c0f74daf815e028c20a40058b9a19641c58375000a01aa65dcdb5040e36ba5d8c32d076d02ee05d8f2e975f3b240fd469183061a425d6c4290672156a5d4c167020d044e0c48112951f0ec4547467b8306035c0ab81210cf52e9e1b2804f09f11f8e319857c8ef30ce41dc47698ed21f8c3bc80ef105d1f8e07580f10f691da63c487e301da237a3afc6bf0d9603c436046dd8ebe1b7407786e48ebf03b407586fe805301840fe802901651d5620f874b8ae6156a3a4c5a71d3d1d0e29b82808e83109c244837108a51c36268870c8e370b842968093049d0276026809c8e33310c70583891c191c061be85108dcf15ac2d285868dc31b9c5c286e1092e128438c8b890e351b9e380845f0dce1da2380c6e70e021d043af8b8909221d523a0c6e70e021d7c24c874a8e1b1464279470188b22d8c380874309261d32380c4590e811bb60ee84e28dcf2e1437684970dce1c045c484550e991c063a48b8509421bb2373c49d0e1a1d045c4870109221b9a380cb8900ee01e416f817501d212443808ba71ced1d0624c849116c61d025d3c6991d823e925d1c93503650d561aa8414973f01dc00c807b005207bc1284b9d85ba2e662af852b0b392e5e03b807b049e09242958b6c972713845c8c66b0c5d2e3613680eb04fd)) (q (ReplayFast.packedGroup 6 0xc2c65d475d9a5e160239bc06300be15542a48452865302fc19445818eba16041c287371b5e1184777475d8b020e1401280170e6e0da41e88087015e028c02f8d23082a04cc67a8a751e561b342418cee8e6f16041c280af0146115420a458180c6160421d8be11a420e2c6924581870a01842c08dc918dd16060438737070a005c010838b17c2307c06384bd0b021184081458180be2ff40c58025002e0da41e0858100c2310c02a8eef08ce0a243ae473780c639340318c3b18d51bae2ac854d08a51a3e5c884e28bf30e1405780a30821026e05780a3013513be12a82071bad0cde59d8eba8623052c60841bf8622297a0b4cdf3033503e601280170ac2157c1b6409b87b61042043c0f9037e0e1437580870986131c6388c2b191e18e451d85850136318c52f8f7314a1026e02f8c0702fa04c431c8a3b015e028c0108017018a05a42088d3b18fe026c2fc41698b0a3e5a04dc3c100aa008c29683df043a2f4462a8041044a053a043c6eb037e36fc0438c8b18e20e1c0988d3b18fd021e0df80f90dd636fc1c2805f098a1cdc1c38087023e04c423684a717fa288c6348c1f1b0a16747ae8c0d01ae0e1c6348385004a005c1b483c10b02031c02f8bfd02fa2c7a043c09b010e34ec634409b80c234ec62240878042005c043809b0d1e1d1401080170c3e32042ce85851f19026e051801702d232042c285270a5214ac2778099186e00fc5e4408780be026c0b48c8117fe308c0be80c70b0a015419b8c5100e617cc2e88527015e028c01280170a5214ac2778099077230dc5e48c7d044e0f1c043433780460874295852682d310ec6c2409b804605a4228821f0b0a026c04041698e8a05a42ce858501360cda3a2c021002e37ea19bc021002e008c77780fd08760b8410e8c5082d334ec640409b82d21d146f98e21013602f40638bbd14220cda0b4c0c90136187c21d87bd1eb5026e039805f0042005c08180fd0ac210ec2ce8bff02d23ba460782850135388605182649bf715840814df3815e009447f81448e8b34ec62d47378dd606fc07c8dbd18dd1ca6394873706821d126dfc6eb01f206fc0318c6b1b7b04c46c946eb81f206fc37584551b790f4e05780a307a610426dec389071a0cf40318dbd098634147274dbd80c6008400b8cd71ef91bae07c81bf070a018c03086eb098636f4098846d1b7e30ec6e4cf711c2130ee1c2806300c20e2c61d4dbf9c06391a6dec1bf01f2364e22a8eee9b0b009400b836d0a520da26b7cdbd071636ea699cdc50716371a375c6eb1b9234cc69dc43b1ddd34ce0988dbe9a5f10ec68246eb80c6008400b86eb1cc6393c689c43b19af04c408146eb870a0e2c37584c708aa335a683ce5914ce38da66bccd71c9234160988eee99d31044294852699af02fc009805f00aa009400b836d06d2157c29483c107ba3bbc2ce81311eba364c6b78cd703060ca2375c0611cce3884737843b0f7a08146fd40f981f21bac3ab473b870a1492375c46f037e018c2b780f90e761bac0308cf909a21452375c6eb08de0e1405780a319d232041c38415191933a61c28f3b18e51bae1c280af01460e2c3758f89082a3952375c38b08de0e1405780a300c21bac79d843b0f7a10547b48e108dd70e2c1c280af0146018c20a8f7d02621baa39dc1bf19d21cec237838500c611e40988c6b1c063d8a39dc73b01f2116c3754d0385c21bca39dc1bf19d203e4237873b00c6321c67cc3850a4d1cee031838518d604c464380af0146105464183fb0e7614a4010801700463e040f48f3d01f933a60df843b08de0e1403180611e7630ee7068e510f7a37aa5ebc6991d823aaa2c3c28b1cb506fe61d81bf00c62f9c07c86eb037e018c2c38d3108b6018c5f38d3517ca0184687838517ad30ee0df806317ce161c6988d3517ca01846878385187611b45ebc7bd17ad30ee0318be700be33a46998cf9024a115436584ad09261b325f6c4f117af0814681458780c606fc699832789863d920dfc385015e028c0df838b064e34e45048d3a864f06fc1c283271b5e0e241c585871a591bae03486ce8b0f161c7998d048b0f01841028d10864f0e140df838907160c9a194c1591b090c9e0308455064e344c69787bd040a341a193c45500c2130c6888f851a5906fe0df828d88be11ba109c41517d506fe07c8bed00c22f7402f8bd5140e2f842fd8385037e12b422a84c3098a2f645f5817d018e2f945f785871e5616745eb807101ae084c7928be3050a3c8a0dfc75d1eca2fac14683270d7606fa193c0c717b10a3602f8bd502fa2f620dfc06117ba017c5ea8055051106f60df81bd0a750a267978f2906f6004419483271e4a0a3414485770a761a5a07cc4b907fe1bac07c8f6517d519fe32c8f291d323cbc0048f4e81f312e437583ff070a02bc051806301f2105464145f98b3a0b7c07e41299f1a167207cc46f07fe1bac6f98385015e028c0318061002e008c07c8415191630ec0f78525088e139c28a40f98bf211bc1ff86eb02520e14031806100be0154604850f02fa3cec07c86bd1902069c1908a4c8bf302bc05183850dd60ffc20a8c6e8253130433f8fad0bf204a47ce8131183d3e762be86d89be71bac1c280af014610546f94f9b89a213d27cbc131059919862be83910cc21a826f9c3ff18de07541c2846f1e7632346f98c611ee6) (ReplayFast.packedGroup 6 0x29d40a64bcb80c6189c1c28ad117c913160518155002e02540ab80ad00c601840108245029636241028d8c8623018c3138087070a028c02f8a2f18d630040698c25024205f47a78f2d0c0e30dc2628c83062202e40628bcb18ba2f945f18a511e810c4625c806300be30040be8121145e189c0d6831102c22f945e544c58972018c02f8c0102fa034c0908f4f1e5a181c2fb8641145e189c05680a30042005c06381ad062205540b081571796304404b8095029a14b423d859d098a12ac6424c3780c6021c61283851b5e320c063806300be30040be80d302422d9e7a78e9900aa0ffc35d8f6e8eaf05843ab4a2d80e606ec2d64a25807a1d5e05c80848623018c02f8c0102fa034c0308c47015a015418881ad0c0e3cb42d58a77050a3c4c63b4311815a018c010815502ae0c4235ec16114590ca600b8023048e07a2144c03d017228920d3c5550879021e1c280af01460ca420a8086825311e4072c41f0879021e09480e500c6021c6358c69070e31ba043c0e502522fac5b38329010e12941c2806300be04c42c28479086e303c229856f034e0a2464141a781ca04a45b38beb026216141c28087094a018c02f832908f210dc229856f181e099c2c081a7051312f43ab41a780c2015462587570daa1d8c35e81a70511303e0318c2318520e1c6124beb80c6321c5eccc81070e32325e4c38718951d165e783871791107662d838718c10ca60948087083a1d145ec832918592fa6252846a8e8b10740948c1e883b04a40728087070a018c0c0841d094e288c5f08c6b18d20e1c1908c6f17ce2fa45e38be502da1d125f4c05500de02e40864be780c6281c6354be5898e2f8c2ce441d88aa10725f1c0af01460f7c208441d810e1294094841d070a34145f7845f08d52f5602a810d168602e45e24a078cba0dea2c0c05f17fe0e1c602441d810e03940948581140e10742ce84c71b7a2d9a394c3850e512d9e5f28bea940f1294031805f1595160601080170ac2335c503446b8b261604264438f870a017c2fe8a0b17fe0e1c6028c09098e16141c7441d80be10745ea8c0902621d142c28ea8883b0604252838508d62f8c20e85990b1e166c02a8017004616145b38bb703d201bc05c87491ede0b341628e99023e0a140884be3802e008c12281e888d7166c1c2841d0b0a3e0220ecdbd17dd106e5288a5e8253021c252838500c6018420e81291c1a343c5b38e1e871f16042ce4129883a004c031841b071e2f8c26381291a422de42ce846b0e8b008400b810508da03f2235c01700460b840f48dea8253131c00980630042005c0948bab1a6a16740988eef01fa11ac7544129898e018c0948be7150a004c528874497cf297c3a2c2071a3104a62c280130042005c098874502512f8e7b2838f871e0e3420e8087094a0e140318e4d1a6239ac5b3c5850262018c02f8021002e040c21b85250e7715bc229441b88360e3c01d838d083a03940438385015e028c031805f00aa008c7be8d6b031610446dd83c10a5a0f7c05f821d19aa389c0a7822504ca38b220dc41d0836028c0318207040a38ec5b38df688370e3c1c6841d070a16147b9841b0b0302bc0518ce88837018c7c8438f883a039404380631c8a34ac1c785811b8a018c7228d2b0262017c6b98125083516060318e610262017c6b98d33097a0494367438f81ca1074031805f1ae6371409283f91c8a34ac0988e65071e161432f86d90d3e15f220ec41d0712039402f858119ce049467b45818b02107408f8d928b0310741c5838901ca0e1402f8581024a36bc6ba45819b5e371a20ec38b0712021c0728385015e028c0318581083a3df420a8461083510761c280e507120e2c20e813108c236bc696441d810e0e1407283890716160405780a30836105469680e507120e2c05780a3070a021c2c0841b082a39a4194c4a50e760ca220dc18b0972117c22a86d90d9615f434c86730866107420d8b3b9e9e1d7625586410bed1cee031805f0ade114c21b8d048b03017c6b48ce71af2161409886d90afa1a6476086c11f4a1b12194c5850e7503961c280af0146009400b875d01ca0da421d83290b020e2c2008d388b030e14012801706d210ec5f744019606103a194c385004a005c072836908b6005c1c2802501ca16042c28369086a021c252806300be114c2b982c881cb160401080171a260392133c05f0302062c5f9421380c2312c0638c1881cb0f040438581070a03e425280ad0146018402a85fb0802084c5f3818b16762fbc69c8d1501360f441ee8cad19fa0ca41038cf31a3a29441338edb01c92cee04385810802084c1c28be917d62f8c1ee8bb717b202e459d84550f7a2f6a5f4c581070a03e42c28be9070a149c2788c0f00c2081c1048cfe981f018468582051a012fa62fd8c0c97cf17ec1c280f900be33ac04d84c70b3a2f9c0df8ce297cf017c5ea8061040e3382109c4010b020e141098be70bf60e1407c8daf0b0a2fa468d8c0d9ee62fb665d8a51862629425f4c061040e34425f3c0af01463e1a109c0af0146084a200c0870eba16041c58bef17ce2f8c2788bdb08022cea5f1c06f00ea2edc1ec8be8967701845ee81b700be2f540c580551e5e3d840fb820305162f7c59d8be297cf1d741c5858117de2e462c28cf88ebb16043ae806317ce34d42c280611a1e0e145f685269677))) (q (q (ReplayFast.packedGroup 6 0x55417e809504d22d741238de088d7090453b8d068803100420dc38508c236ba200c14d07160e24043801303ea0e140308327080211ac20d8e231c3216146068f331c09106e1c2838907160c9c10384ef0b0e161400982050835161e1c58ed289df081c1c2838907160c9c00980a309de39a434e8e3d047a2f8a277c38507120e2c19380130b0a3ccc60682071c6911ae1c4838b09de11ac66c8f3319bd11ae0b080bf006e005c011846b0bde174c2ef808289df0e2c0308ec70b0a0e141c4838b064e004c2778c0d1c0913be2c2838507120e2c1938013040a081c20dcc0d1bc910061c4838b00c601846998dad1ba23ccc1028da0864f03e45cd42c3818a2c7a0fac08701d233d40fa82c318de021c02f8bfd01a603a40998c1f0d6a05f406386a500be2ff40be80551e5d0b0e0fa814d058631a4190832717ce17da193c1f5010e017c5fe80d3183e05f47a74311807a01bc0be875701723c5a161c2c30782021c0fa838505262f1c01e805f17fa034c60f817d0d4e1d5a161c385015e028c012801708010a4e05780a30bb907d60fa80bf016e05341c48385015e028c1498411197a0f746dc429380c607d405f8d6e83eb05341c5806300c207d47be8e111caa08147998dec83eb05341c484a7070a02bc051806103ea2ddc7058205040e37a4715826514be08fc3a4841483eb129c1c281f505263ccc74f4293813603e405780a314be10543a4826483eb0e1405780a3004a005c0fa8e5307a210020fac14d010e018470a805f1ae200dc02a8075064a37040be81f51e5d09860be824581a63d3a120c18b1e9d08ee1148082843739941c68e6a829b0c440438063029a36ec10d8db304763884121806315de189c5f6423b80c601846d58037197e02dc530823b0baa020c1108a05040a367a11dca6100c6017c6a280d300c236ac0748f53006e0e142f58f2d040a03cc53b8d9f085e370c6e787bd14ce37141c68dcc84370c440a6806100c6081c6d5414d8622018c030805f029a091410d823b02fa354c1038d5e84770c4403180611f2a0c440438127017e00dc1c2806300c2017c1c683ff035a181c2f5824104c2081c6a98e170476387a130c06300be38cc71d8d5f04771ef4069842f01e5086e11d8311010e018c31380e90146018410d829304c22de47068c111c0605dc6f5869d1d161c72130c29307fe0c441c6821b048a021c09380bf006e03a41c280a300c6015401280170836034c0be8327061606b430382610bd63cb476d80f30b5610bc142836905860b1473284771a810c9e1c2808706220914149838d09de106c0698ee7064d13be0318627070a018459883e11c3d106e031862700be2ac46bf83e18b0a3032193c127017e00dc031817d149206ac1458607040a395c72e85eb1be203cc21787bc852709140a68311010e018c030805f1c9a38746bd80d319760bf418585871491086e122814d0622021c09380bf01d2018c030805f0d7e04cc19383e11c3a35ec6cc821b05fa0c2c1498e5a8437049c01b805f00c635ec0308e1d017e02b405182051bea098411e862b0442336c71480830436175c72d43e18622021c0938c3718750c9e01080ad029509160a68087015a018c010815502ae09140a58d98848b00840aa80ad010e0c441c6814b02ae055403186270146018400b8ad1197236346c88d97012e0f845f682071b1d08ee0a68311010e018c31380a3002e166c2ca85990476132420d815502ae0c9c65c8095048a36445f6824088370c440438127047630dc16f82e1014613ba193c4ad1e5508ee0a68311010e049c01b841b00fe058419385b107fe01840318e1d184a081c502823b1c71106e0a68c111796021c0748063083605bc65c8cdb18770ffc374441b8b3216542cd831100c6189c194824114a2106a612c06300c238741028df497970c44031806102d62f2c6648c25040e3342612c06100c633242cc859b0c4e028c5288261040a08ec6614c11829a0c44043812701d2018c02f8e4d02663c3a5e5c08702c205ac1938311024e00dc05680210b620ffc0a5806100c6387405182e105be081c1308e388b6305f405f80a314f21ba411082df09df09845028240864f021c031805f1ad635ec65a83ff064d05ae056802102d6052a193c59b00c6017c01181610dd20b8410e86f31ab2089411384ee829b05340be805f00c606041938d7c829b0e1405780a3029a10520facf2d01a616ac0fa85b089df16640318627140a2f8c6f1446b81a61a0a20dc0a31e8109062778063182105361888087024e03a41c280a300c6005c5e5860708360534235859b15ca0f7461286bf012a11dc12082451f0213bc71d4c258146018c00b80231db609940f48c2488d7049c031806100be11ac6a980d30d4911ae0318627070a08145f28063002e008c54d8b1688370c44043812701d2106c0bb846b186f118435f441b8622021c05f80370c0a174c1c280af0146298420d8217010930962778c119bae08146f14a05802e28125f1c0a314a2098220dc5990b36018c313806119aa3324103841b19a129860568063004205545304bcb89720c440438127017e02b40318021035a05540a68a61829632e2235c063010e0c440a6816119aa0e145308cdd098616142354a6180c6298431384c5898e16720a6c15702aa02b40518021002e025c1ea84c51796) (ReplayFast.packedGroup 6 0x324365845f09321b3a200c0c9070a009400b84c106da100406486d9004a005c1c284c106da106c6c2857b0d323b042a4847709e91306064816f002a0d5604380d300c6017c21a84550d9e3e7434c86a1157e19c426084a50316090424e849108a617bc2b98efb0d8605047c586c482df0054064808701d20e1405780a3002e008c0b784b90b0e11e42d68f4503de0d5476945ad82de021c09080c909361b222c3c16f097211ba23bc1d50e2d05be043812101921b3c22f8087024203243678385004a005c22a836d083605ba20ec4930955106e2b184019d021b520b7c0c9010e048436c86b502fa005419e80d30af61a7c32f8b1f017e0e4200ac0c9010e009400b801502420ffc367816f16050f4e01e86bc82df0324043801502420ffc063817d01a605bc1af8f4f1e5a181c0d681550db905be0438015024203241c283ff0d9e009400b845506d900560a6838b070a03e4064808703ea03a400a85ff185a16146068479183a05bc7a283d287af36d460b43d3829a0e2c0fa8b91185905be0308c19004a005c1b584f10406305a00ac16f029a07d40438025002e2c0c1c58bbd07b2018460c8385185a16141fc8527082e00520b7c14d019207d40b783d707a50f866268c65040630f21e9c38b070a009400b85ff185a16141f0836b09da0f4a1f0c3f9082e0f821ebc14d03ea05bc1c583d706be30b42c283e1871633e461643d7870a0f5c01280af11fe05340fa80c902de005c1b5845907a70e2c1c280f900c2306461684f105860f4c60b43d7815e00941eb83b885872944166416f80fe0e2c1c280f9015e0184012816f11fe0b0c2c287bd1832305c60683d384063072161c38b1859084e2c28c2c82df0e141fc8025002e0da46c283e48193021c0fa840102de032416183f900c20f4c1098c4900ea018460c817d023e3b621e9c461029a021c0fa840102de0324161811f01a6116c00a817d018e2d9a188c5c10af900561c280d300aa309c6168075064a1ef460b8043036e005432e8b448587106c35c838501f230a41618c6107c23232161cc8900ea047c2ee40c982de0e1401280170192116c1b440c9870a05bc01280af11fe03e40fa83d717da05bc1ec83850586100403080c900de2f3c5e08bc507fe2f4c35d846d0f7a080c5df40c982de0f641e08385058610040438311185230745de8c2d01920f4c0c581831856302c2428f2a87a700f402a814f04523ccc60b431182de0f641e08401023e021c06983110dc62f12188c17d023e021c069831085870f442c3416f8802021c2ef841d02de0b0c7b2431182c21a9c51242c3823e1adc1e980d30972130c16180450bf20f041ea805508ee0c445e2447782fa034c06286bd0d7e2f42161c17d0586316a1e9c0d3070a028c00b8a11183a0f4c6d784c31856062c58f8b4307aa2b921e9c3d3004a02bc47f80a30d4905be0a68401083a1adc2ef811f010e034c030805502de11dc19285ad188a308c62d8c7502fa03146b645ad81a6018402a80450cce306460e8c21031229dc1458f270bde2d0c2d68a2d036e306c7818c168ccf0114069806100aa05f42ee8c59188229dc14585ef1e4e16b451680b9036e313c5e28f031865177606986e288ef0e146138c5f18f205f406282ff126a06cc25c8dae82df0534200841d0d6e177c08f808701a6018402a802302de309c6248c7d18be05f41908045018a17742e985ad145a06dc6298c39043a088411b8a9d179905be0fa86b9029a100420e86b70bbe047c04380d3015a015419284770b2a1664183816f02d61c7402282f3050a0ca439485ef0b56199c605472980c201542d687290e8a06ec0dc8c2e8e8b018461f81b718611ca601182398472087238ec0d30e3905be2cd86b7023e034c1c280af01460f9c20784c308da05bc38ecc5b18461b8e0be82c282df166c1f380ad0042005c011872902de3cac244814b0aaa0b840f484f882df03a4636816f0dca0cfc3714477829a07d435c8401083a1adc2ef811f010e0e1405780a30e3a105435c86b70986131c23684770e8a05f40c58c2a8e8b1d142ce8385140630b45f48c2a94070c945038bd48e8b165c2af8a2b07ce1ca238ec0d3070a3d942618be51476284450f86bf83160b0a35cc0ad1ef2027a35bc0af004a01d435b88ff027d1ade35f85eb00ea0e1405780a30d6e0f545198be508291ade2f58385015e028c20786b708da2f9435c833f14551afe2f5807500de0e1405780a3140617945e683d30d4b131420a45eb80e201bc03980ad0042008c2f58bbb17860874170814a8bd701c403a80a3002e05ac57283d5182517762f78f4e883b053420085df083a303c062817d023e021c06986a50bba0ffc5d145dd8bba303c062817d023e034c05680210bd629dc7968607035605540ab814b182917ae607811f18f605f406989350bd606aa352c4010bbe053412e841c8bd700840aa8157167a30522efc40103ea047c0a68087070a106c6078beb02fa16147b98e2119763e0411082fd047a1d1401e8161017228a22eec061179231122ebcdf3015e028c2c28a5f1ee6105429382650abe1d222d8cdf3070a2844616858514be3dcc5284587815e028c0128017081e11b41b4446b82fa034c2358f2d0c0e06b40d9816105fa297c66744ef897205f405f80130146005c149846b1e5a181c0d681b3040a)) (q (ReplayFast.packedGroup 6 0x1d022d0cafd176a12f45d945878ad22bca2c0c1850cd10f4e05c83d2800b030c00240bb80de02ea277c18b15450196061806484270fe410944c78ac21d52260c0bd143911de01e8a9c88d702f452041ed80a607b2079c19301e510c601e8756883b0ba4759441b819a25d2200c0590b550ea6009867886ab01c42c4807515a63a840398ac70f22153c2a3835482d316240a8802f1dda02c41df8191013d0096011821f004202b47668f1f00be17f414380d7004a162405783bf02d2060c04f8f431ea20bea041c4ff01050e9e1dd83b908420cb421e438f80e201cc16d43558a2a1d82194c1e109c10c9e016801b03dd0a4e1d38001001a019a133c1c103fd08ee2988b370af908e60cc84b6843706ec0fb42178926128424f881e84270e2c10d41f58ae2134428541ed846213c40e181ec837b108424541b78326041a0d9c0bd029d05be2ad833102d71364019414d86460f0c1d440f983920872079c3f3090a12da064c0e11eed021e2b7850a810715242a0854f0aaa015676481fc80870c8453885d51e520dd200ac05f002a07d40a6808300862fcc1c280af014610541c2838901f20e2c02f85fd00c203246aa8d811e6616146068d4b04063582021c08300be00542fe81f5029a0e14030804307120e2c07c8daf1aaa36042c28c0d040e3582021c087002a017c02a8bb902c2010c04180e9070a02bc0518177187610546024055802a017c50580830bfa07d40a68087070a3d940648c051e320ffc2c28c0d17f603cc02a81630dd103ce78c805f00c22fdc1c28025002e0dac278809b84062fd202ac01500be0e1450581f501063d946028f190b0a17f46068bfb07fe024c12c86f28087020c00a814d070a02bc0518043067a0e2420a85808087020c02f8015029a021c1c280af0146015404d8bf303662ffc0218c05081e0a4c1e083d11772300c01e83250eae174432583a908f63cac3448bf08087005402f806117ee07d40a680871e320ffc0638f3317ea010c0db80f317f605bc5dc816b037a2fc417081570dd105be1ff808702c208a46818c3a81e716642cd805f0bfa2fb204dc05f00c20e2c7b280c902de3602041c01503ea0534043838501e6020c1c4809b0b36084a04dc0f9006e130c26384b900be17f405780a30b3a2f9404d8d431aee32cc05f81270302085c35e40f980be03e4556421389860e14030805f042608e40c08d831aae175c1038d628473017c03082388427017c1c28061042608e669e8d470bae081c69f421387120e14030805f042608e46a88d790bae081c6ae423980be01841498cb7195e175c1038cb08427049c05f8599006e12e402f85fd00c2058435e8a79078208845f18a050426081c1048d4884270e2402f8025002e2c0c6ae408381e6130c02f80150bfa07d40a68087070a282c5f98c0704ce084c26282390bd6020c5dc423980be028c00b829315ca05ac5ff83c107aa2fc41908c0301aa055c24183a91de20502041c05f002a03cc0fa84c3180e099c5f98087070a00f405c81611812017c02a85d717f6296c2e9823b01062fd41108a0484270e142cd809b071d06f60d980a300be015400b816b01322fc41ec80d518062fcc192817b0b6d06ce02f802300e601bc5fc8239177103ce00a80f300be3c640a680c903663ccc5fa41b380be0054079838503ea17f40a680c901f23c642c2846103662fec030820317ed03ce1c2814d002a032402f81f500c20e2c6c08d550b0a06f423687bd01e506f600a814d00be0e2c6c08385019203e42fe81f5037a06cc6b041bd802a017c0a6838b00c2081c6aa416f9aaa3ccc079c2051a95032602f858107120e2c6ba401583ea05340798389071600540b78e690b0a0e1419380611c32004c06482071c6a06ce7b982c282df0e1405780a3082a021c0798123029a0e2400a80d303ea0e1403084b9098e130c0b7817d017e06cc70d820709de11aa0d9c4b9010e03cc09180c901a6090422a85f70d96190420e416f80c236a46e585d7040e36c2079c0150192021c06981f501d20e1407981210bfe084c0b781bd098e130c6158a110b621cdc60e8c2d17d206cc293832909f106ce50881b2837b021c00a80f30242303a0d9cbbd168610020b7c0e9070a084c09440f3802a03240fa814d010e0e1407981b302de11e20d9c0e901c905be1c285851b5e2f62079c0c901e6117c36c40f38192005404380d3029a115436580f3070e124c25c86cd095a31fc0c58b3a81e7032400a857d0d3e197c34c8ec10d2e021c22a86cb0d6a034c0a6806100aa0e441908045067e10c41a186c90da214a42b2816f1896130c079416f9cf206f42da8e99048229dc2d040f38e6e11dc27c4015819207d4043833d002a05bc2c2835502421b6433081f502de1614064808706aa04840be80d3070a00dc0d98479085e3d3c2f785e902c603ca0d9c4b906aa02fc04381f502de1614064812102fa034c7a78f2d0c0e06cc17e82cc86ab0e140318061004a005c20d835506da13441ebc56f0a290d560fa816f0b0a0324043801507ae0d5220dc1f502de005406480870daa0f5e2c2838501f2034c07480af014601840918c191852026c14985d7177a30745a1840108f2103c1af820307ad10060308c1900de17fc26284c31dd6062c792828505163c8c610416f810e05bc20081231859100620084590802) (ReplayFast.packedGroup 6 0xe3401d806a800b0494002838b1d321a0c008800300cd32160388f1a9907097c0594c7f80a20da263ec0eb1d852f465e88c3898f7087c1284c7980ee01f41f34c7780f201f4247437186e2298c1f14c7582320ad2638c4fb09ea134c1b44bfb824e04845fd4c6d9df61722635c2df02ed0bde0cc82f6884b10842128eca98c713540f284f483a3074410f4c6182ee05cc06d8b2698bf09dc7654c5d96c610b40194c5b9e02170260fc4ad15712f866728c1f1dfa2f82530c41f14c131667c1819a98ab09bc6244c3583b630d2629c353084610f2628cc5112ca12544aa4c518922126c4a94c4f84462882350c56f0d4131361738b7098973b2c0b94c3f80fa30fa601c5891805312617382d690df066c7c1809e90d721ac24c886e9807309c393474b8292300a393c4270e9512362ce872702e511f623e848c898301042604c47831e038408e4c4583223b2a55ac02d15693106012817302ee01e461d80db1efe014404f8c3f865a00ca61ec3bd09a60cb427c4c3b806200b42c48ecb1dca02c447fc8ff013d18b6316827c98730b9c1814c3596e2191c7c9442d885a052461a8c379772123a61ac48909160ee40a48e969863051c245490f8ae2309c2ad4905920a243a617c2e711f530b601b806a982b305461a8e951ba930ae0ed820a888f076c7c9443f887e111c0e34c2784ea309a356c04d0d5930a614c855a984b113c221855a982b309460a4c2784ee00ca4a0c2cd094d243e4a082eb121d309610482031885308e6398e311843081c70a4c1b81260f9256acad508f130567008e9518ad304e13c8330852701741494c1180a2040a482c2e905ce241206fc11b159d037606e80df0ab5303e28b856b0a213036214833a980f09bc136890097172e2c75d4c05811205ca601c42d09152ffe23282c8934326844cd4bfd8ade1432347c68f04f92fe61a28bf89343124c4d04bf986862662205c3410dd9101e205840701652fd61d9803297db124447346bf978e1afa5f5c56f0ab605ae26b816a97d30d3c21e4be78852135c3914be593ee12644f1464b8aae021a2e8c64b0ba12f8e24989e897b3023c0bb4bd78932278235dc26d0d752f5609a817093a7126424889d297a73ac45e8c64704fd102624c88e0880b10142044bcf868622fa5e6c17102e62f2e02481029793097411d4bc787e60eea2d8c2590b612f161f583ba9787096411d48e591ca126424888da978301340ba4bbf8b260c725dec4990936233a5ddc8dd093e234a4e3c9c70932126c4dd49c793be127c4e34bb987e60ee2380c56f0e012e8e26884f691cb239446e49b3803a00c41b44935926a26cc24d849113611d862af8760972314a400f808f06c61bca5b3cb9116cd08ae12c822a972709b42b3828e91cb124c4724b918932124c4f64b6796ce277a5b8c25706011b1e00a86c696cf12444eb4ae98aee2ba434f4aa387fa0ffc45f48d191a22a8a3abc75707d1234624d849111a11afe75083bb0d7e114a48cc49b09222462379c6f307cd2cde59b8892968b0cec0194b4386be0cb41dc4419883214e45a149d183b609f2353c5290d4d26ce4e8849513652d0e75e843c924b249424a891a9677071c0f44b37892a220258ac1db0ea92c265848499093a20ca584c9dd0942210a501ca03093212444ea4a0394062772579c1e315cb15945724ac7958e127424d882695db0cb41de4ae59d763a0c34c853716292b4e19e80e48a27144c2be49eb93d6126c24889c093d727ac24a89c495a31274248883a958f27142518842958b03ac0cf86a4958715c426c855a955b2ab44f6849710892ab6248849d10792a8e469849511c92a7654e87e1092e239254ec491093a1f7a493c92d0922249a546c80d0922203a53fc05106d529e64c88a77893a204a533c1a90ef929862b7816e94832e4c1414a3b91e228ce24e87e6945b28b4414c82909362112516c4a3093a271a319c2e91cee18cc34b84bb1cf23aca514ca29093612744114a299386128c41f4a25944a234c25187e0944b126c24e87da943b1084503c053009e10f2502ca050922125c4164a0593a2127441545c18b8215e24bac4a112e9280e249849913d525d62498499106d24d6249849f093226f240cc4fb09ea0d8c56247bd81d61eca3b0c57316e11d5e03f822e8e571cac73b475584da09f23a2c7450eaa207424d882c8eab127425189b28e8b127c24c84a110411a9617486a486730ce426d473787d60ee2399c33307e20ee2395c26d1d451ca626887238ade156a38ec3eb08291c5e2be86991d823e9413f826d12051c3609c88188dfb144c2bd46f3877e0fac1f446e986c22b0a2f5c5eb0c7519a616e86688dbb005439a46d1802a1c8a319c2e90c651b3e00a87328d933e0427d46bf8162047235ac0b10d690b6e09a82da8d7b00bc00f81028813102405946bb81de09fa35cc55d0b46167235bc339065a13ca0e8c1d1038613d235ac21f00620efa358c5eb0d611a9e1ab870c8d4b18b475545138a261a62350c42b0ab51a2608c842b01cd19e600f81ee8ce3008c10f46698aba2bb21acc35907d1199e5eb8e768c6718cc73b466186c619060f384f88bf3347c2cf8d268bd73eb475d45e9951a167c53f45df80b22c222eec0ef01e21dda2ebc0150df916de2b28e828b6b005439545b187fe14c22d6c0a5043e00b40a545ab89a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62402c8db100023efa0dfcdb107f20f0c201413d88f612aa006cbb7037e32a46d8813d194a003464c844d192236b46d48c85194206446494db181862eda6cac39b195904f60068c991b2a32440bc818f192601c40df8ca9192a031c02d813d176d36be1c389f09b2b06fc6548c95018e08c60028bb6837f2edc0df8ca10322324c0388c95017e06546488d951e3506fe1188c91192a02fc0c78c9300e2003464c8cad00b605e405880a5148a290c1d18c9f082a12e47b78609037e327417f815b036106fe1d18cd50162029420a81bf04ca14b42624231846217d60928c948463003464c828b02f204440068c99051617d42dd8205040e325c64e8a6f0462086c64d4d95832a2c6664a81251921140e1e88410855303045db41b59b1a328208bc50503f900360068dad176d00365db8117168e080464b8d95001a324208bccad176e015c0bc80a50a0a140c652800d192206540c78ca11926325403880bf152a296c6518f37022e07ec66781b5193609ec110825904ca327208bc0ad0152291452181f91b2a0aa408b8b19192d00360068c948bef17dc32e83789b5b32540928c91089a329405f817900ae063c64980711e5e3ca403483788cff1114655437b889a3292006ccad176e02fc0bc80a500ae2914521800d050a3b540fd8ccf0402327c64b801d006207340e58c9b0a0a140c104855b194a32746cb8a950b96328c6708385071632a421a8a5f037e0da41898e7f04c900366568bb7017e0034652850516a2326c03985de801b05e433f85df001a0dea6d5c28503f536a60c480590516002c7978f250c273d8400781f68017002400586128d2307dc77186909b433b847d94d9f82aa052a6ccc17f0be5365e0398f2e9b2b08146c9cc9f0542326258cc331163136461048c9c9afb052c52d8d7d1925363e1508c9e9b1b0a6c64f4b05850a2c146494d89840e2eda6c2c12f193d360e11e86ac9aff112c220855a9a6f02fc7a6478188ca0b323b5c76b0f021f3407787c68f0303ac07688528ed71e043b580f10efd0f0e1e18d37079232a21e1c3cd0786329a56ac5910aba15842a184c915a907662af81d89afb3cdc13d4d7b80a60dba6bbc55d059a2962692c04d0abe15846924d7580a20412692c32d1a4935ce2ae82cd14f535be2ae82cd144535b66f78e15040a31ca6b5c2e705d224026b4c0e3029530be1748c2e9ac706a45e849b787160e1c640474d8942128c4db4723883e1c8a39ec52906be31e239cc74d0e7a124439c474d892a126c3a6447d8b1202ac054807d00f211f26b0c52d1d0d2f461378bd09abf157c6aec52b0e911d667948cbe8e9f1d64248874e9ab305640d64d5788760db26aac65d1151206629488189aa700c401782789aa314a427941a786be069c5664d4b84a2291e3388a469a93352440184990ffd352624e84a112bd32ee2478cbb091135164c1849d1015350e41a8499108925764ae849709261ffa4aec80109422572546ca8d12ca12744004a8d892e1244401493b951a127424b898885df0b84049852d0292051c01982ef12761c6a177c52d19060ec424482ef07c935061d884af0911190629583650c8134fe12880cb012d34f626a81e5159932e61738cb9187134ee51f8d3b17651aa61c5838d0d522eaa69dc38b175534d60618a949a67030c0608b68821f034c0874d3191d6077442a4d2f83c2076c44b4d2d8a6e09f2695c55f0aba149a693c3d5019a0fac20846a99742014c354464d8ca61932692c3d906dd348e1ee8ab29a43030c03346a98abe15843544d1b906a03bc3f34d198ae20ae21ebcbfd07ae0df42934d1583c22e2a689c5611d0d34460748f54836f123c0db84889a1f156c28a8ec91a1d283e00e8a0e9a1f0a940fd4d0783c22b92682c1f30a19340e29584f499ef0fec2984cf384b20fec11d43e187c233cc10382051bcd33ce6ed82091c0d300602b8c008b07163c2c6824b10dd0c362c1830c9803016402e8c0097e7060c0bd8bf299df015c0608f6e99d7166c0b94aaf83822aba674c5890b39339e47f832d013d3396175827305a9338e29484fa91eb05ec0c0817f1b2922a60bf80c7021921760ed81dd11e9213642688a903b62172426c1e103ba2132670c03900d5337e01680fc99bb035c0a04cdb87e612145d8474782fa04943a34cd982d20a1a66bc03500d5335605280b1082133460a58c138036304a16bc27305ad32ee0c9814a97f732ec5fd8bde982700bc1b5464f806200bc60945d98c9e176228bc4d10a2e13d2667c1c903f52ee61968bb88ceb12ac0a08efb0ce933267a582d698db014c61f4b6b8ad22dac75941ff9d9207fa06ac03701aa055c05f814118da01aa661c18b048932fe1928374997b03540bd8140953f10c454f84009977049c0928ce29973191455f8fa28ec703c47554747817e06ac7ac806a8e1704d47c546ff871239a22b1c5630ade005422b87308dcb127437245638ade15b43b185630eb6126437f45638eb615cc38585630ade15ec34c8ec1002a1d1c39884650d761b5265bc4990eb532d60918f149967155c2a482b48a7709bc29d4c0f89a2018c0308c0e996314ac0d384f8995f2d2410f426182420982647c093150128162d384c892eb25d450246618a5a1982566c529159911de05c847698c714ac6314c8b80b63cfa644c0591e4d19fe02c867e80cf) (ReplayFast.packedGroup 6 0xcd234ac05108763a94081468f8876304233fc1e1148119ee24e87c88cb3015415a46139b4e353c0928c428beb12940de45d9893621f22d9c041068e176404244ef83c612ee3428ec11a5a13821fac2e71d760cdc35184bb07e912ae17383c3066d0fd63248c38876f2dac35786b31d822afc32483b71f490f0e25284bb157204d465c43b7987219ec62443ab9a12368c6628d4d1bf237f41e38a9e873303ec21d8b4486f705f40d640d5824e03521b0c0eb01de202a1a2c26f0d1d08661f9821882a3052c0a8819309110c9602886bd06d90c6e1a288c085e70fac1db42cf82e601240b842a98a7a151c2d9428b85160aa460e82051b490aa6104820318310a2e6ce8c17040e366a118cac109ed08a63428ec10e861382113c3610879089617081708447135c1bf850a84330cb41df4201805e007c07e41ed83da20ac07588da83db03b407787de801300246698cc50446332a0e5c1931d9507262d382df062d06fe1368c7c836b14ac27c414199ca3e2c7b6831b028106161048390823b350c250849d13bd042e2b0859c810714b460d40678aae1524158400d87b22bb2005c2df063100260048e25044e379a004c229044a3772001c3230755000600080031932363408e8c91046202d45db82011daa325c1048c9d195a033c2828ca9192a00146524003800204746488231016a2edc02b8207040a32746568c97193e033c1858ca9192a04940be800b0be6171c0048003163d002e08e8c91192a05f45db812500e22c140854009846202d405380a301422edc0058a451486019c0358ca3071613c40298ca51252161452e832b08b60b2c6138a60800304746488231016a2edc02b8ca10312002464e8c95024a000464c828b040a32b40df8c968003002464e800119422edc76a8c97007208c408e8c91192a04940678ca9031202d402b81fb199e072c64d8d970b96020a004c001176e08241038009192e070464c4009976e081c0fd8c988003328411880a3176e002c0da8c9903da01cc03a8c9b194e07240008ca318da325c0c28ca9019e3642000c1ed00120004142811d1922062411880b5176e003464e80cf195232541c68125169e01aa006c1ed00e2324c0048285023a32445db800b001a325417f8d9f149107b6142811d1922062411880b5176e015c2f98f2f0c063cb40c2811d192206241188bb70016003465480cf192a327434a82ff043106160c28bb6836b0a1408e8c911942062411880b5176e015c0da8205040e325c6568c9d037f042c79786131911042e11880cf1952047464880b5176e01cc0048c9b021607b474c8ca30b9a019a0dacbb7023a2c6209dc463059904761bd81b50ca608c408e80cf195204ec5db41b5846204745db8a45148606fc64c81b50ade110c76481fb1b2606fe3368bb7040a32b464b8c9f0462047464a80cf195202d40538bb7001600345228a43089a110c2278449022632940e38cab07162c6c25e840319460f043bc81be823b3274179800b001a36146c7811c847f0fac11f423184620bcc030823105522edc02b800d078632a47858ca700ea0e6465283250412325c64f82cf1daa0a846508c91031229321ccc3c31952018400683ed016600ac65685050732298a1e1c52f046308c464e439f882216cc20a423f873e140a11acccf1daa09420c2c185192908c61328bb700ae002c00682210462166c1348235047e326c64b80730372327c1858c9502ee328405f817f1af908c61348a451486294464f42199a6e367c64941b5840232540678ca9030b327c14282a105360a5c64883c31941044e097811d0886113c614400b801632ac255821919260fd46528185192200840898c9d02a632a41188c9482270bcc27783f5194a061464880d1005a2edc1c583790cb23a640fd8285022606d2277c00b195612ac0c28c91195232540be8bb7024a002c655821919260fd465281851922034458f829300ea0e246538ca3090a3a22255c021004e003405a8db101660fbc654400b805a002c64c8dab001632640c28c91031603442778f2500e61e4464d400b830a324433f81851922062c06884ef00163c92179cd89193108662558c99030a32440068a3904320aa42778c9d051632841798c9e843312ac64c8219030a32442558c990bea327c1458ca1147200341794a39830a32440c1807101a20a1479284ef87ea32940c28c9101a20084013800d016a36c40598ca907de0fac65584ef194d12ae2558bb7017e3252255c4ab0beb061464880710306034479243f5830a32441fa85f5193219fe64f828b19420a140068d89193a0bce18582f28beb12ac1fac185192203442fa83f507e20fb46558ca71952062c03a8db11e4917d65db867f193a00bc6ca842b0706061464885f5055206146488a451486081c64c850901c63214649467f8cfe32a4013800d06ed19fe33f8db1005e36541c1842b030a32440688a451486062c79280710016324c64c80e30a1112ae0168daa830b12ac64c818519422edc1038c9f14723272168c48b077d08666c48c9c830b0084013800d030a02d46d880b319520fbc6d4418581c2324c0c284ab1932016c016821f193606ec1688da1043136a62cf8caa9b4301c47b344ab9b1e12aa284c5070a12156a255c02d03f50f0e0c4812507863684041cdb1148a290c035838b194a32b40418d7e8787)) (q (ReplayFast.packedGroup 6 0x307c54184ad05ba109c08e8573159e1d04166819081db056c68d80ed01d6238a0c8c1011506210c6b481910bf22f840ad411d82020bd416389051a3e04740adc7b90efa03c43c6411d9a3e2a0c6b3812318cd038e16e82e108ce038c2b9811d076e056c1e1849d07ea18cc3f443c382b60b74170846701c615cc08e83b709161c2c24e87ea82b70b7417080e30ae604742b783c302b626321e1c0e30ade23b20adc841180e35ac0ad8901158a116c3cc415b87863e945e8862902b633221e1c16302be32e21dbc3b711e221144c88931158a1ef21dbca3314ee11ec24e83b70786202208ec46705ba0b842e2862d093a047424c87ff0956202a316c49d0ef5171607182e10ade171425088408b8b038c2b789da81c7119c16e82e101c6171453c43b790121f9c1db87f88b8b18b417084670b8a116c31d88f1108a1f040758a4c8c771274425462d88ce0b8408e448b893a1fea071c48b01c60b74170849d1021122e071856505ba0b84407893d117209bc63e879f08b62982071c42701c6122c25282dd0c5a1ac431682e107ea12743ea462d85c218b424e863a8c5b109c071848b094a28c44b740e3826a038c252862d0aca0b741708733093a12843d9874b127a260c137845b18fa1e7a3d9c2dd0d631ac447c474b8e9625ba399c7330fc2200c407874b9d8a2bfc62a47339022126431d87d50fba232c22d876c8c7712ac403462d85c204d423382dd023a116c2e28a7914760b9c7d18cb90c763a9c7d2816314ce2112071c2e108ce038c22b811d05c2038c22b82dd026a352453083f50bd61ecc46e45c592e2127440443f189361f02071c2e115061d04316842708a60b7407185c51491038e21382e11506114c24487330c5a16642c787410e960ccc0318c771ad2038c61388e1014a02443db842708a612241f884148ef71dec3f347b785ba166c3db48438b32163c52147b787d209a463682488c5b0b8409a84670c5a28ec3db88a70e1622ca3dbc2e105ba1dea316c2dd05c2119c3db862d12de17ac385890a8c5b109c4c88971108a32e4316819f13be1ef622d87c08f6f11ec24e87b710121fe440983c3076d1ede24e87b70ace15ec34c8abf093a3e2c31987fa8f6f1fa42f587ea8ef712743ea83f50fad18b621784a10c5a17ac08e462d9026239c3f5446785c20b742cd845908ce117c3bd8d490c5a128424c88428f67128424c87e08c5b18b43ee849d11b918b63d9862d093a1ef2316ca6104de20b43b987b7035218b40ea851703c220ba3d9ca610f6620b46b187728f67127452687b28ef70b8422c846705ba117c3bd47b7951629823bdc77b01161edc0758a61149a35223dbc833093221023bdc77b09421eda54fccfd196a351a545c2e71a912a2625088ae94c335142508499101d29360cf8bd08bd717ac62a4a498b32163c28482b88e1715a417583370af6129434c8ab9157e1c2a473c5670af61a6434b8abf1cf20bac7c588e71d65291652287ff01de1dba522c0f101d61e5a20eca4501150ede1728273076e1072522c80701e2258a521c509056929060ab8c3894630b9c19b48f991663b1445c48f799aa052a479c4ad099123be2248a831571239e09a8ac891c315342a98559195d23661758eb28e0b05ec38248cb8352101a06ac17b01a91c8e2b08722918305f469b407380e633ba216c02d085922f677c8c58916b02dc66b48ab82ae32f242bc18f1dbd1f960668d2280870e1c021478b85ba31ea216c01b08591d762c78c408e4f1624393474b84ea2b0a38ac75d04891c1e0278eb88e0b02e46ac46e7809a0cb41ec836a8a070fac2814309861228c228dc7151c99137607d80f502d510fe1ab83e2880f3adc61c42238e662aea045c40711de022c2c48bec811723dc11188f9087e1f9426e840711de1c14383808b1d761a6455f88b50a36239c54484270e96122c1d981351f1622ac24c88e10ac21ba46138bea8a37101c24888ee89bb2364203849b11dd10fe203849d11dd10260fe8b4709aa13d21ccc5db045d0bbe28d86e68117101c47787050e0e022c479855f11ee134424d84990922127446c88e111ce1f942948f45083e168c2c48ba701ea111421f8bf50731088e20388ef08b21022045c8f709ba101c47788c111c2107c22b849b0922127446c88e70fca116c374878b08b2232c034840711de0ffc2b787050e0e23e42938bc31792088c6468857117a3a4c177808a947307e40e948c1880e126447745e981d22f52203c45511c2124c46084068b4713445664407880e169c45e825d0b4623e42b285790d46192431b88b4880f290c4798a4108be23e475d869f0b8614c412a865f149222f4230878b1786215c16e85e911b214b451c8561148a101a2f4c49f11c211a4465834100d20e42203c7e508be11843c58a41149222f438287070ac22384080849f01da23645458a7b0bd2101c1644a4388be23e45208a4d0a56292445e82dd0abe3aec34f85c30a6209542ce8a43063a17fc31c81810b5d28e616e82550b3a28e40498ef8949b117c47c8a411786215a524c45f11f229045e44a45812631841294a4384aa096418c82dd10ad101e178840694830fe42644a398fca16240b48287116a04e447348c1895a239a3e4c52907660d441f34779830205fc19b4743896a30c2192c43b06491af60398f6a8d6701446ab46af9aa6) (ReplayFast.packedGroup 6 0x1ac63fe849d129119ce33984a3093a265a339c81709362052338cecb16bd19a6755864f81d23b6a326c64f06d518b613f85eb918a126c45f40a385c2028a090c94b135625e44898121118d005600a85ea8c2f005438344dd802a1372118c015046105ae00a816a8baf00545f545b5802a3c2a2c2c01518d9158e00a890e8a6b0054560446f802a320a231c01518b910fe00a8c3e880b005460143c5802a309a189c01508090abe00a881882df00540b74153802a054a059c015016500ce00a80328517005473a41f5833e03ac6db413b99aa1322099c3010422095438d412185ca159c1378ec30d161704074813504b6089443c40af9a0e22b2056c52d0cd1028e296809304a1026e4ce8bf91355018e14d8cce80c3033c555401580c2117c00a406188de005202fc321068d008e2d382df063900563678457002900861018a18802b005422e875b09321b9200bc2c9062900560108017002a119408182c919ea1b6436580230d85009601c87468047018c02f84930d9a109c36285870daa129439d401588ca11740108017020600541d180af0146018400b802308263b6c13283c4802b005416f80170042040c22e8bcd0ac61d6c0318023026600940f781f51e11009600a82df02ee02b4031806100be0084157802502760a2c00582e31d96109c56784a50a6a2fec09081270135009600a802500c2017c121859d0a8a185c23142af802a018402f843f06260c3c157443f8b2619c41254133802a0b7c00b8021020605dc5e685630146018c030805f004609940f4809902660f8409d843f06320ae42c98559159e03cc1d083e2887f04d4056806300be00841718ecb0df6109c7ba8acf0dee03cc294843e8277018409d858517ba080c5ef4585840a08246854535866e1b62231c06100be151429e82b48277018467f8bdb040e3402099c0a304ca018402f801700461b040f4813317f60a2a099c2590ddd0056099801515ae04ea04dc09b17ed0f160f483e082770184051826902760054099846300be0974166875f0ce62fea09dc133002a04ec36342bf8a56344a0c8c4ad0e81005623280150146008c2eb819103aa076c0f086f10e5e14ac134821f0c59064609981910bae0afc36e8015078a1cc400a85711d02341c39743c588c604cc0c885d7057e1b74292825d0ae20f14030805f04d614d462d4191802a11940c887350b0a028c03085b504d20f822dac015002e008c0f78c0f0e6116162c28132851b0b84049852d04a506460c881338b6a1934099828d0d9504ce23281328d4b06040d6464d8266117465b45b5823e008400b8f11051b115c099c1330042005c14685b50d4a040a146c4630bae0a3436e801508aa116c39686b10c9a1c22358c06100be0abc17187e28c9b39dc35186490e560c140ea82550c991a962308cb68267017c0998be10d8d19ce22c8eee88c71b44392867308c6028c0308269184519ce05180170046146413481ef08c619360308c1488c71b4423187808c7701445e042138426323437f8e6a8427084c4db8c868c6734bc698415d8c6605740ac8cfa8c6700040ab8cc08c5b038c12545f9879a01041c383211b5e19341a445f78bee04422f5ce7508791776190805d1de5171602581ee8b5704c42bdc43b020114e6632852f191912ae5f98c0b02fa2fc2245c4c3081907d628c81f488cf02940588414880f033c20a43b79f52083a181c1d51f2503b60f0834481c70b8407180ed0606119c55642d984220b62181c407076e3d54181443387fa14c2203c2e101c603b454e43b781da038c1708a9d01da038c16e82e1076e24ea1e1c5191f350ede07683b708b6038c1708974876f0c0c1db88cb05c20f0c1db80e309221dd21e1c49d076f03b407182e1076e1eec24b8776876f03b417085dd01d2038c075882d106e107c21e83b7107e0d7c24a8820876f345418143618ffa03ac3ca430381c60b840768a8c858f3c1c13041ed89421fd20d2c25d0c6d0676249883c832315d416240ed88c203b209cc05309e224a208ec4fd14b903b607182e108be115408e80ed02b6064409c877509261dca0c8c83d092620d209cc95d0aca15ec34c8ec11f4a17ac518847f03d903b608e845f08aa038c17080ed02721e1c24987848273067c09c8191092622c20c8c19f092e101c474413991c6101c45740ed81da067c0758bd112b903b60c880ed01e229142f581390f61064625087b91eaa1e5a0adc7df09261f7208ec45508be038c16e82e1032204720a7c0b9029d047640684931015038e17082dd08ce038c22a811d02b6067440987fb0fae1dc413783611e09067622a819189421e7445b8939130e03ac7aa415b88c2038a08ec0e308c2115460f813509720b8423d811d02b606740c881a5058d06460758190833b0c0c0ce81a58bd629120adc11d01c6118422e82e1183e2a0c09a84b908f6056c18183b7033b1f5436f86db1462101c0ce81a5075d0ede17080e3183e04d4230811d1506115422e815b095a166475d8f050bd61a6429c826b04da1ffc3fe867308661fa41a185730e4e16ac40243038eda17ac3b7415b88aa307c09a815b058e12842f58796858f12843c2415b88aa056c0c8c19f080e2a220adc19f08aa12b421384a11d76101c3528f050d4623f413586490ae62b3c181874105c6292208ec2e108ce038c22a846108ba))) (q (q (ReplayFast.packedGroup 6 0x56e0ad84a1092e236a35dcb1102d6158a2e0ccaf01450fce62a8a411f4903c607887a084b703c435d86cd0aca12e40aa87110e26243408f8ebb0d3e1a8c2e1864907e6217c12d8e730b821a6a1f9c7fb1db603a41f946cd81e21aec22d87408b83031c2e0817f141919a63b78512883b246449240f181e2022c2b385790d323b0434b8eaf0f1e2c5443942e58f3e127c3fc420380f601dc5bd40f18ffa19a42b3808b04da03c43de86cd1d8610742b385790d2e3abc34c8ec105ca080a366c7fd011619a407887bd04da159c36688108f7b09b42b38ec30fb61caa078c08b04da19a42b386bb0af23b0c34c8ec108b61f8407887bc8fc3211c2b385790d323b043f046cd8d9a26123fec6690d76116c3af46698ace15e434c8ec10ff619a404547fb8d7611843fd86bb08b61fe44dc47fb8d76116c24d849f13b91fe624c89c48feb261424c898e8fe7069c1af8d3d03ce00523f7c07b00ee09423bdc77b13a62f8a39ccb890e711fb62ba85248fd7214c24c88548fd3126c4a847d9915e1264459427384e61f623f3c5291f02338a3f1c421186e06f235dc6bb0f432434481857d0d4619240d246bb8d761e842b385770d2e3abc34c8ec10f360b94101808a8d771aec2b385770d2e3abc34c8ec101160ba4101478f84062c543c747df85ea2dd23dec7df13c11aee2b385770d323b0435d8873162a022a35dc5670aee1a7c32f86991d821f8c04586bb1d561d544c280e903aa32c40d3833d06b626043de897a8fc7159c2bb86991d82264c3f0c08b0fbf07843aa47db83aa03a40d347d789a21c8a3eac39b0742315c7168d351c55080e2b382030ea91ef603483fb07211ee61d185268f6f03ec07a85348f673cf421f80828f6307840ee884e8f3f26e424d89dc8f3b03645e54799871231ca3a5c74b103d0cde2a483368f2f0b7460246a9870a1aa2002c0bf00090abe37f82ae885b00bc21646ff89a61bfa211c42317d119d60c38674837f159c0df4795818a36623c7c2e510d11c5e1fd8e7287e71c5c04541b7803e024402886f2820f06dc1dc80b1020e0fca2fac0b10be910e62ad8331087231fa3c6c37f0a291c2e2c48b630e15086604f8ea10432114a3c3c921093224b23c2ceb5112d1dee4e989d88eef201c25089628eeb1dd441d8495104d1dd624b84a313811dce63580db16bd1a2e052868a8ee3164c2ca824a8333066417d4733847a2bda398c73309461cc23b7c0e915bd1d3624b89b08e97124441046d18e961d34368476d8eda1f7424f87da8edb128425188ce8ebf1d7c419849f104d1d7e25084a313711d6e25088468e6f06ec35e46df92c2127c4ab46c78e6e1b1a358c5550dbe14d2147c28f0d62270a363c6c7105d1d2e3a688308e8f1cd43958a248e872ef45dd4741925e1264491473b8332114a39ac735093a128c48d47378942127c41147358fde126c3f944b5896a245c25187f0896b128424f87ee821714b4085448f883e122424785e9096a35a2399c839092a208a398c497137d1cbe4b5849b12ad1cb609a807f16bd1c960268c6a8e1b0f743ae86f08e17109c2eb44358abe13ac21a470998be0ae2383c2e117311bfe1a88d5081ff037407f46fb8096013c0bb423181ea03ec11844af86a612ba37bc35f1aa1118e2af872709aa118a378c5a71d091bbe2c48b988dcb15d423c4307860e284a257c4d106ca12ba283c507013d1b7e07a843c8dbb046415c4435886a156a36dc3c5098d10262ab854908120ad236ccebb0d46192434c8abf05ce2e2c62786368da3127c41246cb9692092a363c4a313691b1620f845287e706f41f981b68d63127c4ec468b85be051c167809916bd191e21387428beb2b7c66881bc836f10840db45e98ac21624210855a8a0f051445e44af8ac20a2c2b1447f81c60942214c24b0b8a093a1dac4a3092a20aa19bc5550a0e114a16bcf930c8e18da16ac4af0912350450283b50e6d0a3e24d8499136909ce24e88c482bf10a42eb4141811a0daa090c2e114d902be36580af13562454466894f0242268c07586291cf903ae1758e791e963acc25280eb05ad04862488455134d03ae09a81bc815f02bc3658121051e03ac1758337094a3aec34c8abf05ae04d40de8ec104e6050424b815f04fe230a075c121114a1fb47aa86c101d611b43c7428f9226231c175868b066e04d42fa86c6824323ec456856704da3b0c358846d06c102be3658155024202bc16a86d102830bac13985671d760cdc34c8697094a2afc7578ce51f160a441478135030e035c0dd814085ab0b7c48988c705d61a2c2f48f54815f02bc4a542259292126c4a141218d96055436281211d761a6434b8abf1d5e1b64112856704e60b5c16a8291051e04d40c180d703760cdc2528141837a0cdc16b847f11862bcc0a042259d761a6455f88a515e63d547d1885b01d204d411246d99d761a5c75786c511f622b449b856715ca080e5c982030b81002e2d3800a8d87075436146cb8d9626ba36ac15f1ea91b360788ec28d971b3436546cf8b4e0c72366c6cd0d9e345404546d19a2a2292367c6cd1226231c1758f550d160484074813505be05c2366c94b128a23ec456856904da2bcc2508ec310c2127c3fe80e91db6250a365c99b0942206a2c3c47f0b0d1b1e386899e8d8b30bc4838c2f05d624da361c33d0e7d1b063f6849d1221) (ReplayFast.packedGroup 6 0xa5417887611cf62f343938eca813b00a4009818509a2157c04e82df0ae20c5418e858b028601341b4832f0656343a0a1c2df0ae205dc21c8c7f054a0cac28a409d8026157c0c280290ae219c475282df0046002c1fd8bcd052a30447728177009a2992009c1850052134404e852b05ba092c12981b5172e2acc02680a707220d4c5a183c50b5a1c8c009819b013e050c7a484ab0b5d0e464d9821e813b0274563429f820e2b7a04ec455013908c62d3855f0b3a205c61e886e813b1d1404e85a70462166c18e409d8e8a061415d80290b4e08c42c6859b013a2e8c18c8295053606142b884d10abe13f428a421d84ea28e20afc15f006615641bf8452813b04044d9809d09da0874004876b1a1234741048bee8463169c01484d109f23a941c887a2805315d436782df005214ac32140298d9e15d40c284b5053e149439c823106ca1b6c27a8029085a27aa36dc58d06a60d9427486da853f0b7c2d38023170a002c14a829f05363b7429286e50e4a08c627b8555046210f2392c58d0abe0d9427481d28c87190c125470f8a4a340a367c6cf158d1b962af84f50a9e1672367c4550969176661e809e896b15d40c285d90d9e12d429286e505be04545df84088d9f12d40c286718aea11e615d84788cbf1494364804d18e1190e2928c63043d176625a87448813102427a45198ee619c227dc119032112d62ba8185096a166c29285a706320c7414d83e0896b12d43f684fa896b06142af8ea50da20b7c011800b07f62f3414a829f18223b943928a6487f70aec36742b1861229441584391983e23dc479435b8592129a0c2c18506b624bc24d891e86b711544058185830a12d44f542fb836a1edc658425b87222cda0c2c2fb17120614358842d0a6a10842c484b504b60b7c04585670aea15dc34b85190a560afc0da8d0306b60d4c292803307f6126c075895a87f715bc5a5824b04aa271411d83fb13491466410851910c6126c43345198ace15dc0758696896b115417d43918936124443f42fb8116159c0c2855f05f614ac1c8825b187a15e434b8eaf096a1bc449a44b5813e0b8c5c984a71eb6190c0cd43b58a56135429a808d0f150e4617d82e5030a1624295855f0e92096a17dc08b0ace1c3c17d82178bb2127c10b42fb830a096c2d382df0aea0bec23082c8842f126444041ff9122126444d41bf86b614620c2c185096a061407881bf0ace09b42bc86991d8207fc2d382170722128c1da89d10b122e7443e4391830a085c07881ff0b4e159c2bc86991d82157c3e682dd0a5633a41da421783fe159c2bc86991d8206fc13680f10ec6157c24f821713a216246ae87ca83ff06143a241bf8eda06160c2835b0a3211542af85750f9e06d42aa854f0a9207fc238839104aa1cd42be869f0b861a647608a25037e10cc3d641bf8f7e06fc42045198a322e8a1c8c471059230520c2c57d0d3e197c3e7852b01e20b742ba86c906ca0ff4667833d08aa10340c2867307fe0e4411d8209040e37620c2c18508aa27120c2c4550e6a115433985750f9e1f4429586c90afa1a6434f865f1d820cf42b3875507f606145744399873218ba3e7c4550f9e1f4622a8a248f9f15f434c8ec10fba1f3c3e884a311011f7658a8734820f080408347ad8116209c48f8b8d0f591f363ee87cd162a1fc2410c1db0e55207e10f83fc903b15f43518649110e2604626895a903315f4351864912c62244626898480531394014853489ef149427b48178b4e33a238ac18b0e29205652f8487010500a605480a1015600a41f04435886a2b7a0e9c1d30ab50a2e03d807701422df20e9c1d30515203612e880c90270d443f3480f838e29a22ecc5d911151cce0258732901b096443a480b9246127c48f401595ba00523e7c49d09361f2a0a5c0b102951e96425849d13f51e864f384a110951e6672887991c950cfe1d38c131975026e19f809a8663283c19884da8f3f1e7c3d047a3842e0ed238ec71d0942125c444477d9242127c48e471d8f9a124c3e746a1893225aa33ac49f12bd06a606b8674833f067c35081a910891a863d1819f1025068e0d1877c8beb1a843d28bee87cf1c741f343a795da2ee42fa83a68f83279424c89f887fb34fc125433f87fa0cfc4f1419d833a275c24b8834867f0cfc1a189ca87fb0d041a189ba834339c41fe419f8342067c4c841a38f82068c3d14809892e12744de480592ce3d1c11c845290070cdc0af47ff98e637040928d708c4f16242c6809f19ce189a3fec52708a11e3e293878e8ff715bc0b585148ff317fc0f8800b0b5e066a0f8c17b02fa0a1c0f885fc8fc30f742338c4a8447111411146bf8d7e00bc1de44fd89fa35fa350ca9f024e0494676415f8d42057c01947db870202ca1fbc38107ed1ef66e58c81024a35e23d5c3ed08290ff64cc83fd134d1e9665a8c088f431e941fe87a68f3f0ffc1fd87aa8edf1dbc621478f8e2602ba3b7ce0d07163842313c3e90775000601b803500010e1e318861f070e189a389ce5518e60e34725451b8a361c4c7bd8c6e8e9b31cc72a838b1ca10676250819c8e27380c1c38c688e2307f415a42fb863a0c5c79c82fa8d9b14d436d46b186ca03ec56f44178e7a0d7c3584015802a069a04ac49b092a128c41b40158e7a0d7c2948c530de6012c00a8d3d012a029c06683bf082d0ed61da874d1039)) (q (ReplayFast.packedGroup 6 0x2b21dac57307690bee1af82fa895b09dc34444ab884216242b08a1d16751236029803288f31394089446398762f3221cc529091910b62918d6c884b147c6f3440b84c6149c6f3440993ce12644fd43fb83ba07843f543e787ce10321e7c1dd03c21dfa1e1c62f0c52176c7a5822f0e5a3e8a1dac27718e90eb6100842286db2eb41de431781f618ec21e42f185be0bc418b40f785be03da1acc3f90ead06465a483fc812b02540c8407b80f601dc127402b80f201ec03b8ceb04a1006600c802b06da31e219fc09305c23b6c19f8172811f023c1ac43918a2a0e6c28643698e363bd4146434187b61c3219fc0db18210cbe1568616859f0e841d18f3c81ef03dc5ec42b183aa2b9404542ad806219e2152c24718c1032631e80c902e104ee0c9813a851f341c045427f8d321a8c7608abf0c920fca0e8c1d118f5087626c821c8453022c009822904fe0a3c24d82ac851f34544b7427f93ea126c4e44229820e3aec34c8abf1d82022c11480130aea09fc147897303c20ab434284e3068211a44a6428f8b4e0b747d280e918d605c409a8fa305c6002c1218d1308d21ff213fc08b04fe0a3c24f82ac851f34544b1427f8026272424f89e0820f041c14780131451041e0458013054a09fc0838d070e610ab668a895a820f10842348107067e0a7a152c08b002611b413fcd070d8d08a615282ad04fe3aec34c868503c208a427180e915a509fe156842f04fe3aec34f8ead0d321a142b282a5050a004c15882cf03ba1bb474184cd099e09640eb820f15d207dc1c6803b1dfe183a167cebb0d321a142b281dd08163a0c26584570aea2324293857104b234140eb42b190a2115424d8854855b09fc15282ad15e60b3a156c74305620a1475d86990d0a077437684b90d3e3ab4311836904b208ac5e181d7041e1a1c495821a854b004c75d86991d820a9419783ad00261154156432f854a0ab4197846911aa33cc46342ad9d761a6476082ac854b0a94446888308aa0e421d6c4470e5d0cbe46a849b11d50ab636f844711aa127c46f427f80260ab4197827f075a2bcc1da88d308ae2a8c5e143b584fe3aec34c868515e6102c24d845711890eb600982ad04fe0eb46838850875b004c156827f093618cc572885484ff3aec34c8ec1075a09fc44143ad9d761a64760849b0c6623ac3aa892c8723126c44b432f802608c4156c45500260ab218dc3cb018616ca156cebb0d321a14156832f15e61bb422e831a86d3077431183cf04b208ba18dc31b179e233a18dc40b06350cbe75d86991d8209fc24f877d162a237a156c2ad059f341c158c853093e2142156c88d054b127c441428f9a0e289213fc8d5162a2472118c28f1a0e1d0a0c2cb21167e081451f414383c2022a044c2df19d1004e2ba8185002600a40a1808909a219040da835305160f143eb8e8d094d022601484d1028606d429583c30026038c4d98c7b009a0e441fe824b011209a20dfc2e10ddd050e13f8143005209fc0df857d0d323b040098185054a15d416682630461050e2be86991d8211540a1423189a2107c2b88b890bd208c41358455044610f420680e90a3618b2152c45b04ff004c40c849f103900a601484570559096e08c865882873144468844704b500a60a18029002615d42d482b1028627ac0148143030a004c156842d0e721ac429a85890afa1a7c2e186991d82131c046826b15be03a413f82a511ad0ac629582e10a4a1b92156c1430f810a960458f55127e253438b88688287115422e8029002615d40a1852b0d9214ac1708ea508c2304432f81768287279424f814283a3012440f402980522b1a0c8c8090e95050e442895911ae1b644bf409d8ae623bc0c840138026115c04e41138aaa1edc21e409d80261174172409990ae1c22046c36506a61b32009c08d05be004c0c285750286026429586c906ca0d4c0898c3d013a01dc11983c503a2046415682a50fad0ab62af852508a2294420441d1876a00cc681821d0a4902762958251013a14940e841138a561b241a983650abe16242168b8908420ed42b1870e813315d404681430026061408982ad01962d3404c80fb01c90ab679c815f85be2d7c0bb80f51d95044e5a986b102be0d4c3648afb16a61a2c0af842106a610b435885350446303427b85710d92164c2c48edd05be157c0898b5f090a0c5c156845282bf1ac41e28462822710b43588535084216242af8a5116be1b6c27b8571043a158c089822302be121460642a5813e0c2c25341438aea023400981430a561b24172852b05be157c37888170eba074e006814482870b94009808d14de281425684b10a32032c132409d8a560b74128807b09a206d42b8855f0c820d4c1e287910bd230f40a282b0811b2b1c22a875e805311543684013830a00a4268801305be0274295824b04a606d45cb808d07220d4c3c883c5075a131a04ec01305be15d40a1809d177e1b2204ec1850052004c04e81d30e7208c20a1c013030a00a404e81d30aea1ce411886c90b1a164c76e82df0ae213442af8319052a0bc414d814284630d941a9857109a20f142f48aed10de12bc76e821c83a70b7c2b884d10abe008c5c2800b052a0bc414d8edd046216340a1c1d30ec21094167409d80260b7c2ba809d0d92164c18e80130aea0614014809d0d9211e42c682df09a2157c011800b07f6) (ReplayFast.packedGroup 6 0x170c270820f0a6213341ff831a818b020c0f182bd09de1a34062862f0cd6138c08489e513ba0bbc2d8899a821312641a189f905de2692062cf93015b258c24c896e8107053c0418b67018a2c2417281ff015a061c3bd40839612042406282e503fe11f40a485430b22065c15d8369012614b416f825f14da31840a380830762352a0cbc0930a5a0b7c1788ef7151e11ba0a4c47d16120424062858905ca07fc04980ad05be065c2aa85570a9217040e3821f0e362d7c04181490df61aec19c419785ca2a3c58480c503fe0b9423e80ad029e191c237871b0f220f5c3e04109829e042414784088213031458482e503fe02b40a78be50f0e15942bb8699157e04240a9c6a112c1042616f81091f15053e0ff82e5018a12bc50140c5829e045c062814f02f2054c34c41798afa271a0bac17504220b6a0a9cec1138e1d0c7c981d5002608c20a7c0c5029e05e424c89e6829f05e406281ff02a60ac40a98499029e341c45b414f96120a3412a814e82f303144fd8179131d061e68388e482f303140ff815302f2341c3ec417983fe2c241708ebb05ce1a643518abf0c9229b40c3830082a72c2407b8be502a625ac0bc88ea830f095409a82d90e3505e6584864f1ea9054e24c8b0901ee2f9476d896101d23d5446f414f847604de25f8ebe821304d453640c5826e21ac3f58217018a07541fd87850a52145c08440c585ae031209bcb0914060b9423e813701ee0c9c156814f00660b8437d414f96120b9407b8137064e00740e287c10aba1c2a09bc5890aba14b417080a3051a29b4484861d148e190c243856d0b81045e08b867512a9045e24c87e88213226424c888e818b219424c8866814b0d8c202403f93a20a0c13882570c9218645b8869b041e049c0bf828909320f4a003c3c5056d000e2288003000e079410f400780061e4407b858f0aa6153c2a38551078214ac110846306a23364308861b00b6001c12985e5028a00fc1e883a90c62061c0d9400787ba08cc16940038a9e19842c7858901ee14ac0018251161a074c2dc40038b1e14ac2788c790006001c1278a8107d20fac06780b2800f03dc11080070d560b4a036c1f10bfd001e3558615013e3364040819b0bfe05ec062800709fa186a001c52b09e231e407b816906aa16241e080a5016205e4036802f0de623fc1df86ab14ae187c0cd85ff0bfa04fc00180c500b20422036c52b09e231e40f280f70b1e151c2a8822103ce053c355811707c601b4199831d06323d2439d411782f202c4052854f0aa2185419d809f0102066c2ff811714ae031424087370c3501b627886ab0162029463c816906aa0f8c1d28333026e054c0cb8a5719b202040cd82150c7218c42ff82ff00d9065e0b4835509e22b2c0a9c0b10b1208e40cb863f0c3e085460086310bfe35546d74137878212e4264819705ee066c10a8c01070e18c42ff81370f2a21b20a7c4f101ee0f0454083a50bca18fc30f8cd900ba01047cc85fe81ef157c1708093015a3b6c53680db01ee35840df8439188a30ec0588627043e13da07bcedb05c229b406d8079015a024c07b814f0b163b6c1708a6d01b601e4049855f02a6079c1a887c9191e2eb435a8b2282a73b6c1708a6d01b602b414681c9051a0b84536814f0b1602b42af8815195d053e2c58edb05c229b406d80790abe152c2a685490cc2053c15781b50afe0d5c2eb85248107020c0a9848883931874765414f829e3b6c1708a6d01b601e404981e706a21f2464786b51d95053e76d82e114da036c03c80ad012603de051871b03ce18743e48eca815b02b418984f11e7a323c1f58b850abe024c170852b1db629b406d81e70f920ccc1678ecb10ae3114052819307ce0e7c15481c90aa6160c31c814f057102b61898b850abe024c170852b01460bec76d8a6d01b60cfc07b853509f20d5c1a8875d00661bc405681cf0a4a1c2c76587e10d6a0f9219fc2e101260cfc25884ec86272e1437f82e1096a3b6c06d8a6c82673b6c0748fa50c523b047a5864502662882047c52d0626023c3d9439984b22c540ed8398894b076c1e1c9d104b20f0a11fc0bf1419053e252829b0542169c16f82bd001628140678a6f1802149c1108b99037e17fc04f81f1178a08fc69383c10c3e1794020814e88c7157c27c858d0ab50a9619386fb054a118c0f742a5854a07aa191c32307922cb42e8808481cf15542ab80e68cb3007466f46439e62033c1f2463d8c7a21740f088588c7b217444f4583894e190c31e801f0b12153c2a3802f0062160c32c81448b07190c30d805b0c7a00c40cd865f043e02042c185ff1e8606ec76781f104421af232fc5890a9e151c00f802f00621966750843f0a2a0e1c34984508c8700c40fd463d806207ec2a785470f1a26b231dc5751026004a312cacd03aa2e2a29bc26d05d22f4a194c1d5045108ae0f0822b0c4a3a9c33189d10a6e0ca2316c25d04b221c20f3c1e703ca00ca000c00100d5183e02e80751e5d16be2ea8f291b5d16b63d888bb03b621c22cdc053009a31ea16bc25d05ad164e1e68e911b5d15666d786550ba629c40ee85f8805300a428dc35f19c50dde1bb851489fb016c39b44f794be1c6a0aec15d1b0e05745ab8cf089db14ac63d44b598c600cc0f382ae84b715cc1e2825b00650d9629581e706ca1b22258c52b09aa079427c44af8b12)))) (q (q (q (ReplayFast.packedGroup 6 0x369c0b38d8b02f6004425c800702aa384406381ad0c16194430385cb02da0284595804119c2375434e86b900be1ccc611839514a5017e1e0840280830cac01a8cc702ce05b41c28e15087631fc09c8a6d00bd00d600880411c1600d46c580db08c21a3a042c0b7000e22d406685cd1c26182435240359b4e310c01a80b70082382c03f801102aa12e400381350e0a05cc30386050b2a172c79685d3116a02141c283c101a2004400384c30d2a384c0968d4f01ae0902068c4c9088a1dba020c041016e310a020c01101a2353c020833d02aa12e400380a1188611ac7088da706f6181c30285cb0ba622d404287191c2a0f041f68fbc81a300440aa84b9000e04b42248e131886369c0c081ad0c0e172c06888b481bb22d405b82c0819b031c0038035116a17242e685d30c120214599870507820372008c0110105025e3cf8e1080bf02846ea8209012d004622b80cd1c2203fc22d80cd1c2210ec7058147085e001c3d38c43007634842e385c91e0e16f402f83471c1a0044222844d1c2612a47a78d4e81ff10ec1e58e0a819b033422b840c81b332fc70640cd878210bc21d8e0b188602846d380bf019a03643d5871881b302fc01d800700d6171c2e48f070b7a017c1a38e0d002211343418d4e819b00ec0038385072e01ac70685c90b7a017a056c4550201001e0038da680df2db4197400f889a1dba003cc430c26113408b8e13024e343430980d9017e047c70680ff1b16001c0078101085e10ec0de8e0b0e3200ec19080fd040201246638159064616cc1e68e0f07820bcc708400f832a0554709818101b202fc34787191c1638246c58e0d00ae2ca45958443089e01bc6638caf001d001e07f8117000e049c686861301b2047c5948b2b015a15cc2218c25019a331c03b80490bae14d45e5845708b20cbc21640cd9b16383470980bf02b200d406c80a10d1e034470589f1064619540668e0e81ff049c686861301b202fc08f818f1752331c6cf8e0d01b200d407f8e0f0d1e03447058cbf07922a9a07fc18f01b2028434780d11c1627c432a80cd8ba613042da8e10800f001c66381171c2606040938d0d0c26036405f811f089a3834066811d00df01bc02b85bf13e1025e1328e00800f155c2a681171c2606040938d0d0c26036405f8057023e02845948b2b0092001c0ca818f1b16046c2268103012e199407f8acd0876115c22c8719015d040e70680711c12012403b8155001e073c019831f1de60e143b7871907ba3352007ce0d00e237fc2c08d970bc600440078f290c4209ec1ba82210ede1ab438c4007809201dc30980d9023e02b41538275000e1134081831f1c1a10ec38c83751e52365c10f8dfe81bb362c66d8e0e8143028470880dd021238346218da7089200146a74109888a037606e8e1301423844070c4bd1b4d037670980e11c1a04246638da7188606040508e1101ba02d405381490cde19dc20183c1078e0f347078e0b027a2ec20a4c0dd0142384479485cb116a047c30981271a1a03646d7811d8d1e382a070c0e1198e0426065814f1c0103860508e111c26037405a806f089a353c02c818b0be60ebc336847b08060f041e380e081bb037470a40e19d1e383a06ec0e10142384405a80a716522cac0848e130292382c52e811d0a0211346a780590316310c0a78e010196331c6d3861300de12f40a98d0d087603746ba8155047d054e0b08a3d04c1053e050852f1c2105260508e11028f0e346214109888a0386050876e81a3113406c80cd8d1e1c62050cc43019a331c01a80b50212028470980d10e32038403581178892184a070c0a11c26310c02b80cd198e01bc6d380b50b8e03842f9817b1b15034605080bb888a384a050c109019e38046218057019a331c0378da7016a060405d8a5b0be63ca42e585d30c06045c38c8147014234340b0847704ae06aa050cda703020334663806f1886033c70081091c16015c05d85cb1e52045c38c8147182a02845948b2b009e11346a7844108961b8c0e380d100660ccc7078a9904423b3a0a3c44d0c25045e62188b50c2611341bc8e0c81c317242e985c70212382c0678e011886015c0668cc7006a01bc6d380b50f2a17cc704817d1a9e038408b83c91c1e121442b4117810a055459e41099b4e04240c0817d1c2611246a741098212310c02b80cd198e01bc05a8a5b0ba60e7462180cd198e369c0678e010142308460a84f100a6045c01787fb0a41045e1b586b3078210c46864109819e38040668cc700de369c05380a116522cac1c9832b1d3a11342208d4f0c261b8c60a80d1038e1232056cda71886184c093824d1a1902965498a910b39020e05680a501060b9c062cc350115029605287f4807f095c0ed86990d46188c760803f045d02960528083018a15d40bc81170d323b042238742814b02940628ebb0d323b04084808a814b051c3e084d11612280c2af847d05be020c11080a51d9e1bec20240a594061f0426886a70a52157c0a3847d018a13e431d80a4828f0314041808b10421d02084c0831a0e111c0a940c5811603142048b09140616242af82df0b4a178417240c5818a2f5c4fa40c58812031404181e3015a1d04084849913f215ac58a82590c5e0d143358ead0686138410589a5099607cc1c84109815a020c0f18b0902aa277458a8259073218bc1a2866b1d5a) (ReplayFast.packedGroup 6 0xb41af80bb09d20ff2016c02d182614b42144147826a12b40c984b31dd904f602383aa810b046413b802d0ae6021209bc19f034504d62bd85ab04ee00b4013802f0856006c23286b30abe129c02c825a8263179c18e412f94f629f42ce412d8382171208ec05b0be5045e3ed851482130c9c593410387b6103207fc3b91975039e7d280a081c33e4c05040dd84ba10ca06dc1d501d2069c00940d98a36168c22b852481ab0b8460240d183063372066c73d0fe500ae170802a817b1fe401140bb8b1210d2001c58b000502e67c9853b03aa132c03940b3921228d2056c3b71f250286041896d08b225c42be86991d8222cc22c89710afa1a64311845912e202b4268807303aa02842b880b304fa09ac2f48a8c816711644b880ad09a201cc0ea80a10ae209f413585e912ca12544aa852906be03dc433825906b208ea050c45912e202b448085670aee1a64760896d09a2028403940ad80e225c44598d0712d502a62398082814307543aa88b2812f28fc5d5838917410216166871080e72b34009400f88b2003a038c4590105017e175879280b3157c3944047879e011a024c6f706be1cf4089404585c2024c0ba80a28083098c0f5805f00820964024404180be011402081eb04c601cc08f80711bbe10946f382c5050a16dc11d8533099e1cfc02c8c3280e70104022805f03d6098c1668ddf00e30974572884e80bf16b412e8041047616b4131805f026e18ca02fc45d08c2149c1668e3080b3030c54a8d211bc6171c282860d03ee374a023c78303b61e22022c62d008215f4351864900b216b41828263008a0b34718852707420e6c1d183851c5638b47178c57008e17e41908daf199a19543ea85bd024e04941a58d171ab610bc3ce40458c5a098c0228e3100bb11942934045823e18b4020857d0d46192402c85ad060a098c1628285008a149c098812f1a3a35946328401017e3cb4303823b02c612fc1bd4045870a047c2be86a30c920c14188817f0d3e3ab434c8623047612fc02e822d008a016c6158702808b031c022405d818e1bd437c8045808a043202cc62d03d6098c024cddf0f02102a022ca0d0ca2128c2014041901a07ac31e82630816377c166847504c607ac406863d1bbe0b342058471010500ee2b18bae806f115c01ac45d01050046054819301ce00ca007c45f0105001e6d3800700ae310a003c03b006a384425e80c7001e383c0c08075002234340038a0d02aa055c6c580351c22031c0078e0f0076060403a80111a1a001c5418ed91a9d00d601b80351c1a1c640224035801e383c01d818100ea113401a8d4f1d3201640208f6e808b00ec0c0800f1c1e01043ac860e806f00ec01b8d4f00223434069800f1c1e060403a800700822c7a01bc0491b1600dc23d8856806f1134706800f1c1e00dc62180bf00ae0e14022803b030201d4003823f14b612e45258f3507821032024cc43017e00446868057001e383c01d818100ea120c0ef88aa806f01246c5807900ba063c621800f1c1e00446868007014200dc05f806b0b8e194c05983ed01b101760088d0d000e353c6218037017e01ac16385c6809300ec0078e0f0022343424180d5188501160088d0d02aa05843f28cc6807b06e47b6403b9c26111401d876f1c2600f405083ef141100ee01d8e12808302fc621403b888a38340078e0f002200ec686403d888a38340078e0f002234341c2803b889232fc02f8d4e801f003c01d80ba801f01246638da7002234340b0803d001e382c022800700820f04621871901b900ee6d381810092331c0088d0d02c200f41f580b9000e02841cb844d006a353c2f781530ba612e401d840e809301741ea804880bf3a6c130405d8092369c02083971a4d0126708800f1c16001c02e85c7009101760078e0b0ca63c1c6d780711c19003e02e800f198d00f670880bd0022343401e80071886017c70783c7166603742ea876f1e5a01c622280351c25017e0078e111c16001c2358c42806b00446868007089a00d202ec3d9009a0cb40038b0300ba2b8422d8d27012d01761d08e14801f0044686800700ba003c222844d1c26353c0c582451d32173445a8c4280bb017470883d10082369a02ecc4300ba383402f8d4f0892384c6d380111a1a058425e808480bf00146d3405d87f21dba007c4451c260e14050800f1d1e11ec02e85031c2101760088d0d000e11346a780e10e29003e1e083d107b2331c02e800f1a9d01760088d0d000e062c12285ef0ba610c46d34041988638340088d0d017e01042e385cd0ca6182402e815502c2331c3f28e0b0e3227c202ec3eb0142104c00384b9098606b40c08e12808302fc0088d0d006e0fac00380a100d60e14208403b802234341e083d50862331a01accc31a9d0046008803508c202b201ac0110972001c0aa8035198e059c6d38d8b02f60104705803b1c22031c0d686070b9601266908c42807701047058035198e369c0b38d8b02f605b400881550972001c0508b291656310c01d80bf035a181c2e5806b070a1c641f6841107be1312020c035198e369c0b38d8b02f605b402481550022010462184b9000e2ca459580bf035a182402e8dd50412380420d84c480bb1ab46c182371c0201cc6ff4041806a331c6d381671b1605ec0388155002212e40038e11018e0104706805d141901066218035198e)) (q (ReplayFast.packedGroup 6 0x163429684c7087a040c265833d059a34a472a8c7303421e7c091857d1ae21a6422686850e9a137c4d4401188b2009c22a812901c61fbc018802500da11642b9841f0ac20044129804d0076162c588816f06d60a3400d403b92821672008c0e30fde01b42b0803b0dce00440a2859c802300c4119821d00da1b9c02680cb00de00940138573083e15842c584c7162205bc1b5811907ba024c03b806700221114555850e80cf00942c584c7066e019a03bc14707ed00ee20f806f006215cc2b0847f007632ba033c5730a1e11340408cb2807711fc2a7879117f900de0a0843c806301b422c8523004e01b422c80250ae6038c20f8561006214b42118451098e042c26d8b49039a092c01b8a51061e019a01bc2cd1ad900c6013806d004a15cc20f856108a2131c198843c804f15cc20f85610062163401d8ec903fa00ec013802500621634263852d00da116420f8561162213fc53f8455081a084c4d480370452068446681e11bf900de018852d004a163422a840d08b200ec26384ff051613741668107006d00ee013803b00de143a01dc06d08b214741f0806d0062116429680270a3a280411482cd01661d344d640278ac2107c2b9802500da00c42c684c700f611642968455044600ec013807715f601f426e809480fb14741f0407b866a3b2428484da804f107c2b980250062163429684c708aa158419a82230076038c01384d9169219641c18249014e02c40af8268804f009c07a8094807703ec04a40318076038c0368459004a15cc20f8561087601ec263803100fa3b2426d84ff0a120214159821f0586092a042c29b0f321ffc3d4407d807615cc01282b900f6131c65980e30ac20c342ce4031804a01ec263803b01c6158401884d70b3a01f46598573004a021203ec07b004a131c26b803103f901ee03684590ff900ee21d806f08a201ec08c857301c6107c2b0803b11de06dc07e403b8076074203dc06f08aa046407187ef004a107c2b080fb089a112403d807d011a1aec647840d042626b2046c4a71eee027a03ec0250ae6158403e809308a20db203ec0e310ae05ca03dc0fb0236046403680250ae6107c2b085890bd21c2c24481bd06722ea45a4847e80df01b422c852680db01b422b845b00f614ac07187ef00de0464046807c80df038c012806d098e116c03784d5083e01642b98b99010b07f4040c30d057101f622c86c880f7009403684c709d601bc20f845901c601ec03e843c80f713ac295856102260b0c03d407d80de1164166802500da107c02c852b0ae615840958307168e0ae2037c45700da038c2b08025083e016426384d509a614ac22c836500de096c6af820280df1584012841f00da016426384d509a611641b2825b17121d3a036c4a700fa027c14e8285027e01bc2fe814500ea3dfc0cd828700da3d0c7af407d80fa115c00185890a5611641de85250d6d01f622a84570a9e000c2c484590ae6107c253808100fa0ef41998bc70776037c22980a70542045a040c4a7050a027c14e829b0bfa186c0378f3b1efe12c4143821f0d2206ec040406f894e027c09f865703360a742fe8075050a17ec069806d00a33d0c792403b803a0642012c459004a01442ab852b09f2075401d845504d6107c21e80e900de273c24d89fa80df15f434c8ec10502022a012c45908ae00ec028845504ee154c2b9841f0ac2116c21e806f010a009411480ec804b021401d8091083e014421e82770ac2154c2b9806f08b6055422a80bb05320b3437582fd0916149c0d082131ba237f464680251b01021601d809101c6116c5ad827504ee107c028843d01f600cc2b085530ae601bc074844d06fe148c5008229059a1ffc0458f550f3500ee028827704ea021401d409188b6014422a829f012902162968c79010a116c072803301fa0ccc647403b88b6014413b82750aae107c2968c79010a039401980fd181a04841d9803a80a309dc13a855300a210fc0488077006602341a7832b069a11540798459055a08a420685270176068414c8297052a32347368e5f1ba2360471180bf00ea049464540f388b2014413a8277012201dc0198553011a11541a6832b08b60d3c076c2cd01771034293874d0c9626b2048c45504ea09dc028843f01c6107c22b8459087605dc0a8809101763d142118b6d078902ee13a827700a210fc2ab857301c610ec0bb848f0129024663d852d0206041c048405184ee09d42ab80e3083e190422a808500a2014c1ae804d0b3611640818177074e041c0a8809183420574414408581c6107c2968091044e013c63d40698a4e1c4a030c52707c1015618a85a8807709dc0e580df1d9500de0d08e54805b08a40d0840d1da1009e0198b5b01f9006e22c801b004e00bc22d8455064e107c2b08573010a0b341da84a7007613fc0168107026e3702016c0e30b52042a004c135095a064c0a384b7023215cc13b82b90f2203cc0b484c70ac200dc215802700d2018401684ab0012016402a40098fca1e4419e85f500121e6c04580ed0f0501a613b8119056615cc15c8135095a05a42638561004e0a140348a5108de2aac06584e9095617d409e4069806e04d4256879102d209dc26384cb08b20cf42b9802d095602ec1af8149029e01a429c414f8f36022c3e28047171505264d4827301da0d8433f40bb845228b2016c01b01c6) (ReplayFast.packedGroup 6 0x157c0f58b0b0b5a213417c82e916e5001614280770abe15740208a5f04d21b5c11080b5012200146958afd170e0b34150811f00d22af2002c55d0ac20e141be8465059a35bc6bb8ae316fe2de4021800506f22ddc55286550232174c60884771ae502462ae855f008208842a080910e020df423282cd1aee2dfc5bc804307422dda048c55d0abe00242938bb3147e1aa40c240198abe15842cb80cf012202ac00c84108123150429e837680ef157c2ae851f00ed02362af85990b2215842cb8769020204ba03bc0770aba2802044ca23024a2b8a03bc0770abe27f43158143164101de2b089e504aa157c04589fd15e6159457488a107f2127c25089cd1092028c3618f3c809b16ec026403f817e049c03b4009801201c422f8009811626bc04889af0116002400981d517162532004c08d135e0024045855f078214a407b8095007e169c04489a0807f3aec43d803f12f5025622a8008811b002440d84a108aa266a004c09513520234004827301ee17aa004c08d0106005c4d780951352020c053808d00121b02046c0951352020c4d7857d0d323b0404580af0ce6023400a80e903b60a0a057c08301621cf41af80af022612445668303014102c60098303044902be39e835f02262b340ea8f930cd2251a053c72b01b6199a04ac28f135d024668389a8811b19ec43b40458006169c0df870700161ccc022408181021a62015c02b08dd00c62108ecf156a00c40a587e2810b03840454029805211e403940819d82257438e844702b501f63e984a11121000e0018d5e80f72874366401f803e047203cc01f047d01de00f8a0c80eb007c2ee406f803e22a2034c01f0bbd019e00f810c80bf007c7b74055803e17ca028c01f1e5d013600f85e280572db401540458a56000c2ec403b9a0e27ba01bc0131722105c0394033964e158430b40319d9e2ad407f402f8b4e2d7c09d8518805b024c635402781d2011200fc01f0afa022c34c8abf071e1c7a012c49b0141007e00f845f0ecd007e03887668037039c0454017802e038c0b8843b08ae116c00d84590012158400f82f51dae3d1c012839f0a56009a00fc43b08aa115c22d84590012007c012852d0a561034013c0af059201a2012c01b002e1e5c21d845501c6115c20f831701ea11640048561004a1034016802f0e46009c13c8a5109621e3a017c16b09a22e7a016c45708aa10ec00b8797004a1034071845b083e0c5c07a845900121b84292802d0a6a02bc1648712805b0024370843b08b2115c01680af08ae115400d843b002e1e5c012840d083e03d422c80090ac21494109844b0d5e185c1148a00805b006c07a8459083e038c00b831708ae00242b084b109e600cc13c8be70a49009e00480e3083e15842b7872304f20714365402581260f9c79e401f8876115422b845b002e107c00d80e908b200242b082cb01e2241471f8c67003e0e341c48e431c82035450d83ed0896111435782d1191d007e3d4897d134e245429b88cc8037116400b845b08ae002420f84550876006c16580f1120a1f7a00dc5890a8e1e5c00d8805013e048435f401b8c3e0a1c2c4815506e611342228ea10c7e17f43408c8f01a2286c3008631035e053200bc459002e059c07a80fb00f2115c004841f0ac2006c00f856f02d6129c3918279038a2d242e0847f0a5602bc326802500d1007e00f802508ae009c4d6402588aa006c00b816701ea115c00480e308ce10340128ecd02163e3c02a402788ae007c292801b0e250096067840d0a5a0f9a00fc43b002d006e22d80090591005e20f843d002e0cac1a98423003e00bc22b845b0012311c2b0801b0ade1b140c98ecd0c99006e22b8455002e108c22d841f087a0d4c22c8009188e147420685f50f3e006a00bc02508b2116c0048c471db6009c7c78016804f107c21e845908aa116c22b800901c61584013836b141e149c50381fb0059009e16484a7081a14ac184817717c208f43cd879f0026017c72140258012009400480f108b2116c16580e305ea24145ba803115e2009a018c45908aa16a415f4027883e115c071803702ed009622c80f108b60b2c22a8c4708462f841f887ae8037149c1648e5480233d5c129400988ae158420f8573004a01b4004801108b2006c291845080370ab44074011802215842b98009083e071c0368a0703dd0046004801108b201b420f801b0b12153c2b984a7004e0a6c1508218804f149c288401b8a9e15cc20f843d094e2abc50b851080231624142841f06fe0e0475088ff0022115421e82391efe11341aa8f210bfa0a1c06b814500a2066a008c41f0012281c036836b11fe1624750837308b60a1422a8239064a11342fe863f0bf618e406980750316141c0a283dd03363c74792400988b6115c20f8027087a00440378031004e11540368459004a00ec00482290ffa131c0d0801b081a0a8472a401b866e122c69c8c8d1b02048c3e24009806200ec0fc806f0022038c012802708aa01b422c841f0ac214b411384230fde00cc08c804d00360a6c3738093013e0024401404d8a5a00940718561094e0acc0858309043e1dc201dc03100de0044036845901c6009401384550ae6107c2b0802d0a5a089c3f7803b094e0ed40b7403b81c614b43f785730ffa0c1c36e816e8037094c3fe8a50802301bc0368459004a009c22a841f0022))) (q (q (ReplayFast.packedGroup 6 0xab4193855d0ac234cc1038b39167e149c01a811f021229cc0938ada806b0e1459f8035165e34842e386531b5e0df459840358abe158409c8d251af62cc459a80930bda041432e803514e500ce01080010abe001c00880050aba2da450f8b41164a2d546998b6f0a4e00cc1d08b5c806b173c6164033800215741be8b611b5e2a5432d811f0b760b24142821a80430014000855f004207ac0e18f0304422a6c029803316d2287c52a8b5d14e20e345b785af00120e6c5b040338042070c54d80530abe07ac1108f03000e00142ae8033040e2ce45278b2f167e29c429385af07362cc2019c005003d008600380198032008450a82071601008610480208033000450f8b07040a2c92008c0050aba157c28f8bb3000214bc5b740078002157c2ae80070a3e2d4451f8b6f003200042af85990b2e07040274007800e004400285050a5e2eca003c011000a001c00fc52f146d001e0088005000e14bc5d24007802200142af85410a7a15742858527070a001c00f852f0021007e0008d330aba2e6c54a8075023e2dfc164829b05422e3c0c48ab6800f001c29782091639004600280010b32165c5b78b69143e14140618b610716007c0198a55006a092c6678b5500c60a845ac8aa1031201d4032801116b900d60008005143e2dbc2828b6116d200cc52a801f160e157c2ae80410c7a08a45aa83c1006a00e45ae8d2516ca17b407c865516823cdc01e403980ae030c000855d1b5e2a54794811f05920a6c1508b591542062402840358002287c01c800516d22d841c5800907422d741908daf0caa16f40ee8348806700045b78b69003e2c1c1c580090abe16642ae859700fe094c020863d04520e841f4401f8002157c003812d03d62d7452a8221008500466928b64800f014c0ec4005800a28fc1d18d2a800b000400280110746001a008c0051a560042002c0050abe15743dc8b208033082459040118002001e1048b6e800b00440028397000a0e1400380010b3216442cb801f00662dbc02380a5006a2af400c80010abe16642cb81c10542333c027c42903d5011e0008b6f0abe2abc00c403580022dbc0608123185a171c7838035050a043a01ac035008e099c59f40478002081c5b740358a8214f476a851080670e8c002401f800a0e8c51f4005801234ac04b8d2b0abe0fb451f82ad070611142268bb5000a2af200cc207167d00160c5800116de030402b85410a7a16642c885970a1a001402f80a51d32048c122401180a600042af85990ac2165c0f582ad15360dbc1ee8010800f157c2ae87b9170d001602781d88003157c2ae8561006a011c02a81150232001400c805b089a1124293838507420e8c00380bf000208145988b2f16722a542ac8127149e2f2c539400780ae2bbc5738af915ea2bac0c680c313e21974033400180b6157c01a80470a7a00142ae8055089a149c1d183a1070a112400c80570232045412a85990a7e15842a1800716da1c84156803318c22a0c47a800114e6049c0514001817e015c00f80510b8e3ca40008379024e2a12003cb17161e2c4c58e800713e1016e023853d00aa01dc2a0805a8033011c29e805500ee150400c805b889a144200cc047000a01542af855d089a28645088a2f144e016c293838507460de451b80078cba01ba002c0050616288c02a804700ee150429e844d0a2200d402a811b008e01dc2268449000e006456a4007800a0c2c02a8449170611345bc8ae3017e011c003838507420e8c1028b7716fe2c2c25e87210b26296202ac047006a001403b853d0a8a0ad41858d18808f001417e807700d21414023805d180201ac185808700aa2bbc54b8ae7031234ac1c283a107462bac57a80c300e9015608f855d0ac202fc093812514d62ac4554810102fe055402880551e52180c1bc81b1070a1d4a043c55f0aba282c5088a2f02fa149c1c283a1074628ac51b80c700e901ae0448aa480bb00d415582a116e6167c2248b82808f01a403b803503f207cc00282550abe157402e81150542046c08c87c50116028c0f081d5008e1b4c0468229011e149a02ec07700d2141401a82850abe157402e8095141628bc0be808680bb01a40f982550abe1574035805d0147075c3e2406b80d6025603b80690a0a00d414280050abe15745718aef152e0c2c5738189010f149c1c285f680d701dc0348505000a157c2ae80bf00d62a94558830b155205fc2938385052501ae05f803900d200d4142855f0aba05f40888e990b9a33e40354069806a07cc142800505fa09542af855d0ac22e1c18582bb05422e5457e8abd02fe01a43e2808b022215f4796869f0c0e3ab4105820d03c2230425087b480d3049451f403580d200d42af81eb150e15742308465080e00242938d3b164211142d0863280d3157c01a81eb1e7215741648b0b008e288c0438ae2806b01a42b08034810f16642c88597024e0494097824d154901a6034800504be157c2ae80090a4e2e1c164808708c210545d98095147e111435485a11642022c0f089f6812b34ec004408780ee150404340698abe15740348527170e025416440878702021a04ac561012311840414069812200140348229051e157423282c9059e0232048c55d17fe2e1a034c0770abe15042ae8ed507ad001600280690b2e16642ae80770abe150436b823507ad01a630e855d058a) (ReplayFast.packedGroup 6 0x9bc451800b05c61292005c003002600442d382df12ee022c13788a30016095479c81db13a218bc2ed85c3045e01fc01f89cf093e33dc00c89e68027000c4fd80110106124424d8457083e00144e786e915b21624024841701ea0094566401180061e84008800308da1e92008c0031096003425189cf08ae00541af86590cfa1f9a006c0030f41002624b884a800f12444fd400380120074002801b0012003401481d5000615f434c8ec1000d00360068009003601b40048011003600ac0048b890b12003400d8ab51d9e01ea008c0110afa1a6476080090006006c01581d5093a0212008c005000600443e9857d0d323b04248808503b6022a008c00d001201b400d400d801a00260018082800f124404240038012000c00d8013003e001400884a11d761a6476086230116001c12c81db0506059411740079122001c434401f9d761a647608497004d004e00d80130ebe00c43ba40038036007c001852b05ba00f40048774803f002475d86a30c920084250801e8043002401084550eed00860048ebb0d46192434c8abf1d82006c045801f000e0fcc4c24009803600b4004800102aa12e400981d501162e2c49f8ebb0d46192434f8ead0aca097478686fd041e1de409380208013117401680090036004c0ea808b171621a2004c0091d761a7c2e186991d82096467b808b088e256a016c1551d761a64760801b08aa03dc0088005005a022c2238634805b055400d80f70022115400284931121003622b800c8023006c2c48ebb0d323b04294801101e200ec013c7d30116111c403401188ba006c2ba80110c761f9c1b1802709ca2d8c01a4027803614a427a8f9b0aaa152463b84fb055d004623080108043015c03c4011803614a42c48575004e00ec1668ab503aa006c29485891d761a6476084270ae629d401085850022139c01c826b04fa022a013c427003614a455a81d50b123aec34c8ec10ae629d4010858503d2012c1f483f9013a1d84135827d17861f1a00ec01b003a115c0068573095600a4015401d88ae01b4006401b8036009c00e401b893a006c147845513e9006e00d8027051e1d6a013c02d005e0a3c04589731d761a6455f8ec11716009c194402d9d761a64760802d051e022c223889c805f00bc2be86a30c92097431b802c805f0a3c4c9402d851e25ca015c57501b2041a014c0370026168c5c48028800f3e4c0ea80070025008e0008082803f201c0d28810800300046af80f708ba169c0df802f008a129c18580bc8003117422f846105be000400f85a70592008c09887fd005a0182011c00104861ff401d401f8046129c12180328003005c22f801f08c20b7c2d3800104520d9c0b9813b0f8a149c04d87bd1c96311c15180c905420264005842705aa00aa020c52d0065009e7c98fa503aa009a000c001054900fe0008438807b000440b403b80021bc201cc0010e4d00d60008404806700043a4402d8002091a010c001038d004600484f30e261e6426984d114c5003622a8011004200340ea87468023116c010800d002215d4004852906be0eb400a8665086e0b2425380590a4a0dc43cc402580022e040f48525038a175a010c45b0116004405380210012004400681d50aea144c0748455081a039420e84f104460b243a6402180020044294800d03aa15d4078802108da0d6c37840218e7a0d7c089802101161894050402186be1244002866901150036008801300420034039851b0e7a11e2006c0110042020c00080f105be004c29486f1102e15442a3854f0aa6118c3ae8341001a28140cc809e8043004400980210b461fb428d4021802203c4009808b0aca15e434c8ec1004a248c58a8021112100962b285790d323b04078801309421fdc58a807d0043000c041401181160084016828f0f860044002849300370a3c4f04011851e3aec34c8ec10036055434b8eaf1cf22afc23d808309720094490826d00222582012c0ef0049006e3b4801b1d5607b2016c455051e00b4493802d000a3aec34c8491157e02842c38f8a805b15f434b828f12e60a3c0758932804b0a3c33389328043116c048401f8002169c16e852d005a35840498121102e06dc61d81ef18f5007614788468037237c7558920800b003c00d89f3000a05542be86990d3e1a8c7608ead0b86192400e801f01ee004c0ea898b01161d444e0825d1e1a03747d78283041e05fc01f401f811600ec4f9401d803a27cc2be86991d82022c7c98968803b022c0ed88948037022c4f9801b1a2a25a200dc9ef12d227cc75d86991d82006c44a84470115006e4f9800501ee004c0ea808b171614ac002801b000217c4378401b800a03dc0128952803311a400440118ad20bac46c8f8b03520a42002c83b000a12844ea400588aa0012003cd11034d0016002893b002212740038011093a0fd44004011811600140508989106e0b9c13f81f50afa1eec05489ec800f01c441e4005801e00142be86990d2e15947608ad1000e022c008883711262bcc25189e9137a020c1af841901720282008c455000e003c00280810af9001e0008007001e00143ba852d0e92022c41d896902d21b54143400795a2003c002857d0d323b040458837094626f400d80e9010603344f481e1097500160ce8455155900060108011000e001400c8033003e165c00085990abe07ac214801d049e)) (q (ReplayFast.packedGroup 3 0x400b80030026127422a8008800700340018001800e0004008800505ce000406280108007002c0458001002200141738133093e000c4e740138006212a008c0031329002e00189e68013000c4fd40078006228a002c00312ed00060018011000a00240018011000a002c00080068023000c00887a10022008c00540118016005c00187a50006212c00585890082128c4e7400b8016004422a800300161e82008c0030f49002e001808b1146002c4ff897700220bac176800303c63e4c31785db1d5a1d9412c822b015a30ac117821b016e0132008c0030116228c00589ff03c625dc13783c28017000c00889770116) (ReplayFast.packedGroup 0 0xf0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29400 : (runProg 6 (evenMask 217) (s29400,get4 s29400 0) p29400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h55 h56 h63 h64 h68 h80 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4971 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5864 u51 51) u53 53) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u56 Z2049 56),(R Z6757 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3449,(R Z7578 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z267,Z5261,Z267,Z267⟩,⟨(R (R Z1312 u28 28) u58 58),Z6136,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2304 46),(R (R Z6861 u52 52) u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3762⟩,⟨⟨(R Z489 u90 90),(R Z5424 u93 93),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6350,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z7084,Z2647,Z2647⟩,(R Z4284 u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R Z5604 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),(R Z6552 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u108 Z3107 108),(R Z7285 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5005,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z5988 u68 68),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R (R Z6784 u68 68) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3524,Z7624,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5303 u51 51) u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,Z6190,Z1375,Z1375⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6892,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3863⟩,⟨⟨Z547,Z5467,Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z6394 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7130 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4408 u53 53) u93 93) u117 117)⟩,⟨⟨Z771,(R (R Z5683 u53 53) u117 117),Z771,Z771⟩,⟨(R u108 Z1858 108),(R Z6622 u52 52),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7406 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R Z4834 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5037 u51 51),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,(R (R Z6024 u52 52) u68 68),Z1116,Z1116⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6807 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3613,(R Z7734 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z340 7),(R Z5353 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1439,(R Z6236 u80 80),Z1439,Z1439⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6941 u80 80),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,(R Z3986 u90 90)⟩,⟨⟨Z621,(R Z5519 u93 93),Z621,Z621⟩,⟨Z1724,Z6450,Z1724,Z1724⟩,⟨(R u121 Z2951 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4560⟩,⟨⟨(R u65 Z840 65),(R (R Z5728 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6718 u68 68),Z1924,Z1924⟩,⟨Z3333,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3333,Z3333⟩,Z4887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5223 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6074,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6834 u68 68),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3658,Z7798,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5378 u53 53) u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R Z6308 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7040,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4068 u93 93)⟩,⟨⟨Z663,(R Z5545 u93 93),Z663,Z663⟩,⟨Z1756,Z6506,Z1756,Z1756⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7243,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4695 u51 51) u53 53) u117 117)⟩,⟨⟨(R u20 Z879 20),(R (R Z5775 u53 53) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1969,(R (R Z6738 u28 28) u68 68),Z1969,Z1969⟩,⟨Z3386,Z7514,Z3386,Z3386⟩,(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4977 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),(R Z5960 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2069,(R (R Z6762 u52 52) u68 68),Z2069,Z2069⟩,⟨Z3472,(R Z7588 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z287,Z5269,Z287,Z287⟩,⟨Z1355,Z6148,Z1355,Z1355⟩,⟨(R Z2342 u110 110),(R Z6869 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3780⟩,⟨⟨Z493,Z5435,Z493,Z493⟩,⟨Z1634,Z6360,Z1634,Z1634⟩,⟨Z2659,(R Z7093 u52 52),Z2659,Z2659⟩,Z4322⟩,⟨⟨(R u7 Z722 7),Z5625,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6572,Z1822,Z1822⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7313,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5010,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5996 u68 68),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6788 u68 68) u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3563,Z7668,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z324 71),(R Z5321 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1381,Z6198,Z1381,Z1381⟩,⟨(R u63 Z2411 63),Z6896,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3875⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5483 u51 51),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1675 1),(R Z6410 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2815 126),(R (R Z7135 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4470⟩,⟨⟨Z777,(R (R Z5694 u53 53) u117 117),Z777,Z777⟩,⟨(R Z1893 u39 39),Z6644,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7415 u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4845 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1123,Z6040,Z1123,Z1123⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6812 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3619,(R Z7745 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5358 u51 51) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6252,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6964,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z4006⟩,⟨⟨Z632,(R Z5525 u93 93),Z632,Z632⟩,⟨Z1735,Z6464,Z1735,Z1735⟩,⟨(R u121 Z2955 121),Z7202,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4576 u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5739 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z6723 u68 68),Z1931,Z1931⟩,⟨Z3352,(R Z7465 u80 80),Z3352,Z3352⟩,Z4925⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z5231 u53 53) u93 93) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6092,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2279 108),(R (R Z6840 u28 28) u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3666,(R Z7810 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z440,(R Z5395 u90 90),Z440,Z440⟩,⟨(R u63 Z1560 63),(R Z6316 u80 80),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2592,Z7046,Z2592,Z2592⟩,Z4094⟩,⟨⟨Z684,(R (R (R Z5562 u53 53) u93 93) u117 117),Z684,Z684⟩,⟨Z1760,Z6514,Z1760,Z1760⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7249 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4716 u53 53) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5817,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1976 u110 110),(R Z6742 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3413,(R Z7523 u28 28),Z3413,Z3413⟩,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4987 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5970 u68 68) u80 80),Z1023,Z1023⟩,⟨(R Z2079 u120 120),(R Z6772 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z292,(R (R Z5273 u53 53) u117 117),Z292,Z292⟩,⟨(R Z1364 u28 28),(R Z6162 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6884,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3830⟩,⟨⟨(R Z518 u43 43),Z5447,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1643,Z6368,Z1643,Z1643⟩,⟨Z2663,Z7102,Z2663,Z2663⟩,(R (R Z4353 u53 53) u117 117)⟩,⟨⟨(R u71 Z745 71),Z5636,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6584,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z3200 126),(R Z7355 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4809 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5016 u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R Z6004 u68 68),Z1103,Z1103⟩,⟨Z2145,(R Z6794 u68 68),Z2145,Z2145⟩,⟨Z3570,(R (R Z7695 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5332 u90 90) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z6206,Z1389,Z1389⟩,⟨(R u107 Z2434 107),Z6906,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3883⟩,⟨⟨(R u108 Z588 108),Z5492,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1695 65),Z6422,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7153,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4494 u51 51)⟩,⟨⟨Z782,Z5709,Z782,Z782⟩,⟨Z1899,Z6680,Z1899,Z1899⟩,⟨Z3321,(R Z7436 u80 80),Z3321,Z3321⟩,Z4860⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5197 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,Z6052,Z1127,Z1127⟩,⟨(R u107 Z2233 107),(R Z6821 u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3641,(R (R Z7752 u28 28) u52 52),Z3641,Z3641⟩⟩,⟨⟨Z387,(R Z5365 u90 90),Z387,Z387⟩,⟨Z1461,Z6266,Z1461,Z1461⟩,⟨(R u121 Z2535 121),Z6985,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4026⟩,⟨⟨(R Z650 u93 93),(R Z5532 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1744,Z6484,Z1744,Z1744⟩,⟨(R u121 Z2959 121),Z7219,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4633 u53 53) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5761,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R Z6728 u68 68),Z1951,Z1951⟩,⟨Z3372,(R (R Z7481 u52 52) u80 80),Z3372,Z3372⟩,Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5241,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),(R Z6112 u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2283 108),(R (R Z6845 u28 28) u68 68),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3696⟩,⟨⟨Z459,(R Z5401 u90 90),Z459,Z459⟩,⟨Z1585,(R Z6324 u80 80),Z1585,Z1585⟩,⟨Z2602,Z7063,Z2602,Z2602⟩,Z4206⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5570 u93 93),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1764,(R Z6528 u52 52),Z1764,Z1764⟩,⟨(R u121 Z3059 121),(R (R Z7255 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4738⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5828 u51 51) u53 53) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z6748 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3425,Z7532,Z3425,Z3425⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4996,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1049 u23 23) u53 53),(R Z5978 u68 68),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z2083,(R (R Z6780 u68 68) u80 80),Z2083,Z2083⟩,⟨Z3515,Z7607,Z3515,Z3515⟩⟩,⟨⟨Z296,(R Z5293 u51 51),Z296,Z296⟩,⟨Z1370,(R Z6176 u80 80),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6888,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3859⟩,⟨⟨(R u107 Z535 107),Z5456,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1656 u80 80),Z6376,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2695,Z7121,Z2695,Z2695⟩,(R Z4384 u93 93)⟩,⟨⟨(R u71 Z751 71),Z5661,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1850,Z6604,Z1850,Z1850⟩,⟨(R u126 Z3206 126),Z7378,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R Z6012 u68 68),Z1110,Z1110⟩,⟨Z2171,(R Z6800 u68 68),Z2171,Z2171⟩,⟨Z3591,Z7713,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z336 7),(R Z5345 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,Z6216,Z1393,Z1393⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,Z3935⟩,⟨⟨Z609,(R Z5511 u93 93),Z609,Z609⟩,⟨(R u65 Z1704 65),Z6430,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2947 57),(R Z7165 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4524⟩,⟨⟨(R u1 Z817 1),(R (R Z5713 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R Z6714 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3325,(R (R Z7445 u28 28) u80 80),Z3325,Z3325⟩,Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6062 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6830 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3647,Z7773,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5369 u53 53) u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6296 u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z7011,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4042⟩,⟨⟨Z654,(R (R Z5537 u51 51) u93 93),Z654,Z654⟩,⟨Z1751,Z6498,Z1751,Z1751⟩,⟨(R u121 Z2963 121),Z7231,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4656 u51 51)⟩,⟨⟨(R u20 Z868 20),Z5768,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1957,(R (R Z6733 u68 68) u80 80),Z1957,Z1957⟩,⟨Z3380,Z7496,Z3380,Z3380⟩,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5252,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6128,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2294 108),(R Z6850 u68 68),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3754⟩,⟨⟨Z479,(R (R (R Z5413 u53 53) u90 90) u117 117),Z479,Z479⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z6338 u80 80),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2611,(R Z7075 u80 80),Z2611,Z2611⟩,Z4231⟩,⟨⟨Z705,Z5592,Z705,Z705⟩,⟨(R (R (R Z1790 u39 39) u43 43) u51 51),(R Z6542 u28 28),(R (R (R Z1790 u39 39) u43 43) u51 51),(R (R (R Z1790 u39 39) u43 43) u51 51)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7270 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4745⟩,⟨⟨Z958,(R (R (R Z5843 u51 51) u53 53) u117 117),Z958,Z958⟩,⟨Z2030,(R Z6752 u68 68),Z2030,Z2030⟩,⟨Z3434,(R Z7555 u52 52),Z3434,Z3434⟩,Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4972 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z971 20),(R Z5954 u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2052 u39 39),(R Z6758 u68 68),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3469,Z7581,Z3469,Z3469⟩⟩,⟨⟨Z268,Z5262,Z268,Z268⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6140,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6864 u68 68),Z2310,Z2310⟩,Z3763⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5427 u53 53) u93 93) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6352,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2648,Z7088,Z2648,Z2648⟩,(R Z4289 u90 90)⟩,⟨⟨(R u7 Z716 7),Z5610,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,(R Z6558 u28 28),Z1814,Z1814⟩,⟨(R u108 Z3116 108),(R Z7290 u52 52),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5006,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R Z5990 u28 28) u68 68),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R (R Z6785 u68 68) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3528,(R Z7625 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5308 u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1377,Z6192,Z1377,Z1377⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6893,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3864⟩,⟨⟨Z548,(R (R Z5469 u53 53) u117 117),Z548,Z548⟩,⟨(R u1 Z1666 1),Z6404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2716 u84 84),(R Z7131 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4422⟩,⟨⟨Z774,Z5685,Z774,Z774⟩,⟨(R u108 Z1861 108),Z6632,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z3302 126),(R (R Z7409 u52 52) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4836⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5038 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,Z6030,Z1118,Z1118⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6808 u28 28) u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3614,(R Z7736 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z341 7),(R Z5355 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6240,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2485 108),Z6952,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3990⟩,⟨⟨Z623,(R Z5521 u93 93),Z623,Z623⟩,⟨Z1726,Z6452,Z1726,Z1726⟩,⟨(R u121 Z2952 121),(R Z7194 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4564⟩,⟨⟨(R u65 Z843 65),Z5732,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z6719 u68 68),Z1925,Z1925⟩,⟨Z3335,(R Z7454 u80 80),Z3335,Z3335⟩,(R (R Z4890 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5224 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6076,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6836 u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3661,Z7800,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z430 65),(R Z5380 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z6310 u28 28) u80 80),Z1553,Z1553⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7042,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4078⟩,⟨⟨(R u46 Z665 46),(R (R (R Z5547 u53 53) u93 93) u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1757,Z6508,Z1757,Z1757⟩,⟨Z3018,Z7245,Z3018,Z3018⟩,(R Z4702 u51 51)⟩,⟨⟨Z882,Z5777,Z882,Z882⟩,⟨(R Z1971 u110 110),(R Z6739 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3388,Z7515,Z3388,Z3388⟩,(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4981,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5962 u68 68),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2071,(R (R Z6764 u68 68) u80 80),Z2071,Z2071⟩,⟨Z3475,(R Z7589 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z288,Z5270,Z288,Z288⟩,⟨Z1358,Z6150,Z1358,Z1358⟩,⟨(R Z2344 u110 110),(R Z6875 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3823⟩,⟨⟨Z514,Z5436,Z514,Z514⟩,⟨Z1637,(R Z6362 u28 28),Z1637,Z1637⟩,⟨(R Z2660 u119 119),Z7096,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z4330⟩,⟨⟨(R u7 Z723 7),(R (R Z5628 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z6576,Z1825,Z1825⟩,⟨(R u126 Z3195 126),(R Z7322 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4795 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5013,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5998 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6790 u68 68) u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3564,(R Z7689 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5323 u53 53) u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,Z6200,Z1384,Z1384⟩,⟨(R (R Z2423 u39 39) u43 43),Z6898,(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,Z3880⟩,⟨⟨Z575,(R (R Z5484 u53 53) u117 117),Z575,Z575⟩,⟨(R u65 Z1689 65),(R Z6412 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2816 126),Z7145,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4474⟩,⟨⟨Z779,Z5696,Z779,Z779⟩,⟨(R (R Z1894 u39 39) u53 53),(R Z6646 u52 52),(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨Z3318,(R Z7416 u80 80),Z3318,Z3318⟩,Z4852⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5052 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,(R Z6044 u80 80),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6813 u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3620,(R (R Z7746 u28 28) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1445 u84 84),(R Z6256 u28 28),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2507,(R Z6980 u52 52),Z2507,Z2507⟩,Z4010⟩,⟨⟨(R Z646 u93 93),(R Z5526 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1736,Z6468,Z1736,Z1736⟩,⟨(R u121 Z2956 121),Z7210,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4584⟩,⟨⟨(R u65 Z851 65),Z5741,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u46 Z1935 46),(R Z6724 u68 68),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3353,(R (R Z7466 u52 52) u80 80),Z3353,Z3353⟩,Z4926⟩⟩,⟨⟨⟨Z163,Z5237,Z163,Z163⟩,⟨Z1235,Z6102,Z1235,Z1235⟩,⟨(R u108 Z2280 108),(R (R Z6841 u28 28) u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3670,(R Z7825 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z452,(R Z5397 u90 90),Z452,Z452⟩,⟨(R u63 Z1566 63),(R Z6318 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2596,Z7048,Z2596,Z2596⟩,(R Z4102 u51 51)⟩,⟨⟨Z686,(R Z5566 u93 93),Z686,Z686⟩,⟨Z1761,Z6516,Z1761,Z1761⟩,⟨(R u121 Z3046 121),(R Z7250 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4734⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5819 u53 53) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z6743 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3415,(R Z7524 u28 28),Z3415,Z3415⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4989,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u23 23),(R (R Z5972 u68 68) u80 80),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2080 u120 120),(R Z6773 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3503,(R Z7594 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z293,Z5285,Z293,Z293⟩,⟨(R Z1365 u28 28),(R Z6164 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6885,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3833⟩,⟨⟨(R Z519 u43 43),Z5448,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1650,Z6370,Z1650,Z1650⟩,⟨(R Z2664 u119 119),Z7104,(R Z2664 u119 119),(R Z2664 u119 119)⟩,(R (R Z4355 u53 53) u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z5639 u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1845,Z6592,Z1845,Z1845⟩,⟨(R u126 Z3201 126),(R Z7359 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4811⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5017 u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R Z6006 u68 68),Z1105,Z1105⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6795 u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3572,Z7705,Z3572,Z3572⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5333 u90 90) u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1390,Z6208,Z1390,Z1390⟩,⟨(R u107 Z2438 107),Z6909,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3886⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R (R Z5495 u53 53) u117 117),(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨(R u65 Z1698 65),Z6424,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2939 57),Z7155,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4498 u53 53) u117 117)⟩,⟨⟨Z783,Z5710,Z783,Z783⟩,⟨Z1902,(R Z6682 u52 52),Z1902,Z1902⟩,⟨Z3322,(R Z7437 u80 80),Z3322,Z3322⟩,Z4861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5198 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z6056,Z1128,Z1128⟩,⟨(R u107 Z2241 107),(R Z6823 u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3642,(R (R Z7757 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z389 1),(R Z5366 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,Z6272,Z1464,Z1464⟩,⟨(R u121 Z2541 121),(R Z6990 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4028⟩,⟨⟨(R Z651 u93 93),(R Z5534 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,(R Z6488 u52 52),Z1746,Z1746⟩,⟨(R u121 Z2960 121),Z7220,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4636 u53 53) u117 117)⟩,⟨⟨Z859,Z5762,Z859,Z859⟩,⟨Z1953,(R (R Z6729 u52 52) u68 68),Z1953,Z1953⟩,⟨Z3373,Z7490,Z3373,Z3373⟩,(R (R Z4933 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5243 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z6118,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2284 108),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3708⟩,⟨⟨Z462,(R (R (R Z5404 u53 53) u90 90) u117 117),Z462,Z462⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z6328 u80 80),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2607,(R Z7066 u52 52),Z2607,Z2607⟩,Z4226⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5573 u53 53) u93 93) u117 117),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1765,(R Z6534 u28 28),Z1765,Z1765⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7265,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4741⟩,⟨⟨Z917,(R (R Z5833 u53 53) u117 117),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z6749 u68 68) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3427,Z7541,Z3427,Z3427⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4998 u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5980 u68 68),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z6781 u68 68) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3519,Z7609,Z3519,Z3519⟩⟩,⟨⟨Z297,(R (R Z5294 u53 53) u117 117),Z297,Z297⟩,⟨Z1372,Z6180,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6889,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3860⟩,⟨⟨(R u107 Z538 107),Z5457,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1657 u80 80),Z6380,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2700,Z7123,Z2700,Z2700⟩,(R Z4392 u93 93)⟩,⟨⟨(R Z754 u80 80),(R (R Z5668 u53 53) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u108 Z1852 108),Z6610,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u126 Z3208 126),(R Z7398 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R (R Z4822 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5032 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R Z6018 u68 68),Z1113,Z1113⟩,⟨(R u108 Z2177 108),(R Z6801 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3593,(R Z7716 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z337 7),(R Z5346 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1426,Z6224,Z1426,Z1426⟩,⟨(R u46 Z2458 46),Z6927,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3947⟩,⟨⟨Z615,(R Z5513 u93 93),Z615,Z615⟩,⟨Z1706,Z6432,Z1706,Z1706⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7170 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4526⟩,⟨⟨(R u1 Z823 1),Z5715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R Z6715 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3326,(R (R Z7446 u28 28) u80 80),Z3326,Z3326⟩,Z4876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5210,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1197 56),(R Z6064 u28 28),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6831 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3649,Z7777,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z418 65),(R Z5374 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6298 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),Z7017,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4057 u90 90)⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5538 u53 53) u93 93) u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1752,Z6500,Z1752,Z1752⟩,⟨(R u121 Z2964 121),(R Z7238 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4658 u53 53) u117 117)⟩,⟨⟨(R u20 Z875 20),(R Z5769 u51 51),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1962,(R Z6734 u68 68),Z1962,Z1962⟩,⟨Z3382,(R Z7499 u52 52),Z3382,Z3382⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5254 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1296,(R Z6130 u28 28),Z1296,Z1296⟩,⟨Z2295,(R Z6851 u68 68),Z2295,Z2295⟩,Z3756⟩,⟨⟨Z484,(R Z5419 u93 93),Z484,Z484⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z6340 u80 80),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2612,(R Z7077 u80 80),Z2612,Z2612⟩,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u7 Z707 7),(R (R Z5594 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1791 u39 39) u43 43) u51 51),(R Z6544 u28 28),(R (R (R Z1791 u39 39) u43 43) u51 51),(R (R (R Z1791 u39 39) u43 43) u51 51)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7273,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4746 u51 51)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5848 u53 53) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u56 Z2042 56),(R Z6753 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3443,Z7558,Z3443,Z3443⟩,(R Z4966 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4973 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),(R Z5956 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2057,(R Z6759 u68 68),Z2057,Z2057⟩,⟨Z3470,Z7583,Z3470,Z3470⟩⟩,⟨⟨Z269,(R Z5263 u51 51),Z269,Z269⟩,⟨Z1341,Z6142,Z1341,Z1341⟩,⟨Z2336,(R Z6866 u68 68),Z2336,Z2336⟩,Z3776⟩,⟨⟨(R Z491 u90 90),(R Z5429 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6356,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z7090,Z2649,Z2649⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5613 u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z6560 u28 28),Z1818,Z1818⟩,⟨(R u108 Z3117 108),(R Z7300 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5007 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R (R Z5992 u28 28) u68 68),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R (R Z6786 u68 68) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3530,(R Z7641 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z320 71),(R Z5315 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,(R Z6194 u28 28),Z1378,Z1378⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3866⟩,⟨⟨Z551,Z5481,Z551,Z551⟩,⟨(R u1 Z1672 1),Z6406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7132 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4450 u51 51)⟩,⟨⟨Z775,(R (R Z5689 u53 53) u117 117),Z775,Z775⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,⟨(R u126 Z3303 126),(R Z7412 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4838⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5040,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,Z6032,Z1119,Z1119⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6810 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3615,(R Z7741 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z342 7),(R Z5356 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6244,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2486 108),(R Z6957 u52 52),(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R Z3994 u93 93)⟩,⟨⟨Z625,(R Z5522 u93 93),Z625,Z625⟩,⟨Z1729,(R Z6456 u28 28),Z1729,Z1729⟩,⟨(R u121 Z2953 121),(R Z7195 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4566⟩,⟨⟨(R u65 Z845 65),(R (R Z5734 u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u46 Z1926 46),(R Z6720 u68 68),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3341,(R Z7461 u80 80),Z3341,Z3341⟩,(R (R Z4899 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5225 u93 93),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6080,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z6837 u52 52) u68 68),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3663,(R Z7801 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z431 65),(R Z5390 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R (R Z6312 u28 28) u80 80),Z1554,Z1554⟩,⟨Z2589,(R Z7043 u28 28),Z2589,Z2589⟩,Z4082⟩,⟨⟨(R u46 Z670 46),(R Z5559 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1758,Z6510,Z1758,Z1758⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7246 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4713 u53 53) u117 117)⟩,⟨⟨Z897,(R (R (R Z5779 u51 51) u53 53) u117 117),Z897,Z897⟩,⟨(R Z1974 u110 110),(R Z6740 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3390,Z7517,Z3390,Z3390⟩,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4983,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5964 u68 68),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z2077 u120 120),(R (R Z6769 u28 28) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z290,Z5271,Z290,Z290⟩,⟨Z1361,Z6158,Z1361,Z1361⟩,⟨(R Z2345 u110 110),(R (R Z6876 u52 52) u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3827⟩,⟨⟨(R Z515 u43 43),(R (R Z5439 u53 53) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1639,(R Z6364 u28 28),Z1639,Z1639⟩,⟨(R Z2661 u119 119),(R Z7097 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z4332⟩,⟨⟨(R u7 Z725 7),(R Z5633 u51 51),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z6580,Z1831,Z1831⟩,⟨(R u126 Z3197 126),Z7325,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6000 u68 68),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R (R (R Z6791 u52 52) u68 68) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3566,(R Z7690 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5328 u90 90) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1386,Z6202,Z1386,Z1386⟩,⟨(R u107 Z2428 107),(R Z6899 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3881⟩,⟨⟨(R u108 Z576 108),Z5488,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1692 65),Z6416,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2818 126),Z7147,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4486⟩,⟨⟨Z780,(R (R (R Z5698 u51 51) u53 53) u117 117),Z780,Z780⟩,⟨(R (R Z1895 u39 39) u53 53),Z6656,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨Z3319,(R Z7418 u80 80),Z3319,Z3319⟩,(R (R Z4855 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5193 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z6048,Z1125,Z1125⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6816 u52 52) u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3632,(R Z7749 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z364 71),(R Z5361 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6260,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2515 57),(R Z6982 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4018⟩,⟨⟨Z647,(R (R (R Z5528 u53 53) u93 93) u117 117),Z647,Z647⟩,⟨Z1740,Z6472,Z1740,Z1740⟩,⟨(R u121 Z2957 121),(R Z7213 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4624⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5743 u51 51) u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R Z6725 u68 68),Z1937,Z1937⟩,⟨Z3355,(R Z7469 u80 80),Z3355,Z3355⟩,Z4927⟩⟩,⟨⟨⟨Z194,Z5239,Z194,Z194⟩,⟨(R u57 Z1239 57),Z6104,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2281 108),(R (R Z6842 u28 28) u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3689,(R Z7835 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z453,(R (R Z5398 u51 51) u90 90),Z453,Z453⟩,⟨(R u63 Z1569 63),(R Z6320 u80 80),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2598,(R Z7051 u52 52),Z2598,Z2598⟩,(R (R Z4108 u53 53) u117 117)⟩,⟨⟨Z695,(R (R Z5567 u51 51) u93 93),Z695,Z695⟩,⟨Z1762,Z6524,Z1762,Z1762⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7252 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4735 u90 90)⟩,⟨⟨(R Z913 u84 84),Z5821,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6745 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3422,(R Z7526 u28 28),Z3422,Z3422⟩,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4991,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z5974 u68 68),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R Z2081 u120 120),(R Z6774 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3505,(R (R Z7595 u28 28) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z294,(R (R Z5288 u53 53) u117 117),Z294,Z294⟩,⟨Z1368,Z6172,Z1368,Z1368⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6886 u80 80),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3854⟩,⟨⟨(R u107 Z529 107),Z5452,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1653 u80 80),Z6372,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2665 u119 119),(R Z7105 u52 52),(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4374 u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5648 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1847,(R Z6594 u52 52),Z1847,Z1847⟩,⟨(R u126 Z3203 126),Z7367,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4814 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5019,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R Z6008 u68 68),Z1106,Z1106⟩,⟨(R u108 Z2164 108),(R (R Z6796 u28 28) u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3575,Z7707,Z3575,Z3575⟩⟩,⟨⟨Z334,(R (R (R (R Z5336 u53 53) u90 90) u93 93) u117 117),Z334,Z334⟩,⟨Z1391,Z6212,Z1391,Z1391⟩,⟨(R u107 Z2440 107),Z6910,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3895⟩,⟨⟨Z599,(R (R Z5504 u53 53) u117 117),Z599,Z599⟩,⟨(R u65 Z1700 65),Z6426,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),(R Z7156 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4506⟩,⟨⟨Z811,Z5711,Z811,Z811⟩,⟨Z1908,(R Z6702 u52 52),Z1908,Z1908⟩,⟨Z3323,(R (R Z7442 u52 52) u80 80),Z3323,Z3323⟩,Z4862⟩⟩,⟨⟨⟨Z88,(R Z5201 u90 90),Z88,Z88⟩,⟨Z1182,Z6058,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6826 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3644,(R (R Z7761 u28 28) u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z392 1),(R Z5367 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6284,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6994 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4030 u51 51)⟩,⟨⟨Z652,(R Z5535 u93 93),Z652,Z652⟩,⟨Z1749,(R Z6494 u28 28),Z1749,Z1749⟩,⟨(R u121 Z2961 121),Z7222,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4644⟩,⟨⟨Z864,(R (R Z5764 u53 53) u117 117),Z864,Z864⟩,⟨Z1954,(R Z6731 u68 68),Z1954,Z1954⟩,⟨Z3375,(R Z7491 u28 28),Z3375,Z3375⟩,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5245,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z6120,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2286 108),(R Z6848 u68 68),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3752⟩,⟨⟨Z473,(R Z5406 u90 90),Z473,Z473⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z6330 u80 80),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2608,(R (R Z7072 u28 28) u80 80),Z2608,Z2608⟩,Z4229⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z5577 u51 51) u53 53) u93 93) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z6536 u28 28),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z3071,Z7267,Z3071,Z3071⟩,Z4743⟩,⟨⟨(R u20 Z919 20),(R (R Z5839 u53 53) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2021 71),(R Z6750 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3428,Z7547,Z3428,Z3428⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5984 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R (R Z6782 u68 68) u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩,⟨⟨Z298,(R (R Z5299 u53 53) u117 117),Z298,Z298⟩,⟨Z1373,Z6184,Z1373,Z1373⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6890,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3861⟩,⟨⟨Z540,Z5458,Z540,Z540⟩,⟨(R Z1658 u80 80),Z6382,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2713 u120 120),(R Z7126 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R (R Z4406 u53 53) u93 93) u117 117)⟩,⟨⟨Z764,Z5670,Z764,Z764⟩,⟨(R u108 Z1855 108),Z6612,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7400 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4828⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5034,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z6020 u68 68),Z1114,Z1114⟩,⟨(R Z2187 u110 110),(R (R Z6804 u52 52) u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3596,(R Z7725 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R Z6226 u52 52),Z1427,Z1427⟩,⟨Z2463,(R (R Z6936 u28 28) u80 80),Z2463,Z2463⟩,(R Z3955 u51 51)⟩,⟨⟨Z618,(R Z5514 u93 93),Z618,Z618⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨(R u121 Z2949 121),(R Z7189 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4528⟩,⟨⟨(R u1 Z825 1),Z5725,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u117 117),(R (R Z6716 u68 68) u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3327,(R (R Z7448 u28 28) u80 80),Z3327,Z3327⟩,(R (R Z4879 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6068,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6832 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3651,(R Z7780 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z421 65),(R Z5375 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R Z6300 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z7020 u52 52),Z2560,Z2560⟩,(R Z4058 u90 90)⟩,⟨⟨Z657,(R Z5543 u93 93),Z657,Z657⟩,⟨Z1753,Z6502,Z1753,Z1753⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7240,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4666⟩,⟨⟨(R u20 Z877 20),(R (R Z5770 u53 53) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1963,(R Z6735 u68 68),Z1963,Z1963⟩,⟨Z3384,(R Z7510 u52 52),Z3384,Z3384⟩,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5258,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6132 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),(R Z6857 u68 68),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3757⟩,⟨⟨(R Z487 u90 90),(R Z5421 u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1606,(R (R Z6342 u52 52) u80 80),Z1606,Z1606⟩,⟨Z2642,(R (R Z7080 u52 52) u80 80),Z2642,Z2642⟩,(R Z4266 u90 90)⟩,⟨⟨(R u7 Z710 7),Z5596,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1799 107),(R Z6548 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7275,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4749⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5853 u51 51) u53 53) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u56 Z2044 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3445,(R Z7559 u52 52),Z3445,Z3445⟩,(R Z4967 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z976 20),(R Z5958 u68 68),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2058,(R Z6761 u68 68),Z2058,Z2058⟩,⟨Z3471,(R Z7586 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z270,(R (R Z5264 u53 53) u117 117),Z270,Z270⟩,⟨Z1352,Z6144,Z1352,Z1352⟩,⟨Z2339,(R (R Z6867 u52 52) u68 68),Z2339,Z2339⟩,Z3778⟩,⟨⟨(R Z492 u90 90),Z5431,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1633,Z6358,Z1633,Z1633⟩,⟨Z2655,Z7092,Z2655,Z2655⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z720 7),Z5615,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R Z6562 u28 28) u52 52),Z1819,Z1819⟩,⟨Z3119,(R Z7302 u80 80),Z3119,Z3119⟩,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5008 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5994 u68 68),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6787 u68 68) u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3531,(R Z7645 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z322 71),(R Z5320 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z6196 u28 28),Z1379,Z1379⟩,⟨(R u63 Z2404 63),Z6895,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3868⟩,⟨⟨Z557,Z5482,Z557,Z557⟩,⟨(R u1 Z1674 1),Z6408,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7134 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨Z776,Z5691,Z776,Z776⟩,⟨Z1876,Z6636,Z1876,Z1876⟩,⟨(R u126 Z3306 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4842⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5043 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,Z6036,Z1121,Z1121⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6811 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3616,(R Z7743 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z343 7),(R Z5357 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1443 u90 90),Z6248,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2497 108),(R Z6961 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z4002⟩,⟨⟨Z629,(R Z5524 u93 93),Z629,Z629⟩,⟨Z1734,Z6460,Z1734,Z1734⟩,⟨(R u121 Z2954 121),(R (R Z7200 u52 52) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4570 u51 51)⟩,⟨⟨(R u65 Z847 65),Z5736,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R (R Z6721 u28 28) u68 68),Z1928,Z1928⟩,⟨Z3351,(R Z7463 u80 80),Z3351,Z3351⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5228 u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1232 u87 87) u120 120),Z6084,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z6839 u28 28) u68 68),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3665,Z7809,Z3665,Z3665⟩⟩,⟨⟨Z436,(R (R (R Z5393 u53 53) u90 90) u117 117),Z436,Z436⟩,⟨(R u63 Z1557 63),(R Z6314 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2590,Z7045,Z2590,Z2590⟩,Z4092⟩,⟨⟨Z683,(R (R Z5561 u51 51) u93 93),Z683,Z683⟩,⟨Z1759,Z6512,Z1759,Z1759⟩,⟨(R u57 Z3022 57),(R Z7248 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4715 u53 53) u117 117)⟩,⟨⟨Z909,(R (R Z5784 u53 53) u117 117),Z909,Z909⟩,⟨(R Z1975 u110 110),(R Z6741 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3412,(R Z7520 u52 52),Z3412,Z3412⟩,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4984,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5968 u68 68),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2078,(R Z6771 u68 68),Z2078,Z2078⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z291,(R Z5272 u51 51),Z291,Z291⟩,⟨(R Z1363 u28 28),Z6160,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u110 110),(R (R Z6881 u52 52) u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3829⟩,⟨⟨(R Z517 u43 43),Z5441,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1641,Z6366,Z1641,Z1641⟩,⟨(R Z2662 u119 119),Z7100,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z4340⟩,⟨⟨(R u71 Z742 71),(R (R Z5634 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6582,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 Z3199 126),Z7346,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4801⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5015,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6002 u68 68),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2136,(R Z6793 u68 68),Z2136,Z2136⟩,⟨Z3568,(R Z7692 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5330 u90 90) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,Z6204,Z1388,Z1388⟩,⟨Z2429,Z6904,Z2429,Z2429⟩,Z3882⟩,⟨⟨(R u108 Z582 108),(R (R Z5490 u53 53) u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1694 65),Z6418,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u55 Z2888 55) 56),Z7149,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩,Z4490⟩,⟨⟨Z781,(R (R Z5703 u53 53) u117 117),Z781,Z781⟩,⟨(R (R Z1897 u39 39) u53 53),Z6664,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨Z3320,(R (R Z7421 u52 52) u80 80),Z3320,Z3320⟩,Z4857⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5195 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,Z6050,Z1126,Z1126⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6818 u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3633,(R Z7751 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z370 71),(R Z5363 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1458,Z6264,Z1458,Z1458⟩,⟨(R u57 Z2516 57),Z6984,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4022⟩,⟨⟨(R Z649 u93 93),(R Z5530 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1743,Z6476,Z1743,Z1743⟩,⟨(R u121 Z2958 121),(R Z7217 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4632 u51 51)⟩,⟨⟨(R u65 Z854 65),(R (R Z5748 u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u46 Z1942 46),(R Z6726 u68 68),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3359,(R (R Z7472 u52 52) u80 80),Z3359,Z3359⟩,Z4929⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5240,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z6108,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2282 108),(R (R Z6843 u28 28) u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3691,(R Z7846 u52 52),Z3691,Z3691⟩⟩,⟨⟨Z456,(R (R (R Z5399 u53 53) u90 90) u117 117),Z456,Z456⟩,⟨(R Z1574 u23 23),(R Z6322 u80 80),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2599,(R Z7058 u28 28),Z2599,Z2599⟩,(R Z4190 u90 90)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z5568 u53 53) u93 93) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1763,(R Z6526 u52 52),Z1763,Z1763⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7254 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4737 u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5824 u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R (R Z6746 u52 52) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3424,(R (R Z7529 u28 28) u52 52),Z3424,Z3424⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4995,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1047 u23 23) u53 53),(R Z5976 u68 68),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R Z2082 u120 120),(R (R Z6779 u68 68) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3512,Z7605,Z3512,Z3512⟩⟩,⟨⟨Z295,Z5292,Z295,Z295⟩,⟨Z1369,(R Z6174 u80 80),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6887,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3858⟩,⟨⟨Z531,Z5454,Z531,Z531⟩,⟨(R Z1655 u80 80),Z6374,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2694,(R Z7118 u28 28),Z2694,Z2694⟩,(R Z4382 u93 93)⟩,⟨⟨(R u71 Z749 71),Z5656,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 Z1849 108),(R Z6596 u52 52),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z3204 126),Z7370,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5029,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z6010 u68 68),Z1108,Z1108⟩,⟨(R u108 Z2166 108),(R Z6798 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3589,Z7709,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z335 7),(R Z5342 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,Z6214,Z1392,Z1392⟩,⟨(R Z2451 u127 127),(R Z6915 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3931⟩,⟨⟨Z606,(R Z5509 u93 93),Z606,Z606⟩,⟨(R u65 Z1701 65),Z6428,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),Z7158,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4514⟩,⟨⟨(R u1 Z814 1),(R Z5712 u51 51),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R Z6713 u68 68),Z1919,Z1919⟩,⟨Z3324,(R (R Z7444 u28 28) u80 80),Z3324,Z3324⟩,(R Z4863 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5204 u53 53) u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1193 20),Z6060,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z6829 u28 28) u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3645,Z7769,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5368 u51 51) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6288 u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6998 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4035 u53 53) u117 117)⟩,⟨⟨Z653,(R Z5536 u93 93),Z653,Z653⟩,⟨Z1750,(R Z6496 u28 28),Z1750,Z1750⟩,⟨(R u121 Z2962 121),Z7224,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4654 u51 51)⟩,⟨⟨(R u20 Z866 20),Z5766,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1956,(R Z6732 u68 68),Z1956,Z1956⟩,⟨Z3376,Z7494,Z3376,Z3376⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5251,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z6124,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2287 108),(R Z6849 u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3753⟩,⟨⟨Z477,(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),Z477,Z477⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z6332 u80 80),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2610,(R Z7074 u80 80),Z2610,Z2610⟩,Z4230⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5582 u53 53) u93 93) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R Z1788 u39 39) u51 51),(R Z6538 u28 28),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7269,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4744⟩,⟨⟨(R (R Z943 u23 23) u51 51),Z5841,(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨(R Z2024 u119 119),(R Z6751 u68 68),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3430,(R Z7550 u52 52),Z3430,Z3430⟩,(R (R Z4962 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5004,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5986 u68 68),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3522,(R Z7616 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),Z5301,(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨Z1374,Z6188,Z1374,Z1374⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6891 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3862⟩,⟨⟨Z546,(R (R Z5460 u53 53) u117 117),Z546,Z546⟩,⟨Z1659,Z6392,Z1659,Z1659⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7128 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩,⟨⟨Z770,Z5681,Z770,Z770⟩,⟨Z1856,Z6620,Z1856,Z1856⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7404 u80 80),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩,Z4831⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5036,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R (R Z6022 u52 52) u68 68),Z1115,Z1115⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6806 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3610,(R Z7733 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z339 7),(R Z5352 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1430,(R Z6228 u52 52),Z1430,Z1430⟩,⟨(R u46 Z2469 46),(R Z6939 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3974⟩,⟨⟨Z620,(R (R (R Z5517 u53 53) u93 93) u117 117),Z620,Z620⟩,⟨Z1723,(R Z6442 u52 52),Z1723,Z1723⟩,⟨(R u121 Z2950 121),(R Z7191 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4530⟩,⟨⟨(R u1 Z827 1),Z5726,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u117 117),(R Z6717 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3328,(R (R Z7450 u28 28) u80 80),Z3328,Z3328⟩,(R (R Z4885 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5218 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,Z6072,Z1222,Z1222⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6833 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3656,(R Z7789 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z422 65),(R Z5376 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z6304 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7029 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u46 Z659 46),(R Z5544 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1755,Z6504,Z1755,Z1755⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7241,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4668⟩,⟨⟨(R u20 Z878 20),Z5772,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1966,(R Z6737 u68 68),Z1966,Z1966⟩,⟨Z3385,(R Z7512 u28 28),Z3385,Z3385⟩,(R Z4944 u90 90)⟩⟩,⟨⟨⟨Z247,Z5260,Z247,Z247⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6134,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2299 46),(R Z6860 u68 68),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3760⟩,⟨⟨Z488,(R Z5423 u93 93),Z488,Z488⟩,⟨Z1614,(R (R Z6344 u52 52) u80 80),Z1614,Z1614⟩,⟨Z2643,Z7082,Z2643,Z2643⟩,(R Z4274 u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5603 u51 51),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),(R Z6550 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z3102,(R Z7276 u52 52),Z3102,Z3102⟩,(R Z4768 u90 90)⟩,⟨⟨(R Z967 u84 84),(R (R Z5858 u53 53) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u56 Z2047 56),(R Z6756 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩,(R Z4969 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29400 ok29400)
