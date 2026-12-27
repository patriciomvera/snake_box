import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900880973856812) (lf 90117) (lf 90117)) (node (lf 11363716796102272647188) (lf 9371981927318366765128) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 107764488110102) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 112711552868493) (lf 9372062976718496792620) (lf 112711552868493) (lf 112711552868493)) (node (lf 8338874188302428700867) (lf 137999715434504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 59930564976683) (lf 3473789)) (node (node (lf 12416393365) (lf 105565330604086) (lf 12416393365) (lf 12416393365)) (node (lf 121510062301387) (lf 138000118136864) (lf 121510062301387) (lf 121510062301387)) (lf 8523800679) (lf 1008926172627337306)) (node (node (lf 1026915284114751620) (lf 126458065109076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726246480931749908) (lf 1130517869235929162) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227907) (lf 426024))) (node (node (node (lf 1597579) (lf 119858310889516) (lf 1597579) (lf 1597579)) (node (lf 136901614297241) (lf 1008918473831350348) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 828755800930730020) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 1695903) (lf 868404) (lf 1695903) (lf 1695903)) (node (lf 125907840311429) (lf 1130484879725854732) (lf 125907840311429) (lf 125907840311429)) (lf 13503516619794991923246) (lf 139646432772107)) (node (node (lf 14832279693) (lf 9371846809433940754486) (lf 14832279693) (lf 14832279693)) (node (lf 7449731147) (lf 1103486373316771876) (lf 7449731147) (lf 7449731147)) (lf 25233924212) (lf 10200973336)) (node (node (lf 90068884478223274941366282) (lf 15301689444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843401) (lf 108863999754248) (lf 1843401) (lf 1843401)) (lf 3244301) (lf 1008906378532012072))) (node (node (node (lf 10000375941) (lf 8265042159511796252716) (lf 10000375941) (lf 10000375941)) (node (lf 11732696719070564040734) (lf 9150593983432754987092) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 936856486981271620) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 1204243) (lf 1144024264971190324) (lf 1204243) (lf 1204243)) (node (lf 44535120453701) (lf 1130514567077117972) (lf 44535120453701) (lf 44535120453701)) (lf 1007715) (lf 125351036878859)) (node (node (lf 6375596055) (lf 1144014369366818870) (lf 6375596055) (lf 6375596055)) (node (lf 53331750395977) (lf 1130525563669954602) (lf 53331750395977) (lf 53331750395977)) (lf 2105589) (lf 139648178307096)) (node (node (lf 95119165653132) (lf 8412670166292385923136) (lf 95119165653132) (lf 95119165653132)) (node (lf 104576584825608357357961290) (lf 8781316788803793485836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277083) (lf 981890277923356712))) (node (node (node (lf 79791760533807327459983364) (lf 9371900847131911159852) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1153027620231151800) (lf 1117015860944126048) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911047) (lf 3359091)) (node (node (lf 10268876947) (lf 1035947767908483124) (lf 10268876947) (lf 10268876947)) (node (lf 99739700883462732043010058) (lf 134704133701654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056371) (lf 15301640203)) (node (node (lf 15235063971) (lf 125357748158536) (lf 15235063971) (lf 15235063971)) (node (lf 6107586627) (lf 1130534361105285182) (lf 6107586627) (lf 6107586627)) (lf 9445881521099734106302) (lf 9372062965723380514840)) (node (node (lf 16040583343) (lf 8412634141893413404744) (lf 16040583343) (lf 16040583343)) (node (lf 6241869901) (lf 7453340366678639755276) (lf 6241869901) (lf 6241869901)) (lf 3375413) (lf 1144034160575987752)))) (node (node (node (node (lf 155659) (lf 1144008871808237612) (lf 155659) (lf 155659)) (node (lf 11437512784544503578646) (lf 8043735291414593568844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195679) (lf 130854232637462) (lf 123710025195679) (lf 123710025195679)) (lf 3457353)) (node (node (lf 7527046280383705464964) (lf 954863182198259764) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 46734412161093) (lf 138001460477960) (lf 46734412161093) (lf 46734412161093)) (lf 109412288176133265261609002) (lf 3383707)) (node (node (lf 10404368998033136959498) (lf 119858981978166) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 121510062301325) (lf 138001863180320) (lf 121510062301325) (lf 121510062301325)) (lf 2040055) (lf 1144039658134208523)) (node (node (lf 12282355875) (lf 123159932829786) (lf 12282355875) (lf 12282355875)) (node (lf 14295802005) (lf 1130525566220091472) (lf 14295802005) (lf 14295802005)) (lf 3293443) (lf 116553870114856))) (node (node (node (lf 873787397950750852) (lf 11543593004) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1116998273120780440) (lf 9150611993433217990732) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585320401457348640) (lf 891813892295540772) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3539285)) (node (node (lf 1140957193) (lf 918839882200645684) (lf 1140957193) (lf 1140957193)) (node (lf 8412634141899923931268) (lf 1103489670241091596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718415) (lf 11543863340)) (node (node (lf 120958896783500) (lf 9371864823832450269238) (lf 120958896783500) (lf 120958896783500)) (node (lf 14027448523) (lf 1130512369127571492) (lf 14027448523) (lf 14027448523)) (lf 2056315) (lf 1143997876691959832)) (node (node (lf 783720904639398026) (lf 139653412798566) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646745) (lf 666609712141336588) (lf 1646745) (lf 1646745)) (lf 3244303) (lf 13690830888))) (node (node (node (lf 13221666949) (lf 7822338316140471222316) (lf 13221666949) (lf 13221666949)) (node (lf 140200686117039) (lf 9371972926716181774420) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134604257418382426148) (lf 1071965575314260038) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539301)) (node (node (lf 1812127763) (lf 1026932871938015284) (lf 1812127763) (lf 1812127763)) (node (lf 1477224663142154308) (lf 137999044263958) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 811059) (lf 12214255627)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 12396644407632502259728) (lf 134703463465030) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007229) (lf 7822320290746845429784)) (node (node (lf 1433647) (lf 9150566950839874437184) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 6272586616372495335436) (lf 121510733373595) (lf 121510733373595)) (lf 3244321) (lf 109958276907048))) (node (node (node (lf 352267) (lf 9371927868729675431980) (lf 352267) (lf 352267)) (node (lf 4765294659) (lf 1144050653250650218) (lf 4765294659) (lf 4765294659)) (lf 16040911047) (lf 3408249)) (node (node (lf 14295408773) (lf 1026943867054456884) (lf 14295408773) (lf 14295408773)) (node (lf 8043708269824413548682) (lf 137999044313114) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9224480056518695862450) (lf 1138794)) (node (node (lf 12013887651) (lf 139651399532616) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 1130517868833275972) (lf 14295916739) (lf 14295916739)) (lf 2105599) (lf 864785690750451752)) (node (node (lf 1369119578441187344) (lf 8412670170690432434248) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 15101305051) (lf 101165002047508) (lf 15101305051) (lf 15101305051)) (lf 3522869) (lf 125351439925288)))) (node (node (node (node (lf 548899) (lf 8264961094718503436332) (lf 548899) (lf 548899)) (node (lf 12819308727) (lf 9150539935839179931724) (lf 12819308727) (lf 12819308727)) (node (lf 14967070927) (lf 1071957876719599642) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 1187979) (lf 12885426228) (lf 1187979) (lf 1187979)) (node (lf 55531042021381) (lf 138001997414408) (lf 55531042021381) (lf 55531042021381)) (lf 7315742797) (lf 10201686040)) (node (node (lf 14698111123) (lf 12214681654) (lf 14698111123) (lf 14698111123)) (node (lf 990906280989720716) (lf 134704133701664) (lf 990906280989720716) (lf 990906280989720716)) (lf 17114783927) (lf 10200875032)) (node (node (lf 12215238818) (lf 136354072559706) (lf 12215238818) (lf 12215238818)) (node (lf 1827015) (lf 693631310173929480) (lf 1827015) (lf 1827015)) (lf 3547567) (lf 7113965608))) (node (node (node (lf 2483101701) (lf 7822284272944942678060) (lf 2483101701) (lf 2483101701)) (node (lf 1548461) (lf 9372062994310682837068) (lf 1548461) (lf 1548461)) (node (lf 1859683) (lf 936849888971980842) (lf 1859683) (lf 1859683)) (lf 3473755)) (node (node (lf 2214731785) (lf 1026926274868150324) (lf 2214731785) (lf 2214731785)) (node (lf 1630279) (lf 1130514566540247052) (lf 1630279) (lf 1630279)) (lf 1958097) (lf 1116987274916986924)) (node (node (lf 2214846491) (lf 9371900852629469298742) (lf 2214846491) (lf 2214846491)) (node (lf 13893198023) (lf 1130525563267301412) (lf 13893198023) (lf 13893198023)) (lf 2089211) (lf 112160387203096)) (node (node (lf 1417261) (lf 8412616123096857378880) (lf 1417261) (lf 1417261)) (node (lf 15101239449) (lf 6272559594774731063308) (lf 15101239449) (lf 15101239449)) (lf 3195157) (lf 15301640232))) (node (node (node (lf 581639) (lf 918828889097732140) (lf 581639) (lf 581639)) (node (lf 864796144030826654) (lf 9150593986731289870426) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789637) (lf 999913478834339920) (lf 15369789637) (lf 15369789637)) (lf 3441003)) (node (node (lf 12013707411) (lf 1144026463994478644) (lf 12013707411) (lf 12013707411)) (node (lf 1646791) (lf 138000118136854) (lf 1646791) (lf 1646791)) (lf 2056437) (lf 13422362635)) (node (node (lf 10625612834976808763408) (lf 126456722931776) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14027432137) (lf 138003608961118) (lf 14027432137) (lf 14027432137)) (lf 69826975096895) (lf 918817893981454360)) (node (node (lf 4228243499) (lf 1008911876761583680) (lf 4228243499) (lf 4228243499)) (node (lf 9224371956933029675210) (lf 7674539165976971395084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244331) (lf 112157300195368))) (node (node (node (lf 1400971) (lf 9371954890327439704108) (lf 1400971) (lf 1400971)) (node (lf 13356277955) (lf 134700106678280) (lf 13356277955) (lf 13356277955)) (lf 2040039) (lf 3506553)) (node (node (lf 10256632915856673923078) (lf 1144037459110920244) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 981897982089117834) (lf 1130507970409906202) (lf 981897982089117834) (lf 981897982089117834)) (lf 958517) (lf 954875280517398604)) (node (node (lf 55528894275619) (lf 125358016593996) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698569923) (lf 1103492972668338246) (lf 14698569923) (lf 14698569923)) (lf 17249018081) (lf 981879282806915112)) (node (node (lf 3691421747) (lf 9150566955237920948296) (lf 3691421747) (lf 3691421747)) (node (lf 15101305045) (lf 882806691967041556) (lf 15101305045) (lf 15101305045)) (lf 3309887) (lf 1144050653250650152)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (node (lf 16577454263) (lf 981896876067078220) (lf 16577454263) (lf 16577454263)) (node (lf 140202699612319) (lf 107764488110112) (lf 140202699612319) (lf 140202699612319)) (lf 3211601)) (node (node (lf 1302667) (lf 14630469684) (lf 1302667) (lf 1302667)) (node (lf 125908377182403) (lf 138003608223752) (lf 125908377182403) (lf 125908377182403)) (lf 7315497005) (lf 327691)) (node (node (lf 14832328853) (lf 8043645207327418089526) (lf 14832328853) (lf 14832328853)) (node (lf 6376005711) (lf 1103475378200330276) (lf 6376005711) (lf 6376005711)) (lf 2039929) (lf 94568200896536)) (node (node (lf 126456052433058) (lf 15033253984) (lf 126456052433058) (lf 126456052433058)) (node (lf 1843413) (lf 101166075904008) (lf 1843413) (lf 1843413)) (lf 3260681) (lf 864791188308672552))) (node (node (node (lf 4630618117) (lf 8486367059599694495788) (lf 4630618117) (lf 4630618117)) (node (lf 69823216672815) (lf 9150566961834990714964) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 891817192172601406) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 5436088337) (lf 954873077803057204) (lf 5436088337) (lf 5436088337)) (node (lf 12027736546106338197510) (lf 137998641659924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007735) (lf 112155286732811)) (node (node (lf 2080595991) (lf 8486529194683838267446) (lf 2080595991) (lf 2080595991)) (node (lf 16040714439) (lf 1130512369530224682) (lf 16040714439) (lf 16040714439)) (lf 1711434936395595868) (lf 125354526933016)) (node (node (lf 3020201997) (lf 918839884214009920) (lf 3020201997) (lf 3020201997)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (lf 3277079) (lf 17046683688))) (node (node (node (lf 22541666230281) (lf 8265096202707324796972) (lf 22541666230281) (lf 22541666230281)) (node (lf 1144019320927797406) (lf 9372063002007264231514) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1892455) (lf 3285391)) (node (node (lf 945853788618653843) (lf 1117009263874179124) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 50033081294923) (lf 134703462531094) (lf 50033081294923) (lf 50033081294923)) (lf 2023651) (lf 14228217940)) (node (node (lf 2885984291) (lf 112163608428616) (lf 2885984291) (lf 2885984291)) (node (lf 15101206673) (lf 1130514569895690302) (lf 15101206673) (lf 15101206673)) (lf 14093884496544902398014) (lf 8412724187497681911832)) (node (node (lf 12819226795) (lf 9150620994035402981440) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956382669815962) (lf 909804095509102604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178801) (lf 116555346772008))) (node (node (node (lf 9887797105876965343236) (lf 9150620983040286703660) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 13624729795) (lf 137999044263944) (lf 13624729795) (lf 13624729795)) (lf 2040009) (lf 3375485)) (node (node (lf 13745439023113) (lf 1144040757645852724) (lf 13745439023113) (lf 13745439023113)) (node (lf 59928820162635) (lf 1103492969715548186) (lf 59928820162635) (lf 59928820162635)) (lf 2023543) (lf 112159515033676)) (node (node (lf 55528894341157) (lf 139651667968076) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734814781461) (lf 1130525565549002822) (lf 46734814781461) (lf 46734814781461)) (lf 17248821441) (lf 94565113888808)) (node (node (lf 12282388627) (lf 9371954905720602493000) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 855768595756695574) (lf 1810645) (lf 1810645)) (lf 3522881) (lf 900814488306352172))))) (node (node (node (node (node (lf 155653) (lf 1026915279751774252) (lf 155653) (lf 155653)) (node (lf 1387172460461588500) (lf 1117002666804592712) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451359) (lf 108863999754262) (lf 69825364451359) (lf 69825364451359)) (lf 3260743)) (node (node (lf 11610988677) (lf 12214255668) (lf 11610988677) (lf 11610988677)) (node (lf 1613893) (lf 138000118136840) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 3506557)) (node (node (lf 12349284500) (lf 109963377180726) (lf 12349284500) (lf 12349284500)) (node (lf 114912724082829) (lf 16845832224) (lf 114912724082829) (lf 114912724082829)) (lf 8523800631) (lf 1026940568519524363)) (node (node (lf 125355399856260) (lf 14227947604) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544308438262509764628) (lf 1130525565817438282) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3252619) (lf 105557411659816))) (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (node (lf 136902151184537) (lf 9150593979034708475980) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690051105) (lf 7010528450110397169700) (lf 53332690051105) (lf 53332690051105)) (lf 3424597)) (node (node (lf 1695919) (lf 16643981364) (lf 1695919) (lf 1695919)) (node (lf 125908377182341) (lf 137998104707084) (lf 125908377182341) (lf 125908377182341)) (lf 13503584176538449985582) (lf 94567328546860)) (node (node (lf 103364428988556) (lf 7822338321638029361206) (lf 103364428988556) (lf 103364428988556)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (lf 2040055) (lf 900803493190074392)) (node (node (lf 10994736874783114616842) (lf 136354743648356) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 2040033) (lf 114361557975048) (lf 2040033) (lf 2040033)) (lf 3293453) (lf 1026920777309929512))) (node (node (node (lf 11074117765) (lf 900814490588217388) (lf 11074117765) (lf 11074117765)) (node (lf 106115691372719) (lf 9371954912317672259668) (lf 106115691372719) (lf 106115691372719)) (node (lf 55531981545509) (lf 999906881764573252) (lf 55531981545509) (lf 55531981545509)) (lf 3424613)) (node (node (lf 1543675923) (lf 954875276826345524) (lf 1543675923) (lf 1543675923)) (node (lf 40136939708425) (lf 1103496267847827476) (lf 40136939708425) (lf 40136939708425)) (lf 1007699) (lf 9329000500)) (node (node (lf 6375858207) (lf 9372062982216054931510) (lf 6375858207) (lf 6375858207)) (node (lf 53331750363153) (lf 1130534359763107882) (lf 53331750363153) (lf 53331750363153)) (lf 2105565) (lf 8265006119719660945432)) (node (node (lf 103365704237196) (lf 954868681233039424) (lf 103365704237196) (lf 103365704237196)) (node (lf 104576584825608357357961242) (lf 693631310174011404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326235) (lf 1008911876090232872))) (node (node (node (lf 79791760605864921497911300) (lf 8265123224305089069100) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 140750441922748) (lf 9372063005305799114848) (lf 140750441922748) (lf 140750441922748)) (lf 1958119) (lf 3506547)) (node (node (lf 14295408787) (lf 119853881704500) (lf 14295408787) (lf 14295408787)) (node (lf 99740291179273090748661770) (lf 138002668584982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859795) (lf 15435874315)) (node (node (lf 1400995) (lf 126457259802696) (lf 1400995) (lf 1400995)) (node (lf 12470404363979179180050) (lf 1103490773510832196) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 9445881521099733975230) (lf 94561490010152)) (node (node (lf 4362461225) (lf 918844282260521032) (lf 4362461225) (lf 4362461225)) (node (lf 6510321749) (lf 7674755338759085572108) (lf 6510321749) (lf 6510321749)) (lf 3391797) (lf 1026943867054456872)))) (node (node (node (node (lf 548875) (lf 100067101294636) (lf 548875) (lf 548875)) (node (lf 1396180759362289686) (lf 8265096220299510841420) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 17114603743) (lf 999903577189629974) (lf 17114603743) (lf 17114603743)) (lf 3195211)) (node (node (lf 139271) (lf 1008906378532012084) (lf 139271) (lf 139271)) (node (lf 55530505183301) (lf 134703328296968) (lf 55530505183301) (lf 55530505183301)) (lf 109412288167125515646877738) (lf 3408255)) (node (node (lf 1270064574955216906) (lf 123157516910646) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 990906280989769924) (lf 134703462531104) (lf 990906280989769924) (lf 990906280989769924)) (lf 16712130743) (lf 139646433312779)) (node (node (lf 15503581347) (lf 125358956118106) (lf 15503581347) (lf 15503581347)) (node (lf 9003002017000365523092) (lf 1130534362313244752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163) (lf 119852807651368))) (node (node (node (lf 1089541) (lf 136350985551916) (lf 1089541) (lf 1089541)) (node (lf 136352328261784) (lf 9371972922318135263308) (lf 136352328261784) (lf 136352328261784)) (node (lf 1585320401323032608) (lf 936849888569327652) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3359067)) (node (node (lf 2214731789) (lf 954868679756480564) (lf 2214731789) (lf 2214731789)) (node (lf 8412670170696942895236) (lf 1103490769752735756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114718383) (lf 918828891312324652)) (node (node (lf 990895282450497676) (lf 8265096208204882935862) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14027448519) (lf 1103492970386636836) (lf 14027448519) (lf 14027448519)) (lf 1040507) (lf 100065759117336)) (node (node (lf 95669055742090) (lf 16643981418) (lf 95669055742090) (lf 95669055742090)) (node (lf 2039961) (lf 5682263784414951669772) (lf 2039961) (lf 2039961)) (lf 3260687) (lf 14227767336))) (node (node (node (lf 13221798021) (lf 8043699245025388494892) (lf 13221798021) (lf 13221798021)) (node (lf 140200686117023) (lf 1117009263874359380) (lf 140200686117023) (lf 140200686117023)) (node (lf 13134604253569890156580) (lf 936859785516154954) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408231)) (node (node (lf 3422773267) (lf 1035940071326974004) (lf 3422773267) (lf 3422773267)) (node (lf 114912455614661) (lf 16844587030) (lf 114912455614661) (lf 114912455614661)) (lf 679987) (lf 1026920777309929483)) (node (node (lf 122058542669978) (lf 119859653066816) (lf 122058542669978) (lf 122058542669978)) (node (lf 14027448525) (lf 138001998348358) (lf 14027448525) (lf 14027448525)) (lf 1810621) (lf 8412616101106624823320)) (node (node (lf 385067) (lf 9371927879724791709760) (lf 385067) (lf 385067)) (node (lf 122610245066907) (lf 7010456379322219577356) (lf 122610245066907) (lf 122610245066907)) (lf 3277089) (lf 981896874993221672))) (node (node (node (lf 614411) (lf 8412724198492798189612) (lf 614411) (lf 614411)) (node (lf 5033730115) (lf 138001997799494) (lf 5033730115) (lf 5033730115)) (lf 1892581) (lf 3424633)) (node (node (lf 954846693886673028) (lf 1035951066443415604) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 927853687049044106) (lf 1130493676758532122) (lf 927853687049044106) (lf 927853687049044106)) (lf 991349) (lf 16643981323)) (node (node (lf 15235113123) (lf 116561923440716) (lf 15235113123) (lf 15235113123)) (node (lf 1794259) (lf 1130525565414785092) (lf 1794259) (lf 1794259)) (lf 17249067233) (lf 900814488306286632)) (node (node (lf 1369129474180087824) (lf 954873079279550536) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 14832853205) (lf 101165002129428) (lf 14832853205) (lf 14832853205)) (lf 3359031) (lf 1117018059967332392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412535047308448284716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802505339063) (lf 9371900864724097204300) (lf 135802505339063) (lf 135802505339063)) (node (lf 17114587355) (lf 8191210137324945391642) (lf 17114587355) (lf 17114587355)) (lf 3457357)) (node (node (lf 1302673) (lf 13422362676) (lf 1302673) (lf 1302673)) (node (lf 125907571876035) (lf 138002265882632) (lf 125907571876035) (lf 125907571876035)) (lf 7315742765) (lf 1008889885857349643)) (node (node (lf 981871590588432522) (lf 136351656640566) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1695823) (lf 138002668584992) (lf 1695823) (lf 1695823)) (lf 2023655) (lf 900803493189976088)) (node (node (lf 15436464290) (lf 139652607492186) (lf 15436464290) (lf 15436464290)) (node (lf 2023647) (lf 101165002031112) (lf 2023647) (lf 2023647)) (lf 3383707) (lf 136347495333928))) (node (node (node (lf 4630585349) (lf 8043645201829859950636) (lf 4630585349) (lf 4630585349)) (node (lf 1564735) (lf 8265123246295321624660) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 999900283755282474) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 139273) (lf 1035933474257109044) (lf 139273) (lf 139273)) (node (lf 12027628456416746422278) (lf 1130525561656688652) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2105553) (lf 1144008871808172043)) (node (node (lf 2214846487) (lf 8412697182392592056374) (lf 2214846487) (lf 2214846487)) (node (lf 14966972619) (lf 138001058709546) (lf 14966972619) (lf 14966972619)) (lf 2056411) (lf 116558433779736)) (node (node (lf 3020251173) (lf 9150485886046581620800) (lf 3020251173) (lf 3020251173)) (node (lf 16711852185) (lf 828743704692031500) (lf 16711852185) (lf 16711852185)) (lf 3162391) (lf 15435874344))) (node (node (node (lf 22541666164741) (lf 9150503889449974857772) (lf 22541666164741) (lf 22541666164741)) (node (lf 1144019871287656622) (lf 9371954915616207143002) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789605) (lf 1071971072872398928) (lf 15369789605) (lf 15369789605)) (lf 3457387)) (node (node (lf 14161191059) (lf 1008922871206674484) (lf 14161191059) (lf 14161191059)) (node (lf 1646789) (lf 16845832214) (lf 1646789) (lf 1646789)) (lf 2007251) (lf 13690830859)) (node (node (lf 10625756950164884619280) (lf 12885770304) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15101206733) (lf 138004682702958) (lf 15101206733) (lf 15101206733)) (lf 69826438225983) (lf 9150503878454858579992)) (node (node (lf 7449468971) (lf 9150593972437638709312) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675162) (lf 8191048000041778364428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309867) (lf 1144026463994478632))) (node (node (node (lf 1663115) (lf 1026915280154820652) (lf 1663115) (lf 1663115)) (node (lf 13624713411) (lf 137998641561608) (lf 13624713411) (lf 13624713411)) (lf 1892553) (lf 3539321)) (node (node (lf 10256632915856606773254) (lf 1117018059967332404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1679437) (lf 1103489671180615706) (lf 1679437) (lf 1679437)) (lf 2040053) (lf 981896874993221643)) (node (node (lf 29140078370853) (lf 126457528238156) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698569875) (lf 1130514570432561222) (lf 14698569875) (lf 14698569875)) (lf 17249018049) (lf 1008900880973791272)) (node (node (lf 3557187619) (lf 8412724213885960978504) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 936849887495585812) (lf 15101305037) (lf 15101305037)) (lf 3350935) (lf 819749693805723692)))) (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (node (lf 1107989974287311026) (lf 9150566957436944203852) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 17114587343) (lf 108863999754272) (lf 17114587343) (lf 17114587343)) (lf 3244369)) (node (node (lf 1433739) (lf 15033172020) (lf 1433739) (lf 1433739)) (node (lf 125907840344261) (lf 134706147213320) (lf 125907840344261) (lf 125907840344261)) (lf 1957999) (lf 1138728)) (node (node (lf 12684845197) (lf 8412580088802280210486) (lf 12684845197) (lf 12684845197)) (node (lf 7449747535) (lf 134702523777060) (lf 7449747535) (lf 7449747535)) (lf 206716307161204) (lf 7379472332187444281368)) (node (node (lf 2751766537) (lf 136354475212896) (lf 2751766537) (lf 2751766537)) (node (lf 1745097) (lf 101166478606344) (lf 1745097) (lf 1745097)) (lf 3293449) (lf 900819985864507432))) (node (node (node (lf 2483200005) (lf 864785693569187884) (lf 2483200005) (lf 2483200005)) (node (lf 69823216672799) (lf 9371927890719907987540) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789603) (lf 936853188446388286) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 663569) (lf 1008916274136809524) (lf 663569) (lf 663569)) (node (lf 15503777987) (lf 1130496974890811412) (lf 15503777987) (lf 15503777987)) (lf 974947) (lf 112159514787892)) (node (node (lf 4228112411) (lf 1026920777712959542) (lf 4228112411) (lf 4228112411)) (node (lf 16040845519) (lf 1130514568553513002) (lf 16040845519) (lf 16040845519)) (lf 2105595) (lf 126454038577176)) (node (node (lf 11068532857727317475340) (lf 9150503900445091135552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52233044189259) (lf 7453151215494289850380) (lf 52233044189259) (lf 52233044189259)) (lf 3490073) (lf 900825483422728232))) (node (node (node (lf 40134926016521) (lf 8412670155297269645356) (lf 40134926016521) (lf 40134926016521)) (node (lf 1581121) (lf 1026943867457142880) (lf 1581121) (lf 1581121)) (lf 1612353545167495266) (lf 3309935)) (node (node (lf 1220629) (lf 1144030862041055284) (lf 1220629) (lf 1220629)) (node (lf 58829979623499) (lf 138001997414422) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 14630469643)) (node (node (lf 1351843) (lf 116561655005256) (lf 1351843) (lf 1351843)) (node (lf 8265082710607389065360) (lf 1103496270666399806) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 140204310388927) (lf 9150593950447406153752)) (node (node (lf 16040452267) (lf 9371981922920320254016) (lf 16040452267) (lf 16040452267)) (node (lf 1810525) (lf 7453250294686092181516) (lf 1810525) (lf 1810525)) (lf 3211569) (lf 1117009263874179112))) (node (node (node (lf 81000834017446539126980612) (lf 9371981911925203976236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14161600707) (lf 16441933832) (lf 14161600707) (lf 14161600707)) (lf 136354878750920) (lf 3391869)) (node (node (lf 18143619768329) (lf 136347495776308) (lf 18143619768329) (lf 18143619768329)) (node (lf 100344827939109294114947140) (lf 1130514567479771162) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523817079) (lf 1144026463994478603)) (node (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (node (lf 12544308438262509879364) (lf 1103512763877933126) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3187075) (lf 1116987273641295912)) (node (node (lf 100067571941522) (lf 1026930673317609544) (lf 100067571941522) (lf 100067571941522)) (node (lf 1810637) (lf 999883785980035094) (lf 1810637) (lf 1810637)) (lf 3547567) (lf 918828887084269612))))) (node (node (node (node (node (lf 548869) (lf 94565113954348) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 1144024264971468872) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 114361557975062) (lf 15101321435) (lf 15101321435)) (lf 3293511)) (node (node (lf 13758472325) (lf 864791188308672564) (lf 13758472325) (lf 13758472325)) (node (lf 46734143692867) (lf 16443179016) (lf 46734143692867) (lf 46734143692867)) (lf 58830516477995) (lf 3539325)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 112713566560397) (lf 138001460477984) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647) (lf 1144034160575987723)) (node (node (lf 1026915284114751620) (lf 136353669906516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916741) (lf 1103512764146368586) (lf 14295916741) (lf 14295916741)) (lf 3260675) (lf 109955995041832))) (node (node (node (lf 1597587) (lf 125355869110316) (lf 1597587) (lf 1597587)) (node (lf 136352328261814) (lf 9371954907919625748556) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 855785095276511268) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 927837191354318986) (lf 17046683700) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8412670172896167502018) (lf 137998104789004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13503584176538181550126) (lf 11543085063)) (node (node (lf 120956615032972) (lf 8265060179407863906358) (lf 120956615032972) (lf 120956615032972)) (node (lf 7449731143) (lf 1130511269615927332) (lf 7449731143) (lf 7449731143)) (lf 2105593) (lf 918817891967991832)) (node (node (lf 10994736874783047434250) (lf 139653278580836) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843353) (lf 122058139484168) (lf 1843353) (lf 1843353)) (lf 3162383) (lf 12885426216))) (node (node (node (lf 13221601413) (lf 9150485875051465343020) (lf 13221601413) (lf 13221601413)) (node (lf 106115691372703) (lf 1026937270387376212) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162274341) (lf 1071964475802632260) (lf 59930162274341) (lf 59930162274341)) (lf 3457381)) (node (node (lf 1812111379) (lf 981896874993221684) (lf 1812111379) (lf 1812111379)) (node (lf 44535120453641) (lf 1130517865612050452) (lf 44535120453641) (lf 44535120453641)) (lf 1007667) (lf 136348770959412)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (node (lf 101553310987325458780586000) (lf 138001461477438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105533) (lf 8412580072309605793816)) (node (node (lf 846771849111306380) (lf 9371900858127027437632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 104576584825608357357895706) (lf 909804095509020684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178785) (lf 1026926274868150312))) (node (node (node (lf 106507) (lf 8412697176895033917484) (lf 106507) (lf 106507)) (node (lf 140750441906360) (lf 1117018059967381604) (lf 140750441906360) (lf 140750441906360)) (lf 16577781959) (lf 3252619)) (node (node (lf 10268876933) (lf 1117012562409111604) (lf 10268876933) (lf 10268876933)) (node (lf 120410416455883) (lf 138003608223766) (lf 120410416455883) (lf 120410416455883)) (lf 1859763) (lf 15436177510)) (node (node (lf 1466531) (lf 13422641224) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 1130512371275055172) (lf 1745107) (lf 1745107)) (lf 9445881521099197104318) (lf 819749693805658152)) (node (node (lf 4362444841) (lf 9150503904843137646664) (lf 4362444841) (lf 4362444841)) (node (lf 6510321741) (lf 8191264172823892541452) (lf 6510321741) (lf 6510321741)) (lf 3424565) (lf 123152416636968)))) (node (node (node (node (lf 286739) (lf 7527091331768779194412) (lf 286739) (lf 286739)) (node (lf 105015777091763) (lf 8412670172889455689804) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202833862863) (lf 855785094605422618) (lf 140202833862863) (lf 140202833862863)) (lf 3244363)) (node (node (lf 647199) (lf 1026920777309929524) (lf 647199) (lf 647199)) (node (lf 55531042054213) (lf 138001863180296) (lf 55531042054213) (lf 55531042054213)) (lf 109412288176132714901618730) (lf 3506559)) (node (node (lf 10404368998033136959498) (lf 125356540198966) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 990906280989769868) (lf 138001997414432) (lf 990906280989769868) (lf 990906280989769868)) (lf 17114783975) (lf 774702701744554008)) (node (node (lf 15503646883) (lf 126458467762266) (lf 15503646883) (lf 15503646883)) (node (lf 1827027) (lf 1130534363252768862) (lf 1827027) (lf 1827027)) (lf 3350935) (lf 123151745187880))) (node (node (node (lf 872488965) (lf 139649520484396) (lf 872488965) (lf 872488965)) (node (lf 12953559213) (lf 1117004865827848268) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1071957877390688292) (lf 15101321425) (lf 15101321425)) (lf 3391835)) (node (node (lf 139277) (lf 981890277923356724) (lf 139277) (lf 139277)) (node (lf 8412670172895966150788) (lf 1130512367516958732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144045712428351662) (lf 981879282806915079)) (node (node (lf 120958896734348) (lf 8412670160794827784246) (lf 120958896734348) (lf 120958896734348)) (node (lf 14966989007) (lf 1130514568150859812) (lf 14966989007) (lf 14966989007)) (lf 1007723) (lf 8264961083723387158552)) (node (node (lf 94569476931722) (lf 17046683754) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101239497) (lf 666609712812425228) (lf 15101239497) (lf 15101239497)) (lf 3293455) (lf 14630469672))) (node (node (node (lf 73735) (lf 8265060173910305767468) (lf 73735) (lf 73735)) (node (lf 140200551833775) (lf 1144030862041235540) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 999910180299456586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359083)) (node (node (lf 5570256915) (lf 112157300195380) (lf 5570256915) (lf 5570256915)) (node (lf 13490512069) (lf 134701180551190) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586) (lf 1116992772475125814)) (node (node (lf 35736342700049) (lf 123158187999296) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027448521) (lf 114361558327376) (lf 14027448521) (lf 14027448521)) (lf 1153058959936684220) (lf 7822338305145354944536)) (node (node (lf 516143) (lf 8412724209487914467392) (lf 516143) (lf 516143)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (lf 3293473) (lf 1008918473160097832))) (node (node (node (lf 1155211) (lf 1008900881645305900) (lf 1155211) (lf 1155211)) (node (lf 5570601027) (lf 134699569741832) (lf 5570601027) (lf 5570601027)) (lf 16711999717) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 123152416636980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 981897982156300426) (lf 1130496975293464602) (lf 981897982156300426) (lf 981897982156300426)) (lf 958565) (lf 16644137080)) (node (node (lf 1351717) (lf 119860458373196) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1103512763743715396) (lf 1728707) (lf 1728707)) (lf 17249067201) (lf 918828887084204072)) (node (node (lf 1369129474180055056) (lf 9150539933640156676168) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 14832853197) (lf 828752501322055700) (lf 14832853197) (lf 14832853197)) (lf 3522871) (lf 1144039658134208552)))) (node (node (node (node (lf 1138821) (lf 819749697295401004) (lf 1138821) (lf 1138821)) (node (lf 16577405111) (lf 8265123241897275113548) (lf 16577405111) (lf 16577405111)) (node (lf 14967070879) (lf 101166075904032) (lf 14967070879) (lf 14967070879)) (lf 3490125)) (node (node (lf 1433745) (lf 13690830900) (lf 1433745) (lf 1433745)) (node (lf 117111747289283) (lf 134704133701640) (lf 117111747289283) (lf 117111747289283)) (lf 7315693645) (lf 94560953106443)) (node (node (lf 10403094669) (lf 139650191573046) (lf 10403094669) (lf 10403094669)) (node (lf 5436465227) (lf 138003608223776) (lf 5436465227) (lf 5436465227)) (lf 16577781943) (lf 1026904284635398168)) (node (node (lf 15436529826) (lf 125359358771296) (lf 15436529826) (lf 15436529826)) (node (lf 2023623) (lf 12348211208) (lf 2023623) (lf 2023623)) (lf 3178761) (lf 139646432870440))) (node (node (node (lf 1409392645) (lf 8265006130714777223212) (lf 1409392645) (lf 1409392645)) (node (lf 69823350956087) (lf 8486484175180238897236) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 1071957877793341482) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 5435957257) (lf 1116998268757737524) (lf 5435957257) (lf 5435957257)) (node (lf 98531217785703672605851654) (lf 137998641578004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17181819088) (lf 425995)) (node (node (lf 4228128799) (lf 8412724203990356328502) (lf 4228128799) (lf 4228128799)) (node (lf 16040714443) (lf 1130507971483648042) (lf 16040714443) (lf 16040714443)) (lf 1007725) (lf 119856968712216)) (node (node (lf 3020251149) (lf 7822338327135587500096) (lf 3020251149) (lf 3020251149)) (node (lf 15101141145) (lf 7010429357724455305228) (lf 15101141145) (lf 15101141145)) (lf 3211543) (lf 868392))) (node (node (node (lf 40133852209157) (lf 9371864818334892130348) (lf 40133852209157) (lf 40133852209157)) (node (lf 1144019871287656606) (lf 1117012562409242714) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369543845) (lf 1071978769453793374) (lf 15369543845) (lf 15369543845)) (lf 3162479)) (node (node (lf 12013756563) (lf 1026937269984591924) (lf 12013756563) (lf 12013756563)) (node (lf 1712329) (lf 138001460477974) (lf 1712329) (lf 1712329)) (lf 2007219) (lf 13691347020)) (node (node (lf 10625756967207516225552) (lf 136352327729216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027432081) (lf 1103490773108179006) (lf 14027432081) (lf 14027432081)) (lf 14093884496544902529118) (lf 8412670144302153367576)) (node (node (lf 7449600047) (lf 1026926275271098432) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029609626) (lf 8781343810401557757964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326251) (lf 981901273039798312))) (node (node (node (lf 1155085) (lf 9150611975841031946284) (lf 1155085) (lf 1155085)) (node (lf 14161584323) (lf 16441851912) (lf 14161584323) (lf 14161584323)) (lf 2040037) (lf 3187075)) (node (node (lf 1253401) (lf 1144039658134208564) (lf 1253401) (lf 1253401)) (node (lf 44535388921925) (lf 1130511268944838682) (lf 44535388921925) (lf 44535388921925)) (lf 2007269) (lf 981896878281670732)) (node (node (lf 55528357437477) (lf 13691076684) (lf 55528357437477) (lf 55528357437477)) (node (lf 1744981) (lf 1103496271203270726) (lf 1744981) (lf 1744981)) (lf 2105569) (lf 1026915279751708712)) (node (node (lf 3557187603) (lf 1008916274808094792) (lf 3557187603) (lf 3557187603)) (node (lf 1843421) (lf 999900282278887444) (lf 1843421) (lf 1843421)) (lf 3408193) (lf 11543150636)))) (node (node (node (node (lf 1204363) (lf 112161729380396) (lf 1204363) (lf 1204363)) (node (lf 106115288719513) (lf 9371927886321861476428) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587295) (lf 114361557975072) (lf 17114587295) (lf 17114587295)) (lf 3277139)) (node (node (lf 1695883) (lf 15301640244) (lf 1695883) (lf 1695883)) (node (lf 125908377247941) (lf 138004682096648) (lf 125908377247941) (lf 125908377247941)) (lf 69826438324327) (lf 9329000488)) (node (node (lf 14832328845) (lf 8412616117599299239990) (lf 14832328845) (lf 14832328845)) (node (lf 5302214727) (lf 101166076616740) (lf 5302214727) (lf 5302214727)) (lf 206716307161204) (lf 8043555118842196099096)) (node (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (node (lf 2040021) (lf 104465953177608) (lf 2040021) (lf 2040021)) (lf 3178765) (lf 918834384642424872))) (node (node (node (lf 4630683653) (lf 9150449846254446313516) (lf 4630683653) (lf 4630683653)) (node (lf 11732696719620923834398) (lf 8412724220483030745172) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007363) (lf 1071961177267748926) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 14026940557) (lf 1035937872303685684) (lf 14026940557) (lf 14026940557)) (node (lf 1035941177416278210) (lf 1130507970007253012) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 974931) (lf 119856096297012)) (node (node (lf 6375596059) (lf 9371972910223507357750) (lf 6375596059) (lf 6375596059)) (node (lf 8781650092566125297862) (lf 1103496269324222506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056413) (lf 10201415704)) (node (node (lf 95119232770189) (lf 8043735284817523802176) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133398278219) (lf 7674512144379207122956) (lf 51133398278219) (lf 51133398278219)) (lf 3195163) (lf 918839882200645672))) (node (node (node (lf 40134926082057) (lf 954857686116761644) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362592289) (lf 9371972933313251541088) (lf 4362592289) (lf 4362592289)) (lf 15504007367) (lf 3342703)) (node (node (lf 46732801155093) (lf 1008926169741606964) (lf 46732801155093) (lf 46732801155093)) (node (lf 58829979639883) (lf 134703730999318) (lf 58829979639883) (lf 58829979639883)) (lf 2056419) (lf 14630871130)) (node (node (lf 11476967587) (lf 119860189937736) (lf 11476967587) (lf 11476967587)) (node (lf 1728595) (lf 1130517868430622782) (lf 1728595) (lf 1728595)) (lf 140203773386943) (lf 9150611964845915668504)) (node (node (lf 1564847) (lf 1116998268758081600) (lf 1564847) (lf 1564847)) (node (lf 6510321755) (lf 855785093665898508) (lf 6510321755) (lf 6510321755)) (lf 3244337) (lf 1144030862041055272))) (node (node (node (lf 11611021453) (lf 1116987273641803820) (lf 11611021453) (lf 11611021453)) (node (lf 15235342531) (lf 16844587016) (lf 15235342531) (lf 15235342531)) (lf 61030211084363) (lf 3416479)) (node (node (lf 18143619751945) (lf 139646433312820) (lf 18143619751945) (lf 18143619751945)) (node (lf 100344827939109294114897932) (lf 1130534358689366042) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8121147495) (lf 981901273039798283)) (node (node (lf 94569074278532) (lf 123159530176596) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544308438262509879316) (lf 1130534361642156102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195139) (lf 1144008871808172072)) (node (node (lf 1387172460461703204) (lf 9150611991234194735176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 12348293142) (lf 1826911) (lf 1826911)) (lf 3162439) (lf 954857684640104492))))) (node (node (node (node (node (lf 548871) (lf 1116987273641361452) (lf 548871) (lf 548871)) (node (lf 1396180759832092722) (lf 9372062992111659581512) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 140202833862875) (lf 122058139484182) (lf 140202833862875) (lf 140202833862875)) (lf 3342663)) (node (node (lf 13758734477) (lf 918834384642424884) (lf 13758734477) (lf 13758734477)) (node (lf 55531042021443) (lf 16845832200) (lf 55531042021443) (lf 55531042021443)) (lf 109412288176133265261609034) (lf 3359103)) (node (node (lf 1270031589404983306) (lf 116560447045686) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 114912724033677) (lf 134703328296992) (lf 114912724033677) (lf 114912724033677)) (lf 17114800375) (lf 125351439925259)) (node (node (lf 125355869642884) (lf 139652204838996) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916693) (lf 1130534361910591562) (lf 14295916693) (lf 14295916693)) (lf 3285391) (lf 112155286732840))) (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (node (lf 136351858475160) (lf 1026932872340865100) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457348688) (lf 882806693040783396) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490133)) (node (node (lf 1187857) (lf 900825483422728244) (lf 1187857) (lf 1187857)) (node (lf 7822338331541218279556) (lf 1130496974353940492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114718439) (lf 11543085067)) (node (node (lf 120958896783508) (lf 918834386655871030) (lf 120958896783508) (lf 120958896783508)) (node (lf 7449862223) (lf 1103490771363348516) (lf 7449862223) (lf 7449862223)) (lf 2039993) (lf 1026904284635496472)) (node (node (lf 783720904639398026) (lf 136354877866086) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 2040009) (lf 130854232637448) (lf 2040009) (lf 2040009)) (lf 3211535) (lf 13422362664))) (node (node (node (lf 11074183301) (lf 9371846803936382615596) (lf 11074183301) (lf 11074183301)) (node (lf 140200686117047) (lf 9150611997831264501844) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604257418382426180) (lf 936857586492899398) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506533)) (node (node (lf 5570207763) (lf 1008918473160097844) (lf 5570207763) (lf 5570207763)) (node (lf 44535120437257) (lf 1130534358286712852) (lf 44535120437257) (lf 44535120437257)) (lf 811091) (lf 139646432870411)) (node (node (lf 14966579355) (lf 112163071557696) (lf 14966579355) (lf 14966579355)) (node (lf 12396576851988690042896) (lf 134703329247300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007261) (lf 7527172385566955733016)) (node (node (lf 103365704188044) (lf 8265123235300205346880) (lf 103365704188044) (lf 103365704188044)) (node (lf 104576584816600607743361050) (lf 693631310576697356) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211553) (lf 105560230330408))) (node (node (node (lf 221195) (lf 981879283881033772) (lf 221195) (lf 221195)) (node (lf 1597507) (lf 1144039658134257764) (lf 1597507) (lf 1597507)) (lf 1892551) (lf 3375481)) (node (node (lf 14295441557) (lf 1144034160575987764) (lf 14295441557) (lf 14295441557)) (node (lf 120410282221763) (lf 138004682096662) (lf 120410282221763) (lf 120410282221763)) (lf 1728691) (lf 868363)) (node (node (lf 1859747) (lf 136352864600136) (lf 1859747) (lf 1859747)) (node (lf 14698586323) (lf 1103496271069052996) (lf 14698586323) (lf 14698586323)) (lf 17249067257) (lf 11543085096)) (node (node (lf 11215908652483279650832) (lf 9371864833728054919240) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6241820749) (lf 8781559983183671934988) (lf 6241820749) (lf 6241820749)) (lf 3473717) (lf 1144037459110920232)))) (node (node (node (node (lf 548883) (lf 7822239236948668891180) (lf 548883) (lf 548883)) (node (lf 12416639155) (lf 954875278302806092) (lf 12416639155) (lf 12416639155)) (node (lf 140202833862815) (lf 999900282681540634) (lf 140202833862815) (lf 140202833862815)) (lf 3260747)) (node (node (lf 81605370723245044590002182) (lf 1035927976698888244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 55531042086981) (lf 134703462531080) (lf 55531042086981) (lf 55531042086981)) (lf 7315742821) (lf 10200743947)) (node (node (lf 14698143899) (lf 126456051843126) (lf 14698143899) (lf 14698143899)) (node (lf 990904631520952460) (lf 138002265882656) (lf 990904631520952460) (lf 990904631520952460)) (lf 2089207) (lf 83566373699608)) (node (node (lf 15503646895) (lf 14630600794) (lf 15503646895) (lf 15503646895)) (node (lf 1728711) (lf 666609712007053320) (lf 1728711) (lf 1728711)) (lf 3514795) (lf 126450682724392))) (node (node (node (lf 1409359877) (lf 7379562415175108132908) (lf 1409359877) (lf 1409359877)) (node (lf 1581245) (lf 1144026463994724428) (lf 1581245) (lf 1581245)) (node (lf 1153045214564942032) (lf 855785095679164458) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440987)) (node (node (lf 5435957261) (lf 1008911876090232884) (lf 5435957261) (lf 5435957261)) (node (lf 8412670172896167501956) (lf 1103492968776024076) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2105583) (lf 94567328989228)) (node (node (lf 1302559) (lf 954863183674900534) (lf 1302559) (lf 1302559)) (node (lf 16040730831) (lf 1103496268921569316) (lf 16040730831) (lf 16040730831)) (lf 1007707) (lf 109961363914776)) (node (node (lf 95668988559498) (lf 139654620758136) (lf 95668988559498) (lf 95668988559498)) (node (lf 16711950549) (lf 6051198665889813790732) (lf 16711950549) (lf 16711950549)) (lf 3326223) (lf 15033172008))) (node (node (node (lf 188423) (lf 8412634126500250615852) (lf 188423) (lf 188423)) (node (lf 140200551833759) (lf 9372062998708729348180) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134604257418382180388) (lf 1071967774337515594) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391851)) (node (node (lf 10403094675) (lf 1117004865827602484) (lf 10403094675) (lf 10403094675)) (node (lf 14027399367) (lf 137999715434518) (lf 14027399367) (lf 14027399367)) (lf 2023669) (lf 12885426187)) (node (node (lf 53330676293657) (lf 125357211287616) (lf 53330676293657) (lf 53330676293657)) (node (lf 15101206735) (lf 138002669437008) (lf 15101206735) (lf 15101206735)) (lf 2089087) (lf 8412634115505134338072)) (node (node (lf 909359) (lf 8486511185782886891584) (lf 909359) (lf 909359)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (lf 3195179) (lf 1026932871938015272))) (node (node (node (lf 1269899) (lf 9150593961442522431532) (lf 1269899) (lf 1269899)) (node (lf 5033746499) (lf 137998104625160) (lf 5033746499) (lf 5033746499)) (lf 15504023753) (lf 3473785)) (node (node (lf 10256524826167014998022) (lf 1117015860944044084) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 981896882577490058) (lf 138001058578458) (lf 981896882577490058) (lf 981896882577490058)) (lf 958549) (lf 17046683659)) (node (node (lf 29139809902627) (lf 123158993305676) (lf 29139809902627) (lf 29139809902627)) (node (lf 1728659) (lf 1130534361507938372) (lf 1728659) (lf 1728659)) (lf 2105593) (lf 954857684640038952)) (node (node (lf 1466419) (lf 9371900862525073948744) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 855785094202769428) (lf 1810651) (lf 1810651)) (lf 3277119) (lf 139646433312808)))) (node (node (node (node (lf 1204357) (lf 9371765739143089799212) (lf 1204357) (lf 1204357)) (node (lf 12819292339) (lf 8412697194487219961932) (lf 12819292339) (lf 12819292339)) (node (lf 140202699612367) (lf 101166478606368) (lf 140202699612367) (lf 140202699612367)) (lf 3178833)) (node (node (lf 1695889) (lf 14227767348) (lf 1695889) (lf 1695889)) (node (lf 125907840311491) (lf 138002668584968) (lf 125907840311491) (lf 125907840311491)) (lf 7315693613) (lf 94567328481320)) (node (node (lf 12684845205) (lf 7822284278442500816950) (lf 12684845205) (lf 12684845205)) (node (lf 5436465223) (lf 138004682096672) (lf 5436465223) (lf 5436465223)) (lf 2023607) (lf 774702702281457688)) (node (node (lf 15436529838) (lf 126458870415456) (lf 15436529838) (lf 15436529838)) (node (lf 135254830104774) (lf 12348293128) (lf 135254830104774) (lf 135254830104774)) (lf 3227913) (lf 12214255656))) (node (node (node (lf 2483134469) (lf 8412580083304722071596) (lf 2483134469) (lf 2483134469)) (node (lf 69823350956063) (lf 981901274113589332) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 882809992917844030) (lf 7181492323) (lf 7181492323)) (lf 3408225)) (node (node (lf 270353) (lf 918844280247222324) (lf 270353) (lf 270353)) (node (lf 12027736546106405347334) (lf 1130488178797658132) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 958547) (lf 109955995041803)) (node (node (lf 6375612447) (lf 1008906379203444790) (lf 6375612447) (lf 6375612447)) (node (lf 14966972615) (lf 1130511270018580522) (lf 14966972615) (lf 14966972615)) (lf 893021) (lf 123155503644696)) (node (node (lf 24741897609229) (lf 8412634137495366893632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117015867118911640) (lf 7231790286609372577804) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3227927) (lf 16643981352))) (node (node (node (lf 40134925950981) (lf 8043735273822407524396) (lf 40134925950981) (lf 40134925950981)) (node (lf 1144019871287591070) (lf 1144034160576118874) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1099004218327990436) (lf 3244399)) (node (node (lf 14161240211) (lf 1035944469373550644) (lf 14161240211) (lf 14161240211)) (node (lf 1663051) (lf 134703328296982) (lf 1663051) (lf 1663051)) (lf 2056439) (lf 14227767307)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (node (lf 14027399313) (lf 1130512370872401982) (lf 14027399313) (lf 14027399313)) (lf 14093884496544902529086) (lf 9150566928849641881624)) (node (node (lf 1433771) (lf 1035933474525855808) (lf 1433771) (lf 1433771)) (node (lf 9224362949183415074970) (lf 101164465258508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391789) (lf 1026937269984591912))) (node (node (node (lf 9887652990688889487364) (lf 9371972904725949218860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15235326147) (lf 16844505096) (lf 15235326147) (lf 15235326147)) (lf 1876169) (lf 3219847)) (node (node (lf 18143619768341) (lf 1117019159478976564) (lf 18143619768341) (lf 18143619768341)) (node (lf 51132727140427) (lf 1130512368456482842) (lf 51132727140427) (lf 51132727140427)) (lf 2007253) (lf 1008918476045942860)) (node (node (lf 55528894308389) (lf 136353133035596) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132995625029) (lf 1130517868967493702) (lf 51132995625029) (lf 51132995625029)) (lf 2105537) (lf 1035922479140667432)) (node (node (lf 12282388643) (lf 9150593976835685220424) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 1071957876316946452) (lf 14832804045) (lf 14832804045)) (lf 3440961) (lf 864785690750517292)))) (node (node (node (node (lf 1335435) (lf 116559775957036) (lf 1335435) (lf 1335435)) (node (lf 136902151184567) (lf 8412724216084984234060) (lf 136902151184567) (lf 136902151184567)) (node (lf 9371954918371161129118) (lf 130854232637472) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375445)) (node (node (lf 1433759) (lf 15435874356) (lf 1433759) (lf 1433759)) (node (lf 117111747289221) (lf 1103463281961631756) (lf 117111747289221) (lf 117111747289221)) (lf 69826438324303) (lf 136348770959400)) (node (node (lf 12684796045) (lf 9150485880549023481910) (lf 12684796045) (lf 12684796045)) (node (lf 6375989323) (lf 138001058660388) (lf 6375989323) (lf 6375989323)) (lf 206716307161204) (lf 8412490000317058220056)) (node (node (lf 10994466657705893576714) (lf 126459138850916) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1745049) (lf 107764488110088) (lf 1745049) (lf 1745049)) (lf 3195149) (lf 954863182198259752))) (node (node (node (lf 4630814725) (lf 7822320301741961707564) (lf 4630814725) (lf 4630814725)) (node (lf 96114251527134608588390430) (lf 1008922871877861460) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 13959831692) (lf 1117002666804314164) (lf 13959831692) (lf 13959831692)) (node (lf 1646665) (lf 1103489670777962516) (lf 1646665) (lf 1646665)) (lf 974899) (lf 123154631229492)) (node (node (lf 4228112407) (lf 9371981917422762115126) (lf 4228112407) (lf 4228112407)) (node (lf 1712209) (lf 1130517867088445482) (lf 1712209) (lf 1712209)) (lf 2056381) (lf 136349643374616)) (node (node (lf 103365704237220) (lf 8265096213702441074752) (lf 103365704237220) (lf 103365704237220)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (lf 3244315) (lf 954868679756480552))) (node (node (node (lf 79790579942186610048679940) (lf 9150539918246993887276) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 175926223028256) (lf 9150621011627589025888) (lf 175926223028256) (lf 175926223028256)) (lf 1892579) (lf 3482023)) (node (node (lf 10182981044251920580612) (lf 1026940568519524404) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 58829979607107) (lf 138002265882646) (lf 58829979607107) (lf 58829979607107)) (lf 2056403) (lf 15033524320)) (node (node (lf 12013838499) (lf 123158724870216) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 1130525565012131902) (lf 6107603027) (lf 6107603027)) (lf 9445881521099734106334) (lf 9371972893730832941080)) (node (node (lf 1958063) (lf 9372062987713613070400) (lf 1958063) (lf 1958063)) (node (lf 6241869909) (lf 936849886958714892) (lf 6241869909) (lf 6241869909)) (lf 3309873) (lf 1008926169741606952))) (node (node (node (lf 13758505101) (lf 1144008871808679980) (lf 13758505101) (lf 13758505101)) (node (lf 15235375299) (lf 134701180551176) (lf 15235375299) (lf 15235375299)) (lf 59930565173323) (lf 3441021)) (node (node (lf 1261025489527668744) (lf 1144050653250650164) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 114912724082885) (lf 137999715434528) (lf 114912724082885) (lf 114912724082885)) (lf 8121147447) (lf 981901276328181844)) (node (node (lf 125355869642914) (lf 125358553464916) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544308434414017740820) (lf 1103496271471706186) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3219847) (lf 100059182432296)) (node (node (lf 1387172460461703188) (lf 9150620998433449492552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034767) (lf 101166075904022) (lf 53332690034767) (lf 53332690034767)) (lf 3211591) (lf 981879282806980652))))))
set_option maxRecDepth 524288 in
private def p21881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c2564cff828a049a67ec1e109ae14c426f80a1029233ee2568461072d33e625683130bbd33de19484b4994714ec6514cf58a662cec6448b3899e714cc1768aad05e600b403c4cf18b9233be332859699db14cc5498c89152133ae02780ee99d303ec0a84583809e160a673c0b3015a16cc2688a6e99c3028412c4aad8a6601cc64482ed155a0c0c5bb4cdf816e02cc53e459f8cee167a633c4cd0a72319c3304cd78cee173a667c5a50cea1672663c0ad037207a2268c32909a13316190832516e51636303808f0b1a16ba65fc5a9011d2cce134808f056a16a4569c6650c0113460368533199d061e01181ae800f001c63a818709a22ccc12a800709a2077429f853b0a6201a4132825304ae08140978149028a2b4a5a8c07703ce2c962cf86770bb52c0e0398329014913460ee853f0a7a14c41088ce104b1001e0ee800702b613440ee82550a7e14ec2988b25025e05240a2826504a608145814b2d965a023a594cb29011d2cc633285b6960701b46728b02965b16dc33285a896072c4c569cad3150e013c0e780b316062bbc59680fb01922ca62d5846501d92c960ee853f0a7614c465c4583811e16a42c185b701e5177e04785ad03d6162e2c585de9627019c0348aec8b6702ec0598a9682af056c021817c800f077429f853b0a62001c594408b8cea16ca003c00703ba01b46728255025e05240a2815700d2074c589808b032208445924b13959e2bac57f8b31016e0c9c3bb80fb15011dde0278cde8aff013c01880b101f615ee02f808f198a1652045c25503ba01b4672800702ae05640a28149025e028429f81bf036613442bd806d0a66022c05b80bb0afe2c4c6678b0e8af7074c03487770bb215ec2d28b2d95a62d440278327011d1dde0e981e88d5b0774268c2110321055e0ee819104222cca003c53f03ba01b467281bf04aa14cc00c8023004e33542688b5301260284097814901120bc417986ad004633540ab853f03ba33940df806903a61ddc0278b2d000d170632c85c0965b066c0d98a930aff074c03485330642120c43381a10b9e15fc2d3808f016e2ba41df8b14800f2bac57f8b31165a032405b800696a714fc0ee853b0a622ca612b825904220992592c19b150d1dde29f81dd19ca06fc298877704b208445694777804633540138533014205241788acf15922b7c57281b309060efc43346ad96a62b42268c53f03ba01b467281bf04aa1ab40c68cbf0eee009c00c806d0a7613742688791096a02f4044835106960c1c15e87c908ae2c940bc87e8964b2c9454082c3165132fe29887b9093a1eca3bbc5310ef21df424e87768d5b008c66a8027003214fc0ee806d19ca06fc299853104a632fc12c825b01120284097814905e60bc466b8ad115962b945678ac915be073c03480b7064e0efc0d986ad198d335e0278b5319ae074c0348b2d161e2e0c0d980b7064e331a66bc4830f692d4e5808aed16822cec05b81cf00ce0324003c327077e001a12ac53f16a6335c036825503ba06fc672c163035d09560ee815b04aa0642671c13901d933860a2812899af31d45a94cc98cee16f263ac53f0386071c03881d916df05740d7458785e614cc2988c89060a0c0c5be8b6f1716014418b82690582161c5c68333083e108463a460f8cea17f22c3c31700a204f4084c08f0b52160c30082b2800f04242de85c10afe161c2d3860f011e001c1704b5396a6061c5a181dd162e2a7402680b71992072c0348cd7029205145c68ae715fa330c07d8cdf819233760478cdb8b5233662c185b701dd335e298821104b133560a28cb299a714fc29e812699a316cc33a85948b8f171c2d8c6770b61061e0388186999f0c0c1764c7f80e631fa666cc89072d332e345864f8cfa193a0c3c1d9035505fe0bf8019030d33260998ae6998f079c04785d9198b19d42d24cc38a660c8c18f8cc196fa32245c34cbf8a62024c04a8258997b077465dc15b032132e61328256996f13ec6528556996b009c0be45938d0e164c33cc6790a7132ce2998cb180de044a62ec4fb18b909561088b5284a7095404f8252995f14c40f084ad195b028412b45ed8ad2129c2b045918b2217b2655c16502ce13a2647c22f07f6323a2c7c58f0ce132963438593194932a603f8310994f13f428d4c9789f6325a2f1c67d0bc53296333851a99470cfc25a4ca183ee00a264fc1610051327602181808ab3140c2ac4c9b829e097a2f5c6890bd5326621386210cfa18da64bc52b0ab132561fc854c990707fc2f2c5391906179215dc2bb0501188e3368622992714c428385608b77163c2dd461f8c3e18ae344862a992319b42f24c8f80fe04a2646c22f0a99069e0ec81a69917109c335866d0c7131ce13c8c72991301cc198827905e1321e298856d0b7308b42a644658cb216e222ec2bd08ba1194274409d813a00a2642c5390c86320e336867e82c3057c0b084e8990301cc54c8c7f86660bc263ec33b014931ee1f9830c98f30fcc1884c778a6226b263ac2b3068a17f433a861698e701cc19882e898e32a4c1df8a9885970cac1658c6f84e20af2636c3fb04621532635c4df09a608bc634c3fb0a99319e344867898cb13ac28e844918c719a4320c67d0c8131861f9854c98bf0f741e14c5d8a3a155c62dc66718b31a24343452189d6148262bc4eb09fe147a28dc4eb0a35) (ReplayFast.packedGroup 6 0x2c062988d0109ae137c57fc339072d2bee299807305da0d540524af58b5233bc0314aeb956613445c4409999be02622d7c5af011d2b9657283bf15bd2b3e67a83211685177e11085de957314cc66045df966a074c5b045dd85e60bb2077c0f901dd0b7e02680fb01dd090602c8afb15f908860e88d08834b135c26f8396834708140c841578a623442008c1d1001e004408682df0349026666981a30d0e001c58a815704422c4c097804d0a7e14c429d8b171572023c2d48b0104c619944ab89530c02120c04c41a382ae2c5c026822102ae001c3438b15160a2c4c09781a31602120c55c808f0b52199430080990481165e133827315ea0aca04ccab9014202640268533093a2c3c64482f1161a099c13982b505862c22120c15704421a1c589812f009a023c2d586590bde090410286870a7e14c46788aff037e06cc41641a396262c0409781a30b9e19dc2d38ab9011d068e0d181e50f6900360d2800d020d055e1108687162604bc04f804d0a7e14ec6698007096a098c58a8157036206fc0e1815b09a2064c0c88467040a0ffc04785df0b5209743328af115aa16dc0cfc0fb033d0ffe6628b7d063a2e1a0abc68707fe03ec56a8ad116de165c0d981568b2f06d45b743ff8d0e0ffc02680310336017c2cb86650bba07a40f681b316690ffe110812f009a2dac56783ff15d52dae04f8b6a95471694047415781f62a8c0ab8ace96df097440c4b6b82b6064c235817e962b072c0e68b3495b706c40f44ab98a660c841928c76954b33bc2ee43ff80ce03240838cd90b7d08860a386870442173466183fe8b9b14cc26b84df00d201ac6668b3a87ff1a1c0a38145025e01341ff8b35160202c455285cd011d2a9634380a1013e135c29884df03aa33ec5a145cd95b61a1c58080fb15710ffe56d8145025e013466f8b150b9a03ec5828aa503a200b404785a50cea167403b81b1036e0ffc57f4b1599be072c097804d011e2ae66798adb025e013458a85a8954b2a9408a8ab887ff056c1ff817c962b19942db80f084431a1c56d8147028a04bc0268b5f162a2d04058806903a2088404785a50cea171412e8b6e84431a1c0a38b4100d22b6c58a80fb014202642998d15170632241788b7904e60c5c5b58b8900660b0c2688ab3036a088268ac0a1013e14c418e832116f22e34688c4690959330e1938cd3198534260ea8b4283db09740f64cf3840a051c04f84d709be34440cb4cf1813e32ea56dc14715ca2b6c0a28ad50d0e2b440e88acb016204bc0268069011e16b431a865b020a0164050809f013214cc6698ae709062b7c178802719e211640c94cf18aa61292672c0870389334e050809f0a623402667c327198531de5878c891619317602680fb01e12dbe0978ce895b714cc18f832315be322456d45d38c6a174a577c07116dd2ba60bf8183156f05740e146078be6181a55acccf011d06f602181bd02ba05f2356c5a7011d1a1e0388d1e8b9b03e4577415199e205422e4c15b0d59168e07d85c884430134054807700c2078e67785a0833f0324076415580d2067a02cc5cd07fe056c0c18059013e11ac0c940598b4617343da8d07156e31dc29f853d1966033c09681bd018201640aa821d0442254c07a81b1040a013410880b303c61a1c5658b01160a01a409f80ed1a2a068a343c5f10cce1a2434384eb0a52097456a8b3518ba325c09980ed00d20c9c59645f189d634722e6cab70b4601bc29f8d1f037d168e55b8d070f6a01640aa821d105207944a943ff8a7e14f411fc047008604b2110cd0700b22adc0aa82211355055627084d70206341410d4059809a2adc0378d07040a1ed4299853115d2096c55a809f014204bc0a2814719ca1cf402c8cd314ae1c2c2d180fb15aa2b9456881d1047e17c431a85ad0b9a023c1ff81548b4701340378b05162a2c040e8823f0be218d42d685a3011e0c6418f832319e62c3a669c145028e028404f84d70a62137c6698b05162a154c67d8b1699a705140a380a1013e135c29884df01f62b54572855319f62b9a55acab7156a1cf22e4c04d016204cc0a880ed1662172255accb3019e342455a8aef81fa2b2a574cab71a0e138426b85311a4e086c0a281dd04ad2b262358182956f2adc5748a79159203ec39e4ab799a62adc0808aee9a4f149c1154d258ba618d42d14d238cd617da669c0db19a5348610882629a3f058c0eb81ae95eb0b0c57a451d8a3a346629c86690cfa19ea68bc15119b21722688c467072d341e6838d1112a608cc29f853b04c5147e275851e8b1f163c3134d079a0e2b545788b451a3e2af468c8d170e7934665a28d1f157a0eac68c82249a3f14cc4c78c77019e32cc0a38b5f0802266408083a3044d34665a288a109e22c1407b8d1f0e79341e6838d1919a5347e299898f18ee088c68f89aa9a0f34146838aee9a3f347433386890d0e325c20083a51331347627d851c9a371a2c316c67d0c593466298814504b207840034d1781ee2c1268acb310ba119ae336866a9a2716b4047451f8a3e0d7c1ef866906fa188633e86209a2331dc11a89109a1f0d4c25a4d0d96b20c845b04d0b828a0962684c0fb01f22ae267ec6890d0e325a57dcaed09062bea65cc0071a0e14fc298853b03c233f465c4c7198e229e2683c211000e0784298825901423402682c0cf19a9340e08081269a03)) (q (ReplayFast.packedGroup 6 0x1340778b7315be2b0459d80f900d20d140478ccf07222e0a1a2c04d19b503be0d28687048214cc03780990226033c0608cdf0442013403580ef011e0ffc18f832107222e32077c00d00b21a1c1a2804d0b5219942db80ef090614a2077c5a90cca16dc02680ee893f069400680590d0e337c1df8221048214cc03780990226033c06082b107fe003402c804d093e01ac04785a90cca16dc1a28551090603be0778ac68aa30134294c0ef15750d161a28ae6893f013459d8adf158201a407c8cdc834b069459b4485827e04d45654241801a09021dfc13f15ce2b7c1a2c48315a10bde0778ac4833f183c2ca4187801a02642998af1166a033603781870225032e0478b050b490046026806b0b1a2dba006ccdf001a0334003400d8196003429f85330a6214ec0668011131e264c24f8263162e042e12e894a8023032c06680110a66343412a8c89064a0bda066c0cb06262cda065c0cb000e032c00880990a62078412c80cd039612c4102806715c6032409c8582819b00442588687167d032e2c38067009a1a1c58a810a802300441898317062a0d12008c33f0a7612d455680990a6200440f08259166e08445594011955a0034033804d0a6614a42988687166e2c5419d833506720efc5358b7316f22d5c59c808f0b4e263c4c98677090212142a885bd0b9e182c008810d05c20334065819e955b0cfc29d84b5166e0cfc29d8aad09692ae61fe839695670ce45a54aad89be135c158833b072d161e09d813915a90efe09d813d16bd069619c833b03490bde082853f0a7a0ffc57d8b768217023c2d386770b7a003408542ed8cee182a16ec07305d9067e17b8c66801b337c29882dd001a07746808006801b0efc0cf800d07222d5a1dfc19f0a6614c404c82dd083e00341df8b37000e161a2fec08f0b4a16a433a86650b2a180403080050565161e2168b5c877f14cc0cf853101320b7420f8421001a328c1628317009a161c0f083bf0566099c13785ef16b1161e18b8531095a11642c345ef8a66177603982f08b0f0adc1dfc5fd0cea185c1a442dd833e14ec196833b09690b6624e8972801b337c0cf80990a7e14cc29883bf033a003416b807319120ccc176841f05b20b741a28aad15662c3403a81b51572127c0e1882c868b14c418d85ef15710b7616c819f0a62003419983bf03a20c942f780730a66067c199809905da019c082853f0a7a161c09442d98a66067c2988099001a0ccc20f842100e60bc4139826705da0bcc64483bf03a204ec033804d011e16942d486750cca167430b860105b22d9401982dd155a06d403d42dd858e0d1216cc04d159e0acc161842d16d100360cf800d0bba0b64587415783be055a16cc19f001a1774299853101320c4c20f8321062a0b6416e897515660d4c5c54ab383be2aca586c2330a7e14ec5868263160309744a94ab38a6212b41a9846116ed1776158831d062e17741ff400d877e074409d819f00ce013404785a70cee16f42e78ab316020034587c39116e52c06559819f16022c3c59bc5310bdd2c3e1c88b7c96030cdc19d8b7c95670efc0e880670276013404785a90cca18042d386770b9e16f40cf80990a6614c4559800d161e107c59b8b0105652cde162842d17012c062de8b00961f0efc0e880670276013404785a70cee16f42e78ab3001a126c0cf832d19462e02580c067160100360e8813b00ce0032580c00f020d2ace0cf853116022acc5c34b01877e0744033813b009a023c2d486650c02169c33b85cf0b7a067c04c85330a62004458080a303be107c15982c5161d2c061df81d100ce04ec026808f0b52199430085a70cee173c2de819f00222b3c04c804d0a6614c4580841f057211642568b0f885a2e2a580c32d06762e2a567c04d161d0efe09d819f00ce2b3c03983bf1a3e0b5c082853f0a7a33d418b8b3f15f7134409443bf80e6347c299853101320ccc20f842100e60bc4139826705da0bcc16b804d19ea2cdc1df82c30bfa180433a86650c2e16a41a2808f167e072457d8220959f067c5758b0116860c943438ace96872c040ea813b033e019c026808f0b521994300868716762d0c1c88b3896871a1c026826f16860efe04c804d0a6614c420f82b3058a0efa5a1c32d167e2c3e16282b29603067c575868716852bae2988ab3867617be0ef8d008bbb12c45c043bf885a2cfa0cfcb01033e177458785ef1566019c09d83be956702a405a8aea877f2e340e9853319122de41928073009a023c2d286750b3a328c5c484d106520efc5594b0f833e17740398d1f168117760598b01033e2e0c2ee85ef800e2d7a2eecb01033e2e341908067009a04ec0ea808f0b4e19dc2de85cf0d0e2d04006c48300190efe0da85dd0479067e299819f1912069212ac25516c108f6016807a833f0efc0cf823d03ba2d6211ec3bf033e07245808b87199e04f4033804d0aa602cc04785ab0cb217bc11e45ad811e16b431a865b0949067e58083bf170e1a1c59d81d3199e04f4033804d033e02cc047419f96020efc3438b3b027a026402685310b5219942db819f0b5619642f78b8703a604f42a9823d847a09745874ae58a7612d20cfcb5904b20814572819f161d2bee19a8afa96df0c54026826f16dd31de0268b6f858a0ad25b5c0a5161301f40e34b0183be2c0257acaf5011d2c1633a8617068d) (q (ReplayFast.packedGroup 6 0x2e062b9854c87e30fc42a64b7389e62dca5bec27905792de631e865096ef021c0e342af8402132422642a5854a006c1574b738ade15325b7c0bd01112da6022830504e60a9a5b2c6270bd92d8620083dd08512bc62478af096bf18843208447098e0dea5aec36707152d6628b8396841307c411a820896af0a7422b4b53880a0f4a5a8c5750a992d2e575862e9687145c10d4b3f8c6e109a1e2c401078918e657586389673189c338851a966f076412b4b358cd2146a598c5770a992c5e074838a962b10ec21c802896270df406d812c961f0dac1e94b0d86a610ba571c3df15c52c1625584a9014a0d642174b018956029257ecd2304bd2bee29c84b90a352bde209856295e301ac0348ae695d719ac28d4ae7886a122a571c35f078d2b7e0ec8d0a95ab01ac190863a95a3005c0be4acf8a960c2a2ffc2dd0bba09cc63c413d808e060a09dc13b027204f209dc13b17f20504609413b827e04ec0a18bfa827b04f409d8c0a8b3f167c2ff419f856a067c0314acb81161672563c4f503052b1601982c3056a2b060cf8060957b104455dc36b07a12ad628785609567097409a8150955b0dac1f4840507a115c62b8854c954709f413d84e8953b0fcc1854a9984ee0a9a54bc32b05792a4e1fc8128952312a42af42cd859a0af2546c4f502fd2a261ee85bc950f028c1ad4a838ada1582540c3f70a9929de0a48a7694fb09a41594a798462071253bc1e118f929ce013818294df33ac232858494d70cac1ad46898aba12b2342c02705511a0634082508d0712cc2a6468183c2157a33fc50f0abd19f6642844c8cf718ac1e0467784b6094233ac0bd060e0222336cb3119d51996668805e8cc717e412f427784ee09d427445ab80be33442d546618ad6143c205855e8cbf17b431a84268cb702b401b81b90cb5197630a85ec8cb701945a8409980ca0262008c31d002115fe099857e8b9b0ff42e641ed839a07b216fc13305bd196618b8c76847b019411e4655801a31c2329c04702f919362958cb68ab314ac2ac46458a663202031c04d00c5017e026805e80c30134030448d8a5a1232245c52d091512262968488890f14b424343c58a5e0f121e0c52f0781112e276844a889b13b4226410780ce041a03dc06500f5068603481a0821b019c08642b580a20ad203bc06500ed0b8e03582e28567014415942b980a20ae215bc051056d03ce02780f281e3013c07840ed809e03b2170c06b05c101e60328078840313c410041ff89e207fa101c4f104050dfe277837e870713bc1c1438189de0e021bec4ef06f907f627881fc8aab14ac2aa43c78a5e0f1a1e1c52f0785190e2978c5e86f713bc1bd45578a56155a227c4ed089d111e2768446889313b4224463d8cda190a2efc67d0bbd175e33e85d68b0319942c0463b8cea2a8a2fdc6750ca917e62fd85f88bd317ec2f446358c7a18ea319c63d0c65189e31e86268c2b18f430a461d8cbe194a309c65f0c25182632f86088c23197c32245898d121622305c6890c9917ce2f9865c8c0318d432d43638cb20d8a2e5c6590b9515f633b857c8a731a1429c45ed8d0614e22efc67b0a71173e34085388b7b19fc29c44cd8cc613322c4c66109990d8e30e83628027162400945858b0a004a2c0c581002515f62be801282a302c402681508b6f07640d745ab8192013c67140c5826203122d4c5310bd9069e03881a685d301cc174408980da0222175c07305d50bbe03982ee835f01c40d741a980e206a20d5c071035506b603881ac8acb14c42b245618a6215822afc5310abd158e298856287a714cc1e943d58a660f521ebc53307ad0f4629983d088af13d422b438b89ee0e2a1ecc53307b1169e0068cec8b4b003454e4597801a2a622c3c00d152d15460068a908a530034546449f801a2a02242c00d14f90ffe0068a76877f003453743458ad615320a8c15100bd031603380c4824b08b40df4123824a152c09142f7839a02dc12e81e685e3107c1b583d6836b17cc308410b801a2a24343853b0a7e098c085800d19be29dc53e813f04ba06d453980c301ee003453b804f1a2d06d60068a830a7e045453781c3036a206212ac00d150d09060bb8c648443056c0d2c1df030f118c0c9410b801a2a240068a930a7614fc131868702162bac0c341a3865a12d20c3c00d153a2a0c53e84831601055e0068a92811f16ac047410b801a14cc53e8c710215031606281068227003453c40ef801a2a2204ccab500f50166541800d801a02645a9400d801a0264026853301de2bc456a806f0226337c01180250182033c02c8b5919120bc41778b5701460c4c19a832906660bcc0c381af0bbe2d7c034814105ee023a02cc00d01de2b54578853300de026408980cf157a03e4060802319be01640358687166a2c54241825503be055c0d1814115d62d7a0d1c04d0346023a0abc313063a055c5ab41a3809a16a433285b7034603b2077c0ef0d0e2c5411084850a663224039800d0132135c26f8241034a2bda120c533191201cc04c84d709be069412042f7809a16942d486750cca185c2db834505ee2b8a1a2c2c5068d0906006804d16262bf40598325011e16a433286010482165c2f742418a7633da110c335166d0696089802505e20ccc1cb40ef801a01640d28687077e069434382410a6601bc04c8113019e030466f8221093e) (ReplayFast.packedGroup 6 0xa6e14d8d789c1303740ff457189e615c2703c0dd0a3d2b9e2478ae696272c4c29045578a0608d42ab4deb89ea021c11883fb1bd52c4e1fd86690c422c4a702c56d0abd380e296843709fa3622700c6270c8d37fe19a81db1bfb06bc01385dc9bb3146c33485e30c4237626fdc28308ad37e66ba852095d713ec57586509bef19a42904d8d8bbe16f43348c911b1a146a6fac527172d37ce24e8c489697361433443c186be0f0427d8b4a9be30dbc274461f86be2b8c30f837a9bdf0dbc5ac4ded86de03626f4cde914c137ae34183109bd3100452a4de78036060a6f2c575085d362e267854c970313cc5c0448d886e12742464bf796720dea5facd8b18ad2bf657e8c5697df2fbc5fb855317e9378e27584ef11b137861508310965b013c5964ddf88aa071a685c3831a16080a6eec5070ac5376e4cb849d133937661be8dd7899607fa6eac52b1ba713ec28e4d199a3214826e8c52b0a5a23f2301c0b50c0534fe1458d3e802302d4008407b806e01ea6a7c48f1a9d354e27b8d52820f032408343c587ba0f126e7c1d102a907b605b81ec9b8f05946e342e1862a0b826dbc1471b6d35e61fd8d789b9b15dc671423d815208f2322c00d0c892bb603380690d0e2bb26e4c56d1b910f2e0a383ca9a5312646944d578ad2355a649c5671925372e29585ce8e0b14ac29787049b93091c6b145fd82ea125c5c1400b8046005c0c140018bfa00040058ac09507143c5414dc7841e06526e2c15b03290bde0d982f69b870cec0a4855d083d2c3e2098b0e9b8315ac2b143cb81ae0f2a04cc0af063602626dfc43f0051329627d8ca49b7b15dc25a42e184d60bd41704dbb88c20ce20d6c163035936e606b83cf196136de19983cd083d36d61fa823116a10ace56982b29b6712542234db189fa10cc6ac851a9b5f12546324dad87f604b26d5c3f9071536a61ef835f06f5368e33483df06be368a652cca50aa9317e62f842a8427134c2678396841b084c10684e89b4304cc6d04da782fa115a6d2c3fb061d368e310837a9b4302dc3364c558ad21532619cc55189a120c6194d9f8266030c675430987f23662055c3090d0500d601a80ab00f136761db8d9b87ee36661b2838a9b2f0fec1c5407b837201ea337c66f0a41163e2c785209b2b138c26c83969b27139c6c8c4db072d320664085f09a270f7c6894d8f983a0b1460d4d8d897e07fa6c5c6690bc6347a6c4c51b0b12199a6c3c435091e11226c2c5e30405360e0998ba89b030b0c6204d7f89ea15326becd590a4135ee27d85549af3021c188458d8b1a0ae26bbc26f05c11dde09c87769aeb19a46b9c5e303f934ce2bb8c8c974330fc5d04d23892e34ca61fc2c5058e30fa2cfc59f00f12ff606e838297d70f8c1bd4ac584d22b125f4cd2303f903e607c8be9172603dc5ca4be9972e03e607c80fb01fa2fa207ccbeb01f22ff25c3c231170d35c62f181fe9adf0fbc2a64cd1980a2e8c07d8c1c8c07166430182c50566001403040f199a203c26b6c0d501a2049a6b5c3ef025935a604e82bc86730ce415e4d6788ce3302548c56915211a2604b80950d11359613982e89ac714442b043cb879632c26b0c36d04fe13a26afc14f15fa14826aec0cf1961356e19a827f05d5007e0c9801f014935663348641088d355e253850d0abd355624c82fa9aa70d946a2c51709d118a624a8d448b7315e42dc42af851a0abc1bf84c70996113469181fe855f189431486110bd20aba6a8c4c90401353e1468d4d886a111a6a5c5170752351a686c4bd097e34326a4c3f5085d33f6288824719f9351e1b583d116fa0e5a6a2c28b088d350e2438ccb0aa935062638379089934fe2198495088e0bec30ac6150c8d34f62e7861305f90f061ee8401078134ee1188087038531266228ba70586312269cc5bd192207f269bc52d0dd134d668486dc8b5314342d44d3382ea113a698c07300de0fbc1ea4d2f8136007c0c84d1d87e63472266c4cd1a5b189c1bd4b3187f208bc5984d2b87f60c3237cc4990df12a4e036806f152534561f48d14966313dc5984cd399a607fa694c4910d5d0716036801500e2007c0c181c49a4f1124691c6110bcd1b0e11686c29a3f07c40ff4ced845e33b268ec07300da0d4c1864d17886a112268ac07300de101c1ea46f989261be2689c35f06f93426039806f07d63422688c3e50b7934361be81ff1a1717a43144d0986ce0f5a680c02d00bd33f62b6856299f7173c308844699ef005400f81828d8701b403881c287b301cc037836b08260f62351c6a309261b0a669c5e919a5164628d85910ce533d620083c299e701cc0378cf186d60f5a676c06d00de0fd40944ce3845a099266ecb6506f5336e275851b0cd2336632085df09821122669c6730a35333e0eb8163032503b666880ec998b0114044416b82d205ac2744cc380d2072c6894cc182b6064a166c271059932de1f68b0e994714042ab4c8199fa199a63ecc630a3531de2758d1918ad2b0656082b298e30ce42af4c67808e03aa62fc6350bd9304e05a83150cd9128e24184a2981701c40ec80a497f7030c0648baa97f30354658466d809e33722dfc04b08aa060a083c1390cda16fc0834b8d887a145427441a1839605640d981a096fb0cc45be4b2d82662cb40784b8b828a07641284b89992217da5c3c3fb010e04b25c1c4330891)))) (q (q (ReplayFast.packedGroup 6 0x239a77bc2350c9939c6118807d0385396672c8e709cbf0a3472f4ef5914e3bce21a86289de323441f088e69ddb06747764eef858a0002776c2d709153bae21a84869dcb0a3c7724ee98816355a773cee707be0f845084ee794720f9c50d4ee5851a2792771c28b1a452c162b583f5160a157a770c40108513b7e2bb826285770a5415d4ccd9d823332744c57704c9205e40b88609b7f3a24224443d887a36fa76dc4971db53b5e2768ed69dbb19bc2244d7389f6125c0bc8d729db713b40bc85bd1da318f4648820303fa036c2648ed10715345e2478d16902f21a41af84eb1012362440b4d1b892e123c43e486d87c610044368d1b0ab13b6605d83469daf05e457d4e4b8ad21582337c6110cdd358e2b48d6298c7318c2904d8989fe362268bc51b18c7318c68b467b8cf618fa521ce4b14851f363e683e10fbd3b560428dac9da701cc0524e0983e2382271ec1791c791dc60bb877094770f8c1ee8a3a9c7b38f44044ed185061132767c3e31cd5122621a84889cbf14b472f470f82ea1c3a766c28d1b512fa60bc8be91a2d2e2664d8b8903fd3b2e14688b690a3213c4284e1b89da386a764c1270252010407544cd886e1332763c0a106b53b1624d83fd19a53b0e2758dd49d830ccc16e4ebf86da13a274bce9715d53af616b8283061532661448341193236a262fc34118bd3aee1f78b729d730a2466e4cb5809632d41534eb787f62dca75ac3e507c6230a759c5df0d161552758c52b0a5a29a2757c33305d53ab61f28dd48ba30374689458182b216042e881549d57219c6ea4b398c5a21b2519c3fd0ac528564268dd48c27285451942fb86be0b6c144834106f60bec3098624944f13fc513480d901a12642488814901b249c249880c944f2ce46d448cd851236a242ecc8b0a352126424849909222172424ca0f09262122402ca27119a2012754c35f0c853a3e00c8027054d28ce51983e507ba2822519ca0b07c228ca67ac52d1d1d2bee57d85e903fa131425f851c90cf219c2488493109521b61af8cf4909b21b42488493109921b6510849910d93a9e20088329d4b13140fe4bf7899612fc5fb4de187f602146f0437f8b1e0dfa103c1f109fe081a528c3e307be294247cc4fd11f13a8e528835f1481271e1ef89c69c6b23b447888ef1c6a32926d3c49316c90cf603f8b69060e0cf4052461f87be187a49fc4fb09fe13f449f4c83804e006c21c8da691c723f420088e2919b126446648c587ca0f744624b1789e2320a52ac52f0a5a295257dc67315f5171e58b830e82a7037c2e381529d4313d462a4e9f853a355613982ea8cbb19746aa4e9d9d3a124424988549d3b21fc24c8a2e8eaf0e7c3ab4e9b9d36124424988529d3721f424c8a2c90cf219c24c8a189c1b0d742658e0c9d3305cc0fe4e978be237543338c5907770eec7294e0d9c1a0e2a74ac16102f93a4e08283c69d2305dc3bc4e8f8a5614bc52b4e8d82e6389a745c4ff16c939462978e509c6709cc1774cd38ace38ca512ca25097213146694d738be231966328669099235ca744c4bf17d117b624a85ec9d0f12547154b4b96961482742c3e507ba285a741c17902ee1dca740ce8107c20f745114e8194a20f9450d4e7f8a2a10fc2744e7d82f205dc3bd4e7b918e0f8446e40ff80ba03fa6c6c4eb1a31294e2bb8d48944b13ac6c64a1d944a0f741f28a1c926724d41ee8932944b28941f08a529cf30d04213477182f21dc273bc1750f0d21c643881730fcd1f8e0b987e29c87123c721475d873e1d72211c23518ae2bf4333842318b2156273aca5d07ca28aa739c04b008e0e2a738ca3b07c2284a737c491091e2832736c2dd06520cd46de4e6b90ae0f7442c4e4589e23912734c4f10bbd332e2498cca9ccf12446654e65991617c263ec48f18fa3532665ce251996394a731c4970bbd34b669686468ed305e40bb87689cc30d54654c3fb1951397e6428d4c86fb03741be4e1781ba385a72ec2d70781396e146837a9cb30f7c1f38a1c9caf012c1554aeb95d6389272ac4fd16c9394e24e85010aa939461af8cdc9b1307c46c44e4f851e2d7a726c3511af128561ef83e707c62852725c3df07c6294a724c0dd1a19391e0438b129c8b05e470d4e43892620da720cbe9170534e62788d389c7f05cc3eb4e3d82ee1df271dc43309fa319271cc1f10a0a1622401c48f0926200a447c4fd111d317e0a78c5e99bb13bc66e4d759aea315a71bc173040538d6478849d11d538ce283855e9c6309fc70e82ea9c5f0cfc716c49b096938ae275851c9c5305e4713c1f103f9213e247884e84ff009c00d827e9c4b10dc24e8486944f124c24887fa90e716f431e8db290a321cc24b849510a121ce4398499144d213e2498491109d388e06d8d0c84ff09fc1398da69bb3115c23b82a69a1b34346ec4e218922123c50f4e1f8922123c5144e1d86520cd425a4dd782ee2e0a6d8c4951b610e066eb838096cb13c428e438396ca0e0a3c8c27906620baa3c7c78f0f2a1e4424e8ca29c070d7c7014e1b8a5a10d42478e19990a11226bac1f11ae9385e5a5851a962f17741a583108c7318e4214429f87ee0a7c58b4e1589d613b44794e138ace377257ec23515f938460118025035e028c2ee4dfd813e02846fe4e0f828a095a6f5c025003603aa6efc0870462377c6f54e0d81b607fa705c1f10401) (q (ReplayFast.packedGroup 6 0x290475184f10a0213322f3cdf911350b2647388e503fa24fc2f3860905920d044bb48e7994a37e420088988f873bec4bc88e71b463c623e0c7c308021f02083c46b020d24fe4f68a0313ca3cfc4f847f18a2a21bc274451d876e038408144b793de281450089f911820f8c29684931caa281a10cc3931e85052e51d8a43096e12f40a58a4f06be29620a5ccf50a42147433484930c4229346d48a56820f041c0d88319029615d425a83f51e91052e22881070362302408381b10296086414e8cc5012a065a1bfcf390f2d08660a5822504a611540838283199e08641bf80d381a61f86785895481a70f541fe85531e86034a1eacf211e490dfe61781b3184908664d783b7036208940228283138a0a9c1fd821919e204540814219927e146c4ef866881a7034c4e5414b829601b4022810703620a74662845105323644085888083130d9c783414b88a2041c0d88319008a0a0c03684f5035a2714153886f07f6052c119821104321fc40ee84e91c1e095c1ae80a1029212b41ea84b50a8a049c06d8cf50fc206245288a4b1482304451c418999020dfc6b68a37080225f20a5c10b020e01b402281b1138a21bc1538451050613d428b8c1309d200a41ae838d06d60e3c0c48cf51486052c4c28a5194a232be66e833d892626aa0a5c28300da148433486210c5a35b424d833d029604143218c811bb62fae2008beb146f28dc24e8a348c87154c6ed8643195d35b629086690c4232946b68dd192fa36a44c44d6d880232be5f5897a948733d451d8a4314d235b45274a4389d614846578668947728ec5214caf8c420dec2ef84931499271601382970326025466247f18a7632bc25a47e1938a1f8429081e50fe11f86334862103ca1f746d487e09b23025404982569adb124c66e45e183fa17846a1cc591e363cca650c8a302e61eda627c1b11d3a13ac29086690ce218d461a887102e6284c21383410fa530d66e88e351426177a1c9c38d07260582609c5171be130462008c32981f13ac70141079e8211440838c0996d209cc1828cc5012e17bc6628095032e0114036888190de354a43fc13b194921e649f851c90df07dc79e4817895e3cd42a641079e820c6444084b50a8a15d408346759bde32846a94319808a19d2083c8811e823d1422a845109ea21bc1838b57052e12d429d8045050601b41db88791e86041c08a831906ba040c112851709d203546504319905a21fc09dc827093a20a2083c107057a0e3c1ca8d42820f0fec1db8d031e8603d41838045050601b46b6833d1b2200a40ee81c90312205c09d810718a60c646038553186a30246278ba7182201a40648c12980f2e7461c80bb009a3bba083cc0f020e301a6c8c0e106de364406c4d6d824e3c3c06d835d10560dfc40f487980da0e4c1c684e907f621e26a1c0a310fb32ac0c948799ada32ac014486f91023d04228804509ea2dbc25a853b0a8621bc14c886f198a02540498097008a0e241c2812710f23c1c6588023032521e6036841f072604442748165005121be6628095008a0a9c013819290a72d6411242f9905a0be44e9887d093a21e217cc52b194a21f442988791e6621bc74d84370a020be46a148819e821154228804509ea12bc2588f4701120fec5ab88811e93379419d887a910301147a3808907f6126c43d80a301420cec12b810b0a9a046c1ea8f370506065c28b8cab06ba20b443fc82b09f6329428d86690c42208c767840106f6215a43dc1df0959205e67a888110fe21ec21b88169e8f025404b84ac9e8b3d040d64f4386d63c1a7a0c4551e4d3cfe2488e509e7b07e40144f3b865a0d6a79cc2350f493cde0ef81929e6b32bc08549e793de27e45028a0713ce230427783e309222bea799c5550a02269a781c4910bc90be6346863518b20f94213834105f227b427786789df73c0c478458f92f2284c78c8efb0b1e3cbc798c4bd06f53c665348a071d623c645274f2f8a3637e433888c10c6a39e2796c22b04a93cae0a783e5068210aa794c3fd1e0d3c9e11889d1999e06fa4e7c9d1093a273a78ecf0913a717c465286710c6a0b646ed83e51e3a109a2c9c52b1e4a277445a89d313b226ec2788e5307ca12442c94f25994a3c8e4a9849d12a13c862f88c810cce08d462c89111ca6243a6edcddb13313c7e1f183e512d53c7629584fb1c560b641a0849112c90b6616c89749e3726ac24e89a698a7314c2a98c3a9e3312442778d3d868234f2509c3e307ca284a17dc49105f53c5e28b836f03f213a278acf150aa9239e77c8f1091cb23bc472840111cd3c562ab890b08022422789c98512ee0a244b34f11940e0a245274ef992f237e477d82891181368e2908ef91b463bea787c14b16b2094a786c0871a55034e06985f093bf18844edc9931b52261a4e5c9490be219a43108da9129527164ef89db138a272c6d18ca681d701240754f0b846a244a784c985132225dc4cd8c9912cd27264e4840113a53bde4a583e1128d034e77b86690c42241c6d4890881a3034406984e89e0f0fbc1e84f0586da0a0248ace2712293c0e6fc8a6291cf3c0c4738ca5117e23644678c9911c9239e46088e711a2326446d4f0391de329447843c18a3619a42f18e271216242448a83c1120d3c064a6894b12920f044ab4b5187ea2d4277fc07d02513bf61b983d29df737e446d4ef99bf2) (ReplayFast.packedGroup 6 0x98a000c08507320002042c00107f2041c235806d09ea0214266816d008606f410c84e709c207bc0af838b0a9a05f406d811501ce038c25984af010e08ac01484e519ea09ec50e89571df625e42f088ff140e29a43b084f10a7517862758df911fa2304394853b8922317a13dccf507f20e2c06d853b1d0209ec4ee88b5137613c4781820084f733d41fc838b01ce036c13d82790bce17841c88c33189a310c62882f5145917867408de90bc210040a787568bcf198c60f45e191de1784511453b8a42274c33485e3040213ac2f386091cf623b446384911ba913961e983fd0722139477d897907ca14ec75888ff14d217862488b168a770f946fc88f91e5d13964e985e104f71cfc4cd8967029e09ea266c3f900da0e4e22b84e3087210ec1c580e901c600a210cc00108d6114c6e2839f1e5a354a08dc4af102e153470e85ee810b00041fc8107023e3662000c411010a0fd4000810708d613d429d845709ba139421c8b510236047c10c8cf5099a1f041c98e9b1dce1f0c406cd430cf11f0e2ba83fd1a9212c454b83a504563b9c74d8411101a19e462c8f1b194631244ff43938f8612c454b88350726329241ac3a5045620341c9864c901b0ff4119855317de31245d38c1f01fa1cba1c9c39302751f0e6f283fd074a0f54640822b04662d0a3e0c353159e31fc6f244cd8f82379463f830b09991f061a984cd935e3a7472c8cf51a3210462788de2872713ac16c84991baa0f9c1f0897a8433138c1fa8b5281c307740c94085899a1044000810708d613d404280e104322df4021817d07260be61b582f88f1f0784256458f8be22d2c3338c5903ca1e3a17ccb591b8908661b582f881c3010c0be85330112025c1758218810b041c2358001099a104403684570876021407042f987de14cc1eb830b02361a0a070c58f09b20fbc6a383fd05f2164c4e980d983ca1eda042c0850052044427284e3076e038406c458f905a255c0f287b8872714cc1c944cd899a14ee02180010a051476791864c86e33c041b8450382b605f2104c503041113e63e081731d4e20d2266c10708ae10ec235853b099a13d4083845709ba021421d841108d601b427c86830236047c27284e301b200a227cc4d909c613e2266c10708d6000420884570876133429d8f370a3a12d42a2880d0b1e1f0a406c0970142022400b80411962049a3e1c2bd1b29163e30983fd1e3914ee2a183fb1e6e12d428ec0bd06b6028c0c944cd820e115c21d8411000211ac27a84dd09ca136424383fb09c6133427cc30b16fa31fc1cb44cd80da121c042802907f61a0c08d811f01b1121e51d8cf51d3a36344d743398be219a43168339090e07943cb87af0f5a21b43d54487846a154c48489071d52242a208c001020e320a201c3d507fa3c1c16b8f230be219a4327881912a2254c1e0c4370926121a1b9c235101a2444575890e86e320f44e489dd1996276219cc4fb0be2316c78a427b9b1e2e5a000c46b09ea08c4043800104f60fd45a8853305de205c003810a859308c40df427b84f610ec0008083010e01b419c82c900510ce613d8453000209ec21d84d909c608c423581bf035e027c051841f057a0e5a164c3ef06e509ee083845702f60004041846b09ea09ec1e082c9152e0ce46b484b506de0dc21b9c3730222100c75783d6878314cc1b583c08593020c03e808704620bbc03682c905e30dbc01442c980da0bc440b8029059237bc6098f3b15c90bc6036853d09d2145c112851d00510b26112851c84f7041c22b817b02da0004041808708d601d40f7827b05621e4415e83371e860b2213dc2f104f5100e1f78f0707a60bac088809c85e30fbc270806d1b26104420a82eb05e20444014427b80ea07bc30987c3099a01b413d886f04a608947858f13186d09ee26d84e71572274a000c231020e11ac27a843908ae00045a8825507ea00941158d031966027c66040018b1e10e4083807d010e08c423584f5119e000413c827b14d6205c25a83718a760e54274400189ea041c235843908ae05b42c780010a660dc41e0c4e90a2e3712140c10f07a500064678087046200041b68613004a0a0416b82dd0146028418983350652387412b8cb11d9214ec07a84e90782100c2668517044a3c2c78d8c3c8807184c4f38a5912f2293c53182fb14d10f0625f86130a42199c62c84f9099a274c28b822507823c546298609039e154c603840311b913e625f851707822292000c36d00ea08c404388cf0592014430987c3099a009414082dd0146028418983350652387412b8cb11d92239c29d80f5044a13a427c88e11e1630f46068b9d1876198c0e78131187e02d400048e18c2601d43e184cd0a42199c62c88e11e29233e043853d11ca3c141ca8aa28b1f10e4083845702da0094013823108d613d427384e103de07ec5a8858f11c517864d989dd1be627622c7cb7d010e01d45ac82d707fa24fc2c785e111f623dc73388ce8b1f3bec4bc8f110b1d24fe6fc89d311e23be42c748e796fa0b741998b5891cb150c1f78e1d05b9238e11884e116a207bc273808700ea0a0415882c907223c1a164c6130f86238416446639e3617c44e986730aa6198a470cf1b1bf2274c6ed860991c6100424e88e085930b2478985e791ce179a266c949128a25344a5895305f6251a164ccf50592179c53088e514be))) (q (ReplayFast.packedGroup 6 0x12146ec409984c2000427a85210cd2178c310809d0132034c08d830f052e0a842288cf3054e182208dc5210cd2178c310809d0132034c338863504c20004416814b0c12046c4ce42a78a6614ea0a5c5210cd2178c04c846b0c4202740698b7d06d62d6430440d384c20004069830f0506052c3ab40d384c2000413f87290b8d026604e85210ce218d433485e308d6098400082a701320ff4652887f1e42376c069811b061a0cfc21383e3130212744c1411b87fa01cc13f8db702360cfc21383e30246036c257411b8a6613d41888de108a214ea069cca509d6034c6ea842709260cfc4c1898f1cba0c32069c3dd07c628da04cc0d31e86034c153800708d6098400082d716fa026416582f908ae046c2718b588597148433485e304be05b41b58b590ca5097e22b84d91a8d026604e80d305ca11ac5be827f05ae09846988533054e001c00084f505420bfc2288455013214ec08dc5210cd2193c12983d5044a0bc411a855312220f0448740998132151443d84b4813314cc179811b0a7621fc29086690bc6094c112865318a6026410cc2351015026643f85210ce617e412f864d17ba30e409b81cf006e014404c40d3854e0274003846b04c200041b8830f061a0a0c16583390432041406985210cce31643268c9703ca376c20087ac86731484334862110fe20846d4840110b1086613d821906ba2d6419c42198a42199c62c86690c5a18846b68643192e07945f587ae81a708cc0698517076e2d642738219043509ee13d882286e30274130800104fe17740508e1d0a8a04a4067ccb1019e36b2153c09d000e11ac1308001054e0dc47a183fd1e490dc6003846b1e4a0ff42358b7d0002001c130809d054e0dac5ac866310321e940b98890854f148433486210bc611ac1b882d7061e0c34141833f054e12dc792851d03fa154c2658d6c896f1484338863509f2329443f89cf02e6109c1f187be854f22ac6d488ac813b11ac042809d054e3a7441684b70b66148433484eb0bcd13363d483e70f550a9e04e808508d6178204ec007010a11ac130800104fe137470e8545013a3a74452812d01b62d2c5128a1310e102760948eaf099a0a9c272879105ae0f3c04e816d025a036c09d8b5906e504ee326858f0275027622b843b013a04b407283b6854f1914153475790c236a443447298506276a331c8911aea2402329c7f51c4e202a322c04902591826452882d0f7205cc48a45e7986a313c4bc8afb07ce261a2f0c9d30b670ff47a1453b90de137a272c1111df9137e1b58d4489bb09fc17544cd899a0dac783879116b113361b58402810b184c04244af8f5638dc44b448781263b1a130c3f907ea0fec1f783db010b11ac2438411010a114c4e9855304c1114e74d89851e2639444c842f197ba06e46124007800213d41178577000e0fd45a88129025a341413140078aee08bc00084f5000e0fe42a684530aee0fe417842fb84fe1772178c4f5045e153426e84af05e2115a003c577045e000427a82fb000e1534178845398ea098a178c22f025204b40bd865284c3114c50a40078002001c1db822f038615dc1318dcd043a2b7c10cc101024508360a28cb0800f0fec1f783db05f615dc1178001082212cc2668c6708d6001c13082330431001e20883fb07de0f6c10e820d05e2001a266c2fb09660fbc2bb822f0002048c658814504c512ce0118ad085f715dc117800109ea0bec2a684dd08ae12be094812d00de05ec0678d050092042c256c2730051114e2298ca4890b09cc22b4219895a021620882190822121404242fb80020bec11781c707de0fec20883db095b33d474e8d19000f293c0038a62890b3204229c4011d550c6600c80271bb10bee000822f038e08361fd841107b608641ed83ef07f60214208820d1baa041442488051c46048a10cca151335083620880850be2375433488491672219a042c2191321001e5348a0714620bec52c4001800215dc11784f5010a0fe42a684dd0a66001c5ab8e6d02bd001e0428399000215dc27a822f010a0fe42a6820d0a66135c26f800708d61e3c6e18afe841b15dc27a822f07f215340de805900d214cc077810b03a20b5c2688e6d0b4e161c1798087053a014418b827f0a5219141608143020f16cc0654085800208bc042846b041a0fd41fd8453008a0a9c01384850632041c662445388d615dc22b845304c912162bb81bf0b6e098a229cedf09c615dc22984b5017a0d6c79d8a6b014602845ac825888a71e3c0f080a104b20db610e83b685e33a7467a887884f704ec4108401194908662008f08841b15dc11784f50a9a137422b8b6902bf32e40854085800215dc117825b09ea010c0de808507ea2d44242825500b211ac10c8069022a044c0988101044e319c011817d07fe06c402782630396337c003824319f102160008577045e13d404281210a9a095408083b6810b11ac0008577045e13d404282190a7a0fec0af807d1b9a098c229827b041a089a13dc27b1b9a087412c80a106b612b46de427b814607841ad8dbc8433010c2bb822f09ea15342998255043205f40438e6d0b92042a10cc22f024e05ee01380230a6632c466a80a10bde042a042c46b000215dc1178c6b02be373404283b682bf010c0448b6f020f3d1c6de4085808615dc036821d010a02240bd836d05e1021604a809304b2) (q (ReplayFast.packedGroup 6 0x24d23c1c7830ed21f120c2c2ab004e0612436c019004e0aaa380c48f092e1aba35dc6bd0d760f7468e86be8dff0fdc14e82f0868b0fd41a246f78a5e1b7237ac6ff0dee0f7437a46ff87c20f9438046bb8d7a0f8435d46f180da01c453c427f84fe1bfc1f086f090d7074416f41fb804e00940fd486987f208bc20648678a6e1f0a1a2c531068919fe299898e847b104c33f41e383c608f2430c2c5164d216624a859290a71e34474817510011f8e0258a730555185674187e310d50bf624a82fd0c2a113a426c4c903f9203624b880c90930c14156483d88362a4241ac4f70462325240bc1751b0d20360bc8592900b2d7c59a47f389d232ac3f9468580321a123f9c1dd042e06423e1c1770b251f06287841d0ac5196e12e81cd0cb504f60ad813c83cf19140cd81e68f6713dc29983eb0a991e962008d7a82a7030c09981528f27152c0e1478f904a1fd40bb87668cf70f7c1af8435051e36cc16d867a8ef70d4c54e4777826a02e42d741db83b606ba3b0c56d0672158a3abc7eb0f2605e43bd472982e605d447946758cea22340b988128ceb05dc0ba87f28c8b00c432240c981920432331c22f025119761998d6483cf2a940f3465388be13a2322c19b00bd0ca61948d548c870b5c1e84609809600a414c81848c0701a40338bc88bff058c0eb81908bcf0c9c18d84268417013c10545e183be065a2d9c3eb161d164e2c984bb1b7d164e632851a868f13c46c44315862a0d1a0c2c04b0309163e2768cdb097612e470c455f89fa12742aa45598a663aea29dc22d1dbd14762098f4289f3299424a8a2c89cb013457a44d999560652166c4670599133603881d7014912de1198a32895f0f9474344ad87c63432254c3e50bbd10be1fc8c8c833b123c320864f170610bc0b6819d037d122607b8d9e890b021c6d24453891e3baa217c48f091110362988ea0815b123c6a6407b815a01ea1b9c56706e510161f784e484f714ac13d440389e2385216fc04f1651003e07d8603058a119416f800f00062b021ebc0670eed0f562768e62870713bc1c143cf89da33621b8c3f506e215ac205842e87830f842de43738a0e157c0f08ddc86e312c4330435d89522c02172c2e507a10cf62068a908673092c12480a4863310042ac42f9808a012409142f180da01cc18742d989ce2d0a153c8c51cf509fe1ef83e70de909861ef8e508313026c014413b828e0292003c32906b500062358007000208c466781c2822f10ec18c40d98462071a042c5171d7d001e23580850aea0984000800706a631ec70e85ff080a3792003c085000e09ec74e85751c6226bc55684eb01b23bc468c40d992f226a44c983e11ca902661b383d7022e0e2a003c0850aea38c4003882b155a26444bb83e10275001e00380850aea38c404c80d9155a0b6427582f91dee375206cc87f07fa062427588291042207441384911d2d02660428575013238c455640998132001c13f8411054e036416cc1e50671036617c80d91ba9026604c827f9dce114a04cc085000e15d47188aad09d60b6404c827f03ca133216cc4fb0a3619a4310881f1b522082165c35318f10a9e40f881d0512206a13fcdd50932225424c85f10cd2178c4b582cb17ee07f204cc09901b325241f38946813317c433485e31baa12644da88a90f7a2fdc74c408588d60264042826100020a9c06c827f135d0a9e04c8085135e0a7413fce9d04f613ac4bc8d1907ca267213dc52d1359097e2978992813311ac04c42578932124c4ba414b87ba0f944b64099810a09840008099053a0366187807304fe171c1b3838b053e038c27a80290876115c1538dc48133001c04c882b01b2255209dc52b1356228c4bb899109e20b6c0a5409981320214130825f1a120d9c1c580db01c603a409d825705b206241fe8ca509d614ac13d42d989ea0b5c13f80290876115c153816d06e6163a12bc26101320214003825f06ce0e2c07480e31a1214cc12b827f0f223abc0148403087619d212bc18907fa164a09dc26101320214003825f06ce0e2c07480e301b6342427a887f07fa062413f80290876115c153816d0806086409d40998a560214141825710563a6c16c89671336228c4bb834105e213c41f282d70bbe02640c442d98a5626ac4cd897713220b6c1784257810a095c12f818907fa274a13dc2d91bb612641f28dd284bf097c13d433989d61ed43d987ad09263a5a12fc9d309d6097c426899913123a5c4cb425f84be10044b642f98932124c4dc4257810a09840008e9f1c3a151412b42f192ce228c4bb834109e212641f2865c85df05cc3d742cb912a05cc3d4425f89d612647564257871204b208dc0e9025902661fe8b3e810b02644d7808501323ac4130800108d6046c18782d7105610444c2899b07c6052e4d584930cf2182c71289a682370264758828310563284208898513360f8c65784cb023607f4451411b8bd20cf429c4085813202144d7409d8a8a04b2042c09908d60274042811b1d3610447588f4307fa203208dc11b14820f94508411b87c60f9c511409d8132001c130800104fe13743c882ef1d5e028c05083350652095c25a854502520f3c04e8cb51e26214c08d409d84fe0bbc1308eaf08d6097c000826109ba0cd419484b50a8a114404e812c823730dc62185531889027622b80490139034e03984ac813b) (ReplayFast.packedGroup 6 0x75c5d8806903ba2ed40e4809b0cae2e3c15f8063175e021415f831b0cae2e3c05c815b171e0074015803300522edc1498182810b0b445dc80d5176e2e3c00281df17820afc0088bbd063601341348ba905660302008c2d50021018e018819b00c6166c2c584a2802300140eb8bb103be2f045508a9f00222ee42338a9716fa09f45dd8483016a37140428dc7176502d65d88b8f175e07040cd80b48023004405d8329177502ee00281d71762077c5e08011064a07745da8657171e013405d81a1175d03565c7819b175e02ee0ad85be80232e3c5db82c3002200140eb8bb1017637142ed8bae81772e3c00281d7176207745da806180c22eb205cc23709c9004600281df17820c940eb8bb100d207745da81c90cae2e3c22c818b01722eec1948bb7006609a41618011033d02e65e08bb100d22e3c241826f00221f241618bb70b7e2ebc0e080b583661de2008c459064a195c5c7804d03362ebc2df8bb705860ad45698237197d001632b8b8f009a022c0028bbd16062eec03580b51772004418e826f033612c45d78bb3178233042e481cf08b22ed45d4813f0b1902d60028bbd01160cac052802108ce0b3c54b4011800a2ef40458011177e0cb426680a5176212c45e084830d3900460028bbd09622f0409b81cf04de0c740358657171e013465f8ad30572073c32b8b8f009a2b542ca845919822ebc33b8644800b2e3c04580d517720c5c05c845908c62f040e780bb000a066c5d78bb3056e17242528bb51752154c09f8bbf00222eec1998ed2800b195c5c780b50056001401980310cb22edc5d7860508aa056c2c58adb030102ee5c785950c1e07aa05cc0d517722e3c0458cc1175e00c40cd80b50b36162c05d81930172007a05ac2c5016903b633b857a81af0c84163826a81732f0419a8bbb06762efc0c3826f00d6014405c831302c62ec40e58137021103560b285aa818302e40ee81d703be2ed45d88bc1027e01a4474406183a201a40f38d830162013400e80c103362ebc2ea815b17520c4c06a810d00c2035c5db804b01d90436189801d005600cc5db80ed81a60b345dd831d1771035612e80d481af0afc16182790be503562cc85cb10f503060f38d83040a195c00e8349176a097434d8bb3042a083c5d4827702a203b200ec02506622ee40608bab003a0c4c191831d177e2eec1e685dc803b00740608bab01ae0354289401d803a195c5d481dd176a04fc0eb8bb100d2206200ec0c11756035c0128017003a008c5508a9f0322064c22f87f08183195c082810d02ce008c32980c082cf0cc45dc8023064a2f040ef86010331043632b845908c604341988bb917820c94060cba900ce04e406081670b0504361988bb917820c945d4813900ce013c0b380c1004a008c102865703221ab42d780a31992181c08683b90bba2eec13782b88663119c012833105a20af2198cba902ce0304189833706620cac5df8bbb177a050403580b90cda23945c748ed82662eb240cc1670182008c2c18653840a0652300c1f91bd90f4e2ee82eb07da0f4a289ca9f1542144c32941678392008c0c88167178207543004187858a2e3a0b3c1c90046061a0b2caa1153e05940b3881882a303ec099800302a123a618d81d5197d239e1608b32817302e45d648e3858229f213cc32317720c9c18f8bc1177609e46dd48dd89622f0232ec16b035d195e05b8bac8c3702cc322460186922ed22d5c4670325022e5d48bad171e195c05880fb0b562f0446e815b02c62ebc5d8803100be16542cd808b0b16180417b8bb48c0304bc47145ab971e03ec32e85ab0062186c5d745ab81f6195c30080b1025e16ac02f800901d916ae33b804d0cae04bc05886010b5615ec5d581d5028a2ed2472c0fb1759195e32b8677171d238e675814517f523861928bc08caf195c5d648dd813e061a33bc1e71759197619283270be717cc5dc4601840a17fc5d881d300d2027c0c8815b175e065c5c7857f064a180232bcb8f119e186e5c780b1013e056c6b38cc1177211642318bc1064a2b142df8bb68c2f17fc0348bb08c03119c5dc45f387222efa2edc1c10366066c3b545d584ba18ec2e2887b1751128e0e581b303d1079e07d8ba8839b072c0d9867703cd04de09b8bac826b04d40e6863a84ef2a8454f864500be2ebc015815b006600a413b8bb68177066c05d81cf199e07a40d98bb0816b02d403142b78176195c5698601064a01440f58459199e33045d881dd19862ed411bc13f175107ae1628325056d068624181cb00d206840d985d519ae17cc2ed86ad094608dc0f545fb99762eba1a4c21117650ca617f832882630c5c09886570bf62b4c30b82b51db209a4179865d176d04c60e780bb062e12942a788dd056a2b4c30d8349084236dc09848dd84ce237463f465d8cba23761e68130919f066c5d74131975604c45d648c5846201f409641a38ad202941ae81a315212126296884890ab125c24a8854916b253c11a890c90330e541c784e88433206410c882c8fc31f844d7487f98ae24f220ac415050121ee0588ce890f321bc5a1428187de0a02435c5690f812126297898e86170fec18546198396073461142f580d221aa135c26b05e90c5602284f509ee212217ac2f5062a120c30c82ed05c521261398848862b0bd418a487184e60aaa251c1d309452046445881102f2))))) (q (q (q (ReplayFast.packedGroup 6 0x257c0bc83dd1c7618f44ae44038cda15a40e68531106a20bc3568531039a15a441a840300ee210429c85df0bd219a462b88451c5222fa420c07718ee27f2356c531039a15a441a86ad105f18a44b046ad839a100c43585310ad220d41fc80770a1e0d9441786ad1db6363445f482f80ee20bc76d88a68d5b01dc356884090d715a403b89b1123a27cc28886ac90a7106c052484397fe066c5ca483f848e34bc19c469d8d3a1e1241ec20d0f8232c240cc20d0011201668f87c981b62e1a3d9c2830ed738341a346ad8bbe10a234ec1790ed51a6e45d83e5116d1a0663188a08cf70e7c0e6467784623392336c399039919762b6826282a310840a84659851e1d1a0e6c1cd07de143c2098d571a8d195e24a848f13c5194e2888dc1049e2c12322cd15080e0dac28780c1160912f666e84bd1c5518f64b184a7047918ee1f3828f05be12ec25e8d2d1b65185e10d8b348c1f05b419d41cd92b6185c279860f0ad207342988c6d00ee25844ae881b08e20f7c24b89630b7a18f42fe87a6830325844b3881b092e060444946178c2e27a44f6863b107e203445c4445888a37e231dc60f0c6f15a42988c6d099e097469d815d82ba07660d781db03b21582095c231010e121409582d71d2518a624b848f1085185e307896112ba259c1ef86171036125c76b88928c2f25741ef835f0462391a307c60f12b1185657781c28c1f25844ae895b051e125413045c9851e0b6c33d8ec50b91181e10d8df68c0b27b477289fc836f09043d340778a5a259201bc037036e056403b8d251b9d180e24a83c08bf715dc41a45f5824a16dc29d45f387d62d722f7c4911c550f0629783c085bf125416f45e5892a10cc43945db871203aa17ec28b05f913560ec84d48bab14dc68545cb849e21aa0a8c151067203522e4c0ad16f2114a2e2c61510a509461288e0504b116fe032806b179d0bd609f82f48b67010c0c145af89ee2a022d6c7290f6d168e71e85958f2a017e0ba8177101100be01780b101fa017a2c6c069039632fa2c1c147066632cc01285ee8af7346c43a849314c90f2620083c8810b152c04242718a1e09c426682bc8a8701ec5928cc6897f12fc6b844b7886237ea214c6370bea053c64d84b70851070666781c08a27123c3e144e583ba0b6204dc09b03ba21e2270c0a91a01051620985b30a1e158c0a2810889bf22d44d244d589b6135427084e70cb9133620d8c708437125410d44a582663172250c3e31cb5120e1178b0888930c746bb40d78aee035a21fc31711c51086287883c8813019430143f389e22bea1f8c49317d10f261f18c9881330fbc04c43498a66137a19dc22d038d0cde2108ece866307dc73f4323808e327a18dc1451815050e0a185530b590c4e5d08c46860b03a4071843c85ef07740cb42df87ca0a3c40242cf8c8213ac1f28629092a13042ef42cd8a12104c6a342b7894e372215ac2330a750ace4348000852705740ed427d95d2071a13cc07d017d09de715851b09823562135c22f0aee1eca134c23116e509761188b76846f15e4117826484370f9c727421587ce3ae2107c4ed08661254642862883d710cc31440a789ee029a0f4c57507e62c320f3c04b0309077e15282ab008a31ea0e8c48f092e20ea0e6c4ed09de27a20e4c43f035d069e23b8000826f0e2409b41a183f62a8a0cfc5331add0666285821f1b92091c238821b03ee3cda046c4330119062e0bb84f10b9e14e430885e90315064624b81790c82178c0c5c84d0891061e1f18b6483031f0c3d341678aee00220b2c3e51cf1003e18b800e82c7123c72f4151867221ac1ae40638666018a09bc0491bd60aaa098c8b7021b0a3c45c41098d02158a078c19b156501060948041024d03b62de84c1088d035e11687b281ab143c72540c188120a0205dc023002e060205cc6410bc6354422440b58aea3182053c57507e1027624a848f143102361478db2811708c4093408586220c34031c2730bb901860a38cb080670d9c27d838b050631f2015c5e51d19007614a8daa80230c147194009845e098a002c5430139000e0018005017e073c46e400380062eb40088005012a17ec5d48b8f01f6004400280a7012a022c322859b0b1600245d882f7039a2ed2004c59b0b16001405381e9036206b2001c003171e00244674011800608140468ba9000a029c5c78009175e2eb407d80f10c8900260ad8005012a064c6b3846311c22ee2001c00900060d245c78cbd119d000e5d48b8f11ca2ea4476800900222ea400280a7171e01342bd800300620b7c5d7820500550046002801d011601a4035806717622eec5d58163034e32c41e488c4801300245c78011033600ca008c009171e00440188033975e00ae0ad802a80232ea45da813f171e013400280a7002203b2015c005012a0642008c61700132ed40088009040a2ea45c78bad04ba168a008cba9027e00140538b8f009a18ec2e28ba9027e2e3c5d6825d10f5001632b8b8f009a00140e481df03ae07745e08bb1176a01a40088bbd063600ac5dc82c500c62ebc0ad82b70066116425284a10aa6120c5df8bbb0b7e04c44738bb680672e3c32b800503ae2ec40ee8bb500222ef40158bb9058a018c5d780611b8900ae0158011177a00140eb8bb103be2f040518657171e0b342338bb716fa035c5dd402b800a077c5e08011177a) (ReplayFast.packedGroup 6 0x1f1c27f851b0cd2178c450815382ee389a01dc03b0e56054c01d82408537124c405424192021e5c0f2880a82a7110c0a985210ce218d401d8519045209b40a6835104821244396814f08560cfc14d88871c92248a14dc23107f60a6c20642418a3200ec221822904da0534120835184620f6c479840d06a20a6a221c03b0886220c289890c88871484334864f0c8214b427587a3091e10d476e80ad02da0a0c2ef893f0f3a3bcc1f2821b0f361e841d6879e82a700ec118851902a6246c0a68885122e148406e8669097e147c48c83ef01fd054e3cc8513110900ee28c803b02a60d8e23b8371000109f62f084b484db13d40b8c2551b69054e01d851902e2054a104c0e901c62c520b8c03b08ee14641fc840d0a7e000423584f506ca143c26c415581f21c420a9c477076d0536118814587f203fe23b840c81a735e40698f0c807703fc44e803b01fe055427f851b0cce316433485e30a32389c0a2814d0aea054c1a9855702e209b452441719dd20e8423d415389fe14b442788fd16c905362e2873910d625fa0a2c52d100a23f474584911cde38243a740c7908a28f201dc0ff113a0dd407f815509fe146c33985f90cce17ac33485e30a5a389c68f803b0732031c3368805028a3a2c2488e210e9e28ac11a8c9a828b39d4104842315fa054c0a6875881ff13fc28d86690c82123c07f81451a9e0d8c0db40ff89fe146c3348641015a0a0c24781550c9e178c29683650732110c1cd8dab018e036c444866d02e209f407f87251de61c8a07fc6710b76053c07f8afd118109f645d8ef3118d05c63c38ef30f09004e27f851b0cd219046c380ad0c9e123c33385eb0bc614b45b28e2902e2004a120c52d1b19055627f851b0cd219042f1875f048205544e0827d136e12443b4427d86ca08c4043829f04f91da61208399139a22c429688ee848313fc28d86690c82178c3af864f091e10d46c380ad02da0a0c49f824107421da2120c435091e13fc3b4839b0f66090445788a905be22aa3d9c7bf0c2e1ef23b4c435091e1da41208ef511511da63de8ef30f751d7e3af87c5106e3a34458475f9b0e174e3b4878302ea1fda053c255014d16161f1881089bf268430b8974877b38ac07889c686c713fc0b8852d01e20e8444d426d91ea38243af4171891e315c333852d09fe07c41bb8b6482ab13fc28d86690bc61d1470488b0828b14b463b84ff0a36199c2f586690c9e178c32080ad1b0e225c7148012818f13fc28d86730bf2051444e852d09fe0e6439c80c71b4e2092063c995122a326c06384de828b0fe4296848f0f6631dc1cc889b07ba108c4528899018f15a40a24013807e2bc421a852d09fe07c468f8171068e082c13680c7002616142e98363077a114c57381d302a9107620e88529113123c4ab480f911224b4406880e92af345c21a8c7d0ed705b4141893e888731dc1ed84428b7f095c41444439aea0a0c221876a8ad708b477f400f8162003a266c50f0999093e2b5824e86d3019c2df401d86d2007209ac3e3162503b627680ec81e30f8c7154031806203c205bc0b70269254e2788e38927f19dc77684848f67148433485e30c8214b421a87b3015924e642489358c2636323a6c28d05161d32498c6f51b191626146828b12d50dde275843518fa0ddc2c4492b94920f8c52e4925821632240318396923b24b41f18934922b26541ee898a91d721e44bd83dd12f9235e541841b067104ae141812a9117039c1fc808a8e5b1cb44458e49125501060498040919723ac1f188d6865f232c1f388d684a30cb41978250921f13fc27e893891fb25fc1f3897091f727341f189c0911f1054084c4130211197627f888e8abb157432e4089908a022450f48f989ea34ca469ceb511a60f9c46348f792520f9c49848f391e624941f3892a91e70f941f18922902b0254049825902cd050e1938142902723cc409848f102923ce2498497127507460e88e4313a9103620680009073275c249883891df0f9474540bd817a070a476c99507ca25c225ec4bd09860dea474c52d10510cde19b8e6b07be218a473c41307d6351a126c24d0956358a472c4131575238e1fa85791919190e71283fd0c8505260a4841e91c3124445048dd8a320002207c35506960292127c511049e103c2b144af89f614ac2574663892a12a21f4c3e90a990b666678cc1037d043e16c887c81130f9c51e4041845e0fbc08780410112198a20ac36b0829233e1178e88916b08bc6b548a78ee21e2a43dc22d04f921ce27b853306ce13a2091c34d06ae0292021c0430245195e439865713f516ce0df85b3038521e61ef83e31311200e40188a090e7195c24889e090bb13ec1ee840110b921ae1f18e48908b0f941f18a0c908314ac2968a66905f14b44d04245848a02922abce2d0aad054e07b8152836f20bc4b08965086a123c27d81b6905f07344b447478462021c1fd81288e37257c1f289588e2715e400446ad8af20992095c3fb025511762768cfa88072a8c22e41cd839a0e74201467b8ad210ba0dbc1b7112510be27b842e8807100c2b481cd09ee14c421744038806259a336c5310ad220d2201c67b080615a40e685310e961c8c336871b0d5a12543a382310b5d1ab63e187128cdb1c8c406874a8c7b08cc2878af6880719b420181cd12c2259c2b48531106a206c29b85691126)) (q (ReplayFast.packedGroup 6 0x45e1188240803f11ac00f409187de1d6200fc477028a237400f85310ad220d408b82310a2207640df401f803e0244151845709520822151c09105460a6446e801f028a12a443785310e4912a62a284a88123045c46e8145049a064a00fc14509c2144419e824d049e09b4048801e880f34542038b048eb3104c6a54749814632b2356c22f043a0992104c4e3041236aa095c2a3053204aa08dc3f9023517d674783f68953342469b8930868b0874356425789521e1a0a2c51904ae08c40a2801304ae045c2fa42578026095c11785190289095e3a483450c26212412b8d8c8e930fbc009853311f1138628c81a6872725ec06e8734868b14641a2822f00250d3e1fc839284c70d3c13141e383c613822a5c54b038d1cb60b98d7487d315d41f4472588a2354a391c495092e1db22dfc9710932209225fc4fb0a5617c471586690df20f5424a876c84af16fc12b84be8df31dd424c87ce8deb1dcc1f1876e8de314c462a46598cb21f3227cce1f09f105ae298816b03b119f60ba84c68ce724ec49789370c76249a26fc4df1305179614785e48247092412581231b7919661ee83e50f95181628986048ca713b433e45658a5a26aa20cc20d1962051c2b2428188320a022c2c8550b09116e219845a8bf30f8c4ca45cf929a0f8c4a445bb87ce25f22c2ca2b093221da2c0c87118f515863a486590e95154678d89ae8707173c1c18cdd0c22350228fc52b1d65144e289851f148d151637c8d290d55147e144828d1451144e145828d14210fa629983e8898f13b470c44bd85be05241cb44af85a20e5a229ca3d0512287a21dc28b051a282a215c02505550fde21d845684c70ce4131430187ee0c3a024c0490555001e1808006884730a41628c2a830b11540c2440b8492068a1d2c5870a520b042a8431386260e946c08ba2874b30fc1608b9e85bf028c670416389da058a14dc4ef0b9e18441468447098e3372136c40b0ca5090629983ef1afd04ae58a888081ff190432780ad1d7a114a076cb8d087a1fc201dc5371c4a394c16b8f288027004c488803b074a04ac07f80ed0026090448383e312150906009803b053a039c2f9890907ba242a095c12b01fe14dc009803b073e247440784350b0a3b72095c0ff01da004c01d839f0a4219a432786410a6e247421a8edd02131dac05640ff8a5a03fc6c68013053503fe118810901da146407f41098a3e03b4009852d09d6148433485df091e204c446892d0f923432076c013007603b4009852d1b1a124448240ed873e23ca009c01301da228427f851b0cd2178c12040ed802613fc28d86690bc603b440288a081db12bc009897505be14d4076803b002614644508d7502da04ac136898f07de042216fc01300760e7c2118a3f07ce0b7a211c03b073e004c1f2898305bf13fc28d86690c42004c01d88a11d1612f414483a900ed03b6009897500760e7c00984ff0a3619a4320866b05be296c51f8495051e0f9c07642df80260b7c24a89a085bf0f9401d801309fe04ac16f882f16ca2282095c39f1305031e6898da901b604aa009c4230076031c00984ff0a5a14641d280ff08ee10ac2a280010b0211ac28988791c56124c411451389fe14b407884930fea07c44138c0f104110ae211803b018e004c1cf83a509fe25f4296851901fe11dc2a280010b0210ac7158493103d10ae1ee897a8847031c00985190aad004e2898013091e029e2498824802700ec1d2839f09fe14b463b80a701e22654009842a814f00ec1d2839f014e25f421183dd130e15a42c0897a8a27031c27f851b0cd2178c402889d091e146c334864f0c820ef621a8c7d0ed6361a053c03b018e15841cf85130a3211dc1d280ff000215142358581014e14b427f85bb077a124c41c8c0f106516ee2968831137e26f424983dd18ed1606287888e8ac3144c0e8852d09fe00ec1cf83a50a36029c715866711f60ddc4a445138a32144c0638557846203fe1fd80fe8a27031c27f825d02da146c33486410bc6361c71388b0868b13d41a283a10001031e06384af874a00ea063c03b073e144c2968519018e12bc2ab8c7712720f6c084c41508ee103400085450a1e04222abc493103912be2968491095e31dc1f2897c818f21442ab80c68a2700ec289823118ae199c29684ff0a3211dc20683db07de38ac248889508d60e7c296896b12e625b421b835f12a5144e01d839f018e144c2abc4af0a5a13fc63b80f111a6004c50f44af8a5a12ba063c52d1cde31dc4698013018d14fe3788b6a8a3f0e7c01d4513891e136e248897089b32bc42298ae703a6160226ac4db03b613542b044bf8922207225bcd090de912be24883e718ed110e3fe83e3100110ae44b83e311350d4611880870269029e0f88890807700ec488803b014e1cf2136c35f144e12dc1a340a7814e13fc28d86690bc600ec45082418f6a3a3441440a78076029c450414d84a62d12053c24109fe146c33886350cd2178c01d8519100a3824053822904da11dc0a68a3f13d63cac50740a789fe146c33485e30482382401d85190452029c52281530fb1029e27f851b0cd2178c40282310cce17ac33680a706a2081c0a9823514cd0d463f787e50fd212bc3e8424189fe146c33485e300761f1c120883b1d1a2282120c03b09fe146c33485e30a3209044ea814d114238244e142418076) (q (ReplayFast.packedGroup 6 0xe61c48a9308e603a420b80e70a3211040088387007208ac12a80e309ee03b40f7833101b60fe43418217031e16ac2d4831304f6195c2908d8d0cd219042f181ff0d3622843c28db5099a361a01cc0e9008206340c1401189ee0044299836704d6342414f801300721fc417382ba80730044684826b00260d9c14f843d060a044430040118022138c2188039060a365c1418b8700b2125c6be40598cde02b42258e91114100e61fc8d1d05e22a4c14182310e022124253845c80230fe4220845906ca00441a9803900b20aec031807105e20a0c67b86770ab9018e14f84f70fe2105a02cc4f706ca1164220801100720d2c1a98073065217746d5802501b60b4c12e84f709d207bc22087f30b52016201cc34b05e612c42d2815f05ae0ca426885dd19ce169c29483bf04ce0c9401c859f0571004620b80630022057a031c3f90ac20d9414f8441082e063427b84e90fe207bc0fc8295003a034c18880db023e02d437880598a4219a432085e303fe22844018d8705b612fc1ee85c48023322416b82f308b21a1c23180590b0e09542d385a500d20844028832503a603bc1ff813f00220e94083401185ae169c02880630022165c1df80af02851606266869c8ac301b4039830c8abb1c0413b84a7894e20343e18696854f0a9c4338658810708c4041437f86fe1ee2215c01708550ba66b082e8812b0254543451f85ee178464944df81c23cdc649409b8136064a26cc4f30a62159c63642cb893a124c28f42a1881e0c4214bc297054221ba0aec2310762021c1a9815d0b020b2a26ac4ed0cc513360bb81750ff1130e1188558897705dc70d4081810202fa221c4410b8a0f8c22181750975110e37a8177088512fe453877102ea1ffa1c1c4ed070512ee0bc878887070a341c144b9914205e43bc410f8a1613cc08743ad875a1c340bb8716895314b439e444d851a230a1f3c4ed07ce1792223c22f02b9046e08d844687070e0c26084c31a5a113208dc4c30236191a253c6bf07ba1af21d6c1790e1d0b6e16d83ac890723c41f188da88a711042e9411b8c4e1282041c0830235106e146828b1369005600a802105560bc220bc00b00250c8e28c83b685cb04045c341a3882e0b92005c1a30ada002c1fd8531045e153428c8265044e0c8c20d883f00fe04046d6441b88361334109432383460bf62b6800885a7048c191420985a639320d1c209001615dc0b3822f07f633fc28c81a3045e15dc080826484b3135c6c5420982ce077412c41b78aee068e117822704c905760728ed48247009c6f3400b8a3211042bb800b0082113c67b80090492092c0ae850d0ab6048c23d415d8aee068c0ae8e70801715dc28c8441036e0104227800b01ae00241068dcd1116089a0dbc577008200240b68233036e082422085f10cd2199c32085eb1b0e22841038672836f120c2bb8009008205b4220822f038a0fd411f887b074201d403e84a9067e06dc22984a70cd20bf2254cdbd14ee294a17ecc57125223dc17e44a78c82178c6c389411c4e2282104c209065d120e220844e88a713ec22084df0b1231f2227c17f008110ee24b867c87e30b5c26c43eb892a0a3c13b43d588b211ea13bc4eb04ee12ec25c8cfa841f14bc10743ad9d8616542c7435991c22322197c8f111b618ec46842db9d8638f42c742638e9e1d54144874a84af1d342b0416982d213520eac5310cf5050e0ea814280670fac019423d8a1e239a02fc50f1c09010602f804102af091c0b34041803e017c2b6851900821b0c2418009049609241ae81a30246143423d404184c6007c02f823d04ae010442484a710a214644678227073e184c0ab865d1c55095e02f823d003e098c42884a7105e243c16d8041894e34bc02083ef06ba059c344855b11ca0dac3c8839682af0cbc12b876707e2055a197c8510f850b6e4ca8e851c5508f600f851904c608f44248851119e089c1cf8934847b017c2b6823c84c7017c330822f0aba33b4117856d14a60d64131425783e21e5a104c97904121f7431d87e6841312543e1412587ce1254734405f80be1a1c09241578fca1f4431d87d8821b1e94717885c81730b6c0ab405f803e16fc05c805f0b0a20343e1877c80bf007c2df80b90b0a1e54468805f021a23c41f2858e821b02e42df8399021a2034416410d8f2a236c40488d1051e348c323862707ce0a3c7988616817316fc08682091ae6207400f83991ae602e421d87728173007c42885f10cd219040bb80b9089e036c1418308841304342df832f0412125c2f886690a5613ac2298256841316fc086832f0be219a4320820907aa1e1a104c5f10cd2190425483ad04121e12254c32f08a717c4334864107ab205c450432f8be219ac29584eb0ff612541978d1110010cbe3fd85f10cd219041d687f904133bcc450410d8be219a429585bf003e04346b9832f041212fa197cd7308a6125440e410d8df212a42f886690c82125c0ba810d0bfa14ac1ea8473065d1be627d87fb0c2e1ff22dfc01f134a007c29584fb0b7e38ac476801f073216fc47e8ec28953082429585f10cd212a425f8d730f12086c3c344bf8eda1d8c3b783e71cd112a63e787d707ce12fa086c6410322113c0868ecb11850436771810c88a71f0c76187fd07ce1fea12bc2570f1910ee1f284be854710ec22942098e461be20a2c22f033d) (ReplayFast.packedGroup 6 0xe1439c80ff0e790e1623a8274859707ac39883fb0e760e040b187410a0209d429982690e421c64278836b0e7a124c1658dcb07fa18741e882d71c490e061668275073a0162178c73b02c61d0424e873c83d71cec166809104ea0f941c2872f068211d439c8d3f03d60b5c32382f107010e1623c8274870309d41ce8733059a02440b18741074e1cbc1e48f430e690b361d1827482c70b34048816307321cca0b1c2cd012209d423c872f06221ce4322873507be058c39e42cd8e7a0ddc166873a86ef11c413a42f18c6a0ff40b242cd859a1cd41ee827508ea09d439c82f10e6217241ce8732859b116413a83ef08f20b32178c27509b21c64722872084eb0ddc178873904ea00021bbc2f108ee1ce21b1c7c907010bc6178848f0e790bc639f83770e4109d639f872104ea1ce41b182f0849710842e5824a85e3203442c87190c6e1cc213ac73f04ea0a9e335852084eb1cfc13a82a701a6004a153c2750e561c84153873e84eb1cfc39082f10e6a191404882750e62007c1f2816d070a1c6424c83f2870b13d41188569033d09d613a83850e3109d617887350e7a12a42098cb707da191439f84eb0d22124c2de8059053a09d420a8115049a0a82178c73f09d614bc188809107ba0bc41c287190b7a124c39e43858a62377a178c73f08d61cec27e851b0cd21884188809107ba15a4297853109d61cc41788719106a1ccc23b8da905121cba0a9c43302a605dc693437d845e2dca1bbc7c30e210db623a896086c705dc388434b892a0f940c54275853a0e6c6ce41718a6605c2076c27501d908de1188efe8273028411b40c9827203220d1c3ed03450cee25b8058866f14b41bb42ef8ada338a128c2310a7d08de0518250830b012c0c24223844608da15ac31112c10ace24783bc82bf021c0af40c78c4218b4063420788462e62048c091040e11e44cd4207840e11cc0484207913602441038823101a0aca103c99709fa226c048820708ee0cdc4ca42078a3619a42f18641113602440fe84c9040e0ace23b8994840f02442258daf050639344b740918f5e0ad410382b513360acc19d899709fa146c334862105de25f414986df113600042e58421049a02941a58dd11c2e024439b434b856625f44af86df05060a244b7840f19510bbe44d816d05de0a4c0c6801f08ea266a177c2ef10450ace159866d056a000414942b3856a1ebc149882303ca0acc4a6433b88d60a4a103c20711350ad623a8293932a226c14982b513360cec06d880d170e208a19dc33716950ad64af8995073a25f402c816313310a4e149899b12be26544b7828b11361ebc0bb83ab0e6e050c1ce897c852725bc44d8995092a0a4a103c2070026266a103c99b1216081c3968822840f266c48584ff0b220ad4103433782ee1eba198ce0103d50ca62ff8cbd037d0c4623a836286132e6c0cd8c20860b30b40cd8ba685e312642de42db8cea1dfc3b281790f450b4e2d187ed10ee05cc47a422b875a08aa168cc7d11410aee1a980fe855f09342e5840e818f0d7c06342a7803e05b46ba4247848e14ea015c4f1005509de238851e84571c7c39381730e29085e2b68c6b05020fec178822f04b2059c730840a83f32fb40cd8b9283df235c02f40ef89fa03ba0f6c1ed016e1762044c2d1072a0e3c201405983f2022402c81e50b9d02260f7821711d614cc02c83db11f2022440688d283df085c28c88eb045e01640d8827703de08ac2bb819f02fe0a9c58d847306d90a9e02c81b1088617141f1803283df15dc10b800b11d614cc11781ef053f13d4634427783f208ac10b8277053e055c495886709050a7e10b800b03dd09de2bb8c6b11d608ac10b85f10cd2199c3278c5904ee22840d688ca84ef14dc3e181ee845723ac29983db11f1085e1ed822f11d614cc5c0827683f31ebc1f187aa83df17e44bf4059842e07e413b81ef0456016414ac16d04b90a4e3e187ae80b314dc02c422b845606344ca422b87c608aa13bc98507c6266a125c24d014908d62378000845706344bf42179e3e16ec4b741ff84ba0a4c69d41f989e60f6c2b781f903fe09a429988ea83ff067c19b41f9846207be40f83e3104506b61ed85370c86157a0c7c24b0f81063623a855682e337f4659415f87ea08bc19d823f10f5050e06e85d5055d044622a82a4820f11d40e640ef8a0a14044a140ed870a0aaa073c75701ce1ca473e880681cf1fac394887481a708bc27a85310ada31a2060c1f1046a2e22057c3e301ba10a42f18621015d02d60b68040815f07fc265837c815311d40d3409d8a3617c427e8a0080e715dc0a2407180a201ac18e8cbe807317140a7803788a61e0c4588173106d00ce42d8e3f11a9004620b8515073e0044220803700660104025812308e60aa2019c0330a3208ac01c84f702e100e60198037050619b400880390a6600cc20b823109ee11041b2833100c71a1c2d940398a4219a432080ad0ce218d41538277092a02744dc8a210ea228bc0a78ee0806f00dc1844033888200444288037007201c422080630a5a36341f283e10b8a12fc1b380330182101c2d1407180e239dc3fd4071901a1f0c3b6406391421f0c25c4039802211044288058806f004422080e7007208c4117811f10a200dc02cc5930d0100de28c822b035a110422983ad073217140a78d5f17ae2e5c60b80a9006d)))) (q (q (ReplayFast.packedGroup 6 0x1244359818d0df5001e3708003000e096c009800f8622006a003c003001e019c00380c10105001e0018093001e1b3c00580070be20194385409380ce000c3678093001e1b3c00185f10182028403286c68183000c00785f100ce1b3c3848065856e0192050c17702f2000c00785f10d9e1a84123869480cf003c0338002813311ac37140938016003c041c6cb09fe146c001406788d6019665386e2801f1b3c00786690c9e1b8457886e6801f13d4334862d00ce01ac007857706220244032824701061bba032c6b50bae019403486a70d3205cc0dd84930dcd003e00784f50c5a019c03586ef0aee0c440488083878a051436d400f8bc6003c35386b50d923a3434c400f8ada18b4033806b03aa045c36b8ae30db5001e6c38b7915e1000e37580830746000c36786a703ca1a62001c06b00ca01a404c84c3000e003c5ed83690006384c1b980c10419000e0508099001e0da4032806b00d22f6c0018be11b220c6a001c06b001e019404c800317ce001c0498be48007032405084c30132003c1b4800700d601945f2850900060e5c1d3836f1962121c5ec8be3084a0242001c06b00ca0da45e28be5156208c42348b7308f2046415e800317b2009407b8cb1090e0eac5f184250d250326035800f00ca026455880c88143130c04c800f06d201ac032806917b6028c05080cc8183008c0d7400f801e0302064c2311d6d0306032809900d2001c2048aa7098608c475b80c8801f001c2618dff19a6003c59b80c1000e334c04c806700ca2f4c5ea8bcb0127154c377400f898637f2003c4c3013208c4033806501ae024c0a383690e8e04a45e38bc318e62f341d380071722003c5e840d78986026406b8ec10a1213cc035806500d22ac45ed836919622fe41e5802309d2038c20f856703b1038e032806b00d22f6c05181c90325035e26c841f06660cb4695409981322bb406b83ef04d1035e06b856701322bb404380e3106a016436b86db00ce01ac2978ae30c6613b42f686d281c711d437040d78dde08c42ac870501322bb42b7883500b2021c04880d701c61bcc37e84ef0cf2125423a870281c71b4c36b83c908f21b4206bc6db0c56019c03583c50ddd032663984f30a12364c1cb82e9014236e204cc11d013209a2060cdfd1c2232c204cc06b00ca01a42998aed01822a9c04c8ab081832bb40bd8533010e03042db81af0216028c16e40c195da01ac0348b3b0b9a160c5a040999c2205c2041c0830dd60eac36d8099073a1b5a04cc06700d601a457186310c3a026411780c10d720fec5c088a10a622bc436386c1091a11b437140c180d6019c30f8289074e1ada04cc06b00ce2b8c31786230ba21a3a041c6eb045e15cc279819e80df007402c4055845e15b4120403b80aa203445284fb0a36199c62c86690c9e125c2958e2b1ae601bc04883dd0022226444f836700762282037c05900aa125c4068ec31149015640680910a4219a4320864f00aa0f6c02c83dd1142058c056828300de0b5c0d98ae680df13dc37880991131015624b8d8d0a5a2282029c243048900a602a80530f4d007600e83f90462049c014866d027a01bc2fd825280df00a42fd838907320e6c1fc839f003a0d9401480db073a19b409e84f70452004c3f08c37173a01bc16382c3187630e411b8a6b06560e541c881a107a61212037c72f1366281c4fb891f018222fa014c39d003a0e7c1fc866d073604f41b28399071200a411480130fc20532014c53309ae15ac01484bd02161d1c66640298a52044c29982b1072232242d383ff0caa12140648a6b0b86161c0da82e0803b007408a8231038e03a4071806f030600a40e180d7027a2e2c041856f07360fe42068122810720d40b8810a803b0074041802501af035c2bb8818803b04f4336839b04620074041c1db170e020a00ec3f9073a004c758839f04520e641b28dab0506007414c84f9025a01d407c872f0ea61d743ad83e509da34f2041c3651b560e6c04182a883072adc0e3413d87f204f427b851703ee0d940b081db1ce6060a09ec1f703b60d9429e8261027a0e2a130c5330a2e0954108892483ef08c434381be83b70e6c1fc8231073a10320bec3990257006c05440c783ee145c11881d90b65018e1188062810b005c0118ac88037021421081691aaa14740b485cb049a108422a825102d2021422a801f010a05a423a80c70a6213d42288f170256104474d8a551d020a0c00d856908ee144441e899b12ce0be454c84e716b20ff44c282610cbe0d0450d4169849a11ac0c98cc107ed006e063824b08d610842b484770a2214c427a8271057a009c00d84391546115c0be823103b605a405e41db8ad2031c235847708420af4013801b04e210e422b817d046214c46bf824b096a076c03e8792810b031c125807f018e09342e5840f049610842b4853109ea0a7c6548451052e0d2404240c78dd20f6436e833b067e11ac37f80591a6e0ddc37286d91caa14842498669018e1aa21bbc6ff00b234dc2988d8d1bbe1a8a19fc4750dd90cee69b847508d60cec37286ed0dd21b5427e85ee85e314e42f482030f6e05cc41542cd886610ea132cd2104c90b2e0cd8c2882870a340a141eb8a72194c2f4884c82c7361c45040ff86ee1cec0f5873105e20e040b187410a020b3404883fb05961cd420085550d161a3431a8427067e) (q (ReplayFast.packedGroup 6 0x134069819b0c36000c2cd8b5b0b1629dc0f084a3010206a459e40319622034c27a84f704e60c540248e57017e2b0c5978a7701fa00c45ad402d805a150425a846300c900b61aa80d309ee13d42a38015096200b406a81dd083900b6258830701660bfc069832d09e613dc1db80f500820b1427a842b07fa00b420f814900c2027c097807900e213dc02c84f50a9213cc02581c70356186407385c51cca0b4a038c26f063a13d427980e500e101e65c28add15f2073c19283d6805b0c1c05982ff09e613dc1db80f505e60ee40788aaf005a01e42d08cef0c36012c59540f189ea13cc18e826f0892039430640d381a613d4279847b08ce084a069c2d501a5039656983d5057103665b18b67058a2a2a069c541096a13d426784f309a612bc109846108f501de27a854902b601da067c861165d02765aa8b0b0cb62aaa03bc5b302fd012e02584f50a9213dc0bf8123158e0ab4183818280cb13d4279847a808301040328962808311c40204065808211d44b087a700ca224c25d896480df127c2174065819e01dc04e806f00ca0f7c00e89ee80df0f6c020853300de08c42b8409d820e010203bc09d039a003c03b409d80ee033c4238205013901de067804100ee041c49040cf9126033c29b804108ea258440d87a71bae18fc62c860b00820f6c29b82690a6625944ae83bb1c49033e03b809d808211d44b087a702ea06c41ed817f120607944a2821f163e0df203bc7a700820db429b8153112501064b38041013a0ad2020c07712c2033c4b389610082000203bc96709d601dc290866b01b203c42de8629091e27d445085210cd218842f18087046203944f584ad01a604d2078c441030201644b380e5827a105a06cc9670a4219a422084eb00ee195c38d85de81a70de41b140cf801e000203ec1771d4a062a021c0591b19006e020807d0086006a052c82f0bbd01f603e8231038a0156126823100a901f6275804300b21484334800f00ce177c03e8825012f123c414407d808600ec24989a080cf23a401d882e80ab092c21085cb00fa18541284043808214843348043049a093c287833d06220fd41188251038a029411f807d15d1010e32284eb04da347413f86f70a8a177a020c013003f007c0858040803f01040698041001e019c020801f096601542b6883d012e039402140978082140c00f407f8186038a033c519036d01062b6818f0082113c02a807f02ae019a03fc22f191e01fc067405f99161482020c50f00be0bf404b804101b2055c124813915de39c419c409780aa1d1c6ae8b8680bf14ec06c805f012e0d746de40eb921a22744c5897f0e7213fc70340d9845e071202fc27906710156209850f01b2017c67e856d0ac638141f780eb1a620152075c335157901561f7800b00aa0ce403e88c501b6243427f81f10a3619a42f1860f0401036602f80d907da321c26781ff1c09036667e800b00aa223427f882f0c8a024446483e506b238aa02fc64500aa33f4005882f01b221441b58f071aae243c02f8d5b066a059c04882eb0ab603c40fd8873125a016463b40d999fa01541b58f0705ce068c20283ef045e34bc2b68531085e09643b0807f116a085c02483a901d50286054810b0142115406c8169002503660548569031a11d423b8113022e26ac2b2897712ce26144c8849106be0852050c0a1062204aa050c4750216089406c847708ea08c420681210141042e05486c30a6215dc085866d02a211dc6ef80091ce216dc57785f4822719b401540478a5e2a22015c1130842137428e88690622006c009811308ea3a6c7408a55008e1b3435886c500561a7a023c04708ea04541c4834e822b0c4400d8869044a0282023c3650a1e14c427a81610966011c3048daa822711ac29885690b5e0a742108d9b073608f417d811f0601011e02385311d29042e12484ab1505040e290866909d6177c761825e80d701ac14d4003800607b207bc00314dd02de00180b681d3000c3bb40e38006368206bc0031659032e00180ca819b000c2be408f8006023a064c0030afd028607c810304e9027606480cd0882073404e80e3118222842f884fb0cd20b44141858101ae004405040d78c9e10d4247893e813b03241fa839901ae11040e6809d0cd2230445c88a1117a181c24e82bb116d038e06480d782ee1e9a066c16d019337dc3208d8712c9031e188847a818307a453b8d0e817b06240c940a182620a2c22640838132020c05088ad0ffe07943c540a1814202644a581e50f59028604180a107561c72050c5270a9e020c04c8833097e11040bf80650286215c1d78c15029e218a04cc527119d020e26c80828113149c18940838a4e153c03282bf0ace141c27980830962334c216832d06b608c41c6816b0179020e2a78065057e11041ce82a50842020c2b3853109e60c4c06380888127149c177408384ee264a035c28d098214d408d4069897e050a032c99300ca01a40e68479132101a623b810713e1019e697815080cb01944ae806708ee262a033c89912da20344108473131a19b46d8828f12f5019603288991316203431b882080cb11dc4ae4007865a04ea001c6e7000e000c57882a70ca1001e032800701521c1a032c00700060194328866b0be2146c38484fd0131019600380650dc61b840018519046901960358069086e123424587090926) (ReplayFast.packedGroup 6 0x10d4084402187a200b2008c033012e0084019801104f614843338df70c9e190427585df00b220b441486a50fea207c27d80ad1b0e049419b8283050e0a4440e81f507e21dea019cdf70322190445088170f01004628c8011073600cc063803a80670e6401080110a42199c62c866b1bee13ac04b8067006600b2033c36704f6193c27585df105a20a40d68826804314843358df70c821104275801b07f2019c69b8d09005a008442885df0c061aec0c886aa804301b40108d1d0b8e00ec14180ad0d5d019e20b824d003614843358df70c8211042758067073609b401d82931052123c0568047050600b403dc3f900f60d9c2f98281023e0a82033c5210cd637dc043844110a213ac03383c10101021e40e81911129019e220803b00ce024426a881c810b0dd400d83b907be040a030c2890081002e1d1800b045e01842bc8265044d01861fa825500c1002e117822307620ed4085815f010a18141a2800a810b042c1da83b102be0a942948074809315dc0244083846201e2040c6450059000e001887c80ff000c1f4407b80061bc203cc003033d01de00188e280eb000c6da4073800602aa038c0030fe501a60018c6c80cb000c0684061800616e202fc0031955012e00181608093000c2a64033808e0242009c66d1049002e00980330092012c00580ea8097000c03940498732002c00f826b0092012c49e893310263b0a025c0410016012c024826b005a018400f805f0ce218d433385eb18b219a4316866b09d613fc0f8820b0122011c03288770926299a032c3dd08020c643d2885d16c2059411d82390bce0d0c074808f036a170406283c5078611f41b082e280c32fd4005890c80bf17c443f4033873e000c02f83fb045e0124025800b003e05fc2bb854d033e210424f802d04aa00cc16d82d306be0f7c2f883471d8619a4681862d020a0f1c23f8d0680bf113c024c00b0092007c4d2404980be012400e832280930e7c001804100be17c43338c590cd21884030800b0aee01240a28a1f12fa23340164061810e0184223887a80c314641138dcc80bf000c02f83f5045a002c00f806101b6022c389823315be19344d0849d133e2d440df808519a9018602f85f10cd2178c0af804b0016243405a8e0a80bf002c00f800314ce33b42bc822d07d236d429d802d102a0b7c06082dd017228aa025c00b11390126001822f0aee04340cf802c808b0c4c0204035875603fa018c05906f500b644c802d075600d4016847101fe00c40bc802d008a012402f81430095017e51a85fd0fa9012632485e90726080a022c39d005900c607f802d00be011400e8035009225f423c804100621f7a024c7ad005a0e9c02080ff00be011400e80590462012429584bb00620d2c33f8eb714110116022886501fe00b41d3839d008201a442b405f874600b2024c02d1326020c01a404588ea00b201ac035005b264401689930036044c4c5802d1322264c00d866d022601241cc8044809300b44c88993003619b44068820805b264402f8065132220840308049131602440c6814b00590186032899109f61484334864f0c822084159852b003a0182032c0651042264402fc05f1ae6226202fc54f00bd019600e80030cfe36d40508065131601644c885210cd218842f184fb0a562264048897b06c6061c1a884cb0889019605089910a4219a4295898b00c322644b6812512f5017e0d3898a80a30e0c020404d851a0102025c47900810126188898a808b1ffc01d88de806b11d44c5403182ee050a016cec30922212c0508a16800f122456580348007000c16a800700060afc06983fd09ea15242a084f7096a11cc110849b1e6e09f466781bf0032009c0168a7f165e2c9c0598b191636013418b81cb04222b34590813f0b1a032c56982f3055a10fc591402d89ea13cc27b80e700363294169400380062a1400180d309ee13cc0038a8f008200b454582c1152a10b453a84b115360c940e783b701ea040453d807f14e100b603284f509ee0a940018007151e00b43f18a6d05e6014406983fd09ea15242a084f309ee29fc0e3807b01ce167400d846305a62a6c6878c8109f60c9402c85c5016e18e2016c4f509ee0a942a0830708c612d2003c39101a5000e06983910082034c1fe84f509e613dc0018007058e0b0c2898b75085a016402f82a2800f010427a84f7054a034c27980d916c610b42588b07076e2db407a81cf064a2b5c0718b470186040455f40038082034c27984f705e6000c00382c705862dd421684b1076e2dec0e78ad9005a2c9c0cd854315560c0c5b8832101922c2a016c2c309ea05fc1728b48800f010427b84f50a8e005406984f301b22d8c2168355016612c41db8b6d01ea073c1928ad707ae2bcc003802d03362c8c0eb8076805b2b5c2588b6d039e00b459180c9160d00b625880f501a600b45548087151900b6179854709ea150403a81e3061e06c46db83cd01761062001c2f301a613d427984f7000600b42168307076e2aac07a803103c606c40dc81e7164d00c60cd804b164d00b627b84f50a8e00542a084b5005a0c3402282ab004e0692016c4f70a8212d402080d309ea09cc18a8e57017e033c53b819b0139000e27a84f70a8e00540208541058a00b41a98d0f162200c40ef8b7f004e0c740248b2f000603ec570404989ea048a001cb110166))) (q (ReplayFast.packedGroup 6 0x1642088009003a16f4648808903f9007e04380030036002404d801700b2104400e80aa802f0c4400d800902fe029411783f500f10046001801b001200440d3817e8023006c00480030066014402c8049007600ac295804d002e004416680b3003d0126024804d80360024044404980362c7c026822f07f60122026cb1d00a2016400b801b001200740368043009a019a028c03300360c4402e8b1f00ed013600880ad00e1007e042801d00a1006e043801f0036016402684110006007404d804300ce14e42f48003013633742658e990065007e00d8059009a0074001809b00660284008805d00d5006e0218087011e0134001801d00fe01ec188852b002201d400f801b086a0f7c0418652809b023c021807b009a01b4147806e809b0a0c0c68e4d009901ee03d80668113002c052408382ee00ca037c0a10021007600b8011091e007a000c01d000205fc0374081986e010461c406f873a0004037801d073e000c0408b310452025c12980a518490206052849e80030e6c1ce800080df05f4037407d98822e8c0208c4680f3127c024406f873a01e409e806f011e01ee0f2803280df15dc052817f00dd01e61ce813d00cd01c6147806a809b0134008400f801e098a035c4ed03d50176038801080830b0c020405b858a010202bc2c70081015602b804080a7016c020403580ba0102018c285008100b61f7802c804b0dac016401b8a6600b200bc003034d005602780f6801f110412b400b800602a2000c0010007005c04e800f001611e423a885107f6000c157839d0029000e00b800b08ea003c428847900a615a4001827116fa0c2a001c00b08f2010404e8089049a141c23a80530a62000c26f801901d9005e00584750462071402a809c801f02741b880910062003c126800b08f20104283847500a60dc42b4801702fe006c1d980ff006a00941f283dd005a34d403587670f021ea40bc82af00f609c4293820680d700c4007801700d607943fa406b8016003c01880170ad20dc4029847500360ecc07f8507006a00941ee802d06ce0fe40bb8ed10bee18f464d4035904a07943d84025804a00d40f28780806b064421440258f1e0f3c214401b80b2225c4bf8981103e1eac03e85fc802f002c23c804108ea014c2b48531046201a4134866d0ab20f6c4b5897f1302083c016400f801611e40208371006211d41ba8059012201ac2b4889d0a0e02bc01a400b80a60dc4053809d004a003c0088433002e0dd402c801b00f2002a00dc09d004a006a00bc09d004a003c00880530106125c00b80808107009404e800f014a014c053809d004a003c03c8371002210cc263801700b101e600884c5010e019c0568e40804b0dc42b48531014201a433680830022027c03c897d010a009404540798ad2020c04f853100d202840088053014e0f9c03640318062023c0ab809c806302e404980b90cda14c42b4806908f2010405a841b046201e4016894906be09a41ed805306e2023445988a9066200c2046c08d09422ff41d58742811b18943088951011a251a05ac0b90cda25242b484750a0e0dc445889cd075602d43a240b986e211d423c809d033202e44a78091112200dc0e88b830c9217a43238627008207f426584a1073a252205cc05312a101f632485e900f900961a58024816f149c60d40b5815e253a023c1f1008d027602985690bc20bdc55a407182ee021a029c5a91aae1434298845f071a01c2005c0a5098d0026005857700a608b435683290011014e00e83b7003e11cc05380b51b7a0d341ab8053016e03bc0858011045a02740ce864b08b502de36181ee80a71b0c029853a816b11cc116853b03c20b62059c473014d004600889a2815b00442d640ab80220bc2053c011134d029600880e6813f004452a409d8022154204dc0111d61025e00887e0811f00444aa408b80222842043c0111145021600888d88103004442f407f802226ba036c01112ed019e008882a808f004448940438022261201dc01111fd00ce00887b680570044403402580221f6a00fc0111355006e008800f0af5005e1cd847a8027008c00b80250135004600980a9002213ac290866b007600b400d8043078225c200dc01f006600ac00d80750a3208240ae8f2c8057004401d802d003e15d4019800b104a00ac0bf889d010a05cc037897e8077007c019853300ea00ec117801a807701fc00fc0910a4219a400f806702da011c00885210cd2178c44e81fd09960d4401d4047802213ac02340678a4219a400884eb008e097400f4047808e26844b884910149011e00888ec8087136c4d0403b803a25fa00fc01f0022004c420802b0085007e00884eb0a4219ac048801f04d600b4023802b814e268200fc0330037004401d88248027006c33680330056006c0088013003e00ee00881e5129d00ae015801a806700443d880330a32044c0d3403380361382008c033003a0042019c5210cd2188401d804100ce00b476680330cd613ac301896a80cf00ec02080330b1200cc033803b0a4219a432080ad002208c403f897d0082148433482cf141d019e019803b0082148433486411a9e086c4ba403b8742006c02c803300763b0c03387c30fba0fac3e9406780360cba01dc48f092a25d4019c011170e004401985210cd2036c14a8d8480671484334864f0c8200444508163091e) (q (ReplayFast.packedGroup 5 0x140038011000208ac5cc40018016001c00b8001046209545cf80450066003c039854a8023002c0028b99172e333c164802c801b0064009800b000a001c00b80010bb60a943f18b99001a00440168b96802300040058017170e0a92006cb870455001600380170002003400d803500aa0044002805b00ae002c00a80450fc630a4793822a802b001c3908017072200246378049057a30046218bf104ce048c0a080c3184e05bc00a4011803612c4005801700a600d400680070002007400f82cb0022010409b80230041007e00c8051003e05fc02580628023014c01a8019040a0c1442181f9199e030c18481d305960c9417a80d7002200ec43680e0803b0064258800b000e005c000820507222df454b80271bd6048c34381f9060a210c18480e10186004417a83270642313200dc007002e000400e801b152e37ac0aa401b803a005c002805700520e4462187b900360242014c007006e1c4200ec007002e00740148710803b005c0178041003a00e407d8c01006f00340038017006d00e60068007002e00ec01bc04301f100be00c82051806306c05884a501f61992011c19b173d002600c80a300c2002200fc01909ca330200cc02b0031007600387108033005c00c401b803a006a00cc0250032002c0cb8195014602540138685003d00661fd8255008e017413e8003007a002c0bf8255032a00640118027009a00bc54b80ed0072008402f805903ca00da01cc081173900b6016803880c300b43a4405f805a0dfa004c10f00110176134800880b300b410c4037805a00da028c50b001101362848008808f15bc004403d805a094a018c527001100be02f80bc800b002423c8004800f0eac004400580120eac00483a30012001c0008047169e00bc002803100d20a94088846d038100c60048cd1030a30ac23a822a805f001c0048001008e2d3c292802f185600c41188069054a11b44e84031801211d4668822a805f044422a8b8710da3272003c00100b230740238bf319a21c845a68c41007a2e8c03e8391180a31440618133091216d423282ed0b62166406f802f00c200c4003801500562f7c0f9816f16fa30ac69c8c4b037a0c7c618848105c5011e0048047169e33440218c41000200ac5be84750616003a024c2bd000237aa023cb4f008a010e2ed81370012148c22880648077002429380b71bea010460c403396e60022016c099001100ae2388008804b0e8c00440219852309c0208b98803f0af4022401d8802009200dc0090a120ff42008397005a2df4010401788f20022008cb9d03363092004c0010086021c00f80dd04ea021c00b80110036087402380030136) (ReplayFast.packedGroup 2 0x62000c012802b000a001c00b800b001a00041c8800f1732004412a8008802300641028049057a099c5cf8b95174a2e4c01f804f0282030c07985b5019a05646678b9a801f048c12a800905790006005800104aa007a000c00d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21881 : (runProg 6 (evenMask 217) (s21881,get4 s21881 0) p21881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h24 h28 h29 h30 h64 h68 h75 h78 h80 h83 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u19 := (R u83 Z917 83)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s21881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5201 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1312 u28 28),Z5701,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2404,(R (R Z7249 u28 28) u75 75),Z2404,Z2404⟩,Z3645⟩,⟨⟨Z289,Z5312,Z289,Z289⟩,⟨Z1706,(R Z5976 u68 68),Z1706,Z1706⟩,Z2729,Z3877⟩,⟨⟨(R u108 Z588 108),(R (R Z5418 u29 29) u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1952,(R Z6304 u80 80),Z1952,Z1952⟩,(R u57 Z3029 57),Z4624⟩,⟨⟨(R Z913 u84 84),(R (R Z5546 u29 29) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2161,Z6656,Z2161,Z2161⟩,Z3321,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5227 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1430,(R Z5734 u117 117),Z1430,Z1430⟩,⟨Z2454,(R Z7502 u28 28),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1757,Z6032,Z1757,Z1757⟩,(R Z2848 u56 56),(R Z4187 u84 84)⟩,⟨⟨(R u78 Z696 78),Z5453,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u7 Z1993 7),Z6366,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R Z4785 u29 29) u90 90) u93 93)⟩,⟨⟨Z1046,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1046,Z1046⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z6841 u28 28) u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3375,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5251,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1579 u29 29),Z5772,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2560,(R Z7743 u28 28),Z2560,Z2560⟩,Z3776⟩,⟨⟨Z387,(R Z5362 u90 90),Z387,Z387⟩,⟨Z1819,Z6148,Z1819,Z1819⟩,(R u57 Z2942 57),(R Z4291 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5505 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2041,Z6484,Z2041,Z2041⟩,(R u126 Z3200 126),(R (R Z4825 u29 29) u93 93)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),Z5611,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2316,Z6900,Z2316,Z2316⟩,Z3446,(R Z5119 u84 84)⟩⟩,⟨⟨⟨Z163,Z5276,Z163,Z163⟩,⟨(R Z1655 u80 80),(R Z5848 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u116 Z2645 116),Z3833⟩,⟨⟨(R u78 Z467 78),(R Z5392 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1893,(R Z6214 u75 75),Z1893,Z1893⟩,(R u121 Z2960 121),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R Z5526 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2100 57),Z6600,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3259,Z4903⟩,⟨⟨(R u71 Z1175 71),Z5657,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2356 62),Z7003,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3563,(R Z5171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5207 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1364 u28 28),Z5709,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2431,(R (R Z7256 u28 28) u75 75),Z2431,Z2431⟩,Z3656⟩,⟨⟨Z296,(R Z5317 u90 90),Z296,Z296⟩,⟨Z1723,(R Z5996 u68 68),Z1723,Z1723⟩,Z2741,Z3881⟩,⟨⟨(R Z621 u14 14),(R (R Z5423 u29 29) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1965,(R Z6320 u80 80),Z1965,Z1965⟩,(R u121 (R u107 Z3047 107) 121),Z4691⟩,⟨⟨(R u83 Z954 83),(R (R Z5559 u29 29) u93 93),(R u83 Z954 83),(R u83 Z954 83)⟩,⟨(R u108 Z2177 108),Z6680,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3325,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5231 u29 29) u93 93) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1445 u84 84),Z5741,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7524 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3715⟩,⟨⟨(R u7 Z335 7),(R Z5341 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1761,Z6070,Z1761,Z1761⟩,(R u120 Z2859 120),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5463,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u71 Z2007 71),Z6376,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3124,(R Z4798 u90 90)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5580 u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6884 u75 75),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3385,(R (R (R Z5104 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5258,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1588,Z5778,Z1588,Z1588⟩,⟨(R Z2582 u52 52),(R Z7753 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3783⟩,⟨⟨(R u1 Z398 1),(R Z5367 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6172 u75 75),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2946 57),(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R u71 Z751 71),(R (R Z5511 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2055 u56 56),(R Z6542 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3206 126),Z4839⟩,⟨⟨Z1129,Z5630,Z1129,Z1129⟩,⟨Z2330,Z6920,Z2330,Z2330⟩,Z3471,(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5291,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1663 1),(R Z5871 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u83 Z2658 83),Z3859⟩,⟨⟨(R u78 Z484 78),(R Z5397 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1919,(R Z6236 u80 80),Z1919,Z1919⟩,(R u121 Z2964 121),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z5531 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),Z6612,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u120 Z3292 120) 126),(R Z5060 u84 84)⟩,⟨⟨(R (R u24 Z1205 24) u56 56),Z5666,(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨(R u126 Z2377 126),(R (R Z7043 u28 28) u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570,(R (R Z5179 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5215,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u83 Z1372 83),Z5715,(R u83 Z1372 83),(R u83 Z1372 83)⟩,⟨(R u107 Z2438 107),(R Z7361 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3670⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1732,(R Z6004 u68 68),Z1732,Z1732⟩,(R u62 Z2780 62),(R (R Z3996 u29 29) u93 93)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1976 u118 118),(R Z6330 u80 80),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3057 121),(R (R (R Z4754 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R u83 (R Z964 u67 67) 83) u84 84),(R (R Z5564 u29 29) u93 93),(R (R u83 (R Z964 u67 67) 83) u84 84),(R (R u83 (R Z964 u67 67) 83) u84 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6715 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3339,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5237,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5752,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2507,(R Z7647 u28 28),Z2507,Z2507⟩,Z3738⟩,⟨⟨(R u7 Z339 7),(R Z5346 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,(R u120 (R u116 Z2910 116) 120),Z4248⟩,⟨⟨(R u7 Z707 7),Z5472,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2016 71),Z6392,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4815 u29 29) u93 93)⟩,⟨⟨Z1076,Z5592,Z1076,Z1076⟩,⟨(R u108 Z2281 108),Z6889,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3413,(R (R (R Z5109 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5264 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1600 u93 93),Z5821,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2589 116),(R Z7760 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3805⟩,⟨⟨(R u65 Z421 65),(R Z5372 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6188 u75 75),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2950 121),(R (R Z4375 u29 29) u93 93)⟩,⟨⟨(R Z779 u14 14),(R (R Z5516 u29 29) u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u120 Z2068 120),(R Z6560 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3230,(R Z4855 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z5634 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2342,Z6927,Z2342,Z2342⟩,Z3521,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5297,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1689 65),(R Z5958 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u116 Z2697 116) 120),Z3863⟩,⟨⟨(R Z518 u43 43),(R Z5402 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1923 u117 117),Z6260,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 (R u57 Z2972 57) 62),Z4516⟩,⟨⟨Z873,(R (R Z5536 u29 29) u93 93),Z873,Z873⟩,⟨(R u121 Z2126 121),Z6630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3302 126),(R Z5065 u84 84)⟩,⟨⟨(R u57 Z1239 57),Z5685,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2386 126),(R Z7129 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3611,(R Z5192 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5222 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u83 Z1385 83),(R Z5728 u117 117),(R u83 Z1385 83),(R u83 Z1385 83)⟩,⟨Z2443,(R (R Z7445 u28 28) u80 80),Z2443,Z2443⟩,Z3690⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1746,(R Z6020 u68 68),Z1746,Z1746⟩,(R u62 Z2792 62),(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨(R u78 Z685 78),Z5435,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u7 Z1986 7),Z6354,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071,(R (R Z4770 u29 29) u93 93)⟩,⟨⟨(R u83 (R Z969 u67 67) 83),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u83 (R Z969 u67 67) 83),(R u83 (R Z969 u67 67) 83)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z6796 u28 28) u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3355,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5242,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1571,Z5766,Z1571,Z1571⟩,⟨(R u121 Z2541 121),(R Z7734 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨(R u7 Z343 7),(R Z5353 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1791 u43 43),(R Z6112 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2938 57),(R Z4271 u90 90)⟩,⟨⟨(R u7 Z716 7),Z5494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2022 71),Z6468,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4820 u29 29) u93 93)⟩,⟨⟨(R u24 Z1088 24),(R Z5604 u117 117),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3427,(R (R (R Z5114 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨Z158,Z5270,Z158,Z158⟩,⟨(R Z1605 u93 93),Z5837,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2613,Z3823⟩,⟨⟨(R Z436 u75 75),(R Z5380 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1873,(R Z6206 u75 75),Z1873,Z1873⟩,(R u121 Z2955 121),(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5521 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u120 Z2076 120),Z6580,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R Z3234 u64 64),Z4883⟩,⟨⟨(R u71 Z1169 71),Z5645,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2347,(R Z6940 u80 80),Z2347,Z2347⟩,Z3545,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5305,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5968 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u116 Z2709 116) 120),Z3873⟩,⟨⟨Z548,(R Z5411 u90 90),Z548,Z548⟩,⟨Z1927,Z6270,Z1927,Z1927⟩,Z3018,(R Z4540 u117 117)⟩,⟨⟨Z882,(R (R Z5541 u29 29) u93 93),Z882,Z882⟩,⟨Z2145,Z6644,Z2145,Z2145⟩,(R u126 Z3306 126),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u121 Z1277 121),Z5692,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7179 u75 75),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3619,(R Z5196 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5202 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5703 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2417,(R (R Z7250 u28 28) u75 75),Z2417,Z2417⟩,Z3647⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1712,(R Z5984 u68 68),Z1712,Z1712⟩,Z2735,Z3878⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R (R Z5419 u29 29) u93 93),(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1954,(R (R Z6312 u28 28) u80 80),Z1954,Z1954⟩,(R u57 Z3031 57),Z4627⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5547 u29 29) u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2162 u44 44),Z6664,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3322,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5228 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1439,Z5736,Z1439,Z1439⟩,⟨Z2458,Z7503,Z2458,Z2458⟩,Z3710⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1758,(R Z6036 u75 75),Z1758,Z1758⟩,(R Z2849 u56 56),(R Z4192 u90 90)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5454,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 (R u108 Z3105 108) 116),(R Z4787 u90 90)⟩,⟨⟨(R Z1047 u29 29),(R (R Z5575 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z6843 u28 28) u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3378,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5254 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1584,Z5773,Z1584,Z1584⟩,⟨Z2570,(R Z7745 u28 28),Z2570,Z2570⟩,Z3778⟩,⟨⟨(R u1 Z389 1),(R Z5363 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1822,Z6150,Z1822,Z1822⟩,(R u57 Z2943 57),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u7 Z725 7),Z5508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2048,Z6492,Z2048,Z2048⟩,(R u126 Z3202 126),Z4831⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R Z5613 u117 117),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2318,(R Z6901 u75 75),Z2318,Z2318⟩,Z3449,(R Z5120 u84 84)⟩⟩,⟨⟨⟨Z164,Z5285,Z164,Z164⟩,⟨(R (R Z1656 u80 80) u88 88),Z5852,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u116 (R u83 Z2646 83) 116),Z3840⟩,⟨⟨(R u78 Z473 78),(R (R Z5393 u90 90) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1894,(R Z6216 u75 75),Z1894,Z1894⟩,(R u121 Z2961 121),(R (R Z4403 u29 29) u93 93)⟩,⟨⟨(R u83 (R u65 Z849 65) 83),(R (R Z5527 u29 29) u93 93),(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨(R Z2105 u43 43),Z6602,(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3260,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u24 Z1187 24),(R Z5659 u117 117),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u62 Z2360 62),Z7022,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3564,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5208 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1365 u19 19) u28 28),Z5710,(R (R Z1365 u19 19) u28 28),(R (R Z1365 u19 19) u28 28)⟩,⟨(R u107 Z2433 107),(R Z7262 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3663⟩,⟨⟨(R u7 Z303 7),(R Z5320 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1724,(R Z5998 u68 68),Z1724,Z1724⟩,Z2744,Z3882⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z5424 u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1971 u118 118),(R Z6322 u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3048 121),(R Z4719 u117 117)⟩,⟨⟨(R u83 Z956 83),(R (R Z5560 u29 29) u93 93),(R u83 Z956 83),(R u83 Z956 83)⟩,⟨Z2187,Z6688,Z2187,Z2187⟩,Z3326,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5233 u29 29) u93 93),Z35,Z35⟩,⟨(R (R Z1446 u84 84) u90 90),Z5742,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7526 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3733⟩,⟨⟨(R u7 Z336 7),(R Z5342 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1762,Z6074,Z1762,Z1762⟩,(R u120 Z2860 120),Z4212⟩,⟨⟨(R u78 Z703 78),Z5466,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u71 Z2010 71),Z6378,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4799 u29 29) u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6885,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3386,(R (R (R Z5105 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5260,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1589,(R Z5784 u117 117),Z1589,Z1589⟩,⟨(R Z2584 u52 52),(R Z7754 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3786⟩,⟨⟨(R u1 Z404 1),(R Z5368 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1845,(R (R Z6176 u75 75) u80 80),Z1845,Z1845⟩,(R u57 Z2947 57),Z4347⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5513 u29 29) u93 93),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u120 Z2059 120),(R Z6544 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 Z3209 126),Z4843⟩,⟨⟨(R u24 (R u7 Z1132 7) 24),Z5631,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2334,Z6923,Z2334,Z2334⟩,Z3472,(R Z5140 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5292,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1666 1),Z5926,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 (R u116 Z2693 116) 120),Z3860⟩,⟨⟨(R Z490 u90 90),(R Z5398 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1920 u117 117),Z6240,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z5532 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6620,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3293 126),(R Z5061 u84 84)⟩,⟨⟨(R (R u24 Z1206 24) u56 56),(R Z5668 u117 117),(R (R u24 Z1206 24) u56 56),(R (R u24 Z1206 24) u56 56)⟩,⟨(R u126 Z2380 126),(R (R Z7072 u28 28) u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572,(R Z5181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1374,Z5716,Z1374,Z1374⟩,⟨(R u107 Z2439 107),Z7367,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3675⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1741,(R Z6008 u68 68),Z1741,Z1741⟩,(R u62 Z2781 62),Z4023⟩,⟨⟨(R Z651 u93 93),(R (R Z5429 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1977,(R Z6332 u80 80),Z1977,Z1977⟩,(R u121 (R u107 Z3058 107) 121),(R Z4756 u84 84)⟩,⟨⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R (R Z5565 u29 29) u93 93),(R (R u83 (R Z966 u67 67) 83) u84 84),(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z6738 u28 28) u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3341,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5239,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1553,Z5761,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z7649 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z5347 u90 90),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R Z1787 u43 43),Z6092,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 (R u116 Z2921 116) 120),Z4251⟩,⟨⟨(R u7 Z710 7),Z5482,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2018 71),(R Z6456 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4816 u29 29) u93 93)⟩,⟨⟨(R u24 Z1077 24),Z5596,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2284 108),(R Z6891 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3422,(R (R (R Z5110 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨Z155,Z5266,Z155,Z155⟩,⟨(R Z1601 u93 93),Z5822,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2590 116),(R Z7762 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3806⟩,⟨⟨(R u65 Z422 65),(R Z5375 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6196 u28 28) u75 75),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2952 121),(R (R Z4379 u29 29) u93 93)⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5517 u29 29) u93 93) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u120 Z2070 120),(R Z6568 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3231,Z4857⟩,⟨⟨(R u7 Z1145 7),Z5636,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2344,Z6929,Z2344,Z2344⟩,Z3524,(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5299 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1692 65),(R Z5960 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2698 116) 120),Z3864⟩,⟨⟨(R Z519 u43 43),(R Z5406 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,(R u126 (R u121 Z2992 121) 126),Z4523⟩,⟨⟨Z875,(R (R Z5537 u29 29) u93 93),Z875,Z875⟩,⟨(R u121 Z2128 121),Z6632,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3303 126),(R Z5066 u84 84)⟩,⟨⟨(R u57 Z1244 57),Z5687,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),(R Z7132 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613,(R Z5193 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5223 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1390 u75 75),Z5730,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2444 107),(R (R Z7446 u28 28) u80 80),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3691⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1750,(R Z6026 u68 68),Z1750,Z1750⟩,Z2825,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R u78 Z686 78),Z5437,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u7 Z1987 7),(R Z6362 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4772⟩,⟨⟨(R u24 Z982 24),(R (R Z5570 u29 29) u93 93),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z6819 u28 28) u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3357,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5243 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1572,Z5767,Z1572,Z1572⟩,⟨(R u121 Z2542 121),(R Z7736 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z5356 u90 90),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u107 Z1805 107),Z6124,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2939 57),(R Z4272 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5495 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2023 71),Z6472,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3195 126),(R (R Z4821 u29 29) u93 93)⟩,⟨⟨(R Z1101 u30 30),Z5606,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2297,Z6895,Z2297,Z2297⟩,Z3437,(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z160,Z5271,Z160,Z160⟩,⟨Z1606,(R Z5839 u117 117),Z1606,Z1606⟩,(R (R Z2635 u19 19) u52 52),Z3824⟩,⟨⟨Z440,(R Z5381 u90 90),Z440,Z440⟩,⟨Z1879,(R Z6208 u75 75),Z1879,Z1879⟩,(R u121 Z2957 121),(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R u83 (R u65 Z840 65) 83),(R (R Z5522 u29 29) u93 93),(R u83 (R u65 Z840 65) 83),(R u83 (R u65 Z840 65) 83)⟩,⟨Z2078,Z6582,Z2078,Z2078⟩,Z3255,Z4887⟩,⟨⟨(R u71 Z1171 71),Z5646,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2348,Z6976,Z2348,Z2348⟩,Z3546,(R Z5155 u84 84)⟩⟩,⟨⟨⟨Z270,Z5306,Z270,Z270⟩,⟨(R u65 Z1700 65),(R (R Z5970 u68 68) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 (R Z2716 u84 84) 116),Z3874⟩,⟨⟨Z551,(R (R Z5413 u90 90) u117 117),Z551,Z551⟩,⟨Z1945,Z6272,Z1945,Z1945⟩,(R u57 Z3019 57),Z4551⟩,⟨⟨Z897,(R (R Z5543 u29 29) u93 93),Z897,Z897⟩,⟨(R Z2157 u44 44),Z6650,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3318,(R Z5071 u84 84)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5694 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7185 u75 75),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3620,(R Z5197 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5204 u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,(R Z5704 u117 117),Z1341,Z1341⟩,⟨(R u107 Z2428 107),(R (R Z7252 u28 28) u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3649⟩,⟨⟨(R u78 Z291 78),(R Z5314 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1714,(R (R Z5990 u28 28) u68 68),Z1714,Z1714⟩,Z2738,Z3879⟩,⟨⟨Z599,(R (R Z5420 u29 29) u93 93),Z599,Z599⟩,⟨Z1957,(R Z6316 u80 80),Z1957,Z1957⟩,(R u57 Z3033 57),Z4647⟩,⟨⟨(R Z915 u90 90),(R (R Z5549 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z2164 108),Z6670,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3323,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5229 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5737,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,(R Z7522 u28 28),Z2463,Z2463⟩,Z3712⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1759,(R Z6044 u80 80),Z1759,Z1759⟩,(R Z2850 u56 56),(R (R Z4197 u29 29) u93 93)⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5457,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u7 Z1996 7),Z6372,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 (R u108 Z3114 108) 116),(R Z4788 u90 90)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5576 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z6845 u28 28) u68 68),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3382,(R (R (R Z5102 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5256,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1585,(R Z5775 u117 117),Z1585,Z1585⟩,⟨Z2579,(R Z7747 u28 28),Z2579,Z2579⟩,Z3780⟩,⟨⟨(R u1 Z392 1),(R Z5365 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1825,Z6152,Z1825,Z1825⟩,(R u57 Z2944 57),(R Z4308 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5509 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2052,(R Z6536 u28 28),Z2052,Z2052⟩,(R u126 Z3203 126),Z4832⟩,⟨⟨(R Z1127 u118 118),Z5616,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2319,(R Z6911 u75 75),Z2319,Z2319⟩,Z3469,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5286,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5858 u117 117),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u116 Z2647 116),Z3854⟩,⟨⟨(R u78 Z477 78),(R Z5395 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1899,(R Z6224 u75 75),Z1899,Z1899⟩,(R u121 Z2962 121),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R u83 (R u65 Z851 65) 83),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6604,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3261,(R Z5058 u84 84)⟩,⟨⟨(R u24 Z1193 24),Z5661,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u62 Z2362 62),Z7024,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3566,(R (R Z5174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1368,Z5711,Z1368,Z1368⟩,⟨Z2435,(R Z7353 u28 28),Z2435,Z2435⟩,Z3665⟩,⟨⟨(R u7 Z315 7),(R Z5321 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1726,(R Z6000 u68 68),Z1726,Z1726⟩,Z2745,Z3885⟩,⟨⟨(R Z625 u29 29),(R (R Z5425 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1974 u118 118),(R Z6324 u80 80),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3055 121),(R Z4751 u84 84)⟩,⟨⟨(R u83 Z958 83),(R (R Z5561 u29 29) u93 93),(R u83 Z958 83),(R u83 Z958 83)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6708,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3328,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5234 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1541 126),(R Z5748 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2485 108),(R Z7530 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3735⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z5344 u90 90),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1763,Z6076,Z1763,Z1763⟩,(R Z2877 u117 117),Z4221⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5467,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u71 Z2012 71),Z6380,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3129 57) 62),Z4806⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5583 u29 29) u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 Z2279 108),(R Z6886 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3388,(R (R (R Z5107 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5261,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1597,(R Z5785 u117 117),Z1597,Z1597⟩,⟨Z2585,(R Z7756 u28 28),Z2585,Z2585⟩,Z3801⟩,⟨⟨(R u1 Z405 1),(R (R Z5369 u90 90) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u116 Z1847 116),(R Z6178 u75 75),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2948 57),Z4364⟩,⟨⟨Z775,(R (R Z5514 u29 29) u93 93),Z775,Z775⟩,⟨(R u120 Z2062 120),(R Z6551 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u126 (R Z3210 u118 118) 126),Z4849⟩,⟨⟨(R u24 (R u7 Z1137 7) 24),Z5632,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,Z3473,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5294 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1668 1),(R Z5954 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u116 Z2694 116),Z3861⟩,⟨⟨Z514,(R (R Z5399 u90 90) u117 117),Z514,Z514⟩,⟨(R Z1921 u117 117),Z6248,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨Z864,(R (R Z5534 u29 29) u93 93),Z864,Z864⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6626,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3294 126),(R Z5062 u84 84)⟩,⟨⟨(R (R u24 Z1207 24) u56 56),Z5670,(R (R u24 Z1207 24) u56 56),(R (R u24 Z1207 24) u56 56)⟩,⟨(R u126 Z2382 126),(R Z7085 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3579,(R Z5182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5218 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z1376 83),Z5725,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u107 Z2440 107),(R (R Z7401 u28 28) u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3677⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1743,(R Z6010 u68 68),Z1743,Z1743⟩,(R u62 Z2789 62),(R Z4123 u84 84)⟩,⟨⟨(R u78 Z683 78),(R (R Z5430 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u7 Z1981 7),(R Z6340 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121),(R Z4762 u84 84)⟩,⟨⟨(R (R u83 (R Z967 u67 67) 83) u84 84),(R (R Z5566 u29 29) u93 93),(R (R u83 (R Z967 u67 67) 83) u84 84),(R (R u83 (R Z967 u67 67) 83) u84 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3351,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1560,Z5763,Z1560,Z1560⟩,⟨(R u57 Z2512 57),(R Z7651 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R u7 Z341 7),(R Z5350 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1788,(R Z6104 u75 75),Z1788,Z1788⟩,(R u120 (R (R Z2928 u88 88) u118 118) 120),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R u7 Z713 7),Z5488,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2019 71),Z6460,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3181 62),(R (R Z4818 u29 29) u93 93)⟩,⟨⟨(R u24 Z1079 24),Z5598,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2286 108),Z6892,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3424,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨Z156,Z5267,Z156,Z156⟩,⟨(R Z1602 u93 93),(R Z5833 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2602 116),(R Z7767 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3818⟩,⟨⟨(R u65 Z430 65),(R Z5376 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6200 u75 75),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2953 121),(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R Z782 u14 14),(R (R Z5519 u29 29) u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u120 Z2072 120),Z6574,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3232 u64 64),Z4862⟩,⟨⟨(R u7 Z1149 7),(R Z5639 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2345,Z6931,Z2345,Z2345⟩,Z3525,(R Z5149 u84 84)⟩⟩,⟨⟨⟨Z247,Z5301,Z247,Z247⟩,⟨(R u65 Z1694 65),(R (R Z5962 u68 68) u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 (R u116 Z2703 116) 120),Z3866⟩,⟨⟨Z546,(R Z5407 u90 90),Z546,Z546⟩,⟨Z1925,Z6264,Z1925,Z1925⟩,(R u126 (R u121 Z2996 121) 126),Z4524⟩,⟨⟨Z877,(R (R (R Z5538 u29 29) u93 93) u117 117),Z877,Z877⟩,⟨Z2136,Z6634,Z2136,Z2136⟩,(R u126 (R u120 Z3304 120) 126),(R Z5067 u84 84)⟩,⟨⟨(R u57 Z1245 57),(R Z5689 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7134 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3615,(R (R (R Z5194 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5224 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1426,Z5731,Z1426,Z1426⟩,⟨(R u107 Z2446 107),(R (R Z7448 u28 28) u80 80),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3703⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1755,(R Z6028 u68 68),Z1755,Z1755⟩,Z2836,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u78 Z687 78),Z5448,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u7 Z1990 7),(R Z6363 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4776⟩,⟨⟨Z1023,(R (R Z5571 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z6839 u28 28) u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3372,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5245,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1577 u29 29),Z5768,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2547 121),(R Z7740 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R u71 Z364 71),(R Z5358 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1814 u67 67),Z6136,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2940 57),(R Z4284 u90 90)⟩,⟨⟨(R u7 Z720 7),Z5498,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2024,Z6474,Z2024,Z2024⟩,(R u126 Z3198 126),(R (R (R Z4822 u29 29) u93 93) u117 117)⟩,⟨⟨Z1108,Z5609,Z1108,Z1108⟩,⟨Z2300,Z6896,Z2300,Z2300⟩,Z3443,(R Z5116 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z5273 u117 117),Z161,Z161⟩,⟨(R u24 Z1614 24),Z5842,(R u24 Z1614 24),(R u24 Z1614 24)⟩,(R u116 Z2642 116),Z3825⟩,⟨⟨Z456,(R Z5390 u90 90),Z456,Z456⟩,⟨Z1885,(R Z6210 u75 75),Z1885,Z1885⟩,(R u121 Z2958 121),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5524 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2083,Z6584,Z2083,Z2083⟩,Z3257,Z4892⟩,⟨⟨(R u83 (R u71 Z1172 71) 83),(R Z5648 u117 117),(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨(R u62 Z2351 62),(R Z6992 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3547,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5308 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u65 Z1701 65),(R (R Z5972 u68 68) u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2722,Z3875⟩,⟨⟨Z557,(R (R Z5414 u90 90) u117 117),Z557,Z557⟩,⟨Z1950,Z6292,Z1950,Z1950⟩,(R u57 Z3020 57),Z4559⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5544 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2159 u44 44),Z6652,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3319,(R Z5072 u84 84)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5696,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,(R (R (R Z7192 u28 28) u75 75) u80 80),Z2401,Z2401⟩,Z3642,(R Z5198 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5206 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1363 u19 19) u28 28),Z5707,(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,⟨Z2430,(R (R Z7254 u28 28) u75 75),Z2430,Z2430⟩,Z3651⟩,⟨⟨(R u78 Z293 78),(R Z5316 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1720,(R (R Z5992 u28 28) u68 68),Z1720,Z1720⟩,Z2740,Z3880⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5421 u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1963,(R Z6318 u80 80),Z1963,Z1963⟩,(R u121 Z3045 121),(R Z4679 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5550 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z2166 108),Z6672,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3324,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5230 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5739 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7523 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3713⟩,⟨⟨Z334,(R Z5340 u90 90),Z334,Z334⟩,⟨Z1760,Z6056,Z1760,Z1760⟩,(R u120 Z2856 120),(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5460 u117 117),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u7 Z1997 7),Z6374,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 (R u108 Z3117 108) 116),(R Z4793 u90 90)⟩,⟨⟨(R Z1070 u93 93),(R (R Z5579 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z6847 u28 28) u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3384,(R (R (R Z5103 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5257,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1586,Z5777,Z1586,Z1586⟩,⟨(R Z2581 u52 52),(R Z7749 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3782⟩,⟨⟨(R u1 Z396 1),(R Z5366 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1831,Z6168,Z1831,Z1831⟩,(R u57 Z2945 57),(R Z4311 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z5510 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2053 u56 56),(R Z6538 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3205 126),Z4838⟩,⟨⟨(R (R Z1128 u88 88) u118 118),Z5625,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2320,(R Z6917 u80 80),Z2320,Z2320⟩,Z3470,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5288 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1659,(R Z5859 u117 117),Z1659,Z1659⟩,(R u116 (R u83 Z2649 83) 116),Z3858⟩,⟨⟨(R u78 Z479 78),(R Z5396 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1902,(R Z6232 u75 75),Z1902,Z1902⟩,(R u121 Z2963 121),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨(R u83 (R u65 Z853 65) 83),(R (R Z5530 u29 29) u93 93),(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨(R u121 Z2115 121),Z6610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3291 126),(R (R (R Z5059 u29 29) u84 84) u93 93)⟩,⟨⟨(R u24 Z1203 24),Z5662,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u62 Z2365 62),Z7026,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3568,(R Z5177 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5212,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u83 Z1369 83),(R Z5713 u117 117),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2437,(R Z7359 u28 28),Z2437,Z2437⟩,Z3666⟩,⟨⟨(R u7 Z317 7),(R Z5322 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1729,(R Z6002 u68 68),Z1729,Z1729⟩,(R u62 Z2777 62),(R (R Z3995 u29 29) u93 93)⟩,⟨⟨(R u78 Z629 78),(R (R Z5426 u29 29) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1975 u118 118),(R Z6328 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u83 Z961 83),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6713 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3337,(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5235,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5749 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2504 u80 80),(R Z7643 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3737⟩,⟨⟨(R u7 Z338 7),(R Z5345 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1764,Z6078,Z1764,Z1764⟩,(R u120 (R u116 Z2909 116) 120),(R Z4240 u117 117)⟩,⟨⟨Z705,(R Z5469 u117 117),Z705,Z705⟩,⟨(R u71 Z2013 71),Z6382,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4814 u29 29) u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5586 u29 29) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 Z2280 108),Z6887,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3390,(R (R (R Z5108 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5262,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1598,Z5788,Z1598,Z1598⟩,⟨(R Z2586 u52 52),(R Z7758 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3803⟩,⟨⟨(R u65 Z418 65),(R Z5371 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u116 Z1850 116),(R Z6180 u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2949 121),(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z777,(R (R Z5515 u29 29) u93 93),Z777,Z777⟩,⟨(R u120 Z2064 120),(R Z6552 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3211,Z4853⟩,⟨⟨(R u24 (R u7 Z1139 7) 24),Z5633,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,Z3519,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5296,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z1672 1),(R Z5956 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2695 116),Z3862⟩,⟨⟨(R Z515 u43 43),(R Z5401 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1922 u117 117),(R Z6256 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4419 u29 29) u93 93)⟩,⟨⟨Z866,(R (R Z5535 u29 29) u93 93),Z866,Z866⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6628,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 (R u120 Z3301 120) 126),(R Z5063 u84 84)⟩,⟨⟨Z1235,Z5671,Z1235,Z1235⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7128 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3610,(R (R Z5189 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1378 83),Z5726,(R u83 Z1378 83),(R u83 Z1378 83)⟩,⟨Z2441,(R (R Z7424 u28 28) u80 80),Z2441,Z2441⟩,Z3689⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1744,(R Z6012 u68 68),Z1744,Z1744⟩,(R u62 Z2790 62),(R Z4124 u84 84)⟩,⟨⟨(R u78 Z684 78),Z5433,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u7 Z1984 7),(R Z6348 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4768 u90 90)⟩,⟨⟨(R (R u83 (R Z968 u67 67) 83) u84 84),(R (R Z5567 u29 29) u93 93),(R (R u83 (R Z968 u67 67) 83) u84 84),(R (R u83 (R Z968 u67 67) 83) u84 84)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3353,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5241,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1563,(R Z5764 u117 117),Z1563,Z1563⟩,⟨(R u57 Z2518 57),(R Z7733 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z5352 u90 90),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R Z1790 u43 43),Z6108,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2936 57),(R Z4267 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5490 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2021 71),Z6464,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3191 62),(R (R Z4819 u29 29) u93 93)⟩,⟨⟨Z1082,Z5602,Z1082,Z1082⟩,⟨(R u108 Z2294 108),Z6893,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3425,(R (R (R Z5113 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨Z157,Z5269,Z157,Z157⟩,⟨(R Z1603 u93 93),(R Z5834 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R Z2611 u118 118),Z3821⟩,⟨⟨(R u65 Z431 65),(R Z5377 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1871,(R Z6202 u75 75),Z1871,Z1871⟩,(R u121 Z2954 121),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z811,(R (R Z5520 u29 29) u93 93),Z811,Z811⟩,⟨(R u120 Z2075 120),Z6576,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R Z3233 u64 64),Z4881⟩,⟨⟨(R u83 (R u71 Z1167 71) 83),(R Z5643 u117 117),(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨Z2346,(R (R Z6936 u28 28) u80 80),Z2346,Z2346⟩,Z3528,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5302,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u65 Z1695 65),(R (R Z5964 u68 68) u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2704 116) 120),Z3868⟩,⟨⟨Z547,(R Z5410 u90 90),Z547,Z547⟩,⟨Z1926,Z6268,Z1926,Z1926⟩,(R u126 (R u121 Z2997 121) 126),Z4528⟩,⟨⟨Z879,(R (R Z5540 u29 29) u93 93),Z879,Z879⟩,⟨Z2141,Z6636,Z2141,Z2141⟩,(R u126 (R u120 Z3305 120) 126),(R Z5068 u84 84)⟩,⟨⟨(R u121 Z1276 121),Z5691,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z7136 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3616,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5225 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1427,Z5732,Z1427,Z1427⟩,⟨Z2451,(R (R Z7452 u28 28) u80 80),Z2451,Z2451⟩,Z3707⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1756,Z6030,Z1756,Z1756⟩,Z2839,(R Z4184 u84 84)⟩,⟨⟨(R u78 Z695 78),Z5452,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u7 Z1992 7),(R Z6364 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4778⟩,⟨⟨(R Z1044 u29 29),(R (R Z5572 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z6840 u28 28) u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3373,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1578,(R Z5770 u117 117),Z1578,Z1578⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R Z5361 u90 90),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,(R u57 Z2941 57),(R Z4288 u90 90)⟩,⟨⟨(R u7 Z722 7),Z5502,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2030,Z6476,Z2030,Z2030⟩,(R u126 Z3199 126),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z5610,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,Z3445,(R Z5117 u84 84)⟩⟩,⟨⟨⟨Z162,Z5275,Z162,Z162⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5845,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 (R u83 Z2643 83) 116),Z3830⟩,⟨⟨(R Z462 u14 14),(R Z5391 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1888,(R Z6212 u75 75),Z1888,Z1888⟩,(R u121 Z2959 121),(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R Z5525 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z6592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3258,Z4893⟩,⟨⟨(R u83 (R u71 Z1174 71) 83),Z5652,(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨(R u62 Z2354 62),(R Z6996 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z5309 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u65 Z1704 65),(R Z5974 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2725,Z3876⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5417 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1951,(R Z6296 u80 80),Z1951,Z1951⟩,(R u57 Z3022 57),Z4560⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5545 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2160 u44 44),Z6654,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3320,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5700,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2403,(R (R Z7205 u28 28) u75 75),Z2403,Z2403⟩,Z3644,(R Z5200 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21881 ok21881)
