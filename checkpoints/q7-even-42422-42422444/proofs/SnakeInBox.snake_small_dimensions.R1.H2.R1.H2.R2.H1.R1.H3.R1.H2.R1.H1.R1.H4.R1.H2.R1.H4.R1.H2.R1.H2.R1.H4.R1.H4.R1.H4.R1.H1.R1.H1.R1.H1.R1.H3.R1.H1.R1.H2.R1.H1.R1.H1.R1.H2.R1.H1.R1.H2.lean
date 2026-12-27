import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26496 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008923970718318616) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 117656200593480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441649815) (lf 1130525565414785092) (lf 119311441649815) (lf 119311441649815)) (lf 3277079)) (node (node (lf 95118293082253) (lf 136352328024184) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 125352782102618) (lf 1499191) (lf 1499191)) (node (lf 105785658223678075989245982) (lf 107764488110088) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440993)) (node (node (lf 84023517438318590189256710) (lf 11543593050) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734412161093) (lf 1130485979774369812) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545428901930) (lf 7231862349700968775702) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 136348770959384)) (node (node (lf 1318945) (lf 14227947604) (lf 1318945) (lf 1318945)) (node (lf 14832738501) (lf 1130500274499485732) (lf 14832738501) (lf 14832738501)) (node (lf 8121147447) (lf 7969876236634862157862) (lf 8121147447) (lf 8121147447)) (lf 116558702215192))) (node (node (node (lf 1204363) (lf 1117015860944044056) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 131949851967560) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769431) (lf 1130534362850115672) (lf 66526963769431) (lf 66526963769431)) (lf 3195179)) (node (node (lf 1433745) (lf 1117009266290393172) (lf 1433745) (lf 1433745)) (node (lf 135802102669479) (lf 1080990361923174502) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305049) (lf 81373255860236) (lf 15101305049) (lf 15101305049)) (lf 3506539)) (node (node (lf 48929945346057) (lf 131953610063926) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026932878448541828) (lf 1130493676490096662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076833871) (lf 130851950936086) (lf 61030076833871) (lf 61030076833871)) (lf 11543863402)) (node (node (lf 2885984291) (lf 16643981402) (lf 2885984291) (lf 2885984291)) (node (lf 16175079569) (lf 1130514568285077542) (lf 16175079569) (lf 16175079569)) (node (lf 206716307161176) (lf 108863462883376) (lf 206716307161176) (lf 206716307161176)) (lf 11543756824))) (node (node (node (lf 13221601413) (lf 125355869569124) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 8486466160781729382484) (lf 12819243183) (lf 12819243183)) (node (lf 136903762043093) (lf 999880487445102600) (lf 136903762043093) (lf 136903762043093)) (lf 3211591)) (node (node (lf 1187981) (lf 126454307209318) (lf 1187981) (lf 1187981)) (node (lf 105565935550638) (lf 137999849668616) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542244) (lf 6051225691885624573972) (lf 195719848542244) (lf 195719848542244)) (lf 3449251)) (node (node (lf 88521223397517) (lf 1572936) (lf 88521223397517) (lf 88521223397517)) (node (lf 126458200121478) (lf 1130534358420930582) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177905) (lf 108862389141536) (lf 16175177905) (lf 16175177905)) (lf 868363)) (node (node (lf 303139) (lf 136355548954736) (lf 303139) (lf 303139)) (node (lf 1744981) (lf 1130534359763107882) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 108864402407486) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 868376))) (node (node (node (lf 4899151881) (lf 13691486284) (lf 4899151881) (lf 4899151881)) (node (lf 132504104607889) (lf 1035945568885227606) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832803997) (lf 10737680392) (lf 14832803997) (lf 14832803997)) (lf 3473749)) (node (node (lf 1220629) (lf 15302230116) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 138004682096648) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 96766955749396) (lf 131407143526567) (lf 131407143526567)) (lf 10470121496)) (node (node (lf 4228112411) (lf 15301640264) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 1130494776672829472) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 7969876235535350530084) (lf 2023635) (lf 2023635)) (lf 1026938371845161046)) (node (node (lf 88859811120685952352403462) (lf 123158188081248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9002984002601856041108) (lf 134704671424600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765) (lf 131948912115736)))) (node (node (node (node (lf 286739) (lf 1080981565829988376) (lf 286739) (lf 286739)) (node (lf 95669055742090) (lf 1026943867054456904) (lf 95669055742090) (lf 95669055742090)) (node (lf 9076798002144061571270) (lf 1130514570432561222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244315)) (node (node (lf 112711552966797) (lf 126454307012680) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161703) (lf 8456585306) (lf 65425170161703) (lf 65425170161703)) (node (lf 15034212510) (lf 122058139484168) (lf 15034212510) (lf 15034212510)) (lf 3391845)) (node (node (lf 118209782145171) (lf 125355869323364) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 1130494775867523092) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 6494001593950499291158) (lf 16175177901) (lf 16175177901)) (lf 116558702633044)) (node (node (lf 10625756950164884619280) (lf 14362034262) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15906480269) (lf 1130514568150859812) (lf 15906480269) (lf 15906480269)) (node (lf 7986798679) (lf 108862791794726) (lf 7986798679) (lf 7986798679)) (lf 126454307012632))) (node (node (node (lf 1597587) (lf 126450951569432) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 954875279644983372) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 16443621486) (lf 66526426882073) (lf 66526426882073)) (lf 3309873)) (node (node (lf 1433735) (lf 1035945572509204566) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 1117019159881777254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 12349177868) (lf 1859683) (lf 1859683)) (lf 3375473)) (node (node (lf 48930482233353) (lf 1008906378532159542) (lf 48930482233353) (lf 48930482233353)) (node (lf 1630279) (lf 134702523662358) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 7305793443383040573466) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1105992)) (node (node (lf 3422904355) (lf 15033253984) (lf 3422904355) (lf 3422904355)) (node (lf 16107962512) (lf 16845684774) (lf 16107962512) (lf 16107962512)) (node (lf 136905708437688) (lf 909834889216999492) (lf 136905708437688) (lf 136905708437688)) (lf 100061598367768))) (node (node (node (lf 1105927) (lf 11544002686) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1008922871877861460) (lf 16040452267) (lf 16040452267)) (node (lf 136354006221012) (lf 747680004065902600) (lf 136354006221012) (lf 136354006221012)) (lf 3342663)) (node (node (lf 1204243) (lf 136349911859320) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 16845832200) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 87970862596116) (lf 125909316706469) (lf 125909316706469)) (lf 3219847)) (node (node (lf 121506840682637) (lf 1572954) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 1130496975293464602) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899)) (lf 1106046)) (node (node (lf 94569074278532) (lf 116561118134344) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544182333624451366932) (lf 1103490772168654896) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 122058944790596) (lf 3227907) (lf 3227907)) (lf 12885491736))) (node (node (node (lf 221195) (lf 15033663584) (lf 221195) (lf 221195)) (node (lf 8855301943827497320592) (lf 8486511197877514797142) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690034775) (lf 972867685371379720) (lf 53332690034775) (lf 53332690034775)) (lf 3408215)) (node (node (lf 117108525670547) (lf 16644407416) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 1130491476795719692) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 107762072190996) (lf 131407143297191) (lf 131407143297191)) (lf 1138712)) (node (node (lf 6375858207) (lf 16643981384) (lf 6375858207) (lf 6375858207)) (node (lf 112163810721930) (lf 138001058627616) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056371) (lf 108862657576996) (lf 2056371) (lf 2056371)) (lf 126453166162010)) (node (node (lf 1035923583015338118) (lf 1117004865827602504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775720983) (lf 138004682702958) (lf 52232775720983) (lf 52232775720983)) (lf 3293453) (lf 963882476215304216)))) (node (node (node (node (lf 1106053) (lf 125351037190168) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 1117015860944044104) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061472918) (lf 16845946950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211553)) (node (node (lf 7527046286980976582794) (lf 1117004868243882060) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512780695877238806) (lf 1080987063388291168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556818520) (lf 13153894408) (lf 193520556818520) (lf 193520556818520)) (lf 3539301)) (node (node (lf 963870385950048390) (lf 12214403126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125907840311491) (lf 1103489670777962516) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 972878684648833046) (lf 1957999) (lf 1957999)) (lf 10469851143)) (node (node (lf 123708011454609) (lf 131955757547606) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989323) (lf 1130534359360454692) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 12349423658) (lf 16712130775) (lf 16712130775)) (lf 10470015000))) (node (node (node (lf 872488965) (lf 100067102130230) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 1080976068271882316) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 720657306387382280) (lf 66526426865737) (lf 66526426865737)) (lf 3522869)) (node (node (lf 1140957193) (lf 10469851226) (lf 1140957193) (lf 1140957193)) (node (lf 16644513974) (lf 137998104625160) (lf 16644513974) (lf 16644513974)) (node (lf 15504023779) (lf 130851279847436) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 10404368998033136959498) (lf 8412634131997808754742) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630687899719) (lf 1130511268676403222) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040902830) (lf 7969741125347505913888) (lf 16040902830) (lf 16040902830)) (lf 14362001419)) (node (node (lf 15235063971) (lf 15301689444) (lf 15235063971) (lf 15235063971)) (node (lf 5704933443) (lf 1130507971483648042) (lf 5704933443) (lf 5704933443)) (node (lf 2056413) (lf 909835988728627270) (lf 2056413) (lf 2056413)) (lf 589848))) (node (node (node (lf 581639) (lf 954863187030343734) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1026937271729553492) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 972859988789870600) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 10403094675) (lf 1026920782142144566) (lf 10403094675) (lf 10403094675)) (node (lf 869299194036617376) (lf 134703462531080) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099004218327990436) (lf 7969732111551181389844) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408255)) (node (node (lf 990878240020267148) (lf 1572970) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1477229061188665352) (lf 1130511268944838682) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1666396739890462770) (lf 7969759141945038684196) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123154362794056)) (node (node (lf 125355869642884) (lf 12885770312) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307530389) (lf 1130525564072607792) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293443) (lf 118760544075846) (lf 3293443) (lf 3293443)) (lf 12885934104))) (node (node (node (lf 1269899) (lf 16107405424) (lf 1269899) (lf 1269899)) (node (lf 450611) (lf 1008923972731666518) (lf 450611) (lf 450611)) (node (lf 69825498701911) (lf 882796790993436680) (lf 69825498701911) (lf 69825498701911)) (lf 3440987)) (node (node (lf 116558702747794) (lf 1026932876770050124) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161600707) (lf 1130500272888872972) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 118757188632596) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 116557292929048)) (node (node (lf 14966595743) (lf 13690945612) (lf 14966595743) (lf 14966595743)) (node (lf 1679437) (lf 1130514567882424352) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 7305703377987562766374) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117015861950873696)) (node (node (lf 3288653861) (lf 1080980466318344264) (lf 3288653861) (lf 3288653861)) (node (lf 65426780905495) (lf 1130522266477199422) (lf 65426780905495) (lf 65426780905495)) (lf 3260687) (lf 116554273030168)))) (node (node (node (node (lf 1597573) (lf 1026943867054456856) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 1080990361923141704) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 16845979722) (lf 48934106603593) (lf 48934106603593)) (lf 3260711)) (node (node (lf 81605370723245044590002182) (lf 1026937273742819412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 1035953267077333092) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025212065) (lf 999917870841004040) (lf 123710025212065) (lf 123710025212065)) (lf 3457383)) (node (node (lf 13745439023113) (lf 123157516910646) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840311429) (lf 16845537300) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574823) (lf 108861718052886) (lf 69826572574823) (lf 69826572574823)) (lf 1409163)) (node (node (lf 8265006124671624773776) (lf 15301640282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7305793455477668479024) (lf 16577650871) (lf 16577650871)) (lf 117659287601176))) (node (node (node (lf 1409392645) (lf 112161730035788) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 8855473095452583051340) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 101165002031112) (lf 53332287234073) (lf 53332287234073)) (lf 3350935)) (node (node (lf 3288473609) (lf 1026943870812586080) (lf 3288473609) (lf 3288473609)) (node (lf 1432213954964602910) (lf 137999044263944) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15504007331) (lf 828744804740546580) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 86871888846986) (lf 100064014581814) (lf 86871888846986) (lf 86871888846986)) (node (lf 98531217821735768159698950) (lf 1130522263792844822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696987696) (lf 999900283084193824) (lf 24696987696) (lf 24696987696)) (lf 15033524320)) (node (node (lf 12013887651) (lf 15435907174) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 1130522265135022122) (lf 14295916739) (lf 14295916739)) (node (lf 137455329968348) (lf 14497022040) (lf 137455329968348) (lf 137455329968348)) (lf 737304))) (node (node (node (lf 4899020805) (lf 100066027978806) (lf 4899020805) (lf 4899020805)) (node (lf 132504104607919) (lf 1080980466318524500) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305045) (lf 738678302235164680) (lf 15101305045) (lf 15101305045)) (lf 3490125)) (node (node (lf 12013723795) (lf 14228488276) (lf 12013723795) (lf 12013723795)) (node (lf 106115221553312) (lf 138003205521416) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 8191102047635353419796) (lf 61029808136231) (lf 61029808136231)) (lf 9059893259)) (node (node (lf 2214846487) (lf 14227767368) (lf 2214846487) (lf 2214846487)) (node (lf 58829174317131) (lf 1130525562596212762) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 96768029491236) (lf 2007251) (lf 2007251)) (lf 112157300195339)) (node (node (lf 3691372583) (lf 1008922877649223764) (lf 3691372583) (lf 3691372583)) (node (lf 119311307415701) (lf 138001461477438) (lf 119311307415701) (lf 119311307415701)) (node (lf 3514795) (lf 122059347443786) (lf 3514795) (lf 3514795)) (lf 6040387608))) (node (node (node (lf 1206973497100812292) (lf 112163072213068) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 417829) (lf 1117010363788755030) (lf 417829) (lf 417829)) (node (lf 69825364451407) (lf 101166881308680) (lf 69825364451407) (lf 69825364451407)) (lf 3318163)) (node (node (lf 1237015) (lf 1080980470345105492) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 1130512367516958732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801067) (lf 7969714098252183502870) (lf 61030076801067) (lf 61030076801067)) (lf 123154631229464)) (node (node (lf 12819095703) (lf 131955086458956) (lf 12819095703) (lf 12819095703)) (node (lf 13758980293) (lf 16845635616) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 999900283486847014) (lf 2023543) (lf 2023543)) (lf 100066027552792)) (node (node (lf 162730271342600) (lf 1008923970718318664) (lf 162730271342600) (lf 162730271342600)) (node (lf 119311441748119) (lf 1103490773510832196) (lf 119311441748119) (lf 119311441748119)) (lf 3227925) (lf 1080980466318344216))))) (node (node (node (node (node (lf 286725) (lf 1026938369496236056) (lf 286725) (lf 286725)) (node (lf 1342130966160039946) (lf 123151745499208) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 135804250415255) (lf 16443277380) (lf 135804250415255) (lf 135804250415255)) (lf 3326231)) (node (node (lf 112711552868493) (lf 116558702215240) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 126450951569498) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025162911) (lf 108863999754248) (lf 123710025162911) (lf 123710025162911)) (lf 3490145)) (node (node (lf 84023517546404981246148614) (lf 1026943871886327904) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55530505183301) (lf 1130488178797658132) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630361895557480490) (lf 7969732112650693017622) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060728856)) (node (node (lf 1297054836638023696) (lf 131955623329876) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15906480325) (lf 138001058660388) (lf 15906480325) (lf 15906480325)) (node (lf 8523800679) (lf 107763280150566) (lf 8523800679) (lf 8523800679)) (lf 117658213859352))) (node (node (node (lf 1335435) (lf 123153758814232) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 8265096220299510841420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348761) (lf 16443490398) (lf 53332287348761) (lf 53332287348761)) (lf 3260715)) (node (node (lf 1302667) (lf 116558702559316) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 1117019159479009382) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304993) (lf 7969732107153134878732) (lf 15101304993) (lf 15101304993)) (lf 3285391)) (node (node (lf 18143619751945) (lf 12214845494) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276495052932) (lf 1130494776001740822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833839) (lf 7969732114849716273178) (lf 61030076833839) (lf 61030076833839)) (lf 12214255627)) (node (node (lf 2886000675) (lf 1032282) (lf 2886000675) (lf 2886000675)) (node (lf 16107962572) (lf 1130522264866586662) (lf 16107962572) (lf 16107962572)) (node (lf 25233924184) (lf 118759067680816) (lf 25233924184) (lf 25233924184)) (lf 12214255640))) (node (node (node (lf 11074183301) (lf 126455381196902) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 9150548947436481200212) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930391) (lf 9932275720) (lf 136904298930391) (lf 136904298930391)) (lf 3227975)) (node (node (lf 11879587985) (lf 131951865233514) (lf 11879587985) (lf 11879587985)) (node (lf 105565935550622) (lf 138000118136840) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603336999258325028) (lf 6051252713483388846100) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 86322065875085) (lf 13691781196) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 1130491477735243802) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507124990128) (lf 111061412429856) (lf 132507124990128) (lf 132507124990128)) (lf 1138794)) (node (node (lf 827429) (lf 16107159664) (lf 827429) (lf 827429)) (node (lf 46734814781461) (lf 138001058758704) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 108864805060676) (lf 3187075) (lf 3187075)) (lf 16107044888))) (node (node (node (lf 79791760533807327459983364) (lf 14228357204) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 864788446912544912) (lf 117654858448982) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738461) (lf 101166075904008) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 5704458261) (lf 15436447846) (lf 5704458261) (lf 5704458261)) (node (lf 5570617411) (lf 1130484879725854732) (lf 5570617411) (lf 5570617411)) (node (lf 127008828350631) (lf 12349243412) (lf 127008828350631) (lf 127008828350631)) (lf 11543830552)) (node (node (lf 6375596059) (lf 15435874376) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1130496975696117792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 8191237164420267802660) (lf 2023603) (lf 2023603)) (lf 1035945568885194763)) (node (node (lf 127005875298467) (lf 12885934186) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002017000365523092) (lf 138003608961118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149) (lf 136347495497752)))) (node (node (node (node (lf 548883) (lf 1117010363385823256) (lf 548883) (lf 548883)) (node (lf 94569476931722) (lf 1035951066443415624) (lf 94569476931722) (lf 94569476931722)) (node (lf 8191327264458147414166) (lf 1130522267014070342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277083)) (node (node (lf 6346382602072256233604) (lf 10469851208) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 136347898544218) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269340830) (lf 1507336) (lf 123160269340830) (lf 123160269340830)) (lf 3424613)) (node (node (lf 118209782210711) (lf 1080990365949755494) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926090784102505085681668) (lf 1130496974890811412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 7305658333195195957270) (lf 15906676941) (lf 15906676941)) (lf 116558702215179)) (node (node (lf 106113677910173) (lf 123159664394326) (lf 106113677910173) (lf 106113677910173)) (node (lf 130305886822541) (lf 1130525563267301412) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 8191327237512327004198) (lf 7986798647) (lf 7986798647)) (lf 10469851160))) (node (node (node (lf 1597603) (lf 1117019159478976536) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 8412679180088710447180) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 16846274670) (lf 53332287332425) (lf 53332287332425)) (lf 3391797)) (node (node (lf 1433759) (lf 1117010365802020950) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 1117024657037197418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483)) (lf 3408241)) (node (node (lf 10330573011789929414664) (lf 100062672257078) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 56629748359235) (lf 138001058545686) (lf 56629748359235) (lf 56629748359235)) (node (lf 110621361578709332299202606) (lf 7231862355198526914592) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 13690830859)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 972885284000301124) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1008906378532012056))) (node (node (node (lf 73735) (lf 12215091254) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 8855446078252865290324) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007638) (lf 792716001010696200) (lf 136354476007638) (lf 136354476007638)) (lf 3408201)) (node (node (lf 1543675923) (lf 12215222326) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389089) (lf 138001460477960) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307497435301) (lf 6125057704176870785044) (lf 130307497435301) (lf 130307497435301)) (lf 3416479)) (node (node (lf 720662262378037388) (lf 15033958496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166948361) (lf 1130500273828397082) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 7305658340891777351716) (lf 811091) (lf 811091)) (lf 1032203)) (node (node (lf 125355869642914) (lf 12885639240) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531270608053633044) (lf 1130512369932877872) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 130855037943876) (lf 3252619) (lf 3252619)) (lf 112163071557656))) (node (node (node (lf 352267) (lf 15302099044) (lf 352267) (lf 352267)) (node (lf 1080969475564880016) (lf 1008923971389489238) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332690034767) (lf 999889283538255880) (lf 53332690034767) (lf 53332690034767)) (lf 3424599)) (node (node (lf 117108525670533) (lf 1409150) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 1130493675819008012) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 7969885233938512265236) (lf 135805189808295) (lf 135805189808295)) (lf 9060286488)) (node (node (lf 10805829787) (lf 1032264) (lf 10805829787) (lf 10805829787)) (node (lf 13691871370) (lf 1130507970812559392) (lf 13691871370) (lf 13691871370)) (node (lf 1859795) (lf 8191327236412815376420) (lf 1859795) (lf 1859795)) (lf 7114276871)) (node (node (lf 1035927981061849222) (lf 963886874261880904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 1130511271360757822) (lf 48934106488855) (lf 48934106488855)) (lf 3162383) (lf 1026932871938015256)))) (node (node (node (node (lf 1138821) (lf 126450683035672) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 123153758814280) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 1130534361642156102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244321)) (node (node (lf 385041) (lf 112160656048204) (lf 385041) (lf 385041)) (node (lf 105015777091763) (lf 1117015861346893920) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401457315872) (lf 972886377069330440) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359079)) (node (node (lf 963870386419851398) (lf 112162400469046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125908377182403) (lf 1130514567077117972) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929895) (lf 999900282413105174) (lf 62129856929895) (lf 62129856929895)) (lf 10470014983)) (node (node (lf 864779649745649808) (lf 136353804124246) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731147) (lf 1130496976098770982) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 882806693846089776) (lf 16712130743) (lf 16712130743)) (lf 1409048))) (node (node (node (lf 1409359877) (lf 1409180) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 8412724216084984234060) (lf 4228243499) (lf 4228243499)) (node (lf 48933972287513) (lf 738671705165299720) (lf 48933972287513) (lf 48933972287513)) (lf 3359031)) (node (node (lf 2214731789) (lf 131951865233498) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 134700106678280) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 5903633724897170210836) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 1270064574955216906) (lf 918834387998048310) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 98530627489893313900199942) (lf 1103490770423824406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 91270202834976) (lf 1974385) (lf 1974385)) (lf 14362435670)) (node (node (lf 11476983971) (lf 131956697071716) (lf 11476983971) (lf 11476983971)) (node (lf 5704933395) (lf 1130511270018580522) (lf 5704933395) (lf 5704933395)) (node (lf 2007277) (lf 999907981276201030) (lf 2007277) (lf 2007277)) (lf 13690830872))) (node (node (node (lf 1237127) (lf 963870386285101110) (lf 1237127) (lf 1237127)) (node (lf 1369155862660497424) (lf 1035944469642133588) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1558297154224275530) (lf 10066509832) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260747)) (node (node (lf 12013707411) (lf 1573036) (lf 12013707411) (lf 12013707411)) (node (lf 106115624272048) (lf 138001997414408) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074083391570215076) (lf 8191093040436098662420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441023)) (node (node (lf 990879889489035404) (lf 16107700336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1477229061188648968) (lf 1130512368456482842) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2023669) (lf 828759099465662500) (lf 2023669) (lf 2023669)) (lf 123154631229512)) (node (node (lf 1368103) (lf 1008918479602712652) (lf 1368103) (lf 1368103)) (node (lf 117112149942421) (lf 16443113520) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 122059079008326) (lf 3318163) (lf 3318163)) (lf 112155286896664))) (node (node (node (lf 1400971) (lf 16644276344) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 1026938371241181270) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701903) (lf 891803990382395400) (lf 69825498701903) (lf 69825498701903)) (lf 3473755)) (node (node (lf 116558232961156) (lf 1080976072298594380) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235342531) (lf 1130507969470382092) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 122055723565076) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 117656804573208)) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 182524098199620) (lf 1130522264463933472) (lf 182524098199620) (lf 182524098199620)) (node (lf 2040053) (lf 7969786164642314584102) (lf 2040053) (lf 2040053)) (lf 126452897923174)) (node (node (lf 2617548809) (lf 1117009263874179144) (lf 2617548809) (lf 2617548809)) (node (lf 103367511432038939215151126) (lf 1130525565012131902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455) (lf 1008922871206674456)))) (node (node (node (node (lf 1204359) (lf 1035951066443415576) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 126452293746760) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 1130534361910591562) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 1187979) (lf 1035944472997576788) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 1080989262411546724) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321433) (lf 14496235528) (lf 15101321433) (lf 15101321433)) (lf 3391851)) (node (node (lf 48929945346069) (lf 125356540198966) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377182341) (lf 1130534358286712852) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574799) (lf 111060741341206) (lf 69826572574799) (lf 69826572574799)) (lf 112161729380363)) (node (node (lf 1008911880453079184) (lf 15435874394) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16175079629) (lf 1130511269750145062) (lf 16175079629) (lf 16175079629)) (node (lf 2039929) (lf 7969876242132420296752) (lf 2039929) (lf 2039929)) (lf 11543461912))) (node (node (node (lf 4630683653) (lf 116559776546900) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 1035940072937799756) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 882786895388639240) (lf 66526963769369) (lf 66526963769369)) (lf 3547567)) (node (node (lf 3288604689) (lf 123155772162144) (lf 3288604689) (lf 3288604689)) (node (lf 11732696719070564040734) (lf 134700912082952) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1035953273856082082) (lf 7305586274501646270484) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375481)) (node (node (lf 85772310036618) (lf 1008906380545622070) (lf 85772310036618) (lf 85772310036618)) (node (lf 127008023044291) (lf 1130525562327777302) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194349) (lf 12349341728) (lf 16175194349) (lf 16175194349)) (lf 15301640203)) (node (node (lf 15235113123) (lf 15436071014) (lf 15235113123) (lf 15235113123)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 14899675230) (lf 69826438225983) (lf 69826438225983)) (lf 15033171992))) (node (node (node (lf 1677860873) (lf 1080963976596946998) (lf 1677860873) (lf 1677860873)) (node (lf 106114751766673) (lf 116556689129556) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305037) (lf 747685501624123400) (lf 15101305037) (lf 15101305037)) (lf 3375445)) (node (node (lf 14161207443) (lf 14362706006) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 138003608223752) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 91269397528596) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 10470088715)) (node (node (lf 4228128799) (lf 14362001480) (lf 4228128799) (lf 4228128799)) (node (lf 50032947060803) (lf 16845586458) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 882806693040783396) (lf 2007219) (lf 2007219)) (lf 963886877550231636)) (node (node (lf 6912663591) (lf 12885770330) (lf 6912663591) (lf 6912663591)) (node (lf 121510330671253) (lf 138001864130628) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 122060286967896) (lf 3383707) (lf 3383707)) (lf 123151745351704))) (node (node (node (lf 9887797105876965343236) (lf 125357211746404) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 417813) (lf 1026943867054456922) (lf 417813) (lf 417813)) (node (lf 105784551419033653416149022) (lf 891809487940616200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342687)) (node (node (lf 30238650343447) (lf 117659287634006) (lf 30238650343447) (lf 30238650343447)) (node (lf 1613893) (lf 1130514566540247052) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 87970996813846) (lf 61030076604459) (lf 61030076604459)) (lf 125353386082328)) (node (node (lf 14966579351) (lf 13691240524) (lf 14966579351) (lf 14966579351)) (node (lf 14832738507) (lf 1130534359092019232) (lf 14832738507) (lf 14832738507)) (node (lf 8523817079) (lf 12349390886) (lf 8523817079) (lf 8523817079)) (lf 1277976)) (node (node (lf 162730942447624) (lf 1026938369496236104) (lf 162730942447624) (lf 162730942447624)) (node (lf 122610110881991) (lf 1130512371275055172) (lf 122610110881991) (lf 122610110881991)) (lf 3162391) (lf 1117009263874179096))))) (node (node (node (node (node (lf 548869) (lf 1035945568885194776) (lf 548869) (lf 548869)) (node (lf 10994736874783047434250) (lf 7114276936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211661586583) (lf 16845930564) (lf 118211661586583) (lf 118211661586583)) (lf 3522841)) (node (node (lf 95118293049477) (lf 10469720136) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 126452293746778) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034212566) (lf 111063023042568) (lf 15034212566) (lf 15034212566)) (lf 3514795)) (node (node (lf 84023517546408279848181766) (lf 1080989266438127716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 42336097181701) (lf 1130491477332590612) (lf 42336097181701) (lf 42336097181701)) (node (lf 16175177957) (lf 8191093041535610290198) (lf 16175177957) (lf 16175177957)) (lf 9329164312)) (node (node (lf 10625756950164884619280) (lf 136353669906516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931085) (lf 1130507971080994852) (lf 13758931085) (lf 13758931085)) (node (lf 8523800663) (lf 7969885243834116915238) (lf 8523800663) (lf 8523800663)) (lf 123155772080152))) (node (node (node (lf 1597579) (lf 1117018059967332376) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 8855392030659290234956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882121) (lf 16846143582) (lf 66526426882121) (lf 66526426882121)) (lf 3309867)) (node (node (lf 1433739) (lf 117658213892182) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 126452293779558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272225) (lf 91268860657676) (lf 15101272225) (lf 15101272225)) (lf 3309935)) (node (node (lf 48930482233365) (lf 918834384642572342) (lf 48930482233365) (lf 48930482233365)) (node (lf 8412670172895966150788) (lf 1130496975025029142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324303) (lf 882806692369694746) (lf 69826438324303) (lf 69826438324303)) (lf 12214951990)) (node (node (lf 3422871587) (lf 125359358771296) (lf 3422871587) (lf 3422871587)) (node (lf 15034056848) (lf 1130525563401519142) (lf 15034056848) (lf 15034056848)) (node (lf 136905775325369) (lf 999903583229689918) (lf 136905775325369) (lf 136905775325369)) (lf 918834384642424856))) (node (node (node (lf 13221666949) (lf 11544002666) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 116555346821204) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 720658405899026440) (lf 136904298930389) (lf 136904298930389)) (lf 3260743)) (node (node (lf 1319057) (lf 136349911810154) (lf 1319057) (lf 1319057)) (node (lf 105565935485086) (lf 138000520839176) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848296484) (lf 828750302298767380) (lf 195719848296484) (lf 195719848296484)) (lf 3506553)) (node (node (lf 88521223348365) (lf 14228652116) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 1130493676758532122) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 122056528871456) (lf 974947) (lf 974947)) (lf 16107266160)) (node (node (lf 125905692565667) (lf 16644030584) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522516036) (lf 1130507971886301232) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 8191327254005001420868) (lf 3195139) (lf 3195139)) (lf 16643981336))) (node (node (node (lf 1138699) (lf 14362574934) (lf 1138699) (lf 1138699)) (node (lf 1080969475564880044) (lf 117656200626262) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008927826794610844) (lf 882795691481792520) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539285)) (node (node (lf 5704425477) (lf 1409130) (lf 5704425477) (lf 5704425477)) (node (lf 6644359235) (lf 1130485979237498892) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941383) (lf 7305793440084505690132) (lf 135805726941383) (lf 135805726941383)) (lf 1105944)) (node (node (lf 4228112407) (lf 868424) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385855918090) (lf 1130500274231050272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 107763145932836) (lf 2056419) (lf 2056419)) (lf 1080981567373705302)) (node (node (lf 127005875364007) (lf 963882476215304264) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002018649834291348) (lf 2007224) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301) (lf 8456306712)))) (node (node (node (node (lf 548899) (lf 117656200593432) (lf 548899) (lf 548899)) (node (lf 95668988559498) (lf 123152416637000) (lf 95668988559498) (lf 95668988559498)) (node (lf 9076798002144061571222) (lf 1130525565549002822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293467)) (node (node (lf 7526974222789667537028) (lf 131951865233480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 1026943868799320160) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967029918) (lf 12751192072) (lf 14967029918) (lf 14967029918)) (lf 3457381)) (node (node (lf 819742003734659206) (lf 126455380951142) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681079912863791333380) (lf 1130500273425743892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 7969741119849947774998) (lf 15906676909) (lf 15906676909)) (lf 10469720075)) (node (node (lf 106113677893777) (lf 126458199326806) (lf 106113677893777) (lf 106113677893777)) (node (lf 8707854107422429315212) (lf 16443015204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 118758396592166) (lf 7986667575) (lf 7986667575)) (lf 131951865233432))) (node (node (node (lf 7158066364012550996100) (lf 1117024657037197336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 8486466156383682871372) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 9395339272) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 783713206245867654) (lf 117658214187094) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 136902151184567) (lf 136347898544234) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 108861046964236) (lf 7181475939) (lf 7181475939)) (lf 3441009)) (node (node (lf 1269787) (lf 7822338321638029361206) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1130507970141470742) (lf 47834058006599) (lf 47834058006599)) (node (lf 16108085478) (lf 7969732118148251156512) (lf 16108085478) (lf 16108085478)) (lf 13691347020)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 1130500274902138922) (lf 5839167571) (lf 5839167571)) (node (lf 136905573990584) (lf 999906881764573252) (lf 136905573990584) (lf 136905573990584)) (lf 100064014286872))) (node (node (node (lf 188423) (lf 100066027700278) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 9150593983432754987092) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 101165136265224) (lf 136354476007636) (lf 136354476007636)) (lf 3457353)) (node (node (lf 1812127763) (lf 954863188104085558) (lf 1812127763) (lf 1812127763)) (node (lf 106115691323553) (lf 134703328296968) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260036) (lf 6493992585651732906004) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359103)) (node (node (lf 990879889489084564) (lf 15302393956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477229061188665412) (lf 138001058578458) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 811059) (lf 7969741127546529169444) (lf 811059) (lf 811059)) (lf 1138814)) (node (node (lf 125355399856260) (lf 123158187999304) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531272257522401300) (lf 1130514568956166192) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260675) (lf 111063962566726) (lf 3260675) (lf 3260675)) (lf 12885639192))) (node (node (node (lf 614411) (lf 15436316774) (lf 614411) (lf 614411)) (node (lf 1080969475564863632) (lf 8855446079352376918102) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 69825498701915) (lf 11006148616) (lf 69825498701915) (lf 69825498701915)) (lf 3359067)) (node (node (lf 85771907383428) (lf 116559775957064) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 1130494775330652172) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 108861583835156) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9328721944)) (node (node (lf 10805829783) (lf 116561923440716) (lf 10805829783) (lf 10805829783)) (node (lf 112163810721930) (lf 1130511269347491872) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859763) (lf 118758262374436) (lf 1859763) (lf 1859763)) (lf 9329000538)) (node (node (lf 1035927981531652230) (lf 1008922871206674504) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232641470535) (lf 1130512370872401982) (lf 52232641470535) (lf 52232641470535)) (lf 3211535) (lf 1035940071326973976)))) (node (node (node (node (lf 1204357) (lf 7114276888) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1117018059967332424) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1130522267282505802) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 647185) (lf 963886878959517780) (lf 647185) (lf 647185)) (node (lf 101717107957927) (lf 1035953265735155812) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556769312) (lf 13288128520) (lf 193520556769312) (lf 193520556769312)) (lf 3408231)) (node (node (lf 7896026205551422750854) (lf 116560447045686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377247941) (lf 1130525562193559572) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 12349259798) (lf 69826572574827) (lf 69826572574827)) (lf 10470014987)) (node (node (lf 1008894837821505680) (lf 14362329174) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6375989319) (lf 1130500274633703462) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 12349472816) (lf 16577781975) (lf 16577781975)) (lf 11543314456))) (node (node (node (lf 2483101701) (lf 12886311068) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 9150611993433217990732) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 747678904554258440) (lf 66526426865689) (lf 66526426865689)) (lf 3244351)) (node (node (lf 3288473613) (lf 136349911810138) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 137998641561608) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 6051207677487115059220) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 10404368998033136959498) (lf 954863182601158710) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217785703672605851654) (lf 1130512368188047382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696987758) (lf 96767761055776) (lf 24696987758) (lf 24696987758)) (lf 737291)) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 1130512369530224682) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 13289062470) (lf 2007261) (lf 2007261)) (lf 14227767320))) (node (node (node (lf 1368199) (lf 100066027847734) (lf 1368199) (lf 1368199)) (node (lf 106114751783085) (lf 8855473099850629562452) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224275482) (lf 101165404733448) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391821)) (node (node (lf 14161191059) (lf 1409096) (lf 14161191059) (lf 14161191059)) (node (lf 106115624272032) (lf 138002265882632) (lf 106115624272032) (lf 106115624272032)) (node (lf 1099008066820014244) (lf 90169885884436) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473791)) (node (node (lf 1302559) (lf 16644571256) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 1130514567479771162) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 7305703376888051138596) (lf 2056437) (lf 2056437)) (lf 963882479503720524)) (node (node (lf 3154436131) (lf 1026932878112227404) (lf 3154436131) (lf 3154436131)) (node (lf 121510599237829) (lf 16845766704) (lf 121510599237829) (lf 121510599237829)) (node (lf 3350935) (lf 130855172161606) (lf 3350935) (lf 3350935)) (lf 116553870278680))) (node (node (node (lf 1663115) (lf 1278078) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1035945570495938646) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701855) (lf 972868784883023880) (lf 69825498701855) (lf 69825498701855)) (lf 3490139)) (node (node (lf 954848892909928580) (lf 963886880033259604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 1130511268005314572) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 6051252714582900473878) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 117653515730955)) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 182524098199564) (lf 1130525562998865952) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007269) (lf 96768163708966) (lf 2007269) (lf 2007269)) (lf 126452293746699)) (node (node (lf 3288653833) (lf 116556688949320) (lf 3288653833) (lf 3288653833)) (node (lf 122610110882003) (lf 16845881406) (lf 122610110882003) (lf 122610110882003)) (lf 3326223) (lf 1026937269984591896)))) (node (node (node (node (lf 1335431) (lf 123152416636952) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 131948912394312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603545) (lf 16443441240) (lf 48934106603545) (lf 48934106603545)) (lf 3408169)) (node (node (lf 1187975) (lf 116558702395476) (lf 1187975) (lf 1187975)) (node (lf 135802505339063) (lf 125352782151780) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025179297) (lf 14898937864) (lf 123710025179297) (lf 123710025179297)) (lf 3441003)) (node (node (lf 18143619768329) (lf 126456051843126) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026937276964839618) (lf 1130488178931875862) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574767) (lf 118757322850326) (lf 69826572574767) (lf 69826572574767)) (lf 125355869110283)) (node (node (lf 1008911880453062800) (lf 868442) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15101173905) (lf 1103490771497566246) (lf 15101173905) (lf 15101173905)) (node (lf 206716307161176) (lf 107763951239216) (lf 206716307161176) (lf 206716307161176)) (lf 125355869110296))) (node (node (node (lf 10000375941) (lf 11544002650) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 963886874530332756) (lf 11879702699) (lf 11879702699)) (node (lf 66526426767385) (lf 891794094777597960) (lf 66526426767385) (lf 66526426767385)) (lf 3178821)) (node (node (lf 10805715085) (lf 123155772325984) (lf 10805715085) (lf 10805715085)) (node (lf 106115691372719) (lf 137999446966280) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 7969669061156398088212) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 86871821664394) (lf 1035927978309894198) (lf 86871821664394) (lf 86871821664394)) (node (lf 117661100425350) (lf 16442900502) (lf 117661100425350) (lf 117661100425350)) (node (lf 132507192107185) (lf 8781505950983259668512) (lf 132507192107185) (lf 132507192107185)) (lf 15435874315)) (node (node (lf 8338730055520019054755) (lf 16643981418) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430134467) (lf 16443064362) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640414) (lf 15973417070) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 15301640216))) (node (node (node (lf 40133852274697) (lf 1573020) (lf 40133852274697) (lf 40133852274697)) (node (lf 132504104607917) (lf 1080980467258097748) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101304989) (lf 101165807435784) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 14161240211) (lf 1409114) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 2007048) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 93468420816916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 10470088728)) (node (node (lf 6375612447) (lf 737352) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 1130534358689366042) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 12349374500) (lf 2056439) (lf 2056439)) (lf 117656804606038)) (node (node (lf 30239724199971) (lf 12885934170) (lf 30239724199971) (lf 30239724199971)) (node (lf 9003002018649834406084) (lf 138001998348358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 130856380121176) (lf 3178761) (lf 3178761)) (lf 125351037042712))) (node (node (node (lf 9887797105876965343236) (lf 126456723374182) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 303125) (lf 1035951066443415642) (lf 303125) (lf 303125)) (node (lf 105785658228184424664121374) (lf 972874282441244680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375457)) (node (node (lf 47832447000599) (lf 1026938374328189014) (lf 47832447000599) (lf 47832447000599)) (node (lf 42336097181763) (lf 1130525561656688652) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630363545429098570) (lf 6125057705276382412822) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 126452897726488)) (node (node (lf 14966841503) (lf 14227816532) (lf 14966841503) (lf 14966841503)) (node (lf 15906480331) (lf 1130494776941264932) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 104464745218086) (lf 8121147495) (lf 8121147495)) (lf 10469572632)) (node (node (lf 1400875) (lf 1080981565829988424) (lf 1400875) (lf 1400875)) (node (lf 122610110881943) (lf 1103500669115629636) (lf 122610110881943) (lf 122610110881943)) (lf 3211543) (lf 116556688949272))))) (node (node (node (node (node (lf 548871) (lf 117654858416152) (lf 548871) (lf 548871)) (node (lf 783720904639398026) (lf 8456454216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122609976533143) (lf 1130534361507938372) (lf 122609976533143) (lf 122609976533143)) (lf 3195163)) (node (node (lf 112711552835717) (lf 123155772080200) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 131948912394330) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340830) (lf 118759604551688) (lf 123160269340830) (lf 123160269340830)) (lf 3375461)) (node (node (lf 84023517546408279781031942) (lf 1117018063457157220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042054213) (lf 1130493676355878932) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177933) (lf 90170020102166) (lf 16175177933) (lf 16175177933)) (lf 1277963)) (node (node (lf 1297089471455674384) (lf 14228111444) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14832738445) (lf 1103490771363348516) (lf 14832738445) (lf 14832738445)) (node (lf 8523800631) (lf 8191246172719034187814) (lf 8523800631) (lf 8523800631)) (lf 125354795368472))) (node (node (node (lf 1335443) (lf 125352782102552) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 9150539935839179931724) (lf 1433647) (lf 1433647)) (node (lf 48934106505241) (lf 1130534363252768862) (lf 48934106505241) (lf 48934106505241)) (lf 3326251)) (node (node (lf 1302663) (lf 1008923974744932438) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 9150666050922397696102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976714764448) (lf 96766418878476) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342703)) (node (node (lf 48929945329673) (lf 100061598515254) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026937276964839556) (lf 1130500273559961622) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438291535) (lf 891813891624452122) (lf 69826438291535) (lf 69826438291535)) (lf 1572875)) (node (node (lf 6644097059) (lf 126458870415456) (lf 6644097059) (lf 6644097059)) (node (lf 16107798672) (lf 16443031590) (lf 16107798672) (lf 16107798672)) (node (lf 136905708437720) (lf 12752191550) (lf 136905708437720) (lf 136905708437720)) (lf 954863182198259736))) (node (node (node (lf 13221798021) (lf 131952939335792) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 8412724220483030745172) (lf 12819226795) (lf 12819226795)) (node (lf 123159866687700) (lf 738672804676943880) (lf 123159866687700) (lf 123159866687700)) (lf 3293511)) (node (node (lf 1450129) (lf 10470015082) (lf 1450129) (lf 1450129)) (node (lf 105015575691422) (lf 16443179016) (lf 105015575691422) (lf 105015575691422)) (node (lf 130307497681093) (lf 7969714097152671875092) (lf 130307497681093) (lf 130307497681093)) (lf 3187075)) (node (node (lf 121506840682645) (lf 14362869846) (lf 121506840682645) (lf 121506840682645)) (node (lf 40136939708425) (lf 1130494776270176282) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 130852622024736) (lf 974931) (lf 974931)) (lf 16643981323)) (node (node (lf 125905692565637) (lf 112163071557704) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531272257522515988) (lf 1130511270421233712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 118760409858116) (lf 3219847) (lf 3219847)) (lf 1032216))) (node (node (node (lf 106507) (lf 1278042) (lf 106507) (lf 106507)) (node (lf 1080961229026328720) (lf 8412724221582542372950) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 891802890870751240) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 10182981044251920580612) (lf 16107536496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13356277955) (lf 1130488178260787212) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 7969876226739257507860) (lf 135805726941351) (lf 135805726941351)) (lf 196619)) (node (node (lf 6375596055) (lf 16107044936) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 134702523744288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 7969885242734605287460) (lf 2056403) (lf 2056403)) (lf 1117010364392734806)) (node (node (lf 819750800901554310) (lf 112157300195400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1761367) (lf 2056376) (lf 1761367) (lf 1761367)) (lf 3260685) (lf 954875276826345496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745499160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 1080987063388209224) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076770979996205891734) (lf 16443293766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178785)) (node (node (lf 7527046280383705464964) (lf 10470015048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 1035951068054077536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 972885277557686280) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 963857191810515078) (lf 12886392886) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111747289283) (lf 1130507970007253012) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 882806692101259286) (lf 15906480301) (lf 15906480301)) (lf 125354795655268)) (node (node (lf 123708011454621) (lf 14362165334) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 16845668388) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 122056931524646) (lf 16712130791) (lf 16712130791)) (lf 136349911810072))) (node (node (node (lf 1089541) (lf 136347898544152) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 112157300310092) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332377) (lf 675621309442588680) (lf 53332287332377) (lf 53332287332377)) (lf 3506485)) (node (node (lf 1187857) (lf 123155772080218) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 1117024657439916144) (lf 12886417590) (lf 12886417590)) (node (lf 7181492323) (lf 118756651761676) (lf 7181492323) (lf 7181492323)) (lf 3457393)) (node (node (lf 1270031589404983306) (lf 8265060179407863906358) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 56630151028807) (lf 1103489670912180246) (lf 56630151028807) (lf 56630151028807)) (node (lf 16108085422) (lf 90170691190816) (lf 16108085422) (lf 16108085422)) (lf 14227767307)) (node (node (lf 12013838499) (lf 15033417824) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 138001058709546) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 13154844740) (lf 2056429) (lf 2056429)) (lf 1572888))) (node (node (node (lf 319495) (lf 918834390011314230) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 9150611997831264501844) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 882787994900283400) (lf 52232909905995) (lf 52232909905995)) (lf 3490121)) (node (node (lf 10134659219) (lf 963870387358842934) (lf 10134659219) (lf 10134659219)) (node (lf 106115288670369) (lf 138001863180296) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 7305649324896429572116) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3383707)) (node (node (lf 990879889489084556) (lf 15436611686) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12101460469257547055112) (lf 1130507970409906202) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 679987) (lf 91270471270436) (lf 679987) (lf 679987)) (lf 117656804573256)) (node (node (lf 1026915284114751620) (lf 126456722931784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311307530437) (lf 1130522265537675312) (lf 119311307530437) (lf 119311307530437)) (node (lf 3285391) (lf 8191327255104513048646) (lf 3285391) (lf 3285391)) (lf 126456722931736))) (node (node (node (lf 1155211) (lf 1278058) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 9150593984532266614870) (lf 1466419) (lf 1466419)) (node (lf 53332690034719) (lf 101166210138120) (lf 53332690034719) (lf 53332690034719)) (lf 3391835)) (node (node (lf 954848892909928580) (lf 11543593032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624729795) (lf 1130496974353940492) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 111060607123476) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 112159246352408)) (node (node (lf 12819112095) (lf 117661435084876) (lf 12819112095) (lf 12819112095)) (node (lf 13624688778) (lf 1130512368859136032) (lf 13624688778) (lf 13624688778)) (node (lf 1728691) (lf 828759099599880230) (lf 1728691) (lf 1728691)) (lf 1080987064931844192)) (node (node (lf 8486322024707295297670) (lf 116555346772040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (lf 3244303) (lf 963886874261880856)))) (node (node (node (node (lf 1335429) (lf 8456454168) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 126450951569480) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 1130525565817438282) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 647179) (lf 116558702264404) (lf 647179) (lf 647179)) (node (lf 101717107957911) (lf 8855473108646722584676) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321437) (lf 13556596744) (lf 15101321437) (lf 15101321437)) (lf 3424615)) (node (node (lf 18143619768341) (lf 12214550582) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111747289221) (lf 16442884116) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 107762206408726) (lf 62129856929871) (lf 62129856929871)) (lf 1409035)) (node (node (lf 1008911880453079196) (lf 15033172058) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7449731143) (lf 138001058676774) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 104465416306736) (lf 16577781943) (lf 16577781943)) (lf 116559775957016))) (node (node (node (lf 4630585349) (lf 11544002632) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 1026932873683042380) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 792714901499052040) (lf 66526963769417) (lf 66526963769417)) (lf 3277119)) (node (node (lf 2214731785) (lf 10470015066) (lf 2214731785) (lf 2214731785)) (node (lf 1432179319744348190) (lf 137998775795720) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007363) (lf 6124994653782087483412) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 711654513434574986) (lf 100062672404534) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 1130514567211335702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317723713584) (lf 972878685319921696) (lf 202317723713584) (lf 202317723713584)) (lf 1138778)) (node (node (lf 15235080355) (lf 15301853284) (lf 15235080355) (lf 15235080355)) (node (lf 14430150867) (lf 1130514568553513002) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 13557497930) (lf 1941725) (lf 1941725)) (lf 14362001432))) (node (node (node (lf 1630343) (lf 1035927980323160118) (lf 1630343) (lf 1630343)) (node (lf 132503030849709) (lf 1035944470984310868) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558295504352788506) (lf 10334978056) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457357)) (node (node (lf 10403111059) (lf 13691617356) (lf 10403111059) (lf 10403111059)) (node (lf 106115624206496) (lf 134704670638088) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 6494001592850987663380) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 2214846491) (lf 1572990) (lf 2214846491) (lf 2214846491)) (node (lf 50033081294923) (lf 1130522264061280282) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 7969786163542802956324) (lf 2007267) (lf 2007267)) (lf 1026932871938015243)) (node (node (lf 3691307043) (lf 112163071967308) (lf 3691307043) (lf 3691307043)) (node (lf 121510599237781) (lf 1130534360165761072) (lf 121510599237781) (lf 121510599237781)) (node (lf 3482023) (lf 118760812511306) (lf 3482023) (lf 3482023)) (lf 117653516124184))) (node (node (node (lf 1155085) (lf 12886179912) (lf 1155085) (lf 1155085)) (node (lf 100067571941522) (lf 1080981566769725526) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451415) (lf 11140382728) (lf 69825364451415) (lf 69825364451415)) (lf 3277151)) (node (node (lf 116558702747780) (lf 1026937274816561236) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235375299) (lf 1103490769752735756) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 828750302432985110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123154362794008)) (node (node (lf 14966579355) (lf 13691076684) (lf 14966579355) (lf 14966579355)) (node (lf 182524098150412) (lf 16442982432) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007253) (lf 882806693175001126) (lf 2007253) (lf 2007253)) (lf 11544002584)) (node (node (lf 3288637449) (lf 117653784674376) (lf 3288637449) (lf 3288637449)) (node (lf 119311441748167) (lf 1130534361105285182) (lf 119311441748167) (lf 119311441748167)) (lf 3195157) (lf 116555346771992)))) (node (node (node (node (lf 1597575) (lf 1080987063388209176) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 8456585288) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287348809) (lf 16846094424) (lf 53332287348809) (lf 53332287348809)) (lf 3457321)) (node (node (lf 1302673) (lf 1080980469271363668) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 1080989263351119972) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321377) (lf 15972810760) (lf 15101321377) (lf 15101321377)) (lf 3457387)) (node (node (lf 48930482233367) (lf 12214681654) (lf 48930482233367) (lf 48930482233367)) (node (lf 954875284410613892) (lf 1130491477466808342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324327) (lf 122055857782806) (lf 69826438324327) (lf 69826438324327)) (lf 11543592971)) (node (node (lf 1335331) (lf 16107044954) (lf 1335331) (lf 1335331)) (node (lf 16174915729) (lf 1130512369261789222) (lf 16174915729) (lf 16174915729)) (node (lf 25233924214) (lf 7969885249331675054128) (lf 25233924214) (lf 25233924214)) (lf 11543592984))) (node (node (node (lf 11074117765) (lf 123156846313568) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 8265105231896812109908) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509781) (lf 972858889278226440) (lf 123709622509781) (lf 123709622509781)) (lf 3162439)) (node (node (lf 11879456909) (lf 1080990364876013670) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 137999715434504) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542276) (lf 82473304375316) (lf 195719848542276) (lf 195719848542276)) (lf 3424633)) (node (node (lf 88521223397525) (lf 100064014712886) (lf 88521223397525) (lf 88521223397525)) (node (lf 126457193447558) (lf 16845553686) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194289) (lf 107762877497376) (lf 16175194289) (lf 16175194289)) (lf 1106026)) (node (node (lf 1351717) (lf 1032298) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 16845717546) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640382) (lf 107764890763326) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 15435874328))) (node (node (node (lf 4899086345) (lf 1278024) (lf 4899086345) (lf 4899086345)) (node (lf 132503030833297) (lf 1026938369496268886) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804045) (lf 972865486348091400) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 15033794656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 2056200) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7969786154746709934100) (lf 131407143526599) (lf 131407143526599)) (lf 10469179403)) (node (node (lf 2080595991) (lf 15033172040) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 1130493677161185312) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 7969849213937586257956) (lf 2023651) (lf 2023651)) (lf 1008923973335646294)) (node (node (lf 56628003266595) (lf 1035951072483262560) (lf 56628003266595) (lf 56628003266595)) (node (lf 9003002018649834406036) (lf 138002266783818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 130856782774366) (lf 3227913) (lf 3227913)) (lf 7114129432))) (node (node (node (lf 95117487743109) (lf 12886179946) (lf 95117487743109) (lf 95117487743109)) (node (lf 169328146415636) (lf 123152416637018) (lf 169328146415636) (lf 169328146415636)) (node (lf 105785658228184424395685918) (lf 11811553288) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408225)) (node (node (lf 84022336846697872777953286) (lf 1035945573582946390) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 46734143692867) (lf 1130534357749841932) (lf 46734143692867) (lf 46734143692867)) (node (lf 1630363545429098538) (lf 6493992586751244533782) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 136348502523928)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980237) (lf 1130496975964553252) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 7305793449980110340134) (lf 8121147479) (lf 8121147479)) (lf 112160655638552)) (node (node (lf 1342097980609806346) (lf 1117010363385823304) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 135804250415303) (lf 1130522266879852612) (lf 135804250415303) (lf 135804250415303)) (lf 3227927) (lf 117653784674328))))))
set_option maxRecDepth 524288 in
private def p26496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1f7848d17493b7e05c80b51ce22ac276ece77168d2be603a8e1906d60dfc57c4edb817602e455e436580da0d945a480990bda17bc2e385cb0c0e17fc098810708a20f9c2468bba9d8f07447634ed982b2057c5a14ed78ad215740b78e7f05520b1a76acba109b23022769c6c90bc53b467388aec9d9f2d1c5aa84d91c322d4a766cde90d0d06760ce8abc9d971304739c5511ce61a1a764c03f01153b1e05c8ac29d8b063c16c4ec382ae3b0604c807b0bd61b1c2f048c18a2a2302485c9bb0a2a26e2324c90d0a2a242a2fac393072e30222eac649013217542fa4ebf8b963af62f780989d771ae43214e7180de39c275cc5690aba0aa416c82c09d6f0b841f783389d6b391c1238eb3804e0832758c24704193abe0a08b649d4b101c2464ea387260e5c74dcbcd1c322f2a390c4fb05c211441b345d39c323032003c0070ca6074461585d30e422eba744c5ff01fd394606480cd1cee2d22390cc2b000e174c125806b1d121c8416c82c1058a0a04151815502fa05d472847219856001c2e98653049605bc390425384a60262390c0550e423a6606280ac8e4301d439084fb17bd3a2661580071786174e32981d1049601542d882991cfe0b1c0f380a302aa05f40ba802b033e06ac0a7836f0ba63a645a58bd11d122f3274cc04d1d323a8c0268ea517113a662d8814f16922edc5dd8e8988a220f22e9c1790146074474d8b24800f092c02a800703563a241258c2b0ba605540be817902ea05bc16c82c105023a62756cea9013118a631480989d571ae42ff4e9980de3a5c74c8bc29d5317fc35c85ee9d333a84728cb2b1592013411780b916d22d3474c811d019a18a62f88e1301fd174e1258e5100de015405642538be6094c2e986289d4f13ec59b4ea180d201ac5a44e9f807e0722003c24b00de015400382c70532394405643659692057c5924007800e092c0378e9700aa30ac0aa817d02f205d40b7836500d608d475081e705323a7a750cb8116422d145af8b8b01760e6473e811d157d39f60268e7c9d3b0fbc0834e9996562f8c026839901313a2614c81e686cb092c02a81e705322eba003c5af049601bc74b821f1856005c013802b1cee3a8404f815502fa05bc047836f06e2001c0bc8e98800f009c73b819f0b5e092c74b821f00d608d474e804d000e3a945a58bd1179a03341cc845109f60d9474481308c171a8c3054ea583ee2b54751c23500d60e4c27d8901040218842e385ed013202ec5a1845116e9001e5c08b4516be2e2c5c480cd0176001a750c24b058e0a645c18e9f978607dc5644e9d8b5e092c74b821f1d360b1c14c82a316553a6e0138e77005605f40bc836f163a2cdc59d84fb08a2240274cce991649394604f80bd1ca13a665b18bad16922eec5db80bb045e01a40668007873211440034e978366083274ac4d706713a4e164829905813a461648e8f9d0602b20a0c1411d0d3a360fa8bd68ca716bc2e7c221044a01cc1238363835a0832003c1310c0e182c2e385cf0bda194c04c800706c53a2e0b78241059a0b12744c60b0d46194a73dc0cd009a39ea732c0bb03060264732860e9d0f01c409c4e8585820b1c12082d89d0715a42ae805300aa0aa472f4e81813e098a73fc16f05960b1273ec0cd013239ee2f585ed0bde170c2e385cb0c1e181c2ff8185026211a40804e7983ea2eaa73bc1751c8d39d6067810c8bef1b242fb4e738d9e1aca0e8c07303a139c61bf836a9cdf0dfc0a74e6d9c32104a368c6d10d371b2c34d4e6b853604320e8c2470411072e0e5801703a139a614d82cb0581399e03880d70279399636385ea9cc70e541c88e619826386460d4e5f814e02a41634e5d9caa2e4272dc09f01420b1a72cc0551caf092c72ac1ab03cd394e1ec80f28d5f015412581ab03d1175e2eb86ae9ca30b641624e4f8af6176c2df4e4d88da1242725c0191c9300ac0e44e4780e204f26f5c17d09190b0e2bd8dea85830b0c05582c09c8b093c2984e43886e389a0dbc577088216aa0dac1b5036e15c22ecc5d90d89176e2ed86cc9c8315f42ce4e3f8af6170271ec6bd0c571b2c31545db8bb61aec2d04e3b8b2615cc15685aa8b4f15cc2d34e398af6168271bc1b1005938d632f83c68c671b3c3194e3389221974365867e9c630ebc1e3465f8d82197a717c061084e3142336c6cf0cd9199e36786669c5b0b5c1308259015938ae2c6842301fa0fca714c5650aae37da103c245040d1aa62de85350d9a1b3c3544e278b3a389624886818d7e1b043404e238aea13342db83dc9c43106470fc3ad0789387600a8029063d386e06980ec9c3301d4177836e9c2f033c0764e1581da009c0e64e138d4618020d8c1af036215c2708c057067d383e02b833c9c1b01d41b74e0b8b221212243c171090d06766fe8e00832f067404f81969c13143c2dc45ad8ae616b21b4c07506d110462ae840d131d102e20885610815381e25185b89c0b125c2dc4e03813e1222700cad508a22b6a24cc171032a12642dc4dfb80ea0ba46fd4dff80ae0b9c19f4dfd82e2127c2444dfb86f20da26fcc50f0ab3159c2ac8df788c616e26fac249041114061ae85009be7167c2608df18d7a1a2636586889bdf116c2dc4ded81aa03740a64deb8b3e16fc35d8de98d9e1b326f3c4370b4537961dc83bb0059378e0d9824503dd378623483b508a5) (q (ReplayFast.packedGroup 6 0x1cfc1b2866f163a1554067810d02da05ec5ac85bb15962d722aac3650cde2c744a885b10aaa159c58a8b59160626a424283fd07be2d5c4c0842f0f812c0e2d88b031cad2c56337899d137e02544a882b50b7611b45ae89a915962c0e0c7886e95970b5c55cc243131d19be4378e6706ca26fc04a8951056a19bc068813f1c8e0b5c0558177167616ec5a0898f8a7e14ba337c3651cce16c42aa85670cde0f7c4c782b11655263e4ce89bf088211144c7848516f919be4c08e6706ca2c0407187c08bb317643314411847e39521b2c91f0f820254143873f12a20ad41b28b4d168e10441678ef5169609340f38ab9035607dc5a2441195962d0a1b2c91f0f8203f44c780f90e8626744df856706ca034409d8e47027e05dc16a84110562110c4b289a900c211b456d436586ca1f043378b05023a2ad2337c743133a26fc0b58139031e26a4236848916290d9648f87c101fa263c2d885550ace038408c80e313020f7c22082b11591025604a8eff169e2f6407c866f161e1f04157811706ca0b3c5b5466f933a26fc2b380d11c8e05dc5f9847708da263c20889a908860ac21b2c5af178a0b5c337816b0282089447240958e7e1d0c16083651d2e05d4163824b048202545818b97178607c45c14095923e0b043a1873f06ca3a5c04a87c09d2f16c45a682cb1caf053443743658b5e171c5a68f011696395c5a281f106ca2d1c10f824b1d2d395e2e38f011696395c75a8b469e030b241604e858af6167a581cb03169a05bc7458e770282009c00a865303912c0e742817516992b2e08e8ab88cdf01c42d7825105ae05ac09e8141004e00540e48221159608340fa8245173101960328b9481f71b2c33740959cce16c416582c902ea04e41638153049e01dc58180fb15c602545624b03963e2c0c0918ab68d7f1b0435f4eff969e399c5964efd9d16194a581cefd02f2399c14d810d019e2c0a77ecb1d0b8e2c02595cb2b1df7399c5a6465d8d96197277cc36f17dd3bde1068bb09deb2d744df85bb1bfa2d62779c2c916993bbe0c782d69dcf2fbc1c98bf69dbf01c476f4ee382ea0b1a76fc20b0412009c0558e469ccf05cc7334e9d80e23a7276cc071006200cc5798b0f1d3b03440a1813a95c7047408c8b0502822b8a71fc385011d1b3636786cd1c7d39fe5a484fb16a938067008ab89cbf0d945f34e51845208ac5c9490d809a2eec5da8e5102ce3a721b2c365121a0a645d4490d86ca0944032890d049e39fc4ed819d03a23a8472f82c702fa14bc2998ed916462e4c7718ba5009a08a41298edd872a0e447734ed983ce06ac56f8e6b83ee2e3a5bec4771675276e0bc829b058d24361288065049e05d473b82c7004e005414c8ac103921c460fb8b7c8b8f034473b45c380a605e4735452796e2056459b436583ea2b7a0ceced9163a055c58f419382aa2d8c0ab81591692399c592404f809e17c430c80990a4e07820c3c48d091204c624d840e812b30ac03281f5012a0e4c1cb8186812b30ac032809503ea02ec027822f000e04c4561806b013217b42e386210326013c615822f00d602642f685c70c42068c2b2855d040213ec56a81871c32136427b890d0a2a094a0c9c1a300d608bc329820109f639c456a413180e6091c1048653042639a204bcbb71c322ed204ac06518563b74458822f02de39fc16580a1014a091c1608193050202541b28653011205041b58097026202e45618ab9033a13ec4ed41319d423bba04bcea116aa2cdc56a80cd017204c204ac095012e0e4c1cc8397030e1c442e185e11d8e37f460b4ec786d62be41b885cb806201ea1b2c2cb05820a0473f8247014a013c117836506aa0dbc76f80291cee3a8404c85ef0b96185c0fa8ac3030e2ac60d184d903c10d961b281f515a90d9616582c1050239fc123816f1162013c117806d156205041b284fb1d8e3bbe0fa8ab7157203340984ec781722ae40ce89008263013c04c81070bda07d41f385c7157212343038e0102610d965928e511d8e0d92558c06d02de013c1178ab1013217b42f785c70b9618842ff8ef3164a39441b2813f1ddd3bce036822f1de3068c27d82009ddf2c945858ac31ddb046407f4ab1817202d45584e6983e207d455f48b182f20a6c73482c7014a091c76d8e671d4222c40fa8ac29dd7184c772c6b90bbd22c64588e671d6b07d455c48b19cce014c2d8810d022600a4067836f029a1c442e1860f1dba22c40fa8ab4916322c475a4edd83ea2af2458c123024a2b5456c84fb07fa38044584eb583ea060c55e4711809e08bc2f5809907260e5c0fa818795aa38645694065985608bc0038ee300ca3ad40298179053639a416380a5048e2e4c0868e67168e2d840ab8ee90b6200a4067836f029a2e8427d87111162026422885eb174a170c244860f091e061a75ac00700ca3b8c5918edd02b2059c7728b6080cb0194034806b168e2e4c0ba8eb49dbb001c5918edd009a30ac774822f013217ac2f785c30b96183c2ff8eed17263bac5b0816f1cfe0b2c05082c10502041c1f3848d03362e941f484a517453bae7758edd009a04041f38189091e12145d283ef08d211c45cf8a891c3213ec5d04eed80e6091c10681ad16fa07dc5604eeb823a2b02774c393072e3b9e5d08e19173d3b966fe8ba4820f013404c8ea9020d3b8e05c8ac09dbb03240668edc9dc3) (ReplayFast.packedGroup 6 0x12c5bf80630bba1b1c2fd810107ce12142478e9696ff027c051802f006200dc5798b7f17d53a5e05b81550096018c2ef86b90c26061274ac0ab0146067c0d18ef68bc7060407c852102fe178c5f5834706962fb45f883fb093612122f1c521169e0334034818101f205fc08e80b702aa027c02585e3020217ec36385e10c1e061424783a506e20e142e58af296ff0e1404645e3814e0f9c242849b17e20fac74a8bec8583148414082c1050e2d3c066818101f205fc08e80b702aa029c0258b7f030a184c35c85df0bfe178c08083e7090a126c5f883eb06962fb45f58e9585ce0cf25bfc5b1030214840a7828105820a1c5a780cd01f205fc08e8155013e012c247848507ce04042fd86c70bba178c74a8bf107f62fb41a38b7e9d2b123c04f834b16ff0e941c28bea8bc716c40c08521029e0a041608287169e03e40bf8467023a02dc0258063006a07d42f18f0a96af182430386b90d9217fc3088101030a0f9c2478484960b14845ad815503ea047405b804b00d2395c30086a30be218645ab81f316092d5e5ab8b7e971f135c2984b7f83e62e3a5abc04b023a055472b86010d46188c03481a3046207fa582c15501562e040d182310132078475184d70a622f5a2f1c0ab04222c545c58b7f02fa3c145c245218a4202ac7648e97160a3cb42f14b0580d6019c0368aef160339c45db45e39d9205ac0ba81550096178c5d88b63016e2c145808098960b3b24055823b045a2f044c78bac96032c040b58ec916c602dc79a45e3960205ac0ba8e6702aa012c76d85e316ae04745b58b05046600c404c8f230bd5178e76d8e95160205d40aa804b0bc6000476c80ff04663ab276dc16b016e3b6c0588f1f16c9178e0b58f371e1e05d479b8f3902aa012c04c85e31e253ce6119822917893cde0ba81550156012c2f18f1f1e2602641198235131e2fda789ce95160205ac0aa804b0bd617bc36386b90c1e17fc07f80cb1e262c165748e9d16093c7e096809502d602ac05b8ae91ce23c7c5b845e381623a5c74a8b0102ea0554053804b00f217942f186b90d9217fc2f6810501320f9c1f78233046a2fb45fb84e906813a5e7648b0102d605dc0ba815500962fcc5ba8bbb016e01ac1198e9701323cd62f586c70c1e3c4a74bcec902ee2eec0358b0102d62dd408e80a31e66305c70c836f181a0ba46008037068e39c474b8afc9e6702ac1c78393181a309c798c4e90a613a5674a817718493a5674a85218a422ea2797c03100662bb474e8b089d2b02ac74a8f2d87320e547318f259e4a14c274ac17517ea3b2474a8bbe9e5708ec5e04e959d2a190c35c85ef025a02540b581550156012c0358233013202dc76d8b651e563c7e27d8f1e9e4f3b2472a8b7e9d2b3c9c79541ef8156029c0518bef1c320dbc5f6802b05b60fbc74a81ee9e570a0405580a70146079c015836f18313ca61f789949e4f3b2409680951e4e13ec5df4e558156029c72a4f2785023c9c5804e5d850202ac0538e5c9e4f02ac053804b03da135c75b8c2b1e4b13a46084f15868e0cd2786c4d703d12c067338b3e8a4305ac0bb81751cce0554055804b0a422c7c5968b3b016e08dc7868b011e293c8e36385e100f13c56733852103ea2c9a290c16b1e2a1484787c0b71db62d92290cf151e1e04b404a816b02ee0554055804b03ea07cc5b28b810a421a8c30a8f129e430e647314f1f931e2dea78ecb711c322dba78ac16b03e63c5c78a8b8f971e3ad45df4f1b8d4618da78ccb631d6a2d7a78bc0b716f13c56787812d012a05ac0bb81550156012c29086a30c2a2de4789c1551e2304740c14f0f82ea3c3c1438bf49e1f05d47338f0f03ea3c2a787ce6702ee2cec7868175165a08dc0b58b1f016e0554055804b16033c3c04c85eb0d8e17845808ae51e1300c403c4b019cce05dc59d8f0d02ea2cb411b816b163e02dc0aa804b01563c3c04c85eb0d8e183c74e8b0102463c22787c06b00ce2c941088ae49e1b0e441ca8b371c322cd2785cbc5050e2c9a784c16b1cce05540c18b1e8a4308c40d1806b0be2186404c81e109ae14842988e63184d3c1e1208ee29e0b03340af806b050e04bc72b8eab0c11189633c862497032e045d6836380e60d8a75ac1ad1d693c0e1b78b889dfb06b41104ef5819e170a108c06f04220822764c07315793ad6039820f04152d5e08c8b5686cb15541b24e97809602c403c80631dca179272bc0cd01fd2f0e2348a8c882301542084b3982ea09041624b21875e0f1209cc06b03fd025604a8b5b02722ce473380710ad215742d7816b1c8e050400d8efd05562af411080c3160f08fc056413996722d6c7338bc31cae2c84038816b027204fc58381190f81395e5ad80951cae072473385690aba009c0d58e770555395e03885b1002a010c01f813b027a05ac0a94bc396722d6c03881bf02d60504723802711ca16bc112822316fb08f41064b73809602dc0ac818301fe3aac3094ae380e204e42d88e4701a2054c03b8e6715c62c045abc123163d2ce65ad87c11cce2de408e8b3e965709740e445e98c4a19e42f44b15817e08541314b0380de02fc10a8ec895973a2c5a54abd83660914106478b8f16038c44e45d18c4a003c33c85d08cdf08fc0f3461f8d62187a2aac555163e04a455b45558242047c55e436596722dcc08e8ad8812b02544a882b5137e))) (q (q (ReplayFast.packedGroup 6 0x2f6430b809917d217bc5b182d70d72255c4a8864309f62e1230bc3930c2d2fa60b88517009e001c7648e7b17b214847508155009602642f886a30c6e2fa42dd82b7050239540fb8b8a97d314840278ec91d42001c73d815500960ae604c85f10d4618dc15c4bd98a42013c7648ea102aa012c5bd8171184e398c04c85f10d4618dc15b81f71cb92e1630b80a3009616ec28f8b7f02e22dc470c836f16de0b6c1748335068e2db25bfc0a30096305c70c836f181a0b6c1748b7e8c2f185c1cc839702e2174a160ce19182d07be0aa82c1013217bc35c864317de07bc70c828117da0fbc083463589f63be228bce6b009e02ac297800703020b5c5ec8ec91cf616bc5c2851711a6087c0d5804f0a422d740aa80ab014e012c0f38be905020a7c15b8b410c6a047406686b91d11145e02780ab014e028c0fb851703ce3c9c4a8802b035613ec78145178a42013c7648ea102aa012c28b80990be21a8c31b8281056d2e16290804f1d923a840aa804b169e2fdc5c285178a2e146c4f14b73823a2dca5ecc04f015639ac297800703020b5c4a94b85813207dc2f78b8517b21ae472a8b2d0bfe0a04789c11d1cad17d62fa8c13071e306a787cbf302f62cb2782c5eb01313bde7388bee9d5b013c5dfcec9177d39ae0278ec9177e0604735817d045216bc0278ec91d5a0884738853303021484750815500960b5c129894912a20d7c60c4ead8302397c16b88d297b32e145ec829f1ca939ee79c822d176139ae02785211cd62f9c72a829f053205fa027c04f17512e0605c853f16c9013e02781f508f22f52160c391072a2fbc70c8bec809f013c0bc82c113bb277411c823b173127765d5823717ed0b0673d82c10156028c4ee8bab184e2e045e0820d035a07cc5c84b818a422d7403481550096398c04c85ed0d9218840d181fe95d739c457f49dd9cf60b044ee8ba515d60e4c1cb85d38ba6305a575caeb1776068c2908b5900d20554051804b013217b42f786c90d721884321820509f6305c70c836f181a0b6c17484d916ff3c546004aeb8156028c10681ad03e62e2a4eece7b009e05b40bc815500960e6457582d716fe3bdc03480990bde1ae43218ead17022e645d085bb13b92e0605581f503e62e024eec45113b93c062288bcc9def14845a24b7f95d614845bf8b45968e07d45a54aeb873239ec29081550146012c5758095168e2d147508b491cfe026427d8e1906de17bc7678b5305b60ba435c8b510c863c525a2c52115f73ad40f98b4495d70e6473d8155009601a404c85ef0d72190c5bf8ead0be21a8c33b85eb0d8e1784027817901562bac78085bb1dee11445db82111e122bea780c06901562ec41088f0915e53bde027816d02aa029c2b2855d09020f9c77b8bb509de0d0277bc521015616c4108814f116d2bae1cc8e7b02aa012c03480990bde1ae43218b7f1d5a013c0bc85650aba0ca427b8aeb17322e8476cc5bb08a2268a575c39902aa012c03480990bd61b1c2f080ab09b23b641088eb503e63c245754ed997622edc2dd845115093ab605580a300960d541b7802b05b60ba41068bb317263a5c04b4b7f873239ec0aa804b00d202642f886a30c6e17bc35c86430bd61b1c2f0804f02da05e40518b7f1c320dac1b7837105b60ba47388ead1dee3b647634ef780d22e6c5768edb806e01ea76cc0690096136419a8059068e3b0c57a4ead80962d845b78b6d1d2f136478a4b7f82aa3a545bf8bee9d2b16ec15c4e7b809e05b41608521015602dc05c80b116862dd45bd8b6515d208447388b631cdb2dfc5b8404f809e2cfa5c7c0b90a7e2c9a5bfc4510bc713ec4ce42c1809e05ec59f404f8ad2157407c82c10bc62dfc15a82ab009d185e1c983971e3911e6055898e809f14845ad81f303ea0a1c11b81550156012c034847916ca3c5c78c81a312460adc31a86370d721a8c30b804f03c22e3c5bd4479850e08dc0b88c2508f2245a71fc4fb17612e0e0b8817d16d52dfe16080f901562fd476b8b788d6b1b2c35a855088f303340348155124611e423b81070f46017448845e385822d840b88ba51dba02ac07c8ed7173214845a3806902aa028c02585e3175614bc2998b7f17260834104802b06de2e84228894904ba2e5405c822d04a52dfe1608b6102e22e9407c8521168e15742b38b7f12ae25242288477174239b44a34b7f815603e41608b611dae2e6411985e3175614bc2998171174a3b745bf8b95059e2e5a5bfc521168e01a40aa804b0172094a2f1c2c116c205c45d280ab01f23b5c5cc85690aba0aac2908b470ace16ec49189a308a21f1c5d080fd1c32104c4ca42c185822ea42f18b0583ea2f522f1cb05050205f47808be30bc607cc5c145e38a422d34034811d016e0554051804b1d6a2ebc0c18e7b0462185404c86a307220e542f38ec717bd0b062f182c11609177e08e85de8bc70b04290811d168e177e0668b728583060407c852102fe0b042908b47023a02dc0aa804b065b03340348b57025d0b060c08521023a02dc0aa80ab014e012c2d88287169e3a5403480cd0bc605340a782c1030600f416b86130c2a084435c86a3176217242ef85ff0be208c4080809907ce38fc031800f065a0b6c5bf4e3f813e028c01a8037170a2fac10a8e3e8bc70a1c2f14b7f867a2fb22f1c5e30a422d3c066818101f205fc08e80b702aa) (ReplayFast.packedGroup 6 0x62c58a461797e62bcc2288ef68ba32cfc7388ae486b72eec577845116010cb62b3819f02e215740b68329082605fc05c80ab0a5e2e3c196853f17a20fbc4c4432d82fe02e4055852f033e05c4058853f15e22f447388f0085bf14fc5d6419f82fe02dc0588ae91ce22dc40278ec916c6067c5bd84fb065a0b7c4ce8b6d06b60e144bb432d82fe02dc0588ae91ce22dc40278ec916c6067c5bd84fb01722d9404985211d4239b45ba817b163e03340f78b5f0356085474f41ef809600d40d085d10409067e0bf80b701562e04297417f809e1484055819f02fe2d4c70c8f311cb905fe0cf81ef0a42013c7648ea102aa02ac025817f065a05bc0b88ea716d202642f686c90c0e04ca23ccb41019a04d2196c17f033e14840278ec91d420554055804b0c2e05f40bd8ea708f22cd470c81330c0e1b242f6809916ae268c4ce832d0a4a2dea30bc04f1d92185c23c80ab033e3a9c615823503de3a4c5d74617809e07bc0cf8b6902fe14847648ea102aa012c04c85ed0d92181c7508155026505fe0cf81ef0a42013c7648ea102aa02ac05380a3009605fc0b6816f02e22cc47538b69013217b42f886c90d46181c31b84790c2e38645c28b3f9676114459b46179826303422885bb18120aec1b78281167d05fe0cf804f02aa02ac0bf817d02f63a9c72a8b351c323cc45ab832d0c2d2d5e5a08393166d0cb6025832c966b05ec0cf8521009e3b24750815500962dbc59a8e7d019a04745ab4ea79d4e08cc11a8bed1e622fda753cec917622ed47988b7e9cab05fc0bd819f0a42013c7648ea102aa02ac02580990bda1b2430386211cfa38647988e55025e002406682051d4e2d0272ac04f1d9239545b14e7d966a2e16066812e8c2f185c5bd433d87ce0cf25c1c09707262f020bfc19f03de14840278ec91d420554025872116d22e0c0bf8c2b046a02642f586c70c1e2e1459d8f1116e92e160278ec9033e1c842908b8302fe30ac11a81ef16d23a840aa84511cfa38645b88b85166d39f60cf8521009e3b24750815516de2cd45c2c11d1cf905fe0f7804f0a4205fc749819f01563cc45ee4b83809e07bc0cf8b691d921c842908ea102aa012c0bc8b31046602642f686c90c0e18840978b79801207fa5b4c0ab131e3c846068f3305812cc65f68bf31c3211445f74721812e11445dd419f8a42013c7648ea102aa012c23c8b85033e2d745a48eb7046a0262322c4fb17dd067e0cf899d134611e419485650aba30ac28f84ed1335067e390819f02aa012c322817d17060cb4596464596d21c845c284790a42013c7648ea102aa012c6158b31013208d432280cd16492cc65988b698e42067c23c8329009e3b242ae8567030205bc0b88b7917622fdc7618b2d08260fbc5f784fb08a2298a322c04f1d920554051804b185608d45b18b2517760fbc2288af5176e18041b786a305b60ba43228333068e2eca598c5eb0d8e183c39081ef009e14840aa817f1d262da47888721170a013c05580a701462cec2288b3706de2fa41748b308e43067c5c284790a42013c7648ea102aa012c07c81791e1e2ec45fb8235013217b436486511d861c845f74ec38a42013c7648ea1170a0554025819f08f22fdc5d88235013202ac05380a306de2fa41748bea9d6f2e1423c804f0a4202ac05380a31cba0dbc5f482e916a13a261ec844c9cd70dc41b54c018232040257ac04b023a04020cfc521009e3b247508b8502aa012c23c8b7f013217c4351867715ea39740cf8bc1176e30045b18e551db22eea0cfc4790a42013c7648ea1170a05540258b7f013217b4364862103fe11e402783290156029c0cf85650aba13b40f44e638ace119c2ae83290826268c4ca845107de2cda72ec04f1d92148472bc0951cfe2d7272ac521009e3b245a48155009605ec1968b24980305540b68171164a2eec1f785bb08a212025bfc2331e552bd65c284790a42013c7648ea102aa02ac05380a300960d541b5836f06f239c41b88af517822ecc11d8be901312bd60158b8508f214840278ec91d42055405580a7009608cc04c8b7f17d2301c5a88af50b7600c46008ec302da2db2600c467065215742b384131e522cc25f4c5ef0d72190c16d802b00960d1c786833496ff14840278ec91d422e140aa804b046602642f786b90c8602ac0538be902e23c345bf4be98a42013c7648ea1170a05540258233013217ac36385e117d22db476d8ae897d308cc5c28521009e3b24750804b17d205ec5ac8c011caa2bf25f4c233170a14840278ec91d42012c5f48b3115ca2c7472ac0371d852fa6290804f1d923a845c28155009608cc04c85ef0d7217fc2f586c70bba02ac053811d17d22d4401b834700c52fa672b8bd98502079a5c2c479072e30aa196c11d065911e623c81ee96f32e0c5f9816f16e90d867498be2840713ec101400d8466002c006813506c208120f7c1ef17a92cfe01581e68a2f0fbc2dd899483df14840278ec91d42055405580a3009607bc29884d709d22e14116851702da05c45bc80990bde1ae43218c11184a2cfc75b83ef18320ce416d836e96f330441ca8c248a2f145c5bc4b858a2e2de40b78bf483df145c290804f1d923a840aa804b000e39ec5c28b8316d62d3c5fb8bf302da185c5968099019a17b40f786c908a2181c09a4b85809e3b240038e7b0a2e148475081550096)) (q (ReplayFast.packedGroup 6 0x58411d80990bda1b24303862100fa3b245dd84fb040a0024097407d8a2e00d4613839300d20584025823b013217b43648621174a01f47788bba80fb00d45d28517184e0e4c0348161009608ec04c807d03ff07d45e8407d8bd61b1c2f0803500d208f41088f0915f900d628b804f03fe00d403e82bb0b9602c430b824b06b6001a2e5c0350a2e07fc03e82bb185608d403a8f2102c601a402580990bd61b1c2f085cb000e082430b45cb83fe01f40278521847e0d6a15dc16300d20aec0588aeb0b76299215dc2331e42012c04c85f10d4618dc74a8f210466012c04c85eb0d8e178403a8aeb041339ac2e5407d83fe145c03e8209057602c430b82410e910aee28b81ff00fa0824615807506de0ba416d82271c323c840b18069009602642f786b90c860aec1208b8b1702136439042bb8a2e30ac0258b3117323a5c5f5420980ea0dbc17482db044e157470c856509ee3c840b180690096082404c80b115f22bac2dd89bb09b23b42104c2270aba159427b81630be21a8c31b82090b760aec4dd81db175108262f886a30c6e17bc35c86430aba159427b8f2100962eac6098c0704120d1c23b833280fb07fc027807d06b61d2203ec0350a2e177c61582350aba07fc70c856509ee3c840b18069009602642f786b90a422e2c2e88c2b00fa2e64390c065172d174603a804f08da37ec2e8836b06de007c16d80ad16da0e7428f85191521148629081fe86b701d41ad45df8a2e15740ff8e190aca13dc02785df0b7626ec4df85130ba2270a2efc36d0a4301d4027835b818e14841b742099376076c15d40358a2e013c01a82091d922ec412582c7000e0a041518e8b164a177c5b14209806a08241ad8247047a2e640fa8bc486b708240ff815580ea055215cc5191215082601a81ff1c32145c790816300d2012c5e08b93176208e41ad82b91d7e08221adc035176209045b442098bfe013c1638281121a2c944ed8bae806b07fc03a85171e42058c034804b006a089c1b5836f06e20ba41048ec9047e2ecc5d6803701723b041ad420983fe00d411380a9041208f439087499ce22bc2390c5170aba07fc70c856509ee01d41b7802906d63c840b18069009e012c2b380990be21a8c31b836d0b7626fc15d89bb0502144c4e1839b135e11a44ca810d08250db67468baa8413145c1048bc0806b07fc03a85171e42058c034804b057200d402a8ec90e422dfc04c8dfb17662fa41b742b980ea013c05780b106b6083400e80ac806b145c15a89dd03fe01d4790816300d2012c04c85eb0d8e178401a8155041316ec28b855d03fe38642b284f70e422e4c03ec4d9137500d603a80691782083401581ad06da2e441b8837f006a01f457f41ff88a208240ff8bef0496090458a41ff88a20824113851718363c840b18069009616ec0ff823f05722f320ffc51708a2306c2dd8749176e08241138f2102c601a402581ff0132299602d87c683ff11445d081a300d217b4364862103fd1d2610482270a2e114460d8f2102c601a40258247047a2fbc5e685bb057302e415c42098a2e114460d8f2102c601a4027804b17122edc11a820917de0b1c1408749013217b42f786c90d7218842ff8b3f171d1d2605b80b914ca2dc2104c5bb0e9a1d2405680c704112cfe59f8006971311445c44b3f85463a2c59f8f1316e12e3e5d081a3046a01a40ff4b8980e62af41068ba1035a07cc5c441ef80ea0dbc00f81ef0a5d2cd60fa8ba48a2f145c6124b0185922f8a28bc517049a090c11380a508a2058c0348b351c320dac738837906de0b6c5788b8f07362c04608834718092e3e29684d717022e2e5cf8b8583ea2f2a5c0c04b072a3afc5b64af1817202c45784b6d8096190c19a8347173607d45e34b69975a2d7e0fa8b92966b09341218b15979a2c0e0fa8ba0960325ac236895e94cb3a2c5e6419f80e6083400e819e84130ad42d780c501820b5c11088d283df01d40f7836a833f16bc0398209041a02b40d6819e8c8b0ccc1f3810e8a2f013c29785170ba301d41b5836f073e148600f80ac8a2f114460c44798aca157412782c70a620a8c27941ef873e02b20cfc0c1044905fe039824902ab0834015836e812715942ae8073157a092402ec4f30a61013e055852102fe02e4058804f16962b9c738898f1cb9013e0bf80b10172013c055819f02e2024c57c81ef065a3ab402e8c170bc6309a02ecead03de05fc058809315f2067c0b7899d134601742dd864480bb07bc4d180ab009e05fc05c8093065a067c0b68b4100ba26241f48471184212944cb405d82aa14840278ec91d4207bc0cf816d015605fc05c8093065a11e430486b90bfe2d04066804b07ce040402e895c865b14bc798853f179507be049817f01622be460c819f08a205c46124093833e05c40b7816d02fe02c40278ec90aba159c1948413065a024c2e88a65133a26244d18af309f616ec0f7851716752bce61383ef168129962b3855d0652104c5f98b2d17ee2bcc1f78e710c8a298a2e8c5670aba0ca42098bb1164a2eec5e083ef0b762992049c32d0ace067c0b8855d02da0ca4209816f02fe02c405c85d10c2e145c0f7845101262f4228bcaeb0a2e2b967388afc83df306c60b85bb1cc5024e0278ec902fe02c40cf817106b605b42e880cd065a024c2908ea101560b842288c2715fa13ec0f78b8b1606) (ReplayFast.packedGroup 6 0x157415a800d015e02dc05c80b10422041415d806f0ba20d5c57c8dfd16e22dbc5b080571d4a080c1558b1f16f60a1c27d891e8ba300d400680b701620aec03780b904220414057804f06ae39c415c435780aa2c1a15dcdfd15d10ae619485650aba01f427b8dfd16e22dec5b084fb057508466fe8b64820b37f45b1821115d101f62b2855d0ba1003601a804f0b5e04140fe800d06aa01d41b5848900fa0d5c15c852115f2185c39280771cc2149411088ea857301d401a836f009e122400f81fd025a16c42d782b904062be403b8dfd0442053c41942b980ea0dac70c8355025a16c42b2855d1cc213dc57c80771bfa0e6c0a78871057221d21abc07d006a003408283970c120d5a43bc24d03dd182603a836f05d2007c027848903fa16bc1018e710936088446a837f86920d1c5ff435780ea00d41b782e906d604b42d88c0706fe0d1c6fe814f10bd01f60068075006a0dbc174804f09120b6c24683e7020a08cc0348161009602642f586c70bde1ae4321807d0bc23b1a03ec04b06660d241a3849b17fd00360b0803500d2013c025800d091a0f9c03e835718123a941fd8b37182a033409081010bfe1ae4304812e8b9709347984357806a003403e804f0912123c246816107260d5c1af89770b96185c2fa82091d4a0fec39fc5fb1bfa1b1c5bd83650313183c0c44617849a185a2e5c7430e7e013c15a85690aba1c9410185f50b962eac75282870556247a392c2b51bfa0b5c4a84617873614ba101c2430bbd01f61c78c18801b04141198161006a01a4027804b013217b42f786c90d7218842ff800d00fa080c6048ea5166e123406683e707f604040908c1480fb0034082823300d2058402580990bde1ae42ff8035041201f41268f248413013c24683e70096304c2e583fb019a04040908c2080fb00d4027848d07ce0414119806902c2012c04c85ef0d7217fc3a4807d0b962c1412182088b97304c7528b4080fb0584034807c84130ad402785690aba263c60980571d4a177c1558b41050e1c92006c105046601a40b0804b013217bc35c86430bda1b243108035009e0034101848d09120f9c1b6820906650db61a4849b182908263038069001604ba101c23300d2080a006c5cb18320414119806902c2012c04c85ef0d72190c2f686c90c42181c01a804f001a0824126848d06da12222e5c5cb162a0414119806902c2012c04c85ef0d72190c2f686c90c42181c01a804f001a123424483e706660d2424d8c1e8b97172c11f8c1904130414119806902c2012c04c85ef0d72190c2f686c90c42181c01a800d0411172e19485650aba172c60d85d1848601722e5c105046601a40b0804b013217bc35c86430bda1b243108607006a013c0068209091a1224121836d87ce0ccc24d834918410826027804b091a12241f3833306720d2426b853109363082082c161006a01a408280751c320dbc015820905be2af40bf820d047a2e2c1cb836c85bf01d41b782e9009e0d5415a812d0b62025c5d98397068e2f0473881ef1bfa053c12182d710ed0826027848d07ce01d41b782e905b600ac70c82b50096082455e817f041a277411e80990bde1ae4321836d1716012c1998339068e13645cd4209809e01d41b782db06aa012c04b82090c861ae42f78099044e07bc5bf4105806a013c04982df020a0e5c2fa83931706015c0398abd1dd207d45e6823d0bbd041616f823b02c200d4034804f009602642f786b90c8617fc0828ec9176e172c5da8ea5164a123406683e707f604040908bb88b973b241708209809e012c246848907ce0ccc1a48208820b0b7c01a85cb0c2e174401a8161047601a402580990bde1ae42ff81050e93013c0258b9f1d4a2c8c24680cd07ce0fec08081211745041611d804b013217bc35c85ff056a013c24683e7170a3a941fd81f502090cfe26b833e820b012c7858bcf164e048408245d18476058458a8069009602642f786b90c86013c17085d1091a12241f38333069218de24d8ba28ba30b8402580990bde1ae4321804f0ba1185e039804f047a083400e85df818e02b22e5c23b00d2058402580990bde1ae4321804f176e2e4c2ef8bb51d4a172c59245df809e012c17085d189b2081419c42df806a024c15a804f0ad215745e08c1b00e62af45d582df0bea0d7c75282ab16820a1c48f42df978201cc55e8bab056a27740b08069009e012c04c85ef0d72190c16f8c131d4a2d042e5c48d019a0a1c1f3810685bf013c17082df0692308424d848885bf013c0258333040b0f9c246409382c201a402585cb1d920934798852f176a024c10286430d7217bc04c822d05bd172e0278ab906c22da2049c1ff01262ed20ffc329071e07fa28bc22d046e2e521b0c249033d0816027848d07ce1224025820505c20ce419984d7069214c4124820989362ee2102c32903ff024c5db407d819a0a1c08340358a2e00d403e81ff04122fcc10283608413172c03481610411172e0588ae48413309c11a8e19181a0e5c03a804b013217ac36385e11ce2082457e41ff806a01f45dd8075157a2e940ff804f047a0d6a03ec517006a309c60b807d017202c45e88afd04222eec27d805f12c90aee26c89b8842308f4108407d8a2e00d460b807d17e60aec1b0cba506c2001a15dc035040b07fc027824116020b1203ec517006a309c1c980690096)))) (q (q (ReplayFast.packedGroup 6 0x25c09ac1f51dd101f603e8093801a00d400280931e4226744d18525026a309a049c00d01260154126852f009e07bc0028c19133a1cdc1ac80ad073e25c2049c035000a04d40af8b350125057e006809303ea3b72049c03501260034002815f1d360e4409a8bd082bf003401a838f072a2f343048bd08127003401a800501263c8404b8133072e0e4c2e981359bfa0b5c4a44133978201cc55e8e78812f3a8c5eb4093801a00d40278361176204cc04b83550722024c5dd4133872a07fc16f8bba801b00d4118800d0266001c1084133801a01f6027824f058e01f414c8be680fb08245d4400d80fa01a40258231006a00347648e7b013217b436486210c0e2efc0028134801b01f4034804b0266277404c85ed0d92181c310800d000a277403e813580d22de409a400d84620aec0af807d00d2012c09989dd013217cc33c86a50be21a8c33b85ef0d7217fc01a8005009e08245d58b9f17261d2402b8ba5033e00342dd847d01420f9c24782a282bf08c415d8005026615742b2832909ee01f4034804b13ba02642f886a30cee17bc35c864304122eac19b815f174908260fa8230826701f401a82091e7204ca15dc1f517310826118803504122d7a03ec16102ae174403e42a3875214cc29584d7068108c601a8bd4842307d43904209809e0d82101cbd107de2c9a0cece5104622e5201ac035047e0154002804f0e6e177a0b1ca8914fe11c4531407d82c2058c5f94035806a090402782c505923a0c002807d018e0d6c55c80ad174230ac039876d09f62e4a03ec035000a2ae46158241009e0b141648e8300fa2f7470c80c717be02b4039876d09f62eba03ec0350482013c16282c91d0600142b2855d065201f461584f709b21da42ef4035806a031c002804f157230ac0ce8bed00ae38645f78203015a08f42f18bb0840701cc71f876c833b30ac5cc85650aba0ca426c84f7133500d6002804f0ad215740b0819d006a12342448ab9091e080c1088e191d4a0fec1558b5704123ba414389390a4a24da104c73f041108460278489000a04b42d885f51ce237ec6fe849b029e2fec605834b1109080e0278489000a0ca42fa8dfb09360dfc4ae403595723c84613839707260b0401a419d82c201a40258ab913ba067404c40cd818e0332099c069009602642f686c90c0e0014099419d8bda1b243038161000a01a4099415f8b7600345428331140d041632086c90ca10336039823d015902be03a836a806b303401a8c1280cb097c05640358b76268a006c5bb090100160278035001a001405780b7017202c42e8821105760904162806f1d21001601a804f00ca001423c824b058a0b1c14c8dfd05b100160328035009e122411f8dfd000a0b1c151849b018e0d943748356800b09440028065047e0cb40278521001a3b9c0824065800a00d40278489091a0f9c09685fb0a22057c30b82031bfa126c3708ea5033a3ae403280cd03ea3a8a066c069009602642f786b90bfe07d41088b27019a2bd2370c55d0ace2e7c5b78bcb081e055c4588bdc8c2f057c0028035009e1224246812d0b6215a42ae8dfd0482126c06382c5058e0b2474182a9015a101c0378b6f1816053c09486e082bf17ec2888005001a2fb40af8e191dcd17ee01a800d18562ae423c85559856093c298852f009e0b1c16284890aca15746fe849b07420b6471d84f313b6015c1b280ad0e0a0b0c3804479806a0034027848d0912001424783e717da1c942e88ea51bfa15540ab8b2d019a2bd40c4c5fb0d8e0622082cea70209057e4ee8105800a00d4027848d07ce0034034804b17da3a941fd8b2d17e203340af812100bb02647548100800b00d4027848d07ce122400680690096041402e84791856001c1cb8bc50e4a1744117834902ae04a404c85eb0bde1b1c35c85dd0c86018c002833288f30ca401a804f09121234006855d0ace126c207847917e90176082803500d2012c02e8c2b072e0cdc10186430d7217bc04c8157042237f40fa8b6080bb0ca401a804f0912003402e8617071e242c1a4836d0e4a093c0f7490b8652041402e8617071e00d4006812d0b6216bc15c824f04922fbc7388dfd0442053c41b42b986520ae202ec5650aba089c02e4617865200d40278489001a15942ae861706921c94127805c8e4b126c5f84617820a0ca401a804f091a0f9c034804b0c2e02642f786b90c860ccc16d82e11c1a2c5230bc00d006a055c15c824f0ba337f45b542b98aca157402e4105865200d40278489091a0034034804b0aba159c0828521047e37f415c8c2b0bea185c11a890b01321c942e88bee921704b40ab819d16d60a8c163472585c208fc02a83e7009e012c2f786b90c860ce426b81e90046031c1ab4637887e0c7a30bcec9091212342ae85671762174624d82c70546103a15cc23f131d0416194800d006a01a4027804b00fa30ac1cb8617066e190c35c85ef0132055c0828dfd16e22dac120835a820b0ca403e8c2b072e01a40278617009600d419b86430d7217bc04c81570c7e1b1c2f0812d0b620d5415c810500ee00c403d835d10de37f40a74337872e0ca4027848d07ce122402585d105b60b847068ed506da0cda30bc227046a08e44ee82c517260b2403980c71d1d17461cb804f091a0f9c244804b06660ce41a484d90c6d080e11782391729003601a804f0ad2) (q (ReplayFast.packedGroup 6 0x2c3c08c80c90036009c01a8231012a01b415c8b991d922ec406684fb1856093404b809302ce05642e88bf28127012c0498098812f0e3c2e58bec8127012c2f786b90bfe2f6407f400d806a001402780931c32025c02a8ec9019a21dc081815b001a12241418e67093e2d0a081ce1900ea0014027810300ea013c09980b1000a013c0258b4b163a3a845ae80b9072e02642f786b90c86383416d82e916a20d1c19983e707de12345ac4133800a013c0258e6716963a845ae80b9072e02642f786b90c86383401482db05d22d441a38644812f00d404b8092816304f4014836e812f00140278e0d0052391c5a24093800a02540cf80971d920b047338211033e025c76482c100e2013c09e80d1019200a401a82311cce001404a8b7f0126012c0998e6118122cdc5898bb7023201ac05880991e42149460b8dfd05ae1f42058c055009617bc35c85ff016104ce0cf80971d920b04038804f027a03440648029006a08c47338005012a2dfc049804b00da0824099809907220e4c1af8b1b184e04646fe82d70f9904ce00280951d92082402a804b0bde1ae42ff8c2b09f62ed4585811901630cf40804097806a00140988e67061600d4049809716063a6a04bc19f13ba00d40498131016207f40c38097072604ca0c3cedf00da01c4027813d01a203241188e67009602642f585ef0d8e1ae42f085ff030e07d4797807915da084c388418780962c9c58681ff172902c6038804f027a034406480290036399c05881e08127067c01a8005012a061c76482c11cce08c410882c100e2013c09e80d11cce2dfc19485f50096024c1018bb7166e2c4c0358033023202642f586c70bba018c1b68488840701c4027813d0192399c5bf8329000a0254025855d0ace01b410480990bde1ae42ff848d09120f9c207849d15c60402049c2c100e2013c09e80d10192399c19485f5000a0254025820300da02642f786b90bfe082404984fb15e6300458d409380962c2c0498bba841308245a0420380962edc59b8b13182e01ac08c83ef00b907be5e68bad09f62f5a0c3c329006a04c47338283006a04c4027855d1cce0ca42b38187033e277401a813100e2399c118804f027a032406883290bea012c14480990bde1ae42ff81ef033e00d44ee81311cce01c4027813d019208c419485f503ea080a144c5670aba0ca4209856509ee01b460d8b37182e3b541f7876284072f347858b27040601b4083419f800a013c0cf82df00aa09342e58b5300e23a1c09e80ad01a20a22185c16502b600346fe8b1e85bf2ea415cc03516090a8e05682898b620a220cfc04f0b62057c0388e87027a006c068819f049a02b4144c0c50182054a0cfc32902be399c141803504620ae4124819f16290a0e002804f0aba159c0b2815b001a2c7c2468489093a103a118c04f016e02e47578af0833f0b841c7806d0a2e01c4027813d01a20324733804b013217b42f786c90d7217142ff8b69033e07be5918b091dc230020cfc071009e04f406880c90096068c007803303ea2c320afc00516b504c60028b44819b3ce473d8bac806b001404a804f157203345a78c2b00e204f40148635019a00d411e8bb0819b2ae402780cd1d9208fc03e82a2819b00140278131019a01d470c810386de2d4c014813c819b04c455c89dd000a0254027804b0ad2157406680711cce04f403e82ab003600a406480d1047a057c24683e703c207bc27d8ba118122cdc58981a3050e04640cf810283df399c5db8b2502ca02c20f0c04b16822f045d58c1302ca0a1c0d18231033f18043518619067e07820afc23d1cce0014006815f0162174c5d08b370b760a1c49140b180e2013c09e80d10192399c0028095009601b41c984fb17262c2c5928119050e03fc30086a30be2026405b80b116c60504577415f800a0034038804f027a03440648e6700962f04613823100d63c8430086a30be207bc04c40cd800a013c5a982c100ae0332098cab913ba0014027804b02be12341f3813106aa01d41b5836f06e200ac01482db05d2391c5a88b5d168e3b3c01b8347072e0ce431f86410c8e1b1c36486790c7a171430d830d06162df40028095095a012c7508b4903462ac400781f305120a0c1d98eca8263013c0af848d09120ca455c855d0ace067c7338130833f00145a38afb0581057e2ae8ab90aca0ca427b89dd000a013c025800d02be0d5403a836f00520b6c1748e4716a22d745ac8ecf068e0e5c2dd83350eea190c35c85ef013202c47388ae682bf157455c8565065213dc4ee8005012a013c2b485670bea0b7c733807d0556104c11e815f00d60cb427d8ed5182e2cdc2dd819e865b01c4027813d0192399c002800d16822bcc5d58287020e07be05b80b103dd0b7e2ae8565065213dc002804f16ba2d1c5ac82c1018e16ec26c8073047a1dcc056407d8b6201f2160c0051cad0aee5928b7316c50a8e0028095009e2d741ad8e7e833f0fbc53a415f8aba159419484f71776067c0af423180962d0458d81ff175508460b28b41166e082627d8b2483ff0a1c77641ef96f6050457f419f978213645c9415f97822e4c59285bb050e24f2049c3ef180101f60388e87027a006c06880ad017e030c0a94035800a013c5a78bb100e23acc09e400d82ca05a459d8e6716b10016006800500b61ee2006c035001a024c03e8c2b000e) (ReplayFast.packedGroup 6 0x5bc05646cd8d9a1aea390cdf10b3d189e02986268e2312b426147058a6e1c062eb86c28c4f015c205435b86b6189a374c04301e517a603c85e902711b8612082628d9f01cc12380ac8d97092c0f3405d809a0172339c4b707c7165c2b8411582e6035c08a426d87c61b5c339837f0a2a13f42a285bc8433086405f808e84cb09b405082648d93118c04481528d8f090416345df8bbe0b62360cde90b791ae625584c08d6f1a2426046b387ca1b5a358c4590b711a9e22c828881ef164c11840f181ee005407846a58a2a16fa351c5730b4e0c9e2ae85b8863b0c7400c83268d3f15942dc46998182023a34bc5a70abe0cb2349c65d0d1212fc2a583c48d1b15d42dc468b862a0a0a342c59908251a0e1db82a285d715ac196830b008e0bac18f467b876e0c3233cc315057519de0c782d48ceb19fc248466f896a00b2336c06900da115c1d78e350ce119ae25a84b30059019612b80648cc7097416b465986da19ca32bc06d00ce0dd2329c06d00d6194a32ac6bf0d39194e256850288af0ebc22b4651848e3b8a327c015039119361738e0e8c8f0104046464580860732321c575039918fe22e81528c7b18f46cf834b1b3118f61a383491b3518ee0b980d7026d18e6287838c8a5f028429745fb80f217ec0c2463582e60432318c165050e03fa272c4a10b71137e26f84e50ae117fe20085fe8c4712ec2b8462188be186e2bb85b88c3311842dc461785e60bc42b846158aa20c7a308c3b70511183e0218e168487090c13146098a8216e2303c0c3074a0e9c2a08e068c0b142411145df848205f42ef4601808e0c7a2ffc10f0052383a2fdced30c21127624e85e48bef17dc07345ab9dca127475585ab00c517e622f830c8beb0c8401581cc8be706c40e645f1820217be709800e8bdb0b9c18f45eb80560c822f1c5730b71177617381028ba7086c2dc45d188be16e22e6c66d08a5172e1c385b886af055c2f383570305172617383208b8f03041c2808e8b8b0b9c19145ab81ce106408045a9829216e22aac45b0331154617682eb0ae114ae1f284908a4f03cc230814e8a4b03141d24521875e0c041e242b78c463c6c15b451780863852064c159019113560028e0080c7012c031412f80d204ba100c06b040101e603380788673014419c4101809a040207fc04d01fd01ee033807a86cf01b41b344d38d821a5a268c6c10cd5133e360868a899b1b2c32a433f8d720cfa24ec6b90bf112063638f0488fb18ec31844798c7618121f2c6850d050f8e342867487c31a1433143df8d0a19621eec6850c9d0dfe358869e86df1ac434c436d8d62195a1b5c6b10c990d86358868c86831b3c1a0435f8d9e1a4a1adc6390d4d0d6631c867a86af1a8c30a433d8d920cf21a1c6b70aa10d063598550801f1734007433f8b92003a19ec5c5001d0cde123820c866b015433741b78b2206da103c073040d0cce0218e1a811f01bc047432d8aea133a0f3c05503cd07ae02a81ea83d301540f441ed80aa07b2106c0730419082e039820a861b15dc1ef410d80a60432089c053022504560298114811b01bc046408b80de022a048c06f012104460298110821f014c087430b8aea133216fc57509a90b062ba84d0857715d426942b98aee0f92151c57707c10a262bb83dc850715dc1f142318ae616a2115c5730b5504de0388136827701c409d421380ae0d02108c07316f908262c785a684070bbc70741ff80aa378a0f7c00515b507860028ad8833f0014569419d800a2b3a0c9c0051581061e0028abe82bf001455b4141800a2ad209ec0531ce904d628585b88267143c10f4131894a065a081c0570685033623888fa8193032c08b80fe816300145644099838637ca04bc1ab039902560028ade812701cc6fa407d800a2b82027c04f000a39a4560404f800a2b1201ac5f1013100360028ad4800f2b0c002c005001a001c027815f00e2092c02a8e87058a0b1c14c8132800f057c0068005009e01f2002c04f000a01d40584005801a013c0498071027a009c7588093009e399c01a800d000a025404b8c2b03de001c0a086531cbd001e0038005012a064c27d8526812f00340278e67006a0ad4288824f058e3b5c140855500e2013c09e80c91cce001c04b8b7302ce2dd204bcb1f02ba2cea003c00d009e025c08180cd10ee001a066c1030262013c00680cd0207025c03a804f016302c40494097801a025c027824b058e0a641628055020601c4743813102670b640c680ac8263013c006807d849601f2081c00d012e013c066c24b058e0a640028b4c812f00342b4855d012e0334733823116723c1c16482a8819b02e405b800d000a2b2c5a14097801a013c2b4855d012e089c16282c7050203340388e67027a3b5c154802701920b24106819d05750336006804f044e0b140028b4704563bcc5a54097801a013c0498071027a009c7588097006a001404a80cd185604d40f740cd812601c4027813d00363a1c00685c7049e0a8a04bc005012a00d40068093012e091c12781ef18562da427d8b02812f01c4027813d0192009c733800d00960b1c76b820d05022b8c15d806b013217ac2f786c70d72183c2ff818301fe2c7a049c131006b0034002804f0ad2157412082c5058e0b2477d82a8801b0014027800d169e01c409e80291df200140068eff169e01c4027813d01a2))) (q (q (ReplayFast.packedGroup 6 0x2ce431e8bc916c12ce60fa8afc96232c7c1424afd99362ce45928b1f0ba302542dc449780ae067c2dc428b8e023a120e7c057012a073c1458c3d156630fc1a28b6118750a2e0e7809505160d1c1a48b1116c2339a145c1a508ce189c02b805319760a2c67541cf812a06942338627013a015c02981cf092e320c6268c87158e0d143048c8107522c7c70385d118b9125e02b8b3485170fa457e41cf839e0692142cdc3069637420e7cb23039d09a61a383491b8d073e04a84670b72073c2538ae6839f02542dc80a9013a0b3c30386090a1e09a20d2c28b034a0a140e78b5b068e0d245b18b57092e37125b1c1cf16b60a141a3834916c62d965928bfc96c70d241a380050b722c7c6e34b5b850a015c6e881cf069606945ad8497000a015c6e18c0f16c316e458fc09d07062c7c1d34b5f870616e25adc0571ba52d663668e8496af007c00883db16a3116c18f4b4f89b21bf20e7c1a5050a32740e78c9b16721234592809d074e2c7c7024b3980ae2b5e5a08c9495a3004434c8acd8a1216e20e7c1a5050a327459c81cf00ae2b5c56883451599073e64d81cf073612345a08e0500ae319c02a8c73015202742878267169b07c463d4b41868a32420e7c48d002200740e786431c092ce60d28285193a12341c18b251c091236053805700a6159c2ae840f09192c9600f80110aee15d41914285834a0a1424d8c9c9647006c008857701e50a160d28285068e015c24d8dd2850b0694145849b05091dc600f80110646142c18f428595e20f646e441a5834a0a2c3728b24834b0a1457781a5193513d622f83a4850b0a1424ec0571929069624e86e503490b9604e83a4850b1274142428b89ea050404e8c43068e0d245888cf119d233cc24d8b38850b018437b41a78b22110c2d341a58dee10f43b84107834e06941a0400b89b208e475e8ebb0672002c17282e3020e0a2c142859d06821aea2e8c11f07d61bca24ec48f16461b9424e8b4d168230fc04e83a515ce2acc2e84b41891e2d025a6c48f0dca029c02b8053082a10dc20f87670912102a5a5c62d0c3e07e2592c44d07ae2c925a2c5a30dfd2d065918b40968712c41964b4195ce02741d2849d167e2b742dc4b3f8036004422f846301e92cee2b5855f081d2b8e5718c76966f0f743624b25893a2b9c30d4aef86922bbc6ed4b23966e2c8c5924b39874a2b9c56f4b258dca2c9402b8ae7181e12743728dd115d61132591c49d0dca02741a383491646371c60183a515ce17462e8844c96470d243728b371d1202741d2838115ce30745914b37813a13d41a38b1119d20e945738381164513d602b8cec89e313d42af84f09623007c00885770aea0c8c5884b359b720d246da4b319b5e0d1c6da4b2d9aee07d46c9468b876e117c3454b278af616f2592c43708721bfa2eac5d506712c8e24e85b8963f007c00885070a0a0c8258ec0a7003637dc09b449d814e12240f740e780f612740734b1b80c20cc464a4b158a0a0c2a589c25d05b12bd60298af4961f164c1568230961b038c1e6474f84e21d3a585c3eb19f92c266a581f71ae12c1e0f881f318f92c1615a82aa9607340c634811d1a592c060fa812719992bfe625811b186d1d46686811d1a611d3e25586b90b1639ca375c6eb0ea21d7c21c874e8ea3108c21387508dd71bdc375841f0de52bf609086f295f7321c08f8c4c8dcb2bbc3724af595e62bd461c805315f3045c6264af580a63174579caf3023a048c65c4af3998a046467b4af1803600440794aef814e1222576cae70b712bae1eb85b88dcb1b940f78573013a0e9457385d095d3047469c4ae7813a0ea428383a48dcb1b9400d801101e63274573811919e52b9e0298d1e8d83363c6e984d91bbd19f6360867c95cb14ac2e046d78b7a14ae29586d695c707c463f41cf80220074285850f039d2b86306832295bf0e042dc4adb8dfa1bac19886f295b307d40f98d528c4b143416f460d80ae0154305c4b109e517a628385d08bcf03cc076812f88c20a22004cd3503ea34ca001c1b503cd0006001812f0002002411440038c1a182c31285e70272000c03c4229845217a256ac2f70ae12b4e0228320873b0e740564acf829e18fc0688e4691331e1c07188989597333c66883eb19692b26029810f004202b2562c3b70b3215c2561c307079a1984332836108fa130c560c54d04fd2afe1838abd895a12fa55cc303097d2ade55b8361098215142a6859f1c7a09fa55bc62d0d8609fc2a4859e956b05bc367426d88da09b42a58547156313f436885bc84db11b41368a629523070c13f862d0c5e0d841f084c10a960f1a544c5b7029e053401e808e94cb0f7c3474a6388da114a4eec513095e13f24edc50f011208824e1c0e104fd26ee07083c69373163c118422b888608aa4cdc343131f0f841e2493d8a0a16e249cc06f00e6088410e850d0ed124de1b0862c8edb01bc039825d0ed9248e2db822091f701bc03888fa921b116421f867a921712b426048fb88ba063c0a748b18a1a073243bc35d08a51f462178e308f9b0eb420e83c68eeb11f4332452780de008400980710a4e052a3b9c5b7029d1db628482208ed3004c01181cc842f085c133422b8b2208aa1b3c23f06cd1d8e020808e8e9306e40dd857086cf06ac0f44105871e0b8419c810506cd1cfe06182cf04c516fe2c185be8e4b) (ReplayFast.packedGroup 6 0x1694221844515c22b6a07fc00b022e1bdc0ac82fb01ce1054065801b003e004437f81d50646112437883e70202180c1ac823b03ae16841ca80ff08f508ee2bc857d0c1a1bf20ebc0e70016045c37f81d508920f9c36c815905f61054065801b0b421b0c35d836b1bd21c0c2e085bd072e08ec02e80b706a5075607384150036002c070805700aa24340ea81d715b50b862de870283af0fbc1f884f10a221c0c2ed85bc8347056405d805c831305640658189003a372207fc3af0bb1039e0eb801b068e0d246e3801b01fe002c0eb81190346039c1a4834716ca001458f8e0481cf006c1a4834716ca00146e28b1f01cd03fe00581d70232006c07f81a388ce0fbc31386f281ff03fc0eb800b02321b9437f40ff803603fc0d18aef03ad068e23383ef0c4e1d7a07fc09d074a0dc400d81d706920d1c5b2800b0232001402a80490b461b141f282691b1a37ec0d18dd7195e0e3c17080ff092907761f2849483b317dc2fe41d78016326c08d801b07d6075c02b80530de6102c233849f03b1075e08d83eb01c2015c02986f30816119c24681d9121a2d0400f8011164a068c58f81d7163a0c7a0ecc6f70dca10dc37f41d781c2052c36e40a9801602a40eb81d90232046c64341d983ae006c0298c4d069234420ebc00b01c202a457a80b10036014c0ec8c4d16520d1c0eb8d0e83b3002c05481191915075e04e8afd094a2b7c1d241d5921a1bca054c0a9191503fe01c8067019605640d280b30bca1784755833f0902077407f41a3963e02741c283a501cf051c2dc40a980be015c5988b250036027402b8055003e004459a8d7b03ea36540548db706f20e941d386370a7e13c456d40a98036002c02a8d7b03ea36540f98d5d00a634540658057166a00cc058804900da0e3c17080a90bfa18c46d380e71a7603240ac85ab03b23af2073c09d094a0b341d283a901ce1822054c0531a2a01546bd80a9013a012419e81a303ae07546c88629041e05640b282631a760b346d3413787de1bca00ec16707de040200dc057093a006c5988137093a015c59a801b8036127402b801d1b42127402b8055042f07d46c44137964a006c02b819f014f029c04e8afd094a06546fb83a4803b085c00e8136842f2bf402b8b10826f015c0cf8607059e125c073c0a7013a118c2aa401d80ae303a00dc01b00ae350200dc01b02b2014c02b8d18803712740058123016e00cc053809d00ae006c00e83a515ce0dc410b854101ce125c22f8463070204dc36d870906ae0bfc30985e5034a32b2309c03300ae014c0248d190b573aac06580c903ae0cfa1abc057195634a41ab81a481cf038402b80530aea16d45928b3317f22bdc0a980cb01ce0c1c3874541813a2b9c1d28057070e303c24b421780ae01546c4418583e6355200ec49d001606143098541024602dc0198057033e0154029801d1a162e7406585ab042e361200ec12300ae067c070809d03ea07cc00e82170dba18f422e87548c7b02a404e80570d920e6c1c282670c79085e2508216803b015c008801d0c862e1a2a0c49d0016048c070863f0db90616247849d0016048c05b8184834701ac0d1833c834b02cc03d4147803e004422c8b5081eb0c2c077c56b0505002e02b81a501ea051c0058ae701de1d7461e8057033e15023aec14101de2b9c2a08c428eb7117c1db82828017051c07a800b094a3182005c14700ae002c64a42178eb616e2005c0f5028e03bc25081a50282085c3ad815d00a6314c61680b300151d6e04e83890eab2b441d34217834a05040a380ef0b71050623380a700ae014c00f801b0ace15740af8e0d1c8e104c1f784d50eb903be00d80110aee03cc559400b80ce03d40a08147034a0fbc0778395042e123c20a804915ba310c04a8b3f0b722bc421f87670016327c29d87650b4604d6380853481df006c0088573088611146218c91012a1d6c0778307060211743b081350ea92c8e0298c52842f051c02a8c76828f015c02a81471b12085c0a380f500ae33b40028b230a812cfe00d801107ae03bc22e844c8a83006c0088aeb01e5085e0a380a9013a015c0fa81f31b4235a42a0821695fb1294573476f8a0a11fe258830a87931b0c2d14147868e050423f80f5068e05040a384a50792047469f414787920d1c002814100a633a40a3811d1a2d051e5918ae71a7e051c2dc43c982820d1c1e4805700aa360c0fa8d9d0a7e13c45a78dca8793069407a8141068e11fc1f78395013a0ea43798167082a123c221843f0dfe1bc42d186bd0cba0f241d983af020211ec1ac860288ff014c68b414181ea069404e8053003e004423f8141063e0f643b78cbf07de0e9431b84a50de60474664476f803e004418f83d91885050607a801b0022394c0a08afc8ecb1dbc21f87649673015c029856b0abe104a23fc0f51672128402b819f08fd2cde59b834c9673015c0cf809d074a2bf61c0847e8dd702c42dc447f963e2c942dc41cf8c060d6423f40f5839e007c00d80110dd6116c22e8459063e2bf407a8b388bb317641e24afd8036004407a805715fa30f41a58ce495fb0d241a28c3a8dd7073c0d284670c4e02741d2838115fa1bac59cc057187e33ac1a38ce695fb073c04e8b3f0749051e053809d028e06520e7c1cf15fa2ce41a48b5703ea368a5abc0551b192ce602b80551b12073c57e800500ae)) (q (ReplayFast.packedGroup 6 0x197c59049d993b22966020815094af0ed42348e2a94ab011c724831e94a70c047104a1d8e361c0472047d181c61f42147c271051d28662828b42942f141416f4a0f875e0d74215830114130f141b9836d0cc1196632c837293b305340a880bd011d272628a8534931f005c015831e87c715d425883e2927b24f43e6493f885a10c421a87da927b10bc2198a109083276421b89c88f9b20843f1842b0ff51df622582888ee310ec21084370fad1d9e04d80a30336149a3b2c765085210f44fc47658fb6109440047618336053a3afc80706ba1fa23aece0d07191d6606083a88eaf15d449e47558a2a2c9a11cc35d04711cf623485e51bc104d609a8e388e4314142f143cf8ac20f3c2d3471f87560a2238ec7051d091c6e28c85348e1f383c279470988ee16f2381c50b1bed1bfe174836889a3134433846fd8af6160449f46fb8a0e178a37bc5110a8517f623685fc8de7165c25c85708de311dc2368a6e8ddf15ac2b081e309ed1b9623b8a668dc716542b8469d8d3a134c26e46dd808e010c14146db9c4a38e236cc72115791b4631a86d10d7d1b4e1838abf131e1a3a366c0e3078d1afe28f85830b791a4e18486928d4311c42de435f86be1aea195c4af0a3e0caa337c2df065a0c64337468187ca19fe23884908ceb111c2d346558b22169a31ec0e30ef918de2be859e85eb0bd456a4635895e147c27e4631818e098a313c31f0575184e01f808c8c1b070c35c46078c0e282421e88188c0f10dc21d87dc8c071a042ce45fd88e2297a2fdc0291c1917de0c7822c82ab02ac0aa45e581f619d22edc27104fd17661de802c8b7f118c2f145ab80520064079458988b6178a2bcc3e10d1d0bde17b82e9061506ee0dd81ad065903fe2be80ff13b90b8617086d28aab10b42188a0c8a8310b42188a0e89f7153c1e344f5818a0ea2278c6bd0b3d07560ea869c89b71af42d144978962125a267c69b09431aac29a449d8b0614642de4185895a0612246c48d14b1125e2c784ec891b1464529447b8a2a147c50c444f81fa38ba20bc5150a3e29521f8c0e30f2109b6217826c87bf0ebc53143c3877e15c21cbc47714d10e3e1df81090d090de6256809886b300640e6435784b6089219fc51314ad0cf636685a086570cc426d405580aa287217fc5151c9d0b960e382ba85c31afc74242dd8a3216fa142c57b1be509b621584170fad08b622e8ace800308b40004269816617ea114c0b5045108ee13482848473145413641a58aee2b1201cc0390349081e06b863481930134064417f80d201b45aa8e1916a601ac5a48ec9168e05fc5ae85650aba136427b873c83bb0fec32640678e82019c286871683ab1afc2cf406783aa01b4033806b03ba140c35083df06e90776256873a83af06ac0f341d583aa1434285871a83ab07543ab850f0e3907560eb850f03aa1d620ebc71f03ab194c256869d099e06120c4c0e30f9906160e184c0828f15842d34141847e07b209bc027002a0732083c1ab03d503fe32a85a081cf15bc154409181820242054cdb71b7a13ec6c840a788b20c3204ec5890afe1614554405780aa286c2898a1e80ab146428a8a1680a712e4016403b8366081a00fcb0903ea061200dc1c31081004622e8acc801f033c14b810c8017014c00d800b001e2c8c1a48d1c801f007c005801b001e0d1c00882e50076014c0af8aec8077014c1c08d16803f002c00d800f068e0044250805302be16e458f8d168023014c5928b2e801f2c8c005c00f000a039c00580a7094a15dc2b9844c8017002c00781190db2006c1a3801101ce032c070809d00aa00ec00f83a9074a0f9c3ad844d0dca34fc6c18167072a02dc0fa805d1b3a08e429f8dca8093117c141403b8016003c08c801b068e0044073848f093634fc05b8188801f0044073800b001e045c04a803b094a2aec054403b8076112c070809d007611341db84f5050500ee04a85730151003e00880e70036002c007801f00921134372803b08ce2ce2024c0e1076e0a0c23086dc807711043788ae706161bec1838c90803f007c225400f81ce006c00786ff08861bcc24d83ef1939003e00880e7082a006c00580e100ae01542cd800f0de62b6c22483ef07e21164141859d0ac215ac35d84f71bd21444170400f81ce10542d186c306d61aec00580e1121a1bc436c80cb00360154024835305ba00ec18083c3060e1bbc37d85750a161c0c2bd800f03261392007cde9020e003c709801d0c621702008c0e7001603fc0088119012a2c94054c0a718c10046073801b028200442228441003f04dc37240118152039c0a085a501fe0bec20a801b00ae014c00f801106461bc43068adb08861bdc372846708260eac1e2865d0cfe12520a0c6d901fe0bec07384150016032c00d801f00221bfc0a08323063e1124226823b0b421b0c35d836b0e06051c30686fd06560cbc1a9803303aa059c0b28b5883ab025424783e7164a015402481010bfa180c1ac833d014e0de424d8d331a8a350c083844f08f5051e0a080e7164a11343b88147064d050637f80ff01ce10540ea86f7168a077436240ff81ce002c08b80ff091e050422683d503ae0254371850f0c35075e07f848f05c9050607f848f0016045c59280e70036007c00886e502820fbc3798441063e1dc456f40ff8016045c07380a90036007c00886f701fe) (ReplayFast.packedGroup 6 0xa419045ef805600a459745bd8a1a0c2a122c88f110e11b444241b3836609140f3451b83da02ac089417382da053206bc0d702e50a461cc84908203142410f404d8522040402685ee88e7146c23985bc9783033c0884bbf849a07b20bcc17902252eee12885389773164422085a6976f12c450c876f1c96011c3878bab83c60722146c4b702cb0cec2794101851a0a440b28100971f145422a890a966f0ad45d54af19bca0a2236ac36f0da91ae659b859c85bb0efc20742b785ba3b3435c41a99d0a1b0c2eb871a827306a415b813886ff12b41b0837f15e2130238ec515171e0b5c128871c899f133c27e4ae98d121974262827d0795192e32e864a8e53047468141839a262ba46444063816e060c77580628017002c39447018e02167a5dac119022e31825d9c56d0abe0aa25d8c1bf1be52ebe344869b0d722bc657881bf03fa087a5d6c50904ba150a5d5c25105a52ea628680ef05752e961248ba38e92083231cc0890c7119e62858678942f143450b4629809a18a2580c1f316012e8670e8b28973f1a242624b9d894e116422e80f09493011418f45558aaa27bc21b8a4897370894111825504190d5e04083568ec301c40378760972b01bc03a838c96e308ec64d493d82122dc23a9c10905510f0e5a983c2816b12cc189830a800302d400046f9927a0b7a376c6f9086e10ec37646f98df210f43a944e789ce15c25aec18f0c7d2c161d783ca949b165c27948ed8776391a375c8ed149a1baa50bc4b5038a0cb20ddc1bb04191bae47682b30dd602c45ae46eb91da0acc2828575142e1baa0b5c16b1c8d2be60a9814f01a21ba250bcb95142e117458281c50a0a2be45ccc25f07492c1628282570c4f12d431342f9877a0be257cc22117260832568c59915a1027604e8b0494bf35b464d81f31b19095e111822504ae08321efca5f07bd2bce5798c5d15f230e25cbc31307720a0a5cac8ed11a5189e28286268ec3026c051876085d301d41744263813602941314b45968a150a5c8cb4507492e3e15a82c282e705cc0874b7d808e0c2a5b0c0ab1d011b865b086e084872d1412148ed8a0a23b45bac45d16d923b65be85050aea17445c788ec958b15b40d78ac491db23b450b8505172209740e28b7504412e4e05083a4972323b432786e911da193c2318a170296391c5c5c09f0749193e013864e91db285c2828575170a2e2c2dc844d11da0782174c2e900592e3e0c68b8e96cb2d944af843112fd2d962168b6497172e2c2828b43168a2e3e23183a48c4f005c01586269717118c28285431713031c1d24b839706331c61f811d19792e1e0658100970b09741124b83970231440918cf89703045c08c8c5e96ff0ac45894b7d8aea141423085d096f7010449e4b7984ba087c5bac33705ad2dce22e8b6e96e338442074b6f8a0a2db62ba85d096d700fc34c4b69858e0b5a5adc2a9054a05e40874b49876e112a598c5670b71285e50b803f16922d6c28281c9096a0c2a50bcb5b142d2b662cb8b530ae1264e4d6847113251dc65988c6315b235223b2c7710ec92d9621b895896c70aa406dc0db0ae12d86050809f05892d762318756878716641e14b5b9692171a5a9c27316a5171e02085c696af0a5c2b84b5588060fe42b84b45814214c2476c8ed0f992cc65a28b3096a709d40164b519b2e32340fa8d7c969f314c1f78c94969315d42828b47010202241d24b47812a2b0a526c4610a0a15d44eec2b30dd524f618f84b306591f3649e87cd13ba29325a2c1f703e231ba5a0c5ad167f164c1574b39991636540fa8d7a95eb16641df82750ae12aee2308de5005a03a41864915885a2452420c841086210b44e6480f95ea203c23b880084db09b455d4b35902e2cce234880c966335bc56c8c78965f09dc2a84b29808a03ca593c10b0d092c9622e85e281a7034c06a85708c73118c31c4b2385660a9258fce4702952c76138891894cf11b45334b118102053a582c57d14e92b0e22e85b894ef020412d82209487145435447fb8ff629dc219841d13fd23b64768431086a1e52476c8ed087a1e5a3fbc7f7086210d43ef47f793de10f43fb47ef886210f43f7437d86fa16e23fdca430ff6109c4f94a778fc6106440549e9895a2ae24ddc57b0afe29da281c1fd06aa140a114c1a1045117062c285c08e0b14543828e388e230c244f44669855e08c2250c0e31585115634484a087e71c44590412d875a163407e845507e604b4334814d0cba26ea4f4c30713d1199e230830c80a712dc02945c18cce37a41da847707e6170407c8b048e3f0bec38f4b098852208a3aac30f05050b861708754867b15ec19e43c989820d841e444d189a2168a57ec507071913466f8890a88ab163407e84d108a91c462bc87108b9b1734343499b860e266a57bc4410cf519f623186fa892719f424940cd88da033257ac46d08e21ffa578c4ad09fd2bbe257858b0a262bb60ed84dc89a313441f94ae786ba0dca570c44104112b7e244840c95b705340a7803d01e5000e1268002958b0c2c02381c895772aec4f584230fa91f6e56289f9083a1f6a4eec43913e507562be81d513b92b5606d81108bcb13446f044538bca114a568c3bd0ae12b3e28a871c958b106421988009577107c21c87ee956708c42d68591088d29a600b802701e5299e180842b14c738cc5904a5f8ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae25a81ab065922be45788a708ee22f2464c323063e142c5a148ab919222d423b88aa9973116415c4ad19bca0a0a1e1cad1078532d66a38d4109b234ca63dc65d18f52ff601f81cc957310f4212880894230f6407849ff969e3272372c6e515191f8e236846914011c4e1f387651422108c3f146e38e261b8a325c765101627fc21c8a6e88331064710864b069918ee2558ab8846b08d427b413b97e615ac33c40dd827618ec06e802917f932ce0bb8e86995f2cd4112410b8906042a617c11f185d223e4518431111d0fc61f888a2995715b42b580df8212037a59dce111675039e153824b01cd329e1db86a6914322843c7426b84d6087260fccc9176a33ea5f5c5630ab615a42b78ba2970b15b42b185690ade1d247648bdf09dd17a62bb85e8951711a432c424f93262a2a062c0c5049d13762c184dc8d031064340407988c201e2350c5850d4105862bb8c1e80030584000489388b2224a0fdc55703f51d5622f875482030974080428d8b2a0a3204ec59b01392e062848b8496f30edc5f54b3581822cd2096c41d02592d8e2848b78940f09d45b142578a12095a501c11b170102762bd809c8ff7106c3fd46f384e61bca178c2e705e20a0a4fbc9f7140e11c45014c11817a191a600c0431c6d039e2b080e683f7157c2b6856503f52cfe07580e900a52b9612581ec801f110400781b6955f142430c4aad83d20d9c25a832c955706b45ef4aa9812a1862553c46d15c90ff6284825d07fa2e12551c58f092e182c5a18a3f849a075a4f6c09f075127ae0f181bc9127111418645df8bbe19da3f9c06106a51fbe53e83208fb7117460047d78b5a2cfc2d345218862148239ec1db1b111c565ee83a68e271c4c553851f15551c4e28a851915451b8e5548aaf0a262ab226ec4af0a3e137222ac51508aa2af220dc41b084a1fba20dc41b085210d44f5441b8faa106c3eb426d84da1f6c4f687f3084e28fa356c45f0511190625285248bb30114608453d89621b8a061c0c30335148e02283d91c3a03ca27ec5050659003e1db867b05120114190802905da0b9c204840f02f6043400780950349134e35684d315d911be17d882e88d7038c47b445388c2054a1fec1cb039a142477e43758a7a16e21a8c3fd110d0ce602285ab06450c160a7803d0299066604d80a303310bf606a85d884a700f404641fb8c2e040a03cc8c7111e329c464845908be224c45b835d0e261c5445e84150e7a114c3c8846f08d601842d186bd0d861b14266869b0c3e0dac1f2837306ea0d4424a82fd060a02cc0fd83390c823b4c03c41fb81fe12bc27e852309b2094c0fd4ca788be224c45b835d08b222f420a84410e7a22b2249c46d092531fe4c98a92951314245444c7d8cd60b02560c6890c562b042604317861212fa024c317009131ee2a383c698bb018464546038a1e0892229c4530922151c3014a7d805200640764a6194c211c453e469d82ee391a153c5610ade0a9a31ac635095e1a725abc25d05a52bee284850f074d19661ae865910ed1df606383a88e4b2bec62e46ef8a1a0aea1aac2fb06aa18e2275c4610ef90c9e2a9832681170304045424f849e1c92201c3a709d638221fcc10f021a0fe42018b5689d70e9c22d83a889cf138c275857089c31384273452984e61bbc379435b88b20a0a06dc4d70425036606c80da846b185c7074201846a08041ad852898f302040a94a898a0e2a223e6cb650f9924fe49f843d086e1fca637c4350876291a1ffc3ff07ee15c262ecd3718ba048467b4c5f8242049c0948cb28217042c2cc840c987b1ddc071883a812f15d404b4c2b8ae630aa616c57304ba30ae1598be4984f35746bd81f31915226e3c480e311352f5e6538bd7185900260048c60984b338462181f519b530860f482aa983f0edc3714c1b8a16117c18a8b9498331cdc396835d0e85181603780730c09305e2cd86ea982b24e40e44c138a1e37da276c5630ada13b2608c3d90645303605184888cdf142c3374b4b969609fa605c50b0615302628485e281df117c18a80ef0cf11a36286868c85cb143418d82e4817f088c05f808c980f12d40e28678980b0c2455e49038386240a532c37714ca1312600c18f094d2cd61c286468b8b15d42bb85c49143038c450480f901e2cd44114bff8b2e0aaa5fece1108252bb62c58aec977f2efc0a0854285ef0bdc1b44bfb8a2614d25fcc08104490dfe128837e8c3315dc30c45eb802e17aa5fbc50d04492fd6286832c97e7117c18a828887870f0c0164ae397e62b8c6364bf397e607d40f98d5897e7353c0fb8d7497e315fc2348e2695e311845784bef838623825f6c57b0db117361d784ad061212fc1ae85cc97d7243422c843f17d301141444877876a21da27fc51509fd2f9e2c0859e97c7142c16f482f88c20a0a124c07304923a6215bc2b7105d2f7e124820c97bb03142534bd9888a169a380c7010a7123460e188d097af07d46524afb95f604a408e8d1097ab193c076472997aa04a43944bd598d2047c62342a183da07a415081b497a3009c076464588b215dc2e8461b836219120abc4590c35018e094815700c505660ac811d00c52f3e08e8cbe97972f2c65f4bcd921a116424d817b061a0eec0874bcb99e60fbc6764bc9869234625e3c609178b031c1d34b2f813e0e9a442c0151109221e0bd8112910b) (q (ReplayFast.packedGroup 6 0x264c63f824f08d229e230bc617081d28ce52383011465288e181830714452ed62268b978f9a36e25b8c6e31b790b1e04f82c6962333c468e8c9a960f18241d14751960607cc3a84ae988a2325a56bcc1f02462f3a11dc23b16e129be61981f11869288601483229427092c15049f988c2118c18e46af976a314a143cc53050e31da062c0c516250d9e35783668c97011c19044398872192a02bc6ad18362bb202ac05700a910e63b28438868b31cc1a28c708d9704045ef8bac866b0cd436582d693ef27dc5838c6903ea355a4fbcd73162235324cdc045064503163b680c491830e0430a4821868e36223f1c7e318e9202e6d28d13050e35e2208c4111cb20b4a3f1cd81068e36120cac0a101560652363c9f913ee1f8c509447b806600c4650405780ae11ea11dc23b15ad10e63638439083e202a363c821084e29ba23dc47b14411756256899a89a7144c460405580aa287a133c2d905aa1b1c120826688330c0420c40ef89a614d2045c66b16a60692005c0ef18360c5422f850b172e1d7401f800b180e022a29bc43d084a200a1f6c67300a62b6211ec6030a6e08f45d142e380a20b8c1f685d48a97152c1e5471f885a125218bc31715d10a4629a8495092214e4148822f02ba399231bc07300de088a302c4ad0db235dc485436f8c6e12bc28f836f0d850196302806517f202b225fc4ad097e1c7c1a04e0185f62f8a6fec2fb01c212d26f2cd9b0fc11e163c284210f051fa63f484250fa5243e3d7890f087a2502487c9511bca243a643c061190d37966f289530b02167436185d71392255a6f2cde510b937de07580e90cd537d65c981ec9bcb166c3758de484bf1424050825f17d6087a6f8c0b1155d37964a6858106f1378e1a38c8a9aef06fc17d850282e7044c08a8bc102e534e62588d3889c7157c2714b858ab62e12337c66f155b12cc6bb475587721d52108c2250422088a007c591001d18d628f8634846708fc5564139846604e2281c5370a0618e26f0c43d084a201a6efc50902ad372e00c8087008a1d726e4cdcb1baa0d1c64f4dc79b92374c1a38c9c9b7f370464683471b7d1f9e18383030fcd370e2b8855107a629226d3c431087a1ff26cfc307060625b26cdc431087a1fe268ec1191a39351e21b8d35887a1eea54cc11117820eec05346e58a2a2a622fec5fd0dc929862848d470201000e2ad8002872f2984236839698df31bc69a4763896a1d8c62c4cf78142027c0c682c719ed36666a3821e9b2f16e46c9c2b1016102f605e82209ae335c41d246218a1e18826c7c4b10b4135661588d588c2703043094d8d8b8e2d726c5c313157535de1888c0a9aeb00fc02181528c1712c430582e70e1d35c606082209adf09341554c7d81d203ac63e4ca7877e24f2525c313194d168618a8c0a8a831504525843b0ff113ee2d086bd0cba18ac27d827e9a630b0416f856b1a61099e04f82669ad302843234ca789620c6c6534d598162055a6a9c93d01d9352e14b8614995f32bc16f4d498142023249ec5991279351e30982208def0ad416486f71c9d2b162b68ac5065903165d680c516ad0d9e1b382d29a7312cc59d4d3787021d5a69ac819085a1fd253dc015011d1b963728a7a93b305444ec8763013e391a686cbe90059329e2bb8aed15b12ff610f8bfd0441138e2b584e308252fa65f4830c96b715ec6864b098b6e150a538cb79087e0c846534a01887a2802536ca6d14e210ec4064a6d88422c2240fc17d015920264048a6d0852207a404c43b08422022526c1e31499281e5038b5a9a670afc0564d318b6e0a22694c0e1105d345e1588db883030ad40c086629a2b10fc6534d1192d62584687c965095a15ec04c4d0d88da389a685c2b10bbd27e64fb846d08ee27e2684c08908c6053a276c4ed011231621bfc51506fd177e0c788fb0bbe1f6a66bccd716b133d63a4820a99cf05b408942198082086262cc461061a0eec0a847298e523164696812119e931663948c5882a3339c0a844ed88c20c3415c83bb07720c84276804119cd33f673b82d696930a0c5a484b4942b0ac476249fb942a1f7421489fa93cb10a44f24cfb8bde0c82276c4ed064108d62b5856f046905be0ba816f165e0e243b94cf981420e9a568c4491839002e0058ad08787002c1e14c018016300259fc00b167d031600580c48bbf002c2ef4c7d801631f217ec00b05f9014e005805299ef002c7164ad980162b62335c00b0cd52bc60058af08493002c12442e980160ba255dc00b15750e76005839c96a7002c5a9466f801619ba55ac00b15691b3e00586ce80cb002c03240ad801602b2016c00b00592bb60058de48d2b1a545764ceb86121f4a4f9c29b02f10c5e2a583168e9f143c2f147138d7a09e435a44db886a136a349c1c30e9d14de287808904450dfe2eb837f0a6d136e34984da8e2327cc3888a148c971c4c3254ce782d6054a672c30f0d59336e067810e81b3036408747758eea176a66bc4670fb52fc62108bf0999b35ac64c81f31b1530de66b8c3703e63332667c2510e01332662481f1188d331e0f98d08998b2f642228561014d32fe2868618997b15d42868e068c0702243014cbb87b22ca2588c1f718e929660c68b1089db011452c40038ada158c2b4856f09e6000c27640f58a160c5422f80f4917b076c63b44b588c20ae21b7c36f15d9) (ReplayFast.packedGroup 6 0xec03c81b881170c6c189808a8077166c0b281bb0dd60244230803b082a03fc2cd829d0dda1d9420b867b06360c4c0748095011506ee22481b98eee00ea0b2c03b0b3606e40b2850d044a00ec2cd87cd0fee229c0dd89150e3a304416f41bb8c4e2d8c04a8cbc82cb00ec2cd816503731f3420a8eef0fb60ad42338b59114d059621a803a8127118400a80eb02a100ee049803b08c215d40b2850d0ba100ee2cd80930dd600ec12881650a1a0b7c17d898f0ee22e6c03b81b9137e261c4d189af12f6283c4b541b99c721af4266865d0a821c1435741658b36024c375803b04a2239c475870511c9024e01d883300f3143412d825505be191c0dd8222807701e450c80930076024628683568077024c07f803b05a60b6415e82bf031a082a01dc09301fe01e40dc81d10b36165c25885750e3208d416f85af007602440de818d0532112c1db816115ea20bc14a80eb02ca022a14cc76301d62bc20dec4610b2e12c42ba82d705260afc14c81bc846b12c42ba8095149600ec04841d188c2165c25885751d8a063c47d8eef05260afc14c81d116da16bc0dec1bd07c623b4182420b8e3202b20dcc09301fe01e40dc8a1905be0e8c2db85af1d8a063c7778293057e0f8c6f68e4715b506e604981b90b36113464d8d6d03ee368a0dcce1d0859024e07f8079143212c4419850d043e089437789390c8e0104049831316a63b242cb852f09ee383c04a81608127263c48f409184e627aa01dc59703a200ec105809319ea06e42948bff080a08d203cc09100f20b0417fc50d08c20cf2160c0790b361bac11485a2853b118476288fb1dde0a4c14e829903a20cf417f82c10ad631f441742ff8b5e15d418d84c7037901e622482ff00f2149416c42ff8c8a0bfc03cc0790d610cf62ba869f065903361db867b17d21e5203cc6450a4a0b5c07f864501220ad403c886910ea033419e4079857e0a6c14e82b50a0a15d41db8adf10720b042b284b30b7201e419e84671c221a1241cc3d516dd191604885050c891e5653e8d5284531b0c2eb879511cd024604882290b361fa637583a289072dec16f422984521126286821f05be285c48f436f832a0832114c0f10b36024422682288123024407f8ec51dde0a6457142ff85fe211a048c59b0fd203c42868091089208a661e8cf0812303fc1b787e901e20b042af85750b5e14342b58cf509061c64335802f012203c461e8cdd194233541148ce08907157c6558e87090603723f4c2df06df38741b7842d88ba063c7778e7715b50dbe4c7836f0a1a10b21b7c36f0d63211c43a81a9108510b648f821e86df166c37583a10c8e2e042cd86eb05f623ac71c86bd0cba20f20eac7e9087a279207fc1d50b3603fc1b7883885170a2c4e4436f8a1a11842ba8d9681ff10b4358836f1072248441d80ff123920ee2868b42907310b446546af86ee25da2a0c54106ee1aba3cac8e317f623922cec2e51b1510b60ea842d0d62167441b88df087610dc3ca459d83aa10b41b7859d106f025465f483188c21bbc6fb8ba88b3b16042ce86c30bae239c35ac8e5139223aa216c36f085a14340ea890f06af0d5c1d346af8d5e28c2216c6b11062237c46c842d0d6920c61b788e68d6b23942c0859d0d6a1b0a3b8c50d16e91ad647585d713911ac61b7890f03aa166c5e28a1484cf0ac4133436f982e07560ea86b106de189c42e86b510750dbe35881d51432189c0f5885d0b3620dc1b788308d6b097450c81eb0b361dc21b7c1d50d620dbc42e86b103aa16042ce86bd0cba286431381eb0b361ad441bc25d0ee11ad641b883d060220e21b7ca1908622224445836f111d07560ea885b0d62075444f81d504e216042cf86bd108e197445983af0d6a12a4377888d05f610c41e241d58d6220fc4288859109e20c442a83af06ba21140ea8856908b12c4377884d05f610c4504483f8b0220cc286883e907b20f441d42e3872a0b8a41ecb21107920fe66789f08d632174358859b107e21124f8c21f109306cc571483f820209740d9877185621dc2358c6b113e220fc41e8b5b1091211635883a2907f1ac441f477793ea20da358c5751066143404a86b085ff21141698849056a0bfa21ac777086a20ea4fac43d0eed27c641b8437107d1f8655c89fd08521f82129c0bf04a60284106491f973635a410649159bca366c21a89f0922702546e148a79b4e27d421a87e484d710c459041bd837a15c2039c07300de026c052826a837b06f457648979c2208ea143c2871919225600f8b4d18e5188e0d886228d4f050416b435f934e0d7c4d440658a12019207fc91712261a9c07f891e905b229c44a83b5112d0d7e5f3835f15dd1a562568baf0d2905b60bc811302da198a3c2c785087620b207fc35d01fd229e1d783ad114920b621488a6905734bc683811d18d920960ca82d6903b29ac214881c8fab36d46f18dae8e232094388440d821a184217ec5eb0aa212ea067c02d05fa033c20646af9642289229bc59b0a6e27ea353c9151231172622c86a717d21722308cad70d5e310a246c7d519d61f7220bc4150c2210e219fc33f082e123219fca5d067e296a1cbc397148d02fe05f821e904b20945278301060e28d2412c303060e289a15bc82d10560adc41247ab883e1eaa53acbc315011b9628986e4872f0e5c542846914e9291e1cb8a8e849f))) (q (q (ReplayFast.packedGroup 6 0xd642f480e707a606b4159857701d6118405886f306ea07346ae8d9503ee322a0d6c0e90aee099a073c5e906b2118425e859b035a0a242b380e7009e2abc0e540e788c20a241dc83b70ace03ac2bb82b30a82078c0f28abb0136028c56480e6835b12f41e8835905f2166c2f481ad056603ac05885770de612f40e681c31ab906b6075804f0ed2072c10d81cd035a2cfc28481e309ee29dc7078a7107490be62bb835901d20f442f484bd0b36099c15983d10bf215dc058853b09d612dc19d80af05f114ee29d8ac28bf30f4423085f90ec2129429345f981d615dc59f809515b1099e0278769012a099a2f4c0950a0e18621becc851912114462a41f183e217f4539437b8aea17e206cc17b01b1034e06986e883e317f453a412786f60df200fc5e9003e049c0f8889507d63122093cc6707d6311a00fc01f03ee07d45854121824e2c040908cb68d5f2e0c62f86af1406049462246af98be30bc61845e98bd20fac67f8cc718950e360888ad5002a00a41c646a5818e2bea34fcc250c8f2c4408d812718a519160d98141043918ee00a8a208c6b051c15145f98a1637ba2f4c8951aa9174e18a8be28a8315842a0442188da10822a4c56b05ca2bb205ec0bd1b310a9e2368e331c61039e07382a68a3316642a4432b88e20caa06fc27501bd12762cb8bb68657161435f86d506551246236849083f707ec2ee830a89231244359849c87870c2c196804707850c46188831916a5133e28c8a9c88ab10e46b6435588aa0d5426742f194fa0bc22a4c2750ea5151653e875485eb0bd41b445418ad615bc503452f88662c321c6c5f906420a8a101c2030c9a0e32246c749017d10962a286b681bf0efc06f437f866e3b241524363815614c2153c2c5054d0d66049890e831b022423186c9084a053a07fc44d0f9a2f82049c37f097a063407f857706b2143c0498b4706c5024e044825d1702276c0d680930399105e0e18ac086c70dfc0c683590efa0ea44ed860301420d8a1acc0ff031a105c1bf8359031e13d221dc383168d0d6607f818d0b3610ec1ac88e4884b034459442678436300207fc59b04ce03fa1acc8eb0e3a239a133c37f031a166c133809518260ac45f2426786b20dfc2cd818f04cd0d661cd818d809e06fc1bf818d082a0d6424684250a8a167c35e8ac11bfa2e7a212cdf30af61604212893a891b166c6854359831a14bc5b2421b80560d620c6c18d074612f4027837f037e12342d186bd158203845ae821b012a1864297c59b06fe013c25e848d031e11741588af9042a3b12294c5d315f106361bf859b097a123412e818d142a0e92246c1cb009d120e71c86bb1bd215ec3528b370e09112665284d9195910d66e084d91af90dfe1bf8874882f02542f4437f90de20cc74286c3082e143c1bf859b086a21c421dcd930bd110d6742886f0d7a1a2425e8d11157e218a216c2b116ad105e25e8416884b37cc1e4858108761eb2210c471114909ae183826a882f21841f181bf109616042cf86bd0d1213141818d10837706ec108440586120f2a1f1c04f10b90de63f587f506021f721abc7e709190c6e1868be90fde0a2202bc31500ad0c5e0148ca6858f0ee467242998a1a32ba129c25d14c1091e2c18634831b063412340658d12242c437404f8076013c03289b7038626fc4d784ad079210ec3e3406584a6019402781c3137e1f1c2568ab70792038448684291329094e1298065009e25ec0e189870612082c26286bd0d22167c23e854904fe2994070807716b9094e027887480cb013c01d89b6809f00ec74286bd0d120b1c027831b05320d5c12983171d0a1b0c2eb86bd0d1201944e481c3098a2b0417d80e1096a10545ad899c84a7094c1abce850d7a1a240c289a8853326cc74286c30bae0a62129c9791d0a1b141f286c306d61af4266868904a6259a18dc04f058e3a1435e86890076063c18d81c3062e1a2419ec90b098a0c0c4b2431b93661c744d8404f858e0954027829d812a2aba027c04f1d0a1af4344831700cb3a1435e857b04160de44c0404f84aa0b1c0278255058e0194080825d0076166c6378ec905390b1e74286bd0d1200ec43582c7062f070c17fc90b12ed0b1e74286bd0d12070c0c284c50606222a105c68904150b063288772809f0974080804f155d0afe40e84210876201a12dc0a1058e0b5a123c2b105b10196080825d04b63bbc12382bf00c90a7622689f6809f3b240274299939226c212dc18f0b362dfa12ac8eb04aa235c74286bd0d12070c262830311a9094e31d825284ab00ec4704253886e124418189e908da11c41b981050699082e184831683a3005c19a41bd886e12420b2c2b105a503fe1588bb48123288c5194073971a2e9c0f98adc807700ec2588bf5041500ee01d816500e60bfc46940738076166c03981650dd6234c42085a30d7a1b0c32e85d712a6255c0488535067e146428a8b211505024617d862480e703fc0b281bd03a200ec1058073106202444ab803b12a602742cf86c30bae00ec11ac9c912a10246189831b076e243421f893d0121082e01d88d281230c4c2cc8575012107460b2803b11a6143416f850d08ba3874594848302a106f660b8164837700f412941b9837210a421287e48373280440641658076217203cc56b1bee20ba01dc03b00f2166c3758bc481232d4c335891280f3) (ReplayFast.packedGroup 6 0x6b44d58269134e12c45fa88de84d321a40db897f035a257c46f852912e60c044cb89af0e3609f41ba86aa836f09a44d681b70b4621a436185d704d206b437589ab06be26ba134c2e9035a14145dc80b506520cbc13442e9835a26ac4a582e91c761eec1a18209134d0ba64a581ad069e1eec4af80610882262c4d382e906620ab41098c82869f12c42d083a2836f06dc4d6841512be1eec2138655131506de69a895e835b06b44d283911356237c4d489af06aa21a20d6c1ad135e257c4d2897306061ce40e18b9f10d21aac4a5835f135633dc1d241ad835a26b44af89a512e60c0c0e184c50d1e0f741d589a7129638ec15684150f761284030897f069e06dc198898a875708243dd84150fe50d7e4e489a8835b257c4b989a50606351c2d186bd0d1206b21a1c91909ae0d0c1af89ac86870d0c26b82e912bd0d0e48c81db0b162c744af8061177225fc0718433169606fc1d58343095e26a21d5c8df0a1a0bec18086ef12e638a44344343961a0f841a183af132d0ba63dd89a71232262c19882e884d3269c1d5826913490eae4d389190a0a2ee44af81fb13160cc45df873c8723252c46f854110d10b6e2828a190ede2a8c0df82e7065e2ee416d432f83ae2d0a194cb0f12950c7e4d387bb1316257c1098b1a85ef164411882f7055a252a17bc95f0f7601840df891905b6269c08388bc85b724643dd8655082a25fc282847f05f6038c3ba8b0c852f09746b8426992be24640ed8b1d03861a4c1d587bb00c22d2c0fc80e101c618744bf886908de2e7a123c449196108de00e83a683bf2b746078347180505e66a08d3f068e31820abc5e514ad02de33c803a80bb2064401867f104d00ce2368a62806314cc1d1402399ce05e416b40138046004c60a401d846e0ca428282f7065a0e6c0ab86ff05f600c40d3870909d615d424780950c1617f4662831f05b617bc14b80330c22007405b826900ba376205bc3311052204c3f6865906ba01761f78d1a803b00744ad40339c3a069c08880f70b26352a00ec0510c22127c40288070dea37646a18c971a360cbc0ae8033016e032c02e801d048e077c2f842979c3a025437f8cef19c6169430a82970c220e4214bc297022117be0ab839b0062025428282f7065a182c2fe8cc51c3a08dc19486ff034e1c2427584a70b4e11742c981110d5e0a4c67783919796127a149c33b11360cc43c142378a0a0bdc196839b02ae1bfc01881a70e1213ac04a860b042617f46e68d41192a33b466281231c3a09a424f82370b4e37442c9811105e508de1cd81570dfe00c40d3850505ee0cb404a860b042637342758d410bfa33b464a8123198a0c7c05b87091ba605741c8806d1b6a15d42d286150bde0a0414b8293052a34646e08d89019608dc314460b834e0e6c2828575137208242c784450c16185414a86748bfb055c384839b09d6148c5ce42f7806215d42b2855f0b4e141427242698fb21f7c1ae87d282af00c42828575061615942af84e50b4d00c6275850507360bdc0ab8d43192e2dcc3848dd900621e3c4558123025233bc2fe8dd682af0e6c0188b73118a22d41ae889080631c241cd84eb0a0a15d4247803b012a1c5400887190566322c69d8dbb02ba184c0188ce302ae03c2018cca9006234ec09182688e33198c12e86130b9d1c562ba8505012a2b0c419470f80862f52196cb7d06591c262ba8505012a381215dc2bb1c963842382c0950d190bce4ff8bc906920fa46e942bb9c2237fc17982ba89d715d428284ea814b029429846d58b322c8a29ec5750a79137635f86d509b91c0e0e189088ddb070c3ce46b7858e34321aac51506a901e62d08315183601e2182c14f060a073e06081ce8d67294c4b341358a2a04d2358c48503dd1a860ed8d7a8d33334c66c81f3188119ee5df8d4e8ceb11fc5a18aa3008e17b2069c0d3188518f604a8d36845315f4114859e81a715cc26480d2839f0e2457d8698803b032c1f781cf003917f621f80f08b932a242f1449f8ebe1ffa204c4a3093e34541db838308121c543ab85c88bf311342308b4881ab03c407680d5051117a658c8b170b710d5625683548b0b15d438142d38b9e0b4a2a5c52d1b79150612e8bad0c062aac4ed453b8b2619d2295c09506f514a62ba84f7812a304a275c0951c0d05560aa8e46896f130c1f0854a87fb063c22e8b811aea0ff224bc5850a2a1c221e9cbc704b60e9a1c9c575057616bc2b8437f812a14a40e543758cba2c1219dc63d1105007e00f89f685f311c429586a085d30a0407e82131a32339c5e08d4119da048c64a42bf802e2f42150cd750391099e0e18906849b2f1c77741d78962163c38781d7049a383c24b41dd88fe07745514255837e013a10bc59709622ab46c78c0b06321c3c5d588c883331d9c0cc42018dd620ca0e3c1c7038a00b20f2c2af0b260aca0f1cda1042e3252001c24d0542138414a800281530d642cb80a88343011c020821081cf118433384b507762762054c0e70a1202a423085770342168c35e8689035a0bec5988282835b070c26241a18a1211842bb84150cce12d433d856705f62b0c5368bed057d039e2f484bd03960952054c0e901d617a41ac8577097a166c07383d3035a0acc0f180b10de60734174853306b2135c6ae80a9170a0dfa054cdbd1b6e0e4c6c880a9034208020f1c59b097a)) (q (ReplayFast.packedGroup 6 0x40ac82bf01b60f9c71d8bc108be0b1c28b81e7035a0d943a787290573234422788d4835b00040ac851701b61ec415c86ed035a0d820f3c0db07ce16b471d82cf032a079c707801e8573051c22f81870ae62d7c35640a181420ea20acc00108be0c3415c83150ace1d3c0e580db07ce38ec56a8159028a23446688d0318d204643bc415982b2113c195415983960f9c3d889610d8e070c07e86af090e3412000c0010cce12d462c838b0ab1000622f8e3b01b60f9c0b98159000206b43d880fd02be1d3c46a41ad884e0caa000c15904e238ec22f80db07ce05cc1788361039600040d6844f0dd906b668180fd065500060e580e112c2070c00081ac82b3036c71d814506c2232a0a2c145084e1eaa0a2c7b1084624a201bcd61000316b406d83e71c762f046818c69006e056469682cb059e051409f8d5f13ee355c6518d23036600046a843b581fa1d44628436183c218821a4c147025d0d1607e80f911a22c0a181c1e10b090bc62c2856717e50b86180852e85b718841d140db8412036a126cb79074507fe48683a282431abc16781208267070c4784063986633446618cc108f6018a092c44903fe07ac0f6834f0266005c6a440db8caa036a08dc77901c6214206dc0db0f06256c12680db1c76018416d885303b6038471d811b03d6009c0888646823731d4092811b18b6339c62442db92b6018412680db1c760b6c15f81eb18ee076c42942db80c2310a126c8a901b7036c12682090caa201416d895b012a018447f8aaf05c10bb60e1830904fe18b43178361096d0b864ad8a2d100a29040718433060230fc5d08c8e824304844fb42c183861282126c65501b6169c2c7824d11fd047e0e188fc81b7036c08f824d9c7615cc2d3855d18260e8c22e818f07a5047e0a386550f32047c333895b11ea10cc0718cf0823f19544ad8e3b0b5a036c3cc806109ae0384467827103b6047c5a581c311fa09342c28bf303c210cc47a424d8ae602541d1845d0499052e57286a6827b0894160821c81b7195406d40e7840e04f40868a7b0295036e26b80e701b638ec01581eb05b602544ad857305c21d5c10d860915c50b86230823b063a0bb417b8e4b09f9039e26b82db12b6025408180e708c216dc17086970c02225a170c4d705b6256c04a810301ce27e411d40e78eae302411d831d15a6039a16dc67d0aba169a161ce3b08ba063c0a682070d5d0a1609b86e884f30e0c1d142698fc60d141a583491afd075613483a2837338ec104825d05b627da09cc2f11c1d02763b2846f013a06e41458452813b11bc20d876508b202742568359050210540ea857b1d0a145417086bd0d760b0c344869b097e05a409c84fe83ab2654214857f102e167c6f983b50e250276256841b082a0754404830308c202a4536809d1d0a09e414243038f0a0756256841b082a11640ea89bb0b3e37cc13cc6bd0d761a2413c84be83ab075436c857b037107561cd846706060752237cde108cf1ec4214895a88a71f8400e853687bb11a445b40a7814e32e41dc83210082114a090c44902420f7408d8cc8889330dc53781f703ea332a1eec12115fd0d7e556821a86571ebc3bd82f98f260d7c06987c70f820cac17c87c30a821eca195c79307ba1ef41af80d30f8e0d5419543dd86be034c22483dd0f861f1c19587c087bb11243d9835f07ba034a224c77b0a521e4a1efc46d0dad0d7e3d783bd06be105422284430f6a1ec43db83ad0ef61e4c3e086d30f7a007429487c30f660c041ef435f8f8e0ef471d87a30b0e1dec3ed84670f82290c3e1801d06be1ef206ac315001604ec02180d487bb1f1c1ee87c087bf387c32d8de90f8e125c3dc43bd8f821f141de87c687bb1ee41de87c508da0d7436887bf04121dbc20a82fb07be1ed45dc8a8b0f6d0cae19587b285f30be43e1832b84721ee217cc3bd0f8a0be43d88bb90f6a299c3dc42f987ba1ef43db83bd0f8a1ec4195841f05f21efc28881d7093a2eb43d743dd877a1f1424787930f7211b41ae85cd0da21ed43df8aaf15c21ac21dec3bd0d361a242bd83dd121606fc3c9877b0c0a013c3d743dd8f7a1dec2cd86eb05161f0a1dec57b09e1035606a82b887571e4c22d83918a1e0e1e04a85e286eb0ab4058435f8f2615cc25e835f08b211141cd8375002213b42b3828915a6086c0e1818686eb116425e839b088a15cc18d856715990d7e2b9877b00220e6c25e87b10fce0c740ce42f7942e141400e8b0f05ed03d622e868c818b2c3c2e980f5018a1c3a147c581051d0d3e0838644868712e4526432f877a185a06eccb301b90c4e04d8cf683af14140eb876f065e0c4c33a432997222c2218fca170a1a0bde17480c5975a031412e850d0aea025431e82b10bc62c541c3856b0abe2e9411042e98a4a0a5c19b866285b7041c0ff8100823f0b2c5728c5b18ea049408f8c351dea312213ec0fd18a509a61c0874e83af286455681d6836f17e40cb41ad8386131449b827e81a706dc4bf81ad12be034c4d68b650b461af432e886911be14a44b983010a5e1eea069c94b035a034c2828269036e2c3c48c82db134e076c33d82f7063d034e46f81b712fe06b44af850d04fa163c5a1847f0f760184071809501a509f64a589a7135606b43dd8b0f068509a61348869037e237c0d68505036e14a431382df0df2010412b4269837e) (ReplayFast.packedGroup 6 0xedc2bb861917fa06545d140258a1a009413a8273016a00b2012c5690c4200940cc8939059e01d2012c0250ad218844868d1508b21a3456940cf84ea1a745938e46819b0f8c439402184ba0e8a00aca1100420c5c2cc801502120b742e283bf04ea166404a853d0c35008601480f3133622142ec8095002a15dc084859905ba117c06680290042009c06783bf04ea139c155817d0242090457141218212166413a857705ba0efc22f80cd09ce0aac0908ae305920b12090c3bf04ea146405884e681e715d408482750b3203c450883151a72244a041c50f044a2ff404186ce8137026c1d2407580ea30646db40db81c60ef2047c52910b9018e0c582d68047052416c40018412000200fc1c3171d000600f806300020e8a00fc0230002007c28285a70d2e157c1968b15131e0bdc0e44037822205b4327401f8046000418e802300c6000406d83e71c7600dc5c981ed003e04dc374813b01b60f9c109815e803f38ec2d680db07ce0004031803704262e4c0f68121004609b40dc801f059e03cc44b808f0f6104862d680230b56086c11d81210f6100de5c581128047008c01b834881e7234448186ed08460ed201bce3b0002018c01180370b4e157c2c780f30aba11842b985eb03d62c1c57140f389fa0e8a01bc02308c200dc0a3828909961a8a01bc1cb006e0004011812f0ace2abc03183a2806f086c000864a8047008c0798047000217d407983cf0046169c2ae8125061a16dc71d858f020e00dc03180db07ce07ec0a0864f022204ec40787b105e6376a0a0c5a70aba018c0008a1705d2075209dc5ad0d5e0b3c34f41258a2e0f6c26585e281e7008c2d386350ac2157c7118516804700dc03180db07ce008c079880f024a34c40e18786824b31ac6b58d6306961ec2079c0230b5a018c06d83e71c7603cc1518ad502421abc0ca820903d903ce0118d3101e6036c1f38e3b178200dc39481250386018c0f88ccd084622e2092c2bf1c760cd2079c2bf14fa036c1f38e3b1782018c0f340a787ce22bc23883dc8047082471d8023014e00dc06d83e70bba04940798ad5071a0c342db8696824b000404a80630ae629f41ed8ad30b72131c27e827881e7018c06d83e70b5a38ec09081ef101e1ec40a2841f10360cc40ed8d86814f08240a04023806e036c01180a7035a018c2d68e3b0ae6169c1e7858f142620940f640a78046036c1f3864d003d008e06d83e71c76008a047c3451a0500de01b8063811e018c22c8001014e2f7411b81470635029e079808f00c6116406d83e71c762a640008573015605c40be8b2f027202543318209003a2f1c0e581ed003d023e03184590002036c1f3818f0fb6029c0758125029e030404783a71bd6198a092c7db02ee03ce10280da814f063c0318459000232e44498d8d0ace1a3405340638002036c1f38e3b0ae6018c47d845d031e1f6c09280f316ba05340608177015a0e9c104801d04b2052c109837f003d03ce07987b101b60f9c00085ab1492383c11d40f380c611740c78e3b01b60f9c09280010ae60b0c1b285ab15862f1c707830501a21ba407981d1003d018e00080db07ce16b471d80f1027627cc08a81110226339c01380150052387404f808d1c1e0e9c16b801d02da2cac11d801b0676018a09dc20901b60f9c10980f101b604ec44d8789111201842138c3e8277000406d8e3b02b21ec40af8331131e04ec0f5873c82b3036c2d680f107ce38ec35782cf02b2041c14941598b5a03c4357819102b2000406d8e3b02420d3c61e83a71596007400d415f84761ec20acc5ad01e2000406d8e3b0c26030459a808d002e07ac09087b1066209a40ed813b8f4a10643d3410381e21b0444d8cf2806f382c2d340018002116c1c888331c76036c1f3800108b604940818037031e05643948792806f38ec06d83e70002116c01b812599ce221c25340378002036c1f38209006d040e06d83e71c76072c3278209022200de109837b03c2057c1f5819e8003049409d80370002036c1f3826d0206087c10482b919a2226c19d83310426359a15ccc3d19be07dc61f421f806e049406d83e7000209b409d81031c76169c2c7814114bd040e06d83e70b5a09b471d85731c96072c32782090a1604440f08103059e16e435787b10702225a081c0db07ce392c10481031c76041c32781110525049609d80370002036c1f38e3b072204942d3835f0b1e040c083821f00460a4e0f18c250d3e0a4a10fc5a70b1e157c2d680db07ce38ec167838106be302c44b81370f62044435741258a1e04ec01b800101b60f9c2428697024906ce0d98141043d07be06d83e7199a203c1cb86c7066201841098c92824b036c71d85a703de163c06d83e71c760ae409281c3028207c434c42b981b60f9c6698cd1101e1074211897e83df0f9c44c811b0f16070c2c68271095a242c343882d068106b60f781e107d2057a09dc037000216b4231813b035a1b2404482cf02a204dc30141ad8656000409d8e3b01b600dc23183e702e606b415c81cb01c625fc2118d0301fa233215cc1c308d61bb20d6c1cb07ce2fbc1368cd0806f0004078813b0ae6015c23185ab01b60f9c71d8bc104da0ce40f0874f02b231a46b08037068e383c6b3415985721bb209dc0db07ce09b4181405781e21ba427b864e800300040ac82bf035a015c021813a835b)))) (q (q (ReplayFast.packedGroup 6 0x15d42cb8a4b018e15c2009c01317761d12066c49d001a1aec6f488dd11b62394473849711d5031e2b7826f13860a0a047c08f11a5003600680c7002a3a1447540c79d0a229c2d14007800e0a4205fc00705c50136003804c8137001c0d14035800e00d2046c0070901022e22580150899012639283bc804709745898023016216a4604804881070c240e182ed0a9a153c2618579080901fe08381b280e31114000406f8dd215dc600406d872a0e645b08d211bba17fc6ea406b98ee325426c8c9e80d32cbc2fb406787161dcc0a980d11975003604e85a2800f00340038e850e95014e00e831e801b1af4006869b0ca61d02006c6bd0e761c5c26687070a52195c39540078e4e014c3a3806900da01ac033817f000e00342fd815480d31d1c0348001082a1b7c071866d0e1901a6029874700021114385406780ce2c92029c0d30e8e1cd4373805300ce0004034873108821cba034c00100da0f9c0ab84470e461c1c1ba861880a701b403484570ce2197c3e886e6809315dc07f4041857a34ca007cbb9002a003c010c90f12a9003e14e8461001e02542bb8a590805003e2308021012a003a010c021028603a40758071002a0edc2bb804900de165402980b102c209dc0d78749047a088c2868cfb008101be03780419a2a010401080e913da391a037c04100420054103857707b202540378dff08161df40638afb1c0901be01083d90092010409f8143002a081c038806f1a722fdc0e2859c80df14b4103872500de0b444878b7080df0ad409e81bf05b2243c15b4049802a0ac2020c02101d2005402082af1be100860248021005201bc020c25d008101be48680210eaa0e8a010c3b7105e118457b890d00de00843f4832080430054024806f00420edc2308af7010a1b7410e865102c90086486802080df11842bb808280930054487846115ee2552007c6210d1a003a022cefd044901060b58cfc804b083c19b88250419005600a81bf010e01bc0128599076e15dc04a81a5036201045bc804700861b7401f8683009220bc2db8045074609742e78bfd06de198a022c415095222041e4887a80830edc2bb8095010e16642f98015876e15dc00a890d008a01fc020875b050616c437986cb0745010603f8045002a243401283b70aee010403a809509c22eb41d14041808a01fc0438015121a15dc146804108be020e28785d080830c840208b81074501fe00a890d076e01fc2db850904f20a0a03fc06f00fe117c23083e3110101fe037857713b901160228075812a1882022c025002a24340438599076e15dc022850900ea20bc14185b1034a01fc00c8b93174602fa03ac087004a02542cc857705fa0692022c1ff002b021c0128599076e15dc00a85af0a1e14240d28075036a020c25d85510089020e01280150b5e14242878087076e15dc3398a71074501d657186a5002900f628783a2802b00f403a8087004a16641db8577012a06940458015036a12ec273808c802b022c0128095034a01d400a808700de16641db857717660aac04d80cd0976137c0418bad0565020e0438d15074627b43be8082819b01d40128095034a022c2bb84b915d62cea04dc0750b3202541db8577011b2bac207408b804a025403a85990aee2bac19740158c6e00942cc83b707b2103c1738e11012a0edc2bb81a507da2cfc00a4075812a2aa40848599076e15dc03a808b01d901d603a81ba807b005c01e408b88be372a01ec03d0421021e04a80870a1a18dc046810901160b7a046c025012a069469c808d07aa1a32046c625010f009404a81a50992345425983b70a7a32fc043868b011a026c0e3408d8b32037406f4087804a02540d2860f1a720f5c346407f8976188c03ac017091901be22085990b4d011668a83a2804b0094022856d0b790096012806f008a09d413983b7088204842f38682804b01bc01280450ad23454066406f808a09d4139807500dd0096139807f037e0734090841501e60edc03f8273039a1b740228d15004901fe0228d1504e60edc03f8283037614241d1407f808a34541f18025804a01fc04380210565021e4408b13074501fe2db80451a2a09cc2b48599076e15dc5fe8b93174501d622f850f172a021c3ad802d01da0bbc31c406f808a009413a8273076e021c3ad80ed019e3422022c04504e609d403a806f005a15a4045821b00fe0c3c1d1825f155e0232066caaf074501fe022827304ea01d4037802d061e15a404583b70aee10fc22c831b002202041d34075808a009413a83b700ea10fc085890d045a03b203ac07f04e609d403a80cd074501d6139827500fe03342b481250caa022c3b68074824b09cc12b8045039903361db845f0a1e1adc60d8769042101fe2bb856907aa0114220802507b2054c139807f019a16e203ac2750ad2022c159807481e721ac268886e819b09cc458407f8422143c0664045804a09cc0438045008e01040d081210b6e11040a980cc804b04941398025010e04842208b790ada0b9428481a100fe095c02181b704ba03ca03fc03d00fe02140db819517d6094a092c273004a0494043c3b70a1e021c024804304210496126802482430edc5f485b708c206843418333037500962b485990aee009421f8459081216e2012c5690c4209cc01281210c3206545f581cd017d0486284856905b503ce13985690b32) (q (ReplayFast.packedGroup 6 0x11144f780370f6100f601785af0b6e00e4604803c8073007c477403781c6020a00fc02f0b6e16bc00f89671812235200fc96b003e25842d785b70d1a2352017c03712d200bc1ac800d0d7a1a240c28a1e806f00bc6878968805f25944b488d512c225040128967051625aa003c0e3000d00b610a804e8043024c43540198b36345a001c0210a0a000c58785930b4e006401c80ab018e03b41b14019803a2e2c01c40038006007400c8e0b0cd10066001850500422b142ba8001003216940ee802d012a00bc01b85b90632028a01cc0d9000500de00e80031c061414000802d06a215d416f830b00ae159471484990c220caa017c01d0a0a0e945c48b44805b0004001801d0882121200cc003003a382c118400396de00bc016800100a2110401b8463161e141400e800300420064562803f15462efc12c8531048a040a01bc505005a2c3c000802100322b1400e800300a200fc2208259006e1cfc2d282610aea025417580390b7101460168505003a00bc0008447012a012630c885e806f141400e8003005a0124587802f1222096411889b903da309c3508591006e263450d8a0b08e2202a024c001059208c4559855f064e0f54185402f805e0caa01fce1107ee025429e4039882611945c580e6805f00b40178003003a031413083a4805f0084282802d158a2c3c000801d0aea111c01784b101e62a8a017c02d161e14145df80210032384401780030a7e0184035402f8042238a016c049005a141401085930b4e006400180f7158a098c03780a51c220e3c028866b003a2e24337803f08821ba41b88243018e089c2b58685053603e4017841516c2030c01c87b1139e1b0403d806b00da017c025805b011901ee0ae8169086a34f202fc05b0bc232d4091807b194100e6024802d0a0a00842c985a70032000c07b8ac504c601bc0528e11071e0144335801d171219bc01f84410dd20c641b88243018e089c2b58685053603e420a8b61018636fc0bc815b014e012c030805f0f9e1b040368dc9016e091c04684d90bc200e467640a780d62c7c43e405180060084282802d0b26169c024826301ee2b1403780950aea2d5402840a58aea03ea037c575053e08cc0d584e3012a0f0a024c02d000600842828049093a08ca024c02d0b2600842828ac500062d84024864f021e014637082aa809300b4001801d0a76174c5c4402d8a0a037401680d109f900b6001801d09920abc55985a11711002605388af084222b2001c00300021f5a001c5050a8600740018009005a0e041ea8b930cea14c2016c003001200842828543003a0b7c3b7830b0c9e0aec2b5855f06c60ca4086845f019900260108b0f0092118c41a40038a0a008400c8ac50a8600742ba80b50b4a037c587804906e20e7c07680a5057603fc16f830b0c9e15ac2b28e4506c614c4037866b0006066c113803f16a2078c5eb8c2500120144059803902b617840468395005a371c3e440ff814a15d418a8319088e02541c78e4506c614c433583f91add03b60108505158a15d410b847f143212c418c81c9012a0ffc1a1404980421414024849d08fe28642208a5481bf02d428282af01be03b433a804881f712c427980f3812a0ffa076c0211066025433e40df8882075c02480c580f2031205ac505064e08c2051c5b1118101262828543003a2e4200cc0191c9602d455686f8805b3514612812319390086051855f0b4e014c010802504620abc00e8767005a012422380a30aca32fc02940cd8826111a051c0cd014616f400e80df0702119206fc50d070d033628683870b7a0f542d380251681028e41b801d004a033429480a3003a14ea051c50d0b7a0094196801d0aea164432a82eb1c3a17b455982af0042104c593809507f1012625884b301bd00b62598a170a1a071c01681a105bd008650b80250a1a012406c80a3015605ec0be80ed012a03cc010857507861b5425881e881e700745dc85910caa2acc1fa82af0a7a3082076c01d090903ae375805281b300742444049803a3034286856d065a009400e857501da03ac06c8049055e0acc5a980b50a7501262b18231003a112c02440d98ada158c2b480d881db03b4012801d00420acc00a808b172d03b6286856d065a16f42b18569004a00743908231055e2d4c1888295051a2e6419440eb82e2007424540df9c220e3a029c85d004b014c50b8b0f04ba007437580df004a0a6206fc50d04ba088400e8575052e02542e540dd861603462af8668819b0abc55940c78c62150a05bcd83104231da009c0130836031c05b8013001a1b14294850b0aea235446c88db11d61a045a380d2816f004c00686bd0cba166c066896d016e25ba066c00d0d7a18ac01d81bf018e004c32e859b01a209fc06e86eb0199037606e859b01b5037600686c30bae033a068c00d0d7a031c00986c30bae19742cd854f0dd6033413d83c7019f261c4e48980819b260c3598990818f004c00686bd0cba166c20d886310ca02de1d686cd0779004e00988330026031c05b845901a621945f88866818f003435e80fb18361ccc3a187370e5a21dc23b874c816f12c405b81c5002606fc2cb800d0d7a18ac2a480c70ad20014006809d0d86187c0fc81d3001a1aec43288670b8221d2009c4610b36033437584b1016e071400686bd0c5606fc36185d70026152404a80c78962) (ReplayFast.packedGroup 6 0x12e00b85b8807300e401e80210b36012c015c02b0745012e02588cb0b02167c36185d70d69012e01e88e68073005c010850b0b36007c01c8d93158500e629488eb11be10dc01c4049804200ec2e9802100760124294803d003e012c700893f0b461af446c86c507ca1b0c2eb836b0cba0f142a388eb11be239c721871f0a6a14e41a68a1d08ea147405d80be8097005c01d850b1586159c2ae85650ad210ec1c94049804200ec2e980210076007c02484310a160b7c17d85a30d7a197459080068093007c010803b009214ac49f4049807a227c010801f007a00ec28582df05f6012409a88a28093227437e859f0d7618cc361836b0d7a197401d84311186216446382710a5622ec2978e1f078a0f3401a83b3076203941a981c103e6013201ec021007a011e2cd8200807b00842cd80ea8043243c049802111c100b600b8ac3031e019a010c021005a024c0248047003e2a346f386c507ca1af432e803d0379012600f802d0126166c02382b10c0e38e436283e50092003c2258c8700b901262cd801f063a11346d580390121011e00b859b056202c4609403d946e007c41382e114a2003c0f8402d804200f4021845d031e011c070863f18f200b40428ec51dde0ad466b8415039e1bdc1d34047804200f474286bd0c56010c049891b04aa176a021c01709ed00f604989b680732d6c003c949000e010c1b883a300860dc40038867007a00e2022c0030745001e0038001082a219c01e801f08ba110c22280450f521fc43ff82710b1a0eb43cd88150baa1c144084045800e219c22e803d0002110c0b98445003e011c49a80451479011e021801f0602001c0718001082a2c343328479007a0184095804701fa245a023c0070002110c4c4404580c209f2021c867008625c402280950b0901161958999000e007c0008415058225f2021c971000e219c230839111b900f60038b0f1291001e4a480171342001c01e886709ee001c02184ab1342268c2bd8bb1009d010e02189a1000e024c00686bd0d12219c022804f037e242c5438a83145e02a41058a44808b01144d080070126003435e869b0d12268c2bd88670c0a2672022c9a1007a001a021c9a1000e268c433803d133a024c00686bd0d12242c1aa8254807b024c00686bd0d12070c4858900806b15ec2cf86bb1bd211cc36283e50c661b0c2eb86bd0c5610dc2ed85350e02390c24a851d0b7611c414780cb022e026a003c99911ba26844d1803510ce001c0c7871d1339001e4d089a31d0a1b0c2eb8035000e272453f40079342268c74286c30bae00d44e4800702c6027436d4007806a26844d18e850d86175c4e4876b0d8a0f944338529007606fc2bd800f148a155400384fa806b00944cf402f860e007a015c50d1ab1005e015801715ba2f4c0fb8b8c805700f400f81df003e005c2ba8add17a600bc60e821b1c22383c1f383fb0802308c59e802b09d207d45d3402b82ce005c5e980b9009616d42ab85530b6630a4277822f073200ac01a85e91c2604645c3403d808e005c2ba85770b66072c10d8643064a0e14022402f8696300a00bc0170ae615dc3fd8ad08057010c04b4023938a270428a89bc802f30ac011855b0056154c01e82a5059e00bc00b85b50aae15cc2bb84f30802101c25387cd183900f661582c9158e30ac16682c9005e00ac00b85570aa600f420084f2807b2d9c2b98be102520ef2017c02b004630ac00b85530ab60aa41648bfe8057008c615857317ca0b3c14f8b77167a0ef408e8adc80472f942b982b0802f008c00b85730a5a1b8c6144023802e15d42968c2900563ad45c6802f0386008c28f8513153d00be2968c290aea00bc01e8a94805f3ad40e18b8c8057005c2968c2904a22ef4015802f154a2a842bd8700805f15d4017803d8dca2a5a017c577067e0d6400686bd0d12301401e802f09f20d6400686bd0d1213040df8abd05f61a6c2818648807b28ec5678a38805f134c45f402b8aea00ac28f8513153e0d6400686bd0d121832015c57d0aea008c25580988047133c54d4017985a15d40e58073047e07a400b802b0aea15dc00f832318062b747088347181d007e42f8023005e2504000844312b61ec4222896b003e15cc22e8ac3031e25644ae837508ee04b44884023807a00bc01183751281008e011801f0091008e069896b12b22574011802f04121ec420a803f81c60a9a01ec85f005e250400f80950bc6118c1d1803986260e92011c96310be00e401e88d5003e00fc4a08b1304ba063c01182d2807f00bc1568940807300f401784d712d614b402a89670a960ab400f807d164a274401c8050807b135c01e852d00aa01f400f802f0b7e00bc00f8b25007e00f44b3896b00a200bc000841509ae01544b3896b00ae28142488a0c80af259c25780ee80a327444e589cd0472271a01fc03d12ce25ac00f802f125600e44928095164a24a411c8926807b25ac00f802f0ae600fc493803d08da2d1c494403d805e00fc493896b007a147c00189610956160c558835d012a19f4492403f92d600f428f802f09ae23540018961003e01fc0ed86950326137412e89cb164a11b44e6403d805e135c46a800312c2007c03f892b140a076c0c98aaf13de0ebc349403992ce25ac46a852906aa258201bc0010ae6139200fc941005e000400f80390a1a143c4f38961007a))) (q (q (ReplayFast.packedGroup 6 0x184621404580c230e200fc00900460004291898f003e0cd46124041866a2f14571403b801202c403f85888073008c534402580121dcc06083890b920e8a009c0090002110c011801307060e04040402380122c3c012845f004500960048b0f012a002403880230df60ea427a877d04b5008e004807117262e2c2928b8916d10036006806e803f054c0338218803b26e4004400b80162ccc411400b88ee002a009c009008a0c72006c37d003e018a005c46d10010026027804900820034004850d00910026012801300ca0024005800f003a01b4011803a801b00941d180250016003c22f8039009a002c18a800f089610e400389ed091600340438dc5003e326201cc00b001e00e402981cb0896115201cc075001700e404480db00150226024801d0016013c03480d3008e0a9c0034087801a12146e7402180421982042c06b008e2c82031cdb31a4e11446d8404d809a0e8a007cbb900722ee4007804880bf34ac632811d1a0101060348038806f01041bc40358a1200da00ac035002a00f601e832a806b0254070803516ba030402b8389074d00d622e8035012a014201ac18f08ba03845ae806907362dac1d0814d11f63bbc0ba80ad04962b8a00ac0e108b201c401a801500be2d740c7814d0b8e0d6c2b388ed00a205d4031405f80e200e201ac03500e2063c01c403581c201c41de861108b2021c070890d01ae001c01a8567010a0a0a01ac0e1121a035c22c8071077a022401a809f00be0122044c0071bf6018464e8ae918ad021e0708071077a126c22c84a7179a1aba042cdfb09a900861b68ae68027070c004400d804200342348012803f0d1c00f405980b2007a030c061003d011e215801e806f00dc00a4041897a0d5a01dc5350d52109435540278006013c012c049002b009c1cd8027002a00942848047063a00ec33184a3033a012a01dc0270eda0e84020825d0a12009c03483a11b320ac401d4081812a012a01dcb57156a2c4a013c015003e0ef422687cd0076009c0788061187d00ee28480150f9a11340f0804b077a007c012805d13f2011c0308c8e802b020400a8085090a00ec00f83bd011610e40308c9881030204042c0951bbd02062168e5b00ea0e9203dc0950096018c0a482491245002600489b480470024011406d8012264a032c0091381014e0048266809f00244aa4049801223a2023c0090e2100ee004824e80730024439402780122282010c0090de1007600489c48027002453c400d80122a4a005c9850013007401380210012002c009808701a6001c475801f086e2d6a004c0210012166c375800700160084013801d01a62fc400680870452238a006c98d132206a44ca40099066002c00686bb1bd2009c00e8021010e0024024886e804f002c01c8875004e00e400686c30bae21c44e4886e8073008400e8027008e00e400688eb0d8a0f9446f8e4d000d00e600686c30bae1af4294803b037e013c01c80cf1305013e2cd83bc808f00745b24027804e00840128046804f009c2cd80210dd6009c010805311a5009e4a9890f001a1b0c2eb823512ad0076013801d10ea00740348956804f23ac00ec0271066008400e80270a1a013c2958e850d7a001c34d887110de2b3c28a871d04a202f40fe850110c1013e42e802780420074013806912a601a41458950804f009c74286c30bae272447240278042007447340218042009c4354021804e26c40278021004e01ec4d9404f804e2534013804f00d22382027c04f004e0a74069800718de2d6c4db404f91c2009e1ac800d0d7a1a24040833d009e15bc0df85670ac2009c03680070102166c042895106ba0acc6db404f897a00840e1800d0d7a1a2426282fb00ca242c0278ac11a5221fa027c027009e020400686bd0d1206fc19e40818112024c00686bd0d12009c02781bf05fd01961ac808100ca136c195406580ca02260138942810b009c0274081928a019600f800d0d7a009c02781bf1b3e2e7a013c1c301020d6400686bd010a019422f850f011202343aa81510eba009c17d8211037e2e7a046c0e1082d02161ac800d0d7a197400f800704d61a6c34480811302261c2bd860510c502064698093001a1af4344818511c901fe28388fb0cee3b140b78241073901ae180801e80d31dc404a845d00d20204035805e80d3010c1fe806880fb141c025407b801a1b0c2eb89c9136d01ce287845b009501be6d68da908a2349201fc42f007d005e00b812680db005c17a406b802e2b32008c0170021017e00b840280bb005c609405b802e16a202bc0171585015600b84e480a3005c304404990ea1afc436403d81c6218a01accdb021e0eec1414019838623da005c00b009200f4010859b003e243c15880b100aa00d402b8019089a01442858411178a2ce2028c0170b360ac456180510ef2135c08386a080a3005c561878d0f22168c2bd86bd099a19741bd848300a21dfa02bcc5d003d00d62cd800b007a007c02482b1016206fc0108c5d0ff21ff43d380350f0225fc07a879680ab166c158801f121e002c20a843d086224fc2ef878080a30c042908a5300a2041435c405186020dca01cc0e318f613ea015c01f02721f52005c0391066166c005803d00560082005c039009200842cd801f062a117c2a2800b01aa0ccc1e882b1016214ac225853d1c221f52026c7590405) (ReplayFast.packedGroup 6 0xc02f8041007e001a00ac00b000600bc003800b0006011c042866106da2b9c019802c801f003c006801e801f002c001806503861834347869107c211f413f854f005e0f2a006c02700030cac005800d0002006a004c00b00060254648805d009900060058015001201a4036800300f6015402b81890cc20db40078001010d003e00580508003003c00580030002002c22e806b06ee2f1467c84a500ee2be40a9821d14d2083200ac01b0746021c02b800f802a023401c8355003d002e005800900d201fc069400b802a0074247800b001e02bc2308e6e801f37ec230800f050603a472389ed1716009c70680170436010c5f78186801f003c06b83b906d200a46fc81cb0045002e0048089001e123c0038485003a0a041e0802501ae00ac308800b193a347c6a28cf300b2032406581d8805711841ec80e900550096230800f091e001c242801d09aa0094025402b9c8e3a744f68afd171500a603c836880472fbc415832a803b123c02484f50a4a025403a4013802601c40458043010d004e3208070801b038c001400980260024011800d004e00ac0888137003a146c613400d801a008e0338030801b00ac0888029022602540378351022a383c4f68b2f002e008c003837b0c760032015c01d00c200ac01a83a3004e02c402281cb155e0202022c061006a37d46134035806a00ac231807c806b00ac0308035014207b201ac0b100ba00d459c402b80de0114007807307b20f5c015407380c20124579832a80c301bc01180730936129402a832b00c22bcc0c18c4d0b560fbc7078c8280fb02c403e408980da0224037404d805e01ac02640018002250a046c001011d022e0008130811300040f2400981ee0022043c00111a50206559800880ff2f64004407b834e002203ac67d001101ce115800880e30824004406f8b5a0022036c5a7001101a62c9800880cf164400440638b1e002202fc00113ad016e00089de80af00044ab40558002251a029c00113a5013e0008878809b00044ea40498002065a020c0010f9500ee00089e0807300044a84037800221fa01ac00104c900c61188008805b00044f14023888a002200fc0011299006e0008952803300044a7401580022172009c001055d000e4a28001801200ec011801501e2000415684150032000c00d8035175a0974024897f0a220134612811b07e2161c003849303022a9a001c0090032008c00a80f10002007c0018035175a09740248447002601346128899005e360c6ce81f51921007e018801510e1006600480150062006400188468037008c00a8031113d00660e58023002a03c400c8c3d19a9006600d8015801200ec04a82ad004600dc0d3806908ba063c0b982f900c20054001867d063a072c00c8c4f00be234407e811e8033002401d803700d2005400181cb012a19f417c80610032117415681a702e601ac0178133126200b45154015806e00640348031012a00541bd801f005e2412016c0fd188d007e00480370002025400a845d005a0be40308c90802b002401b82f900c2006401d845d055a063c034809500ae005400f804f00d630ec01c82a10081013e01b8069006223ca00cc03700d2008c3cb8009006e01a40278003003200ec0e5845d055a069c0b9805a809f00dc0348031004623e201bc009006e010c04a867d0062239a01bc00900a60cac071803701060e8c027800311c1014e01183a306562364027c009000600ec0118049050a04dc02782cb0b861842027c25d0a122eb403d8662809b002401d82ad147d0126004825d00760ab44248100806f00dc0188978806f0cac46b800900062eb42888007009200dc0e1897480930024011803b055a000420a897f125a28a42c383de806f002401d82ad000210540718e310cca11f42ed892f054e24ca01ac095006900c604a8049006e16140184049809e008c43140378062013c01180370fea23dc02180f11132012201bc1c3065601846368009004600dc299803b055a0a1409b89ed09ea1032018c031006f008c029806901e2019c026831d002a33a4024803680a7008c033804d063a005402781cb0032018c01b8d64809b014c02680090002025402a40538012000404a805300ab143402a4053802a014a033c09506f6019a026c04f0099019e004809500e6005402781cb0032018c1d5401980460062027c04f00cb038c1954063801200ec0d382ad004633540788bc100b7063c415404f809e0cac02d804300d200c202dc02300a1013e0048001082a013c0d380530f321e841d683c70cc2175c4e4879e80a70024000803b034e0ab4011806100a6063c22e81731886126c2d58039193a383c1508335169e2b8c46782c9050d014e01180f11885013e1958023009e01460788048809f00242998001007602541568415119609c454883a30b0a238201dc02300760116078832b007a011201dc00900ca00ec16c804f178900ee01d82d90efa013e004804f016219f2027c0090046013c02880630012000c58981cb00c2318a028c009009e000c0df80530e06019c16a82d90a4e090413080b1000e207c02d846d120611740284067801201960118063831e2aca02dc0611911014e284809500a5013e004800300460c7401b8bdb009e356c376850900a72c4c02d8b80809f00244dc800303960d9c640825d1659013601187968093)) (q (ReplayFast.packedGroup 2 0xc00f81c3001e018c0368415000200bc01b83f3000d0006043800b001e0004009805d031a0014004400f801e0062000c0150002002c18e801f0022013c005801f000600f404140118016000c0178087033a004200ac00b003e000c017800f002a016c0298071082a00ec00380211641005600f80150016) (ReplayFast.packedGroup 0 0xd0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26496 : (runProg 6 (evenMask 217) (s26496,get4 s26496 0) p26496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s26496 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4869 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R (R Z5679 u100 100) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2224,Z6620,Z2224,Z2224⟩,Z3427⟩,⟨⟨Z287,(R (R Z4989 u14 14) u32 32),Z287,Z287⟩,⟨Z1341,(R (R Z5827 u109 109) u127 127),Z1341,Z1341⟩,⟨Z2427,(R (R Z6840 u28 28) u68 68),Z2427,Z2427⟩,Z3760⟩,⟨⟨Z515,(R (R (R Z5288 u22 22) u109 109) u117 117),Z515,Z515⟩,⟨Z1723,Z6104,Z1723,Z1723⟩,⟨(R (R Z2743 u54 54) u61 61),Z7207,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4044 u76 76)⟩,⟨⟨Z758,(R (R (R Z5547 u29 29) u93 93) u117 117),Z758,Z758⟩,⟨(R u104 Z1961 104),Z6360,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3022 57),Z7608,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4741 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4887 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R (R Z5706 u100 100) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2248,Z6700,Z2248,Z2248⟩,Z3519⟩,⟨⟨(R u71 Z321 71),(R Z5019 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1376,(R Z5863 u117 117),Z1376,Z1376⟩,⟨(R u104 Z2491 104),(R (R Z6899 u52 52) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3808⟩,⟨⟨Z555,(R (R Z5428 u29 29) u93 93),Z555,Z555⟩,⟨(R Z1761 u100 100),Z6180,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2837,(R (R Z7292 u52 52) u116 116),Z2837,Z2837⟩,(R (R Z4240 u22 22) u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z2076 104),Z6428,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7716 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4783 u22 22) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4931 u14 14) u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z5756,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2271,(R Z6745 u68 68),Z2271,Z2271⟩,Z3644⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5050 u14 14) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5980 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7054,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z680,(R (R (R (R Z5509 u29 29) u32 32) u93 93) u100 100),Z680,Z680⟩,⟨(R (R Z1816 u100 100) u103 103),Z6232,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u104 Z2920 104),(R (R Z7472 u52 52) u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5584 u29 29) u93 93),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z2136,Z6492,Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7780 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1228,(R Z5791 u109 109),Z1228,Z1228⟩,⟨(R u126 Z2393 126),(R (R (R Z6791 u52 52) u68 68) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712⟩,⟨⟨Z440,(R (R (R Z5229 u22 22) u29 29) u93 93),Z440,Z440⟩,⟨(R u1 Z1672 1),(R Z6028 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R (R Z7126 u52 52) u116 116),Z2652,Z2652⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5526 u29 29) u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,Z6300,Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z7542,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4598⟩,⟨⟨Z943,(R (R Z5634 u32 32) u117 117),Z943,Z943⟩,⟨Z2186,(R Z6554 u28 28),Z2186,Z2186⟩,Z3372,(R (R Z4846 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4873 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5687 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2236,Z6632,Z2236,Z2236⟩,Z3445⟩,⟨⟨Z293,(R (R Z4997 u14 14) u100 100),Z293,Z293⟩,⟨Z1359,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1359,Z1359⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R Z6845 u28 28) u68 68),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3776⟩,⟨⟨Z535,(R (R Z5302 u22 22) u127 127),Z535,Z535⟩,⟨Z1729,Z6120,Z1729,Z1729⟩,⟨(R u126 Z2813 126),Z7216,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4082 u14 14)⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5551 u29 29) u93 93) u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 Z1966 104),Z6380,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3032 57),(R (R Z7616 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4746 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4894 u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R Z5716 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,(R (R Z6710 u52 52) u116 116),Z2252,Z2252⟩,Z3550⟩,⟨⟨(R u71 Z328 71),(R Z5024 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R Z5868 u127 127),Z1391,Z1391⟩,⟨Z2507,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2507,Z2507⟩,Z3826⟩,⟨⟨Z564,(R Z5447 u100 100),Z564,Z564⟩,⟨Z1765,(R Z6194 u28 28),Z1765,Z1765⟩,⟨Z2848,Z7370,Z2848,Z2848⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z6444 u52 52) u116 116),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7742 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4805 u76 76) u109 109)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4936 u14 14) u22 22) u127 127),Z88,Z88⟩,⟨(R u71 Z1171 71),(R Z5770 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6751 u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3651⟩,⟨⟨Z387,(R (R Z5056 u14 14) u127 127),Z387,Z387⟩,⟨Z1637,(R (R Z5992 u28 28) u68 68),Z1637,Z1637⟩,⟨Z2596,(R (R Z7080 u52 52) u116 116),Z2596,Z2596⟩,Z3868⟩,⟨⟨Z693,(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),Z693,Z693⟩,⟨Z1827,Z6248,Z1827,Z1827⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4418 u29 29) u93 93) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5588 u32 32) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2160 u58 58),Z6506,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,(R (R Z7815 u52 52) u116 116),Z3321,Z3321⟩,(R (R (R Z4826 u32 32) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4972 u14 14) u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1232,Z5797,Z1232,Z1232⟩,⟨Z2402,(R Z6802 u68 68),Z2402,Z2402⟩,Z3718⟩,⟨⟨Z473,(R (R (R Z5233 u22 22) u29 29) u93 93),Z473,Z473⟩,⟨(R u65 Z1692 65),Z6044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R (R Z7150 u52 52) u116 116),Z2658,Z2658⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6312 u28 28),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2960 121),(R (R Z7550 u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4632 u109 109)⟩,⟨⟨(R Z966 u84 84),(R Z5661 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2196,(R Z6568 u28 28),Z2196,Z2196⟩,Z3378,(R Z4850 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4877 u76 76) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z5691 u100 100),Z1105,Z1105⟩,⟨Z2240,(R (R Z6648 u52 52) u116 116),Z2240,Z2240⟩,Z3470⟩,⟨⟨Z297,(R Z5010 u14 14),Z297,Z297⟩,⟨(R Z1365 u28 28),(R Z5847 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z6861 u52 52) u68 68) u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3783⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5419 u29 29) u93 93) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1744,Z6138,Z1744,Z1744⟩,⟨Z2825,(R Z7253 u28 28),Z2825,Z2825⟩,(R (R Z4105 u14 14) u117 117)⟩,⟨⟨Z804,(R (R Z5556 u29 29) u93 93),Z804,Z804⟩,⟨(R u7 Z1992 7),Z6400,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4750 u14 14) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4922 u14 14) u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R Z5729 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,(R Z6733 u68 68),Z2256,Z2256⟩,Z3570⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5956 u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R (R Z7036 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨(R Z621 u14 14),Z5458,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1773,Z6204,Z1773,Z1773⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z7419,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R (R Z4387 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2091 57),Z6460,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3198 126),(R Z7748 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4956 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z5778 u127 127),Z1182,Z1182⟩,⟨Z2310,(R Z6760 u68 68),Z2310,Z2310⟩,Z3663⟩,⟨⟨(R u65 Z418 65),(R Z5216 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1653 u94 94),(R Z6002 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2610 u116 116),Z7091,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3882⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6264,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7508,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4486 u100 100)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5594 u32 32) u100 100) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2166,Z6524,Z2166,Z2166⟩,⟨Z3325,(R (R Z7828 u52 52) u116 116),Z3325,Z3325⟩,(R (R (R Z4837 u32 32) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5801 u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2407,(R Z6810 u68 68),Z2407,Z2407⟩,Z3737⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5262 u22 22),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),Z6060,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),(R (R Z7168 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5534 u29 29) u93 93) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,⟨(R u121 Z2964 121),Z7581,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4666⟩,⟨⟨(R u20 Z971 20),(R Z5669 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,Z3386,(R (R Z4860 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4883 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z5699 u100 100),Z1118,Z1118⟩,⟨Z2244,(R (R Z6668 u52 52) u116 116),Z2244,Z2244⟩,Z3503⟩,⟨⟨(R u7 Z317 7),(R Z5015 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z5856 u127 127),Z1372,Z1372⟩,⟨Z2484,(R Z6878 u68 68),Z2484,Z2484⟩,Z3789⟩,⟨⟨Z548,(R (R Z5424 u29 29) u93 93),Z548,Z548⟩,⟨Z1757,(R (R Z6164 u52 52) u116 116),Z1757,Z1757⟩,⟨Z2830,(R (R Z7276 u52 52) u116 116),Z2830,Z2830⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩,⟨⟨Z808,(R (R (R Z5560 u29 29) u93 93) u109 109),Z808,Z808⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z7705,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4775 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4926 u14 14) u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),Z5744,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,(R (R Z6738 u28 28) u68 68),Z2260,Z2260⟩,Z3613⟩,⟨⟨(R u7 Z340 7),(R Z5036 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5968 u68 68),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u121 Z2548 121),(R Z7043 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5487 u109 109) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1791,Z6220,Z1791,Z1791⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7450 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),Z6480,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z7764 u28 28) u52 52) u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4962 u14 14) u117 117),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1217,(R Z5783 u117 117),Z1217,Z1217⟩,⟨(R u126 Z2386 126),(R Z6779 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3677⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5225 u22 22) u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6016 u68 68),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,Z7104,Z2632,Z2632⟩,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1874,Z6284,Z1874,Z1874⟩,⟨(R u121 Z2952 121),(R (R Z7520 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u20 Z922 20),(R Z5610 u32 32),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2177,(R Z6536 u28 28),Z2177,Z2177⟩,⟨Z3337,(R (R Z7840 u52 52) u116 116),Z3337,Z3337⟩,(R (R (R Z4841 u76 76) u100 100) u109 109)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4980 u14 14) u32 32),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5816 u127 127),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2415,(R (R Z6829 u28 28) u68 68),Z2415,Z2415⟩,Z3756⟩,⟨⟨Z493,(R Z5274 u22 22),Z493,Z493⟩,⟨Z1706,Z6076,Z1706,Z1706⟩,⟨Z2732,Z7198,Z2732,Z2732⟩,(R Z4024 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5539 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1951 104),(R (R Z6344 u52 52) u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3018,(R Z7594 u28 28),Z3018,Z3018⟩,(R (R Z4736 u14 14) u76 76)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5673 u100 100),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,Z3415,(R Z4865 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4870 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5680 u100 100) u109 109),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2225,(R (R Z6622 u52 52) u116 116),Z2225,Z2225⟩,Z3430⟩,⟨⟨Z289,(R (R Z4992 u14 14) u100 100),Z289,Z289⟩,⟨Z1352,(R (R Z5828 u109 109) u117 117),Z1352,Z1352⟩,⟨Z2434,(R (R Z6841 u28 28) u68 68),Z2434,Z2434⟩,Z3762⟩,⟨⟨Z517,(R Z5292 u22 22),Z517,Z517⟩,⟨Z1724,Z6108,Z1724,Z1724⟩,⟨(R (R Z2744 u54 54) u61 61),Z7211,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5548 u29 29) u93 93),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u104 Z1962 104),(R Z6364 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3029 57),(R (R Z7610 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4742 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4888 u76 76) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),Z5710,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2249,(R (R Z6702 u52 52) u116 116),Z2249,Z2249⟩,Z3522⟩,⟨⟨(R u71 Z324 71),(R (R Z5020 u14 14) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z5864 u117 117),Z1384,Z1384⟩,⟨(R u104 Z2495 104),Z6955,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3823⟩,⟨⟨Z557,(R (R (R Z5430 u29 29) u93 93) u127 127),Z557,Z557⟩,⟨(R Z1762 u100 100),Z6184,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2838,Z7316,Z2838,Z2838⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5565 u29 29) u93 93) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6436,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7728 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4799 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4932 u14 14) u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z5759,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2274,(R (R (R Z6746 u52 52) u68 68) u116 116),Z2274,Z2274⟩,Z3645⟩,⟨⟨(R u71 Z368 71),(R (R Z5051 u14 14) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5984 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7068,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z683,(R (R (R Z5510 u29 29) u32 32) u93 93),Z683,Z683⟩,⟨(R Z1817 u103 103),Z6236,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7477 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z2145,(R Z6496 u28 28),Z2145,Z2145⟩,⟨Z3318,(R (R Z7801 u52 52) u116 116),Z3318,Z3318⟩,(R (R (R Z4823 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4969 u14 14) u29 29) u93 93),Z163,Z163⟩,⟨(R Z1229 u84 84),(R (R Z5792 u109 109) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2394 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713⟩,⟨⟨(R u26 Z456 26),(R (R (R Z5230 u22 22) u29 29) u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1674 1),Z6032,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2655,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2655,Z2655⟩,(R (R Z3982 u22 22) u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z6304,Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z7543,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4603⟩,⟨⟨Z958,(R (R (R Z5649 u32 32) u117 117) u127 127),Z958,Z958⟩,⟨Z2187,(R Z6560 u28 28),Z2187,Z2187⟩,Z3373,(R (R Z4847 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4874 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5688 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2237,Z6640,Z2237,Z2237⟩,Z3446⟩,⟨⟨Z294,(R (R (R Z4998 u14 14) u100 100) u117 117),Z294,Z294⟩,⟨Z1361,(R (R Z5837 u109 109) u127 127),Z1361,Z1361⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3778⟩,⟨⟨Z538,(R Z5304 u22 22),Z538,Z538⟩,⟨Z1734,Z6124,Z1734,Z1734⟩,⟨(R u126 Z2815 126),Z7220,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4083 u14 14)⟩,⟨⟨Z787,(R (R Z5552 u29 29) u93 93),Z787,Z787⟩,⟨Z1969,Z6392,Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z7627,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4747 u14 14) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4896 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z5719,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,(R (R Z6712 u52 52) u116 116),Z2253,Z2253⟩,Z3564⟩,⟨⟨(R u71 Z330 71),(R Z5027 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R Z5869 u117 117),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z7009,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3827⟩,⟨⟨(R Z570 u28 28),(R (R Z5450 u100 100) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1768,(R Z6196 u28 28),Z1768,Z1768⟩,⟨Z2850,Z7403,Z2850,Z2850⟩,(R (R Z4379 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5569 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R Z3120 u128 128),(R Z7744 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z5771,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6753 u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3653⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5208 u22 22) u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1638,(R Z5996 u68 68),Z1638,Z1638⟩,⟨Z2605,Z7082,Z2605,Z2605⟩,Z3875⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5514 u29 29) u32 32) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1833,Z6252,Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z7494,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4419 u29 29) u93 93) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5590 u32 32) u100 100) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6508,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,(R (R Z7817 u52 52) u116 116),Z3322,Z3322⟩,(R (R Z4827 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1233 u84 84),(R Z5798 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2403,(R Z6803 u68 68),Z2403,Z2403⟩,Z3719⟩,⟨⟨Z484,(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),Z484,Z484⟩,⟨(R u65 Z1694 65),Z6048,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z7154,Z2659,Z2659⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5531 u29 29) u93 93) u100 100) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6316,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z7561,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z5663 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2198,Z6572,Z2198,Z2198⟩,Z3382,(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4878 u76 76) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R (R Z5692 u100 100) u127 127),Z1108,Z1108⟩,⟨Z2241,Z6652,Z2241,Z2241⟩,Z3471⟩,⟨⟨(R u7 Z305 7),(R (R Z5011 u14 14) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1368,(R Z5852 u127 127),Z1368,Z1368⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6865 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3784⟩,⟨⟨(R Z544 u76 76),(R (R Z5420 u29 29) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1746,Z6148,Z1746,Z1746⟩,⟨Z2826,(R Z7254 u28 28),Z2826,Z2826⟩,(R (R Z4117 u14 14) u127 127)⟩,⟨⟨(R Z805 u76 76),(R (R Z5557 u29 29) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1993 7),Z6404,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7689 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z5732,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2257,(R Z6734 u68 68),Z2257,Z2257⟩,Z3572⟩,⟨⟨(R u7 Z336 7),(R (R Z5033 u14 14) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5958 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z7038,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5463 u127 127),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1787,Z6206,Z1787,Z1787⟩,⟨Z2878,(R (R Z7421 u52 52) u116 116),Z2878,Z2878⟩,(R (R Z4388 u29 29) u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5574 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2093 57),Z6464,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3204 126),(R Z7751 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4815 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4957 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5779 u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6762 u52 52) u68 68) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3666⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6004 u68 68),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2611,Z7092,Z2611,Z2611⟩,Z3883⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5518 u29 29) u32 32) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6268,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2949 121),(R Z7512 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4488 u100 100)⟩,⟨⟨Z917,(R Z5601 u32 32),Z917,Z917⟩,⟨Z2171,(R (R Z6526 u52 52) u116 116),Z2171,Z2171⟩,⟨Z3326,(R (R Z7830 u52 52) u116 116),Z3326,Z3326⟩,(R (R Z4838 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5806 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2409,(R Z6811 u68 68),Z2409,Z2409⟩,Z3738⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5265 u22 22),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),Z6068,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R (R Z7170 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5535 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6336,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7584,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4706 u127 127)⟩,⟨⟨(R u20 Z973 20),(R Z5670 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2212,Z6592,Z2212,Z2212⟩,Z3388,(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4884 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R (R Z5701 u100 100) u127 127),Z1121,Z1121⟩,⟨Z2245,Z6672,Z2245,Z2245⟩,Z3505⟩,⟨⟨(R u71 Z318 71),(R Z5016 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R Z5857 u117 117),Z1373,Z1373⟩,⟨(R u104 Z2485 104),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3803⟩,⟨⟨Z550,(R (R Z5425 u29 29) u93 93),Z550,Z550⟩,⟨Z1758,Z6168,Z1758,Z1758⟩,⟨Z2833,(R (R Z7281 u52 52) u116 116),Z2833,Z2833⟩,(R Z4211 u22 22)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5561 u29 29) u93 93) u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 Z2070 104),Z6420,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3071,Z7708,Z3071,Z3071⟩,(R (R (R Z4776 u22 22) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4927 u14 14) u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z5746 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,(R Z6740 u68 68),Z2261,Z2261⟩,Z3620⟩,⟨⟨(R u7 Z342 7),(R (R Z5038 u14 14) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1579 u29 29),(R Z5970 u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2556 u117 117),Z7046,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3858⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5493 u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1805,Z6224,Z1805,Z1805⟩,⟨(R u104 Z2907 104),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3231,Z3231⟩,(R (R (R Z4819 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4963 u14 14),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1222,(R (R Z5785 u117 117) u127 127),Z1222,Z1222⟩,⟨(R u126 Z2388 126),(R Z6780 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3707⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5226 u22 22) u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z6020 u68 68),Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R (R Z7105 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3899 u14 14)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5523 u29 29) u93 93) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1876,(R (R Z6288 u52 52) u116 116),Z1876,Z1876⟩,⟨(R u121 Z2953 121),(R Z7523 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4554⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2180,(R Z6540 u28 28),Z2180,Z2180⟩,⟨Z3341,(R (R Z7849 u52 52) u116 116),Z3341,Z3341⟩,(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4985 u14 14) u32 32),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5817 u109 109),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2423,(R Z6832 u68 68),Z2423,Z2423⟩,Z3757⟩,⟨⟨Z499,(R (R Z5277 u22 22) u109 109),Z499,Z499⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨Z2735,(R (R Z7200 u52 52) u116 116),Z2735,Z2735⟩,(R Z4026 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1952 104),Z6348,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3019 57),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93)⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5674 u100 100),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2220,Z6604,Z2220,Z2220⟩,Z3422,(R Z4866 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4871 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z5683 u100 100) u109 109) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2230,(R (R Z6624 u52 52) u116 116),Z2230,Z2230⟩,Z3439⟩,⟨⟨Z290,(R (R (R Z4994 u14 14) u100 100) u109 109),Z290,Z290⟩,⟨Z1355,(R (R Z5831 u109 109) u127 127),Z1355,Z1355⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R Z6842 u28 28) u68 68),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3763⟩,⟨⟨Z518,(R Z5300 u22 22),Z518,Z518⟩,⟨Z1725,Z6112,Z1725,Z1725⟩,⟨(R u126 Z2809 126),Z7212,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4048 u76 76) u127 127)⟩,⟨⟨(R Z780 u14 14),(R (R Z5549 u29 29) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u104 Z1963 104),Z6368,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3030 57),Z7614,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4744 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4892 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),Z5714,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2250,(R (R Z6704 u52 52) u116 116),Z2250,Z2250⟩,Z3524⟩,⟨⟨(R u71 Z325 71),(R (R Z5021 u14 14) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,(R (R Z5865 u117 117) u127 127),Z1389,Z1389⟩,⟨(R u104 Z2498 104),(R (R Z6969 u52 52) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3824⟩,⟨⟨Z559,(R Z5443 u100 100),Z559,Z559⟩,⟨Z1763,Z6188,Z1763,Z1763⟩,⟨Z2839,(R Z7354 u28 28),Z2839,Z2839⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u1 Z825 1),(R (R Z5566 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6440,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3107,(R Z7738 u28 28),Z3107,Z3107⟩,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R (R Z5764 u109 109) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,(R Z6749 u68 68),Z2280,Z2280⟩,Z3647⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5052 u14 14) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5988 u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7072 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3863⟩,⟨⟨Z689,(R (R (R Z5511 u29 29) u32 32) u93 93),Z689,Z689⟩,⟨Z1820,Z6240,Z1820,Z1820⟩,⟨(R u57 Z2939 57),(R (R Z7486 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4412 u29 29) u93 93)⟩,⟨⟨Z897,(R (R (R Z5586 u29 29) u93 93) u127 127),Z897,Z897⟩,⟨(R (R Z2157 u46 46) u58 58),Z6500,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z7812,Z3319,Z3319⟩,(R (R (R Z4824 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4970 u14 14) u29 29) u93 93),Z194,Z194⟩,⟨(R Z1230 u84 84),(R (R Z5795 u109 109) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2396 u109 109),(R Z6798 u68 68),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3715⟩,⟨⟨(R u26 Z460 26),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1675 1),Z6036,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2656,Z7145,Z2656,Z2656⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1895,Z6308,Z1895,Z1895⟩,⟨(R u121 Z2958 121),(R (R Z7544 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4610⟩,⟨⟨Z961,(R Z5654 u100 100),Z961,Z961⟩,⟨Z2188,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2188,Z2188⟩,Z3375,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4875 u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5689 u100 100) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2238,Z6644,Z2238,Z2238⟩,Z3447⟩,⟨⟨Z295,(R (R Z4999 u14 14) u100 100),Z295,Z295⟩,⟨(R Z1363 u28 28),(R Z5842 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z6854 u52 52) u68 68) u116 116),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3780⟩,⟨⟨(R Z540 u76 76),(R (R Z5306 u22 22) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1735,Z6128,Z1735,Z1735⟩,⟨(R u126 Z2816 126),Z7223,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4091 u14 14) u109 109)⟩,⟨⟨Z798,(R (R Z5554 u29 29) u93 93),Z798,Z798⟩,⟨Z1975,(R (R Z6394 u52 52) u116 116),Z1975,Z1975⟩,⟨(R u57 Z3034 57),(R (R Z7628 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4748 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4901 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z5720,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,(R (R (R Z6729 u52 52) u68 68) u116 116),Z2254,Z2254⟩,Z3568⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5028 u14 14) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1427,(R (R Z5871 u117 117) u127 127),Z1427,Z1427⟩,⟨(R u57 Z2512 57),(R (R Z7020 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3828⟩,⟨⟨Z599,Z5454,Z599,Z599⟩,⟨Z1770,Z6200,Z1770,Z1770⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7407,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5570 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),Z6452,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7745 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4812 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4954 u14 14) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z5772,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6754 u28 28) u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3656⟩,⟨⟨(R u1 Z398 1),(R Z5212 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1640,(R Z5998 u68 68),Z1640,Z1640⟩,⟨(R Z2607 u116 116),Z7084,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3880⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5515 u29 29) u32 32) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6256 u28 28),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z2946 57),Z7497,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4420 u29 29) u93 93) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5591 u32 32) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6512,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3323,(R (R Z7821 u52 52) u116 116),Z3323,Z3323⟩,(R (R (R Z4830 u32 32) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1234 u84 84),Z5799,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2404,(R (R (R Z6804 u52 52) u68 68) u116 116),Z2404,Z2404⟩,Z3733⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5248 u22 22) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),Z6052,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R (R Z7156 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5532 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6320,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R Z968 u84 84),(R Z5665 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2200,Z6576,Z2200,Z2200⟩,Z3384,(R Z4854 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5696 u100 100),Z1114,Z1114⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,Z3472⟩,⟨⟨(R u7 Z306 7),(R Z5012 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1369,(R Z5853 u117 117),Z1369,Z1369⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z6867 u52 52) u68 68) u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3786⟩,⟨⟨Z545,(R (R Z5421 u29 29) u93 93),Z545,Z545⟩,⟨Z1755,Z6160,Z1755,Z1755⟩,⟨Z2827,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2827,Z2827⟩,(R (R Z4119 u14 14) u127 127)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5558 u29 29) u93 93) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1995 7),Z6408,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4772 u22 22) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z5741,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,(R Z6735 u68 68),Z2258,Z2258⟩,Z3609⟩,⟨⟨(R u7 Z337 7),(R (R Z5034 u14 14) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,(R Z5960 u68 68),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z7039,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨(R Z625 u29 29),(R Z5465 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1788,Z6208,Z1788,Z1788⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7442 u52 52) u116 116),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨(R u65 Z851 65),(R (R Z5575 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),Z6468,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R Z4816 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4958 u14 14) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,Z5780,Z1210,Z1210⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6769 u28 28) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3672⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5223 u22 22) u29 29) u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6008 u68 68),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),(R (R Z7093 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3884⟩,⟨⟨Z705,(R (R (R Z5519 u29 29) u32 32) u93 93),Z705,Z705⟩,⟨Z1871,Z6272,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z7515,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4518⟩,⟨⟨(R u20 Z918 20),(R Z5602 u32 32),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z2173,(R (R Z6528 u52 52) u116 116),Z2173,Z2173⟩,⟨Z3328,(R (R Z7832 u52 52) u116 116),Z3328,Z3328⟩,(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4978 u14 14) u29 29) u93 93) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5810 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2411,(R Z6814 u68 68),Z2411,Z2411⟩,Z3739⟩,⟨⟨(R Z491 u90 90),(R Z5268 u22 22),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1703 65),Z6072,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z7188,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4015 u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R Z5536 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6340,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7586 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u20 Z976 20),(R (R Z5671 u100 100) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2216,(R (R Z6596 u52 52) u116 116),Z2216,Z2216⟩,Z3390,(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4885 u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R (R Z5702 u100 100) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2246,(R (R Z6694 u52 52) u116 116),Z2246,Z2246⟩,Z3509⟩,⟨⟨(R u71 Z319 71),(R (R Z5017 u14 14) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1374,(R (R Z5859 u117 117) u127 127),Z1374,Z1374⟩,⟨Z2487,(R (R (R Z6881 u52 52) u68 68) u116 116),Z2487,Z2487⟩,Z3805⟩,⟨⟨Z551,(R (R Z5426 u29 29) u93 93),Z551,Z551⟩,⟨(R Z1759 u100 100),Z6172,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2834,(R (R Z7288 u52 52) u116 116),Z2834,Z2834⟩,(R Z4231 u22 22)⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z2071 104),Z6422,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7710 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4778 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z5753 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2262,(R Z6741 u68 68),Z2262,Z2262⟩,Z3632⟩,⟨⟨(R u71 Z362 71),(R (R Z5041 u14 14) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1584,(R Z5972 u68 68),Z1584,Z1584⟩,⟨Z2560,Z7049,Z2560,Z2560⟩,Z3859⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5502 u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6226 u52 52) u116 116),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2908,Z7460,Z2908,Z2908⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z859,(R (R (R Z5582 u29 29) u93 93) u117 117),Z859,Z859⟩,⟨(R u121 Z2123 121),(R (R Z6486 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R (R Z4820 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),Z159,Z159⟩,⟨Z1223,(R Z5787 u127 127),Z1223,Z1223⟩,⟨(R u126 Z2390 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z6022 u52 52) u68 68) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R (R Z7116 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5524 u29 29) u93 93) u100 100) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,Z6292,Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4590 u109 109)⟩,⟨⟨Z928,(R (R (R Z5631 u32 32) u109 109) u127 127),Z928,Z928⟩,⟨Z2183,(R Z6544 u28 28),Z2183,Z2183⟩,⟨Z3351,(R (R Z7851 u52 52) u116 116),Z3351,Z3351⟩,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4986 u14 14) u32 32),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5818 u109 109),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2425,(R Z6835 u68 68),Z2425,Z2425⟩,Z3758⟩,⟨⟨Z503,(R Z5279 u22 22),Z503,Z503⟩,⟨Z1713,Z6092,Z1713,Z1713⟩,⟨(R (R Z2740 u54 54) u61 61),Z7202,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5543 u29 29) u93 93) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1953 104),Z6352,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3020 57),(R (R Z7603 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4739 u14 14) u76 76) u100 100)⟩,⟨⟨Z1023,(R Z5677 u100 100),Z1023,Z1023⟩,⟨Z2222,Z6614,Z2222,Z2222⟩,Z3424,(R (R Z4867 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4872 u76 76) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5686 u100 100) u109 109) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2233,Z6628,Z2233,Z2233⟩,Z3443⟩,⟨⟨Z292,(R (R Z4995 u14 14) u100 100),Z292,Z292⟩,⟨Z1358,(R (R Z5832 u109 109) u117 117),Z1358,Z1358⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z6844 u28 28) u68 68),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3775⟩,⟨⟨Z519,(R Z5301 u22 22),Z519,Z519⟩,⟨Z1726,Z6116,Z1726,Z1726⟩,⟨(R u126 Z2812 126),(R (R Z7213 u52 52) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z4067 u14 14) u29 29) u93 93)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z5550 u29 29) u93 93) u127 127),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u104 Z1965 104),Z6374,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3031 57),Z7615,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4745 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4893 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z5715,Z1129,Z1129⟩,⟨Z2251,Z6708,Z2251,Z2251⟩,Z3525⟩,⟨⟨(R u71 Z327 71),(R Z5022 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,Z5866,Z1390,Z1390⟩,⟨(R Z2503 u128 128),(R (R Z6990 u52 52) u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3825⟩,⟨⟨Z561,(R (R Z5446 u100 100) u109 109),Z561,Z561⟩,⟨(R Z1764 u100 100),Z6192,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2842,(R Z7355 u28 28),Z2842,Z2842⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩,⟨⟨(R u1 Z827 1),(R (R Z5567 u29 29) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z6442 u52 52) u116 116),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4934 u14 14) u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z5768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6750 u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3649⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5990 u28 28) u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2592,Z7078,Z2592,Z2592⟩,Z3866⟩,⟨⟨Z691,(R (R (R Z5512 u29 29) u32 32) u93 93),Z691,Z691⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R (R Z7488 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨Z909,(R (R Z5587 u32 32) u100 100),Z909,Z909⟩,⟨(R (R Z2159 u46 46) u58 58),Z6504,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,(R (R Z7813 u52 52) u116 116),Z3320,Z3320⟩,(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1231 u84 84),Z5796,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2401,(R Z6799 u68 68),Z2401,Z2401⟩,Z3716⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5232 u22 22) u29 29) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1689 65),Z6040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z7148,Z2657,Z2657⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5529 u29 29) u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,(R Z6310 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2959 121),Z7548,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4614⟩,⟨⟨(R Z964 u84 84),(R (R Z5659 u100 100) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2189,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2189,Z2189⟩,Z3376,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4876 u76 76) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R Z5690 u100 100),Z1103,Z1103⟩,⟨Z2239,(R (R Z6646 u52 52) u116 116),Z2239,Z2239⟩,Z3469⟩,⟨⟨Z296,(R (R (R Z5001 u14 14) u100 100) u127 127),Z296,Z296⟩,⟨(R Z1364 u28 28),(R Z5846 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,(R Z6859 u68 68),Z2454,Z2454⟩,Z3782⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5418 u29 29) u32 32) u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1743,Z6136,Z1743,Z1743⟩,⟨(R u126 Z2818 126),(R Z7249 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4098 u14 14)⟩,⟨⟨Z800,(R (R (R Z5555 u29 29) u93 93) u117 117),Z800,Z800⟩,⟨(R u7 Z1990 7),(R (R Z6396 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R (R Z7630 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4749 u14 14) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4903 u76 76) u127 127),Z35,Z35⟩,⟨(R u7 Z1139 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2255,(R Z6731 u68 68),Z2255,Z2255⟩,Z3569⟩,⟨⟨Z334,(R (R Z5029 u14 14) u109 109),Z334,Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5872 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3829⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5457,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1771,Z6202,Z1771,Z1771⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R Z7409 u52 52) u116 116),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),(R Z6456 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4955 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z5777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,(R Z6756 u68 68),Z2306,Z2306⟩,Z3658⟩,⟨⟨(R u65 Z415 65),(R Z5213 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1649,(R Z6000 u68 68),Z1649,Z1649⟩,⟨(R Z2608 u116 116),Z7088,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3881⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5516 u29 29) u32 32) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1842 u52 52),Z6260,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2947 57),(R (R Z7499 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4478 u100 100)⟩,⟨⟨(R Z915 u90 90),(R (R Z5593 u32 32) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2164,Z6520,Z2164,Z2164⟩,⟨Z3324,Z7827,Z3324,Z3324⟩,(R (R Z4833 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z5800,Z1235,Z1235⟩,⟨Z2405,(R (R Z6808 u28 28) u68 68),Z2405,Z2405⟩,Z3735⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5254 u22 22) u100 100) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1698 65),Z6056,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R (R Z7161 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R Z5533 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6324,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),(R Z7578 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4662⟩,⟨⟨Z969,(R (R Z5668 u100 100) u117 117),Z969,Z969⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,Z3385,(R Z4859 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R (R Z5698 u100 100) u117 117),Z1115,Z1115⟩,⟨Z2243,Z6664,Z2243,Z2243⟩,Z3501⟩,⟨⟨(R u7 Z310 7),(R (R Z5013 u14 14) u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1370,Z5854,Z1370,Z1370⟩,⟨(R u104 Z2482 104),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3787⟩,⟨⟨Z547,(R (R (R Z5423 u29 29) u93 93) u109 109),Z547,Z547⟩,⟨Z1756,(R (R Z6162 u52 52) u116 116),Z1756,Z1756⟩,⟨Z2828,(R (R Z7270 u52 52) u116 116),Z2828,Z2828⟩,(R (R (R Z4199 u22 22) u29 29) u93 93)⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5559 u29 29) u93 93) u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1996 7),(R Z6412 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R (R Z7703 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4774 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R Z5742 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,(R Z6737 u68 68),Z2259,Z2259⟩,Z3610⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5035 u14 14) u109 109) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5964 u68 68),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u121 Z2547 121),Z7040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨(R Z646 u93 93),(R (R Z5484 u109 109) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1790,Z6212,Z1790,Z1790⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7449 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R (R Z4392 u29 29) u93 93) u109 109)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2112 121),Z6472,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R Z4817 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4961 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1212,(R Z5782 u127 127),Z1212,Z1212⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z6777 u52 52) u68 68) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5224 u22 22) u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6014 u68 68),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2613,Z7096,Z2613,Z2613⟩,Z3885⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5520 u29 29) u32 32) u93 93) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1873,Z6280,Z1873,Z1873⟩,⟨(R u121 Z2951 121),Z7518,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4531⟩,⟨⟨(R u20 Z919 20),(R (R Z5607 u32 32) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2175,Z6532,Z2175,Z2175⟩,⟨Z3335,(R (R Z7838 u52 52) u116 116),Z3335,Z3335⟩,(R (R Z4840 u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4979 u14 14) u32 32) u100 100),Z247,Z247⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5815 u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2413,(R (R (R Z6816 u52 52) u68 68) u116 116),Z2413,Z2413⟩,Z3754⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5271 u22 22),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),Z6074,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z7192 u28 28),Z2665,Z2665⟩,(R Z4022 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6342 u52 52) u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4734 u14 14) u22 22) u76 76)⟩,⟨⟨(R u20 Z982 20),(R (R Z5672 u100 100) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2217,Z6600,Z2217,Z2217⟩,Z3413,(R (R Z4864 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4886 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2247,(R (R Z6696 u52 52) u116 116),Z2247,Z2247⟩,Z3512⟩,⟨⟨(R u71 Z320 71),(R Z5018 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,(R Z5861 u127 127),Z1375,Z1375⟩,⟨(R u104 Z2489 104),(R (R (R Z6883 u52 52) u68 68) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3806⟩,⟨⟨Z553,(R (R (R Z5427 u29 29) u93 93) u117 117),Z553,Z553⟩,⟨(R Z1760 u100 100),Z6176,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2836,(R (R Z7290 u52 52) u116 116),Z2836,Z2836⟩,(R (R Z4239 u22 22) u117 117)⟩,⟨⟨Z811,(R (R (R Z5563 u29 29) u93 93) u109 109),Z811,Z811⟩,⟨(R u104 Z2072 104),Z6424,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7714,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4780 u22 22) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4930 u14 14) u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z5754,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2269,(R Z6744 u68 68),Z2269,Z2269⟩,Z3642⟩,⟨⟨(R u71 Z363 71),(R Z5048 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R Z5976 u68 68),Z1585,Z1585⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7051 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3860⟩,⟨⟨Z679,(R (R Z5505 u117 117) u127 127),Z679,Z679⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6228 u52 52) u116 116),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u104 Z2914 104),(R (R Z7466 u52 52) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R (R Z4406 u29 29) u93 93) u117 117)⟩,⟨⟨Z864,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z864,Z864⟩,⟨(R u121 Z2125 121),(R (R Z6488 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7774 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R (R Z4821 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R (R Z4967 u14 14) u29 29) u93 93) u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1224,(R Z5790 u109 109),Z1224,Z1224⟩,⟨(R u126 Z2391 126),(R Z6789 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710⟩,⟨⟨Z436,(R (R (R Z5228 u22 22) u29 29) u93 93),Z436,Z436⟩,⟨(R u1 Z1666 1),(R (R (R Z6024 u52 52) u68 68) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z7124,Z2651,Z2651⟩,(R (R Z3975 u14 14) u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5525 u29 29) u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z7535,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4594⟩,⟨⟨Z930,(R Z5633 u32 32),Z930,Z930⟩,⟨Z2185,(R Z6548 u28 28),Z2185,Z2185⟩,⟨Z3353,(R (R Z7852 u52 52) u116 116),Z3353,Z3353⟩,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨Z285,(R (R (R Z4987 u14 14) u32 32) u117 117),Z285,Z285⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5819 u109 109) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2426,(R (R (R Z6837 u52 52) u68 68) u116 116),Z2426,Z2426⟩,Z3759⟩,⟨⟨Z514,(R Z5280 u22 22),Z514,Z514⟩,⟨Z1714,Z6100,Z1714,Z1714⟩,⟨(R (R Z2741 u54 54) u61 61),Z7204,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4042 u76 76)⟩,⟨⟨Z754,(R (R Z5544 u29 29) u93 93),Z754,Z754⟩,⟨(R u104 Z1954 104),Z6356,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3021 57),Z7605,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4740 u14 14) u76 76)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z5678 u100 100),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2223,Z6616,Z2223,Z2223⟩,Z3425,(R (R Z4868 u76 76) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26496 ok26496)
