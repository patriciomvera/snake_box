import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478823964700) (lf 891813891356016662) (lf 90117)) (node (lf 26941055131685) (lf 112161729380396) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 981890277923536960) (lf 130306155323595) (lf 130306155323595)) (node (lf 13651122103079349665842) (lf 891787497707831304) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269899) (lf 900819990092513334) (lf 891820483057057824) (lf 1269899)) (node (lf 12416606373) (lf 136353133035596) (lf 12416606373) (lf 12416606373)) (node (lf 12618104422856248672326) (lf 116555346788436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3252619) (lf 1071961174046130184) (lf 3252619) (lf 3252619))) (node (node (lf 5704425477) (lf 116555749425163) (lf 936857586492899398) (lf 5704425477)) (node (lf 35738356260913) (lf 954857686519414828) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690051153) (lf 1130512367248523272) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408183) (lf 7453250294686092181516) (lf 3408183) (lf 3408183))) (node (node (lf 14966579355) (lf 819740901605031964) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 9150593966940080570422) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266164902) (lf 1130511269750145062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375461) (lf 909820588183601172) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204359) (lf 13422911560) (lf 8560181045397803286550) (lf 1204359)) (node (lf 130303739125925) (lf 119858981978166) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 8412634141893413404744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991351) (lf 7674521149379438624776) (lf 991351) (lf 991351))) (node (node (lf 6346382602072256233604) (lf 105562444922938) (lf 7305766427282834440228) (lf 6346382602072256233604)) (node (lf 105015642841255) (lf 123159932829786) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955624935450) (lf 119854284357718) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244301) (lf 738667307118788620) (lf 3244301) (lf 3244301))) (node (node (lf 2214780937) (lf 119853881704459) (lf 1071964476204941374) (lf 2214780937)) (node (lf 5033730115) (lf 1035922479409578028) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 138004682342412) (lf 6913024067) (lf 6913024067)) (node (lf 3506497) (lf 1071965572361142284) (lf 3506497) (lf 3506497))) (node (node (lf 6644097059) (lf 9150449837458353291292) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 954875276826345530) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 138001058758704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375473) (lf 1044939574134423572) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630618117) (lf 1106032) (lf 828755800259641370) (lf 4630618117)) (node (lf 4228243495) (lf 868410) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 9150611991234194735176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1693419988264583272) (lf 882780298318970888) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187857) (lf 954868679756480523) (lf 891813892698193962) (lf 1187857)) (node (lf 34638710399019) (lf 15435956326) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 1008926170815397978) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 6493929530858903093260) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 136348770959466) (lf 1071978770393186374) (lf 711654513434574986)) (node (lf 55531042054213) (lf 864791189785149494) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1130512368188047382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 999881586956746772) (lf 3342667) (lf 3342667))) (node (node (lf 11611185285) (lf 9150503880653881835548) (lf 11611185285) (lf 11611185285)) (node (lf 128106595131529) (lf 1026940568519524410) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 1130525565012131902) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 693636808134836246) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1237127) (lf 94567060389932) (lf 999895880608120864) (lf 1237127)) (node (lf 11216124835161333678096) (lf 13422477384) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916739) (lf 8486484170782192386124) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 8191120055436793167880) (lf 2105581) (lf 2105581))) (node (node (lf 14027202705) (lf 1035937874518523976) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 35738356244535) (lf 8265006130714777223212) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 1117018059967430756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 738667307118886924) (lf 3211559) (lf 3211559))) (node (node (lf 120956816408716) (lf 6715389547731715719196) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182341) (lf 8486457137089800208438) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 137999849668640) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424599) (lf 93461307195412) (lf 3424599) (lf 3424599))) (node (node (lf 1035927981531652230) (lf 8486484144393913319452) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119860459298954) (lf 900825484362317888) (lf 119860459298954) (lf 119860459298954)) (node (lf 16040902830) (lf 138004683096168) (lf 16040902830) (lf 16040902830)) (node (lf 10470088732) (lf 6493992586751244533782) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 286731) (lf 11543863340) (lf 130854232965142) (lf 286731)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8412697187890150195264) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1044909887320129544) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 100064618528822) (lf 1044942872669356064) (lf 42334217805837)) (node (lf 1507492) (lf 125358553464916) (lf 1507492) (lf 1507492)) (node (lf 16711950549) (lf 981901274113589332) (lf 16711950549) (lf 16711950549)) (node (lf 3449251) (lf 7453376393276635529224) (lf 3449251) (lf 3449251))) (node (node (lf 5838659603) (lf 123154362794070) (lf 936859785516154954) (lf 5838659603)) (node (lf 1441187619047604256) (lf 1026915279752052780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457348640) (lf 1130531058946473992) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391803) (lf 7453277316283856453644) (lf 3391803) (lf 3391803))) (node (node (lf 4362346527) (lf 918820090991296540) (lf 4362346527) (lf 4362346527)) (node (lf 126457260597382) (lf 9150620988537844842550) (lf 126457260597382) (lf 126457260597382)) (node (lf 66527500755045) (lf 1130525563401519142) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 909823886718533652) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 1106006) (lf 8560289131788860375062) (lf 1335435)) (node (lf 130303739076749) (lf 12214681654) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 8412670170690432434248) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 693629111553441800) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 119855827861562) (lf 855785095410728998) (lf 385035)) (node (lf 135802505322647) (lf 14630649946) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 123152416637014) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 101164465160204) (lf 3162383) (lf 3162383))) (node (node (lf 153933775536136) (lf 1035951068658057312) (lf 8560226103384309628990) (lf 153933775536136)) (node (lf 14161584323) (lf 1116987273641852972) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 137999849668628) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 8560226075896518934540) (lf 3227973) (lf 3227973))) (node (node (lf 15235063971) (lf 8043681221830785957916) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 112157702848570) (lf 13490512069) (lf 13490512069)) (node (lf 136355080093896) (lf 1130517867491098672) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359091) (lf 999907975236206612) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 16643981323) (lf 999889283538255904) (lf 9463472261)) (node (lf 16040468655) (lf 112163071557696) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1117002666804592712) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018041) (lf 999873890375434248) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957261) (lf 981890281211904064) (lf 1071961176327831594) (lf 5435957261)) (node (lf 11584834534455804051498) (lf 16643981424) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241755165) (lf 119854284488794) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 7674521151578461880332) (lf 3440925) (lf 3440925))) (node (node (lf 981871590588432522) (lf 105563585773596) (lf 1071984268622495824) (lf 981871590588432522)) (node (lf 125907571876035) (lf 864791191127326774) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 137999044313114) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490125) (lf 747682203089190932) (lf 3490125) (lf 3490125))) (node (node (lf 1026915284114751620) (lf 8412670146501176623132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012041) (lf 1026943867054456890) (lf 15638012041) (lf 15638012041)) (node (lf 7584194605) (lf 1130525565414785092) (lf 7584194605) (lf 7584194605)) (node (lf 3473789) (lf 738672804677025814) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205138888510980100) (lf 1008900883591462956) (lf 108863999754272) (lf 9740205138888510980100)) (node (lf 105564995961004) (lf 126457259802696) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1008918473831350348) (lf 1744981) (lf 1744981)) (node (lf 25636552798) (lf 882806691161735176) (lf 25636552798) (lf 25636552798))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 8560289146082511536176) (lf 1812127763)) (node (lf 4228341807) (lf 8043681230626878980140) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 16846274677) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244331) (lf 855760899175350284) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 8264916049926136627228) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 1026920777310191670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608413863) (lf 138001460477984) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440987) (lf 107756703186964) (lf 3440987) (lf 3440987))) (node (node (lf 58827831877675) (lf 8412724189696705167388) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 900825486107148352) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792527921232) (lf 828739306377019400) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 819740897712504843) (lf 828753600967917590) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 548899) (lf 1105978) (lf 8191210135125922136086) (lf 548899)) (node (lf 33538124849165) (lf 11543642156) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 9150593972437638709312) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 6051207670890045292552) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 1008906381149601846) (lf 1044943972181000224) (lf 81000834017453136398098442)) (node (lf 105015777091763) (lf 136353669906516) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644833492) (lf 1008922872280514644) (lf 16644833492) (lf 16644833492)) (node (lf 3383707) (lf 8191264170624869285896) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 7114244107) (lf 130855843856464) (lf 84023517546408279781031942)) (node (lf 141300197695665) (lf 981879283881033772) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821471) (lf 137998104789004) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 999900281742016524) (lf 3522875) (lf 3522875))) (node (node (lf 4362346513) (lf 85769423634460) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 954868679756480570) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 1130507971483648042) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457383) (lf 104465953177620) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 15033171979) (lf 765696601867157530) (lf 1597603)) (node (lf 1062944631225090188) (lf 13422362682) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 109958277021768) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 7305604282303086018568) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 9329000506) (lf 999900283486847014) (lf 1302673)) (node (lf 9076626847213796245654) (lf 15033253984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 1117018059967332438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 909804095509004300) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 123152819290123) (lf 1071984267414536254) (lf 50031738707987)) (node (lf 15235342531) (lf 100061329965110) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 16846274580) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 747680004065902612) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 900805694897848348) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614601) (lf 116555346772026) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630362445917470794) (lf 138001461477438) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3408249) (lf 999910174259494932) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 94561892663303) (lf 999892582073188384) (lf 13221601413)) (node (lf 12819226791) (lf 123158187999296) (lf 12819226791) (lf 12819226791)) (node (lf 114912656949392) (lf 954875278302806092) (lf 114912656949392) (lf 114912656949392)) (node (lf 958525) (lf 7305658325498614562824) (lf 958525) (lf 958525))) (node (node (lf 3288604689) (lf 105560230330379) (lf 936849889374634032) (lf 3288604689)) (node (lf 11584834533905444192282) (lf 864785690750566444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853149) (lf 9150612004428334268512) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 10469687324) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 8043699250522946633782) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062975421309026468) (lf 1130500273828397082) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293521) (lf 855768595756695572) (lf 3293521) (lf 3293521))) (node (node (lf 10847144907794593103878) (lf 981870486714236956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 125351439925306) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 138004682817606) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 855766396733489174) (lf 3383707) (lf 3383707)))) (node (node (node (lf 109960357789828) (lf 94565113888779) (lf 15973416992) (lf 109960357789828)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 1026932872743518284) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249018081) (lf 999900281473581064) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403111059) (lf 112157702848523) (lf 936853188446388286) (lf 10403111059)) (node (lf 106115691372703) (lf 900814490990870572) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 1130485978969063432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457325) (lf 936825693675978764) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 7084369465202851627036) (lf 2080595991) (lf 2080595991)) (node (lf 47834058006599) (lf 1116992771199778870) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941383) (lf 138003608223776) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162463) (lf 122052099178516) (lf 3162463) (lf 3162463))) (node (node (lf 90067113590792198824411146) (lf 1026906484061798428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458688525) (lf 918839884214009920) (lf 51132458688525) (lf 51132458688525)) (node (lf 958563) (lf 74768938336264) (lf 958563) (lf 958563)) (node (lf 864776899690758172) (lf 6494019608349008805910) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 1204357) (lf 12885426187) (lf 7674728322658879438870) (lf 1204357)) (node (lf 97318390292645) (lf 109963377180726) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1116998268758081600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 7010438362724686807048) (lf 991349) (lf 991349))) (node (node (lf 112711552868493) (lf 100064618741814) (lf 130855843004448) (lf 112711552868493)) (node (lf 135802505339063) (lf 15435874390) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1117009263874359380) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1071984263790657544) (lf 3293449) (lf 3293449))) (node (node (lf 100066162565254) (lf 136348502523990) (lf 7305793463174249873470) (lf 100066162565254)) (node (lf 140750441922736) (lf 9150593961442522431532) (lf 140750441922736) (lf 140750441922736)) (node (lf 1859683) (lf 1130507969470382092) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7674701295563557027852) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 1035933474257109050) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1130517867088445482) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457387) (lf 891817184522125332) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 891797393312579610) (lf 2483101701)) (node (lf 3288719399) (lf 14630469690) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1008916274808094792) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 747672307484590088) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 900825487650652224) (lf 8560145025396877279270) (lf 1302663)) (node (lf 16711622839) (lf 15301689444) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 136347495825494) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 130851279110156) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 1117018060974129252) (lf 1071967775276744774) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 100062672142390) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1130496975025029142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408201) (lf 882787994900283412) (lf 3408201) (lf 3408201))) (node (node (lf 10773348923200854310916) (lf 8043699236229295472668) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399365) (lf 7114244154) (lf 14027399365) (lf 14027399365)) (node (lf 1630361895557480490) (lf 1130511271360757822) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506553) (lf 130855843004436) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 918828891043889196) (lf 882802288551657504) (lf 188423)) (node (lf 62126769446959) (lf 12885819456) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 112157300277324) (lf 5839167571) (lf 5839167571)) (node (lf 1711431637323710524) (lf 1071947979906400264) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11879456909) (lf 954873077803057163) (lf 7674701315354766327856) (lf 11879456909)) (node (lf 4362575917) (lf 1026915279751823404) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1035953266137808996) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 7305604284502109274124) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 126454307012636) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907571875973) (lf 918834387058524214) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 1130512368456482842) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 999883785980035092) (lf 3424597) (lf 3424597))) (node (node (lf 127005875364007) (lf 85769423863836) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 136347495776314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958118) (lf 1130525566220091472) (lf 1958118) (lf 1958118)) (node (lf 3506559) (lf 999881586956828694) (lf 3506559) (lf 3506559)))) (node (node (node (lf 221195) (lf 1116987274916986924) (lf 936853181466918944) (lf 221195)) (node (lf 1466531) (lf 125358016593996) (lf 1466531) (lf 1466531)) (node (lf 120960574963908) (lf 112157703094348) (lf 120960574963908) (lf 120960574963908)) (node (lf 3162371) (lf 7305766411889671651336) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 116554004594699) (lf 936856486981271620) (lf 14161240211)) (node (lf 105565935485086) (lf 8486421102795223040044) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269373598) (lf 1130496974085505032) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260721) (lf 7010510422517748121612) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 819740899860201500) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 9150566945342316298294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 138004682539044) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 101166210138132) (lf 3440993) (lf 3440993))) (node (node (lf 95669055742090) (lf 100067101294636) (lf 95669055742090) (lf 95669055742090)) (node (lf 100344827939109294114947084) (lf 8412670166292385923136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974899) (lf 792708304429285384) (lf 974899) (lf 974899)) (node (lf 1035913685262712860) (lf 7674638250666331865110) (lf 1035913685262712860) (lf 1035913685262712860)))))) (node (node (node (node (node (lf 155653) (lf 11543085063) (lf 936849887629803542) (lf 155653)) (node (lf 33538393350187) (lf 116559775957036) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 1026926274868330560) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 909801896485748744) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 918834388870463542) (lf 909834881834975264) (lf 1400971)) (node (lf 12349489316) (lf 14227783764) (lf 12349489316) (lf 12349489316)) (node (lf 12618104422856248672278) (lf 116555749441620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3285391) (lf 7305793433487435923464) (lf 3285391) (lf 3285391))) (node (node (lf 10182981046450943836164) (lf 1117009264881107028) (lf 999907981276201030) (lf 10182981046450943836164)) (node (lf 35738356162593) (lf 9150539918246993887276) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051105) (lf 1130514566271811592) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 8191120057635816423436) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 109964519030918) (lf 1026920777712959542) (lf 109964519030918) (lf 109964519030918)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 936842186350477332) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335431) (lf 13691314252) (lf 7674755344256643710998) (lf 1335431)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 918844282260521032) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 8191029983444245594120) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 112155286781959) (lf 8191210142822503530532) (lf 7526974222789667537028)) (node (lf 105015642841239) (lf 125358956118106) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765561280206010400794) (lf 1117012562409111638) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260685) (lf 747674506507747340) (lf 3260685) (lf 3260685))) (node (node (lf 2214764553) (lf 119856096428122) (lf 7674737351848366751806) (lf 2214764553)) (node (lf 5033746499) (lf 1035922479812231212) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 137998775795732) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 8191264172823892541452) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 7527172387765978988572) (lf 11208532131) (lf 11208532131)) (node (lf 12101532530700077023300) (lf 981896874993221690) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136355080093924) (lf 1130507971886301232) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408241) (lf 891820483057057812) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483200005) (lf 1138800) (lf 828759098794573850) (lf 2483200005)) (node (lf 11879702699) (lf 917562) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 1035937872975020104) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307161204) (lf 891787497707929608) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1140957193) (lf 105562176667712) (lf 909828291207708714) (lf 1140957193)) (node (lf 34638576115755) (lf 136354877866086) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 9150593986731289870426) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 7010438364923710062604) (lf 3277083) (lf 3277083))) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 1071984267951407174) (lf 8043492070650799079562)) (node (lf 55531042086981) (lf 8043645207327418089526) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1130514567211335702) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375437) (lf 1044917583901540372) (lf 3375437) (lf 3375437))) (node (node (lf 15369347237) (lf 954848888681562140) (lf 15369347237) (lf 15369347237)) (node (lf 15638077641) (lf 1035947767908483130) (lf 15638077641) (lf 15638077641)) (node (lf 7315742765) (lf 1130531062570352702) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 6272586621870053474326) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 94563771711499) (lf 1044931877552914464) (lf 1368199)) (node (lf 106114751783085) (lf 119860189937736) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 981896876067078220) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 1071950178929688584) (lf 2105565) (lf 2105565))) (node (node (lf 936845489248239752) (lf 109958276907019) (lf 8560181059691454447664) (lf 936845489248239752)) (node (lf 4362592315) (lf 864785693971841068) (lf 4362592315) (lf 4362592315)) (node (lf 6510338139) (lf 126451354255462) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 765688905285763084) (lf 3227943) (lf 3227943))) (node (node (lf 120956816408716) (lf 774704901707366428) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172896167502018) (lf 954863183674900534) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608643239) (lf 138000118136864) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 96760244731924) (lf 3490135) (lf 3490135))) (node (node (lf 8486322024707295297670) (lf 981870487788011548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 8043681241621995257920) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129722695761) (lf 630578715964833800) (lf 62129722695761) (lf 62129722695761)) (node (lf 10469212171) (lf 7010501420816051503126) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 548875) (lf 12214919222) (lf 7231979443291280621590) (lf 548875)) (node (lf 59926403964941) (lf 125355869110316) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 981890279399964736) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 130851010674696) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 100064886964278) (lf 909835981346619424) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 126458065109076) (lf 1499191) (lf 1499191)) (node (lf 16711852233) (lf 981901274516242516) (lf 16711852233) (lf 16711852233)) (node (lf 3482023) (lf 7674737322161552801800) (lf 3482023) (lf 3482023))) (node (node (lf 3691241495) (lf 123151745466379) (lf 1044946176573243466) (lf 3691241495)) (node (lf 1441187618913386528) (lf 1116987273641639980) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585320401457250336) (lf 138004682309640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440955) (lf 855785093665898508) (lf 3440955) (lf 3440955))) (node (node (lf 4362346525) (lf 981870486714007580) (lf 4362346525) (lf 4362346525)) (node (lf 126457193447558) (lf 100063075188790) (lf 126457193447558) (lf 126457193447558)) (node (lf 57731273498697) (lf 138004682555430) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359079) (lf 936845484885409812) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 704523) (lf 1071984264730181654) (lf 1597579)) (node (lf 792728653582860428) (lf 12214730806) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 981894675970048072) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 6125012661583527231496) (lf 974935) (lf 974935))) (node (node (lf 81605370723245044590002182) (lf 119852807700491) (lf 882806693175001126) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 136354072559706) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1117015860944044118) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 855760899175251980) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 123152416636939) (lf 1071971073274806334) (lf 1269787)) (node (lf 15235326147) (lf 900819985864540214) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 138000118136852) (lf 15504007331) (lf 15504007331)) (node (lf 3293509) (lf 1071978766500872204) (lf 3293509) (lf 3293509))) (node (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1117004865827602490) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080077512) (lf 1130525564072607792) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391859) (lf 1044943972181000212) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 101166210138144) (lf 11074084997)) (node (lf 11745452199) (lf 116561118134336) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1117002666804641864) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712016057) (lf 1044909887320227848) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214731785) (lf 1008911876090232843) (lf 8560226092389193351210) (lf 2214731785)) (node (lf 11584834534455804051482) (lf 7822239236948668891180) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305051) (lf 1117012562409242714) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 1071939184081682444) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 109961632350236) (lf 1071984269562019934) (lf 1286173)) (node (lf 117111747289283) (lf 9150449851752004452406) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062977070778040516) (lf 1130494776270176282) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178833) (lf 765696601867108372) (lf 3178833) (lf 3178833))) (node (node (lf 56628003266595) (lf 954848890023739420) (lf 56628003266595) (lf 56628003266595)) (node (lf 8560226109437932765320) (lf 123152416636986) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693645) (lf 138004682801220) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 747680004065984534) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79174032212100) (lf 1008900880973791243) (lf 114361557975072) (lf 79174032212100)) (node (lf 97318457409680) (lf 13422641224) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262509879364) (lf 1008918474234003532) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 25636552766) (lf 891813890416492552) (lf 25636552766) (lf 25636552766))) (node (node (lf 3422740499) (lf 1008918476045942860) (lf 1071984266475012144) (lf 3422740499)) (node (lf 4228309023) (lf 8412616112101741101100) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 1130480481410842632) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 882782497342226444) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1035927976699150390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 138001997414432) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 108856349032468) (lf 3473755) (lf 3473755))) (node (node (lf 32438747488291) (lf 1008892085552283676) (lf 32438747488291) (lf 32438747488291)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527921200) (lf 8559919828922833928200) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 819740903416971292) (lf 7010510428015306260502) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 77978150488493595035746308) (lf 475147) (lf 8560145016600784257046) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 136350985551916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1026926275673751616) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763))) (node (node (lf 86321394720901) (lf 1008906381418037302) (lf 936859778536783904) (lf 86321394720901)) (node (lf 101717107957927) (lf 14630469718) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644735176) (lf 1026937270387376212) (lf 16644735176) (lf 16644735176)) (node (lf 3178761) (lf 8191291192222633558024) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 9329000534) (lf 1044957171689521246) (lf 819742003734659206)) (node (lf 106115624272048) (lf 981879284283686956) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305041) (lf 1130494775330652172) (lf 15101305041) (lf 15101305041)) (node (lf 3277119) (lf 1044936278015803404) (lf 3277119) (lf 3277119))) (node (node (lf 6510092321) (lf 1116978477548388380) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 105558888153146) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 1130511270018580522) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 108863999754260) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 15301927012) (lf 101165404782618) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 13690830906) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843434569) (lf 1117002666804428872) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 7674539163777948139528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 9060614202) (lf 130854233096230) (lf 1433745)) (node (lf 9076653869361651826838) (lf 15033303136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 1117019159478976598) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 936825693675880460) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1117015862219309152) (lf 7674737355146901635140) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 981884780365168694) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1130488178931875862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 792716001010696212) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 116555749425210) (lf 15638012103) (lf 15638012103)) (node (lf 1630362445917470762) (lf 138002266783818) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3424633) (lf 1044946171204288532) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 94561892663307) (lf 130853292556320) (lf 13221798021)) (node (lf 16040452263) (lf 125357211287616) (lf 16040452263) (lf 16040452263)) (node (lf 123159329734800) (lf 954875278705459276) (lf 123159329734800) (lf 123159329734800)) (node (lf 893021) (lf 7674593206973476683784) (lf 893021) (lf 893021))) (node (node (lf 5436088337) (lf 105562445267008) (lf 130854233178160) (lf 5436088337)) (node (lf 4362575931) (lf 900814488306401324) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 123152819372128) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 828747003226963980) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 119857237147676) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 8265060179407863906358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070777794724) (lf 138001058578458) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342673) (lf 882790193923571732) (lf 3342673) (lf 3342673))) (node (node (lf 10847144912193109417990) (lf 1008892084881113116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 125351842578490) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1130517869235929162) (lf 15906676909) (lf 15906676909)) (node (lf 3408255) (lf 882787994900365334) (lf 3408255) (lf 3408255)))) (node (node (node (lf 109960827576454) (lf 94567328989228) (lf 882809985133166624) (lf 109960827576454)) (node (lf 3959873587) (lf 13690912844) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509764628) (lf 9150611993433217990732) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018049) (lf 1044936277747367944) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013723795) (lf 1117004866834595916) (lf 999903583229689918) (lf 12013723795)) (node (lf 864796144030826654) (lf 9150485875051465343020) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 1130488177992351752) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178801) (lf 1044912086343483404) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 7379517370382741323804) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 8412697182392592056374) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 16846274592) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 127550328406036) (lf 3318163) (lf 3318163))) (node (node (lf 90068884532267569981440010) (lf 9150611967044938924060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140421) (lf 918839884616663104) (lf 51132727140421) (lf 51132727140421)) (node (lf 958547) (lf 738665108095533064) (lf 958547) (lf 958547)) (node (lf 85767678558219) (lf 8560054944608236683286) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1335429) (lf 12886040640) (lf 8560172038198548529174) (lf 1335429)) (node (lf 97318390292621) (lf 112162400469046) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1116998268758130752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 7231799291609604079624) (lf 958565) (lf 958565))) (node (node (lf 95118293049477) (lf 100063074762763) (lf 1044957166320730144) (lf 95118293049477)) (node (lf 101717107859607) (lf 868438) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1026940568519524438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 675616911396077580) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 1008926169741606923) (lf 7674728344649111994430) (lf 819742003734659206)) (node (lf 140750441873584) (lf 1026915280154820652) (lf 140750441873584) (lf 140750441873584)) (node (lf 6913040483) (lf 1130514566540247052) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 8560145011103226118156) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 105560230330426) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 1130525563669954602) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506539) (lf 909831583300042772) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 1106026) (lf 936833390257373210) (lf 4630585349)) (node (lf 4228259887) (lf 15033172026) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 8486529204579442917448) (lf 62128917192777) (lf 62128917192777)) (node (lf 136356019617974) (lf 792708304429383688) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1433735) (lf 918839882200645643) (lf 1071961176059396134) (lf 1433735)) (node (lf 136902151184567) (lf 15301738596) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 8412724223781565628506) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 5682272791614206427148) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769747) (lf 9060614250) (lf 8191291226307494019142) (lf 87421711769747)) (node (lf 55531042021443) (lf 1116992771199549494) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304034852) (lf 1130500273559961622) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457353) (lf 891795194289242132) (lf 3457353) (lf 3457353))) (node (node (lf 11611185315) (lf 8265060165114212745244) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035269) (lf 7516897338) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1130512370872401982) (lf 1941613) (lf 1941613)) (node (lf 3539321) (lf 1044957166320730132) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 918828891312324652) (lf 891809487940616224) (lf 319495)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 112157702930508) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 7010528434717234380808) (lf 2105595) (lf 2105595))) (node (node (lf 14026940557) (lf 109960223178824) (lf 8191210149419573297200) (lf 14026940557)) (node (lf 4362575901) (lf 1116987273641410604) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 9150621013826612281444) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 7453178237092054122508) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 10469851164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377247941) (lf 9150503894947532996662) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 1130514567479771162) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490133) (lf 1044919782924828692) (lf 3490133) (lf 3490133))) (node (node (lf 819750800901554310) (lf 1116978477548617756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 136347495825466) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902830) (lf 138004682899536) (lf 16040902830) (lf 16040902830)) (node (lf 3539327) (lf 1044917583901622294) (lf 3539327) (lf 3539327)))) (node (node (node (lf 352267) (lf 100059450884107) (lf 999903577189629984) (lf 352267)) (node (lf 1466515) (lf 126457528238156) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 1117004865827848268) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 7674701293364533772296) (lf 3187075) (lf 3187075))) (node (node (lf 945853788618670227) (lf 1008922873824018516) (lf 1044942878038360132) (lf 945853788618670227)) (node (lf 864796144030826654) (lf 918828889097732140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15034212510) (lf 1130500272620437512) (lf 15034212510) (lf 15034212510)) (node (lf 3309873) (lf 7453232280287582666764) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 8412535038512355262492) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 8412724203990356328502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1130496976098770982) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 855775192826560532) (lf 3490145) (lf 3490145))) (node (node (lf 94569476931722) (lf 11543199788) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939107644646129676) (lf 954868681233039424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 101164196724744) (lf 811091) (lf 811091)) (node (lf 85769020735499) (lf 8560081966206000955414) (lf 85769020735499) (lf 85769020735499)))))) (node (node (node (node (node (lf 286725) (lf 11543830572) (lf 999900282413105174) (lf 286725)) (node (lf 26941055131661) (lf 11543429164) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1116998268757917760) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 936823494652624904) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 954863185621057590) (lf 936856480001851424) (lf 1663115)) (node (lf 1507506) (lf 119860995244116) (lf 1507506) (lf 1507506)) (node (lf 12618104419007622332438) (lf 1117009263874195540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 7674728314962298044424) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1117009265149542484) (lf 1044943977549987910) (lf 1237015)) (node (lf 1441187619047702576) (lf 981879282807259180) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332689952801) (lf 1130517864806744072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 1071950179198124044) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 864776894657544220) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 1026920778115612726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1130514568285077542) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 855780690384781332) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597575) (lf 14228185172) (lf 8560199059796312801302) (lf 1597575)) (node (lf 130304007577765) (lf 125356540198966) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 9150503904843137646664) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 8559964864919107715080) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 112155286781963) (lf 1071961175925178404) (lf 7527046280383705464964)) (node (lf 100617327796375) (lf 126458467762266) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 1026943867054456918) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 765688905285664780) (lf 3293453) (lf 3293453))) (node (node (lf 153933775552532) (lf 119854284357643) (lf 8560181067388035842110) (lf 153933775552532)) (node (lf 13356277955) (lf 94565517049900) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 137999044263956) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 8560199054298754662412) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 7822320292945868685340) (lf 11476967587) (lf 11476967587)) (node (lf 12101532530700077006856) (lf 1026932871938015290) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542600) (lf 1130512369932877872) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 909835981346619412) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 16643981319) (lf 936849887898239002) (lf 4630683653)) (node (lf 11879702695) (lf 16643981370) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 9150620998433449492552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303956299961) (lf 909801896485847048) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731789) (lf 105558888153099) (lf 936849888971980842) (lf 2214731789)) (node (lf 34638576050203) (lf 917610) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 9150612001129799385178) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 7231799293808627335180) (lf 3293467) (lf 3293467))) (node (node (lf 981871590655615114) (lf 100066027552796) (lf 1071978770661621834) (lf 981871590655615114)) (node (lf 97926681079912863791333380) (lf 8412580088802280210486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 1130525562327777302) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391821) (lf 84664543035412) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565637) (lf 8043735265026314502172) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399305) (lf 119853881704506) (lf 14027399305) (lf 14027399305)) (node (lf 7584194661) (lf 138004682752062) (lf 7584194661) (lf 7584194661)) (node (lf 3416479) (lf 828747003898052630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 94567328825388) (lf 104465953177632) (lf 1630343)) (node (lf 106114751766673) (lf 123158724870216) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 981896876469731404) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 8560081958509419560968) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 112159246434380) (lf 8191291214212866113584) (lf 1204243)) (node (lf 4362592311) (lf 9150449846254446313516) (lf 4362592311) (lf 4362592311)) (node (lf 53332690001999) (lf 1117019159479058534) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 792710503452639244) (lf 3309863) (lf 3309863))) (node (node (lf 14765236364) (lf 7084324429206577840156) (lf 14765236364) (lf 14765236364)) (node (lf 7822338331541218279556) (lf 954863184077553718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777095) (lf 138000520839200) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 12348293140) (lf 3359067) (lf 3359067))) (node (node (lf 1400875) (lf 981870488190664732) (lf 1400875) (lf 1400875)) (node (lf 119860392116362) (lf 8412616123096857378880) (lf 119860392116362) (lf 119860392116362)) (node (lf 62129722695729) (lf 5682227753418909384712) (lf 62129722695729) (lf 62129722695729)) (node (lf 10470121500) (lf 7674584207470803320854) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 286739) (lf 12214255627) (lf 7305766419586253045782) (lf 286739)) (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 9150566950839874437184) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 5682272789415183171592) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 981884780365135883) (lf 936857579513495584) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 14227947604) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950537) (lf 9150566961834990714964) (lf 16711950537) (lf 16711950537)) (node (lf 3514795) (lf 8191246156226359771144) (lf 3514795) (lf 3514795))) (node (node (lf 5838725143) (lf 125351037157387) (lf 999913478834339920) (lf 5838725143)) (node (lf 106115691389105) (lf 8265123224305089069100) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401323032608) (lf 137998104690700) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3473723) (lf 891813890684928012) (lf 3473723) (lf 3473723))) (node (node (lf 6509830173) (lf 1026906483658801180) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 1116992771199991862) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1130500274902138922) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408231) (lf 1044931877552914452) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335443) (lf 14630838362) (lf 738675003700281370) (lf 1335443)) (node (lf 1062946280693907620) (lf 136351656640566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1008916274136924232) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 828747002958528520) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 119856096297018) (lf 891813892429758502) (lf 1187979)) (node (lf 9076653869361651925158) (lf 125359358771296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 125351439925334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 882782497342128140) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 123154631311456) (lf 8560289153779092930622) (lf 50031738724379)) (node (lf 13624729795) (lf 918834384642457654) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 16845832212) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342661) (lf 693636807732150292) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 8412616103305648078876) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 116554004594746) (lf 14027399367) (lf 14027399367)) (node (lf 59930565173323) (lf 138004682637360) (lf 59930565173323) (lf 59930565173323)) (node (lf 3252619) (lf 130855171833876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 819749693805658123) (lf 999890383049900064) (lf 13221568645)) (node (lf 12819226795) (lf 12885606464) (lf 12819226795) (lf 12819226795)) (node (lf 123159329734856) (lf 8043735291414593568844) (lf 123159329734856) (lf 123159329734856)) (node (lf 1153058410315186360) (lf 828753600028393480) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3288473609) (lf 1026926274868150283) (lf 855785096081817648) (lf 3288473609)) (node (lf 11584834534455803985946) (lf 8412535047308448284716) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832853205) (lf 1026943867457142880) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 6051225687487578062860) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 112160655638556) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 900819988146356278) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040484) (lf 765696606900404250) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211601) (lf 792718200033984532) (lf 3211601) (lf 3211601))) (node (node (lf 56628540137507) (lf 954848890426392604) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 123152819290170) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1130517868967493702) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 792716001010778134) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900799099506311300) (lf 1008900883859898412) (lf 122058139484192) (lf 900799099506311300)) (node (lf 105564995960976) (lf 13422690376) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308438262509879316) (lf 9150593979034708475980) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 210014640521278) (lf 909828288926007304) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5570224147) (lf 112157300195339) (lf 882809992917844030) (lf 5570224147)) (node (lf 96111964126363120197550110) (lf 8486403088396713525292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087631) (lf 74774642589704) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 891789696731185164) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 9150359765465805717532) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 100062672371766) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 138002265882656) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 111055640723476) (lf 3490139) (lf 3490139))) (node (node (lf 58827831894059) (lf 1008892085954936860) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458688581) (lf 8043699256020504772672) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312604388730732592) (lf 675614712372822024) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 85765799510027) (lf 8191102048734865047574) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1106053) (lf 1138746) (lf 7305793441184017317910) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 12214288438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 9150611986836148224064) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 6493929528659879837704) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 1044946171204288544) (lf 95118293082253)) (node (lf 105015777091751) (lf 15033172054) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644833480) (lf 9150611997831264501844) (lf 16644833480) (lf 16644833480)) (node (lf 3211529) (lf 8560226073697495678984) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 9060614230) (lf 130856783380574) (lf 86871553228934)) (node (lf 1153027620231119024) (lf 8412724198492798189612) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821457) (lf 1130496974353940492) (lf 17248821457) (lf 17248821457)) (node (lf 3309887) (lf 7231979437793722482700) (lf 3309887) (lf 3309887))) (node (node (lf 87046201075363972919820304) (lf 7379562406379015110684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874311) (lf 981890277923356730) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 1130512369530224682) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391851) (lf 114361557975060) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1089541) (lf 15301959780) (lf 855768595756744730) (lf 1089541)) (node (lf 1433647) (lf 14227767354) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 8265123239698251857992) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 8191047997842755108872) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 7516667915) (lf 7231979452087373643814) (lf 1302667)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 7517061206) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 999876089398591500) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 125351439925259) (lf 8560181070686570725444) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1026920777309962294) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 137998775877654) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 101165136265236) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1117009263874179130) (lf 13490512009) (lf 13490512009)) (node (lf 1630362445917274154) (lf 138003608961118) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3449251) (lf 130855440302100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 864785690750451723) (lf 101166881308704) (lf 1105927)) (node (lf 16040583343) (lf 126456722931776) (lf 16040583343) (lf 16040583343)) (node (lf 123159329702032) (lf 9150539935839179931724) (lf 123159329702032) (lf 123159329702032)) (node (lf 892989) (lf 8191102041038283653128) (lf 892989) (lf 892989))) (node (node (lf 5436219409) (lf 105562176880704) (lf 7231979457584931782704) (lf 5436219409)) (node (lf 4094124077) (lf 981879282807029804) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 1117015860944175200) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 7010456379322219577356) (lf 3244321) (lf 3244321))) (node (node (lf 33537319477261) (lf 123155772080156) (lf 33537319477261) (lf 33537319477261)) (node (lf 125908377215173) (lf 8412634131997808754742) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1130507970409906202) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 891797393312530452) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952352403462) (lf 1026906483659030556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1117018059967332410) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130525565817438282) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 891795194289324054) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1138699) (lf 94565516541963) (lf 891817184522125344) (lf 1138699)) (node (lf 11289668611578869858322) (lf 119860458373196) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14295916741) (lf 1035940071595622476) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 130854232850440) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 1044939579503476798) (lf 14161207443)) (node (lf 105565935550638) (lf 8043699245025388494892) (lf 105565935550638) (lf 105565935550638)) (node (lf 15034212570) (lf 137997836353544) (lf 15034212570) (lf 15034212570)) (node (lf 3211569) (lf 7453223273088327909388) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 7527091322972686172188) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 8486484158687564480566) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1130494776941264932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 855774093314916372) (lf 3375457) (lf 3375457))) (node (node (lf 783720904639398026) (lf 85769424027676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162629) (lf 9150503900445091135552) (lf 59928820162629) (lf 59928820162629)) (node (lf 974947) (lf 747672307484491784) (lf 974947) (lf 974947)) (node (lf 981870486713761803) (lf 1071950179869212694) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 7674737329858134196246) (lf 1597573)) (node (lf 130304007577771) (lf 116560447045686) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 7822338331533634011208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 7305586267904576503816) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 105562176487482) (lf 7010510435711887654948) (lf 112710479093893)) (node (lf 135802102669479) (lf 917590) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 1035947767908483158) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178765) (lf 693631310173995020) (lf 3178765) (lf 3178765))) (node (node (lf 2214780949) (lf 1008926172627337306) (lf 8191237178713918963774) (lf 2214780949)) (node (lf 1597507) (lf 1026915280557473836) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 999876090942701580) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 7453367388276404027404) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 864776897476165660) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 105560632983610) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 1130531061228175402) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539307) (lf 936853181466918932) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409392645) (lf 868363) (lf 999883785980084250) (lf 1409392645)) (node (lf 3154468903) (lf 15301640250) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 1026930673317609544) (lf 62127843385361) (lf 62127843385361)) (node (lf 2039929) (lf 101164196823048) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 918839886428602432) (lf 1071978768245702694) (lf 1433759)) (node (lf 16711688377) (lf 136354743648356) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 8486511200076538052698) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 6051207673089068548108) (lf 3522841) (lf 3522841))) (node (node (lf 120407194837147) (lf 7517061131) (lf 8560226107782356140102) (lf 120407194837147)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 138001058545686) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 909809593067159572) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 918820093004709916) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 136347495612474) (lf 15638012101) (lf 15638012101)) (node (lf 7584194667) (lf 1130514569895690302) (lf 7584194667) (lf 7584194667)) (node (lf 3187075) (lf 130856782643220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 909823886718533664) (lf 581639)) (node (lf 11215908654132681342992) (lf 112163608428616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 1117004865827684428) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 7305676339897124077576) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 1008916276754251848) (lf 8560145030894435418160) (lf 11879456905)) (node (lf 4094009373) (lf 7379562415175108132908) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 125351842627684) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 7674539165976971395084) (lf 3309861) (lf 3309861))) (node (node (lf 10537353356) (lf 10469900316) (lf 10537353356) (lf 10537353356)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238713586335814) (lf 1130525562596212762) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3359063) (lf 90162369658900) (lf 3359063) (lf 3359063))) (node (node (lf 1035923583015338118) (lf 8265123215508996046876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 7527172407557188288576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958062) (lf 130856782831710) (lf 1958062) (lf 1958062)) (node (lf 1105931) (lf 130851950297110) (lf 1105931) (lf 1105931)))) (node (node (node (lf 614411) (lf 864791193073483830) (lf 1044939574134423584) (lf 614411)) (node (lf 12282388643) (lf 13691076684) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1117004865827897420) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 8191210127429340741640) (lf 3195139) (lf 3195139))) (node (node (lf 5704425491) (lf 1035944471588290644) (lf 130855038550084) (lf 5704425491)) (node (lf 105015575691422) (lf 918828889500385324) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967062686) (lf 138001058430984) (lf 14967062686) (lf 14967062686)) (node (lf 3195187) (lf 7010528436916257636364) (lf 3195187) (lf 3195187))) (node (node (lf 10671579287) (lf 8486322014807327686684) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 1008906379203444790) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 1130500274633703462) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3514795) (lf 891803990382395412) (lf 3514795) (lf 3514795))) (node (node (lf 95668988559498) (lf 105564659515436) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939109294114897932) (lf 954868681635692608) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811059) (lf 855758700151996424) (lf 811059) (lf 811059)) (node (lf 85771235967004) (lf 855785094336987158) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 548869) (lf 11543085067) (lf 1044936278686892054) (lf 548869)) (node (lf 33538124898341) (lf 119858310889516) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 8265123235300205346880) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023635) (lf 999873890375335944) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 954863185889493046) (lf 999906875724562464) (lf 1155085)) (node (lf 1458340) (lf 123159530176596) (lf 1458340) (lf 1458340)) (node (lf 15101239497) (lf 8412697198885266473044) (lf 15101239497) (lf 15101239497)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935))) (node (node (lf 3691175955) (lf 119855827861590) (lf 130855172767814) (lf 3691175955)) (node (lf 1441187619047702560) (lf 1008900880974135340) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1585320401457348688) (lf 1130525561388253192) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 7010555458514021908492) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 900805692213379100) (lf 14966841503) (lf 14966841503)) (node (lf 1035937878814244998) (lf 9150611981338590085174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 1130517866820010022) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 882802288551657492) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 14227767307) (lf 8560226081394077073430) (lf 1204363)) (node (lf 130304007577741) (lf 126456051843126) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 8043735289215570313288) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 1071939183813246984) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980775231620) (lf 5771837451) (lf 7010555472807673069606) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 14630600794) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1035951066443415638) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 792710503452540940) (lf 3326221) (lf 3326221))) (node (node (lf 153933104447496) (lf 1117012563684425818) (lf 1071965575716585534) (lf 153933104447496)) (node (lf 13624713411) (lf 1116987273641803820) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 16844587028) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 1071967771384430604) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 900805693153017884) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 112157300195386) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 1130514568956166192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 936857579513495572) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 16644104312) (lf 999900282681540634) (lf 4630814725)) (node (lf 12819243183) (lf 109964048269376) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 109958679838792) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130745) (lf 936823494652723208) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473613) (lf 981890277923356683) (lf 8191210146121038413866) (lf 3288473613)) (node (lf 32439015923739) (lf 16643981418) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 1035947768579670106) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 7453160222693544607756) (lf 3375389) (lf 3375389))) (node (node (lf 981870491076804746) (lf 10469457948) (lf 8560289163674697580624) (lf 981870491076804746)) (node (lf 117111478853827) (lf 8486367065097252634678) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108474179749) (lf 138004682424342) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 738675003700232212) (lf 3457357) (lf 3457357))) (node (node (lf 15369281669) (lf 8265096193911231774748) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 119854284357690) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194637) (lf 1130517868833275972) (lf 7584194637) (lf 7584194637)) (node (lf 3441021) (lf 7010456384819777716246) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4899020805) (lf 981879286095626284) (lf 107764488110112) (lf 4899020805)) (node (lf 864788446912544912) (lf 125357748158536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 140754267504860) (lf 855785093397463048) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1812111379) (lf 112155958018059) (lf 8560226095687728234544) (lf 1812111379)) (node (lf 4228341815) (lf 7527172396562072010796) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 136347495825514) (lf 6510338135) (lf 6510338135)) (node (lf 3195179) (lf 101164465258508) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 7379472334386467536924) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 9150539923744552026166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 16845832224) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 104457765650452) (lf 3391835) (lf 3391835))) (node (node (lf 32438747504683) (lf 9150566931048665137180) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 900825485704495168) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 630578716770140168) (lf 62129454063665) (lf 62129454063665)) (node (lf 774704907143184412) (lf 8560027923010472411158) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548883) (lf 12214951990) (lf 7674701301061115166742) (lf 548883)) (node (lf 26941055082509) (lf 11543593004) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8412724209487914467392) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 675614713043927048) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 981884783653765174) (lf 999907975236206624) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 14227996756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034122440) (lf 1008922871877861460) (lf 15034122440) (lf 15034122440)) (node (lf 3547567) (lf 8560181037701221892104) (lf 3547567) (lf 3547567))) (node (node (lf 5838921751) (lf 126452897726550) (lf 1044949475108126800) (lf 5838921751)) (node (lf 141300197744825) (lf 8486484153190006341676) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321425) (lf 1130488178260787212) (lf 15101321425) (lf 15101321425)) (node (lf 3506491) (lf 936849886958714892) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293661) (lf 85769020981276) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 900825483422728250) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 101166479220778) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424615) (lf 130853695258644) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597587) (lf 15033491552) (lf 747682203089240090) (lf 1597587)) (node (lf 1062946280693907596) (lf 12885426234) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 1035937872303800392) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 7010456377123196321800) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 7114014731) (lf 936849888703545382) (lf 1187975)) (node (lf 9076653869361651925142) (lf 126458870415456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 125351842578518) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 891789696731086860) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 123154362925152) (lf 1071978769856315454) (lf 50031738740763)) (node (lf 14161600707) (lf 954863182198292534) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 138001460477972) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 82465519747092) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 900805694495195164) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035271) (lf 1026937269984591930) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930565173291) (lf 104465953628222) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375481) (lf 936859778536783892) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 936842186350477344) (lf 11074117765)) (node (lf 16040452267) (lf 119859653066816) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 8265096220299510841420) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 7231871349203642138632) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 105562176831552) (lf 891813893100847152) (lf 5435957257)) (node (lf 11584825526706189451290) (lf 9150404810258172526636) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853197) (lf 1026943867859796064) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 6125012663782550487052) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 7822338321638029361206) (lf 125908377182403) (lf 125908377182403)) (node (lf 1044961022799544484) (lf 1130496975293464602) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244369) (lf 101165404733460) (lf 3244369) (lf 3244369))) (node (node (lf 10846928735012479320070) (lf 9150539909450900865052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081294923) (lf 1117015860944044090) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315497005) (lf 1130525565549002822) (lf 7315497005) (lf 7315497005)) (node (lf 3359103) (lf 101165136347158) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900799099506311300) (lf 1035922481624170540) (lf 127555697704992) (lf 900799099506311300)) (node (lf 105564995944592) (lf 136352864600136) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308434414017740820) (lf 1026932872340865100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25636356158) (lf 936849886690279432) (lf 25636356158) (lf 25636356158))) (node (node (lf 3422773267) (lf 112159515033676) (lf 891817192172601406) (lf 3422773267)) (node (lf 106115691372719) (lf 900814490588217388) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087583) (lf 137997836255240) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 909804095509102604) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 819740897981153308) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 100063075024950) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 138002668584992) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539291) (lf 114354578259988) (lf 3539291) (lf 3539291))) (node (node (lf 58827831861283) (lf 9150593952646429409308) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 693629111150739464) (lf 974965) (lf 974965)) (node (lf 864776894657298443) (lf 8560036930209727168534) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 1138821) (lf 12886007872) (lf 7453367393773962166294) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 105565330604086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 105560633327680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1126035161941164210) (lf 828744803935240200) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112710479126669) (lf 100064887128118) (lf 1044949469739221024) (lf 112710479126669)) (node (lf 105015777091735) (lf 15301640278) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354475966664) (lf 116555749605460) (lf 136354475966664) (lf 136354475966664)) (node (lf 3227913) (lf 8560289124092278980616) (lf 3227913) (lf 3227913))) (node (node (lf 100065692762246) (lf 7516897291) (lf 130857454469224) (lf 100065692762246)) (node (lf 140750441922744) (lf 1008900882047959084) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 1130500272888872972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 7453340366678639755276) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 8043645193033766928412) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 1026926274868150330) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 1130514568553513002) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 882809985133166612) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 15436144742) (lf 882790193923620890) (lf 872488965)) (node (lf 3288719403) (lf 704570) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 9150566955237920948296) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 738665108095631368) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 136348770959418) (lf 7674701309857208188966) (lf 1433739)) (node (lf 12953526455) (lf 126459138850916) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 136347495776342) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 1044912086343385100) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 125351842578443) (lf 8560226106682844512324) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 1035927976698921014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678058756990325784612) (lf 1130494776001740822) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342663) (lf 855766396733407252) (lf 3342663) (lf 3342663))) (node (node (lf 1315075282931302404) (lf 918820091662532636) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 128106595147913) (lf 125351037157434) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355929156955920744490) (lf 16846274744) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473785) (lf 1044949469739221012) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 864785695783780396) (lf 855780690384781344) (lf 73735)) (node (lf 1450033) (lf 12885770304) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1026932871938097228) (lf 1728595) (lf 1728595)) (node (lf 761917) (lf 8560036922513145774088) (lf 761917) (lf 761917))) (node (node (lf 9731940489) (lf 105560632983563) (lf 7305766433879904206896) (lf 9731940489)) (node (lf 4094124061) (lf 1008900880973905964) (lf 4094124061) (lf 4094124061)) (node (lf 15101304989) (lf 1035953265735155812) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 7231817308207136849932) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521677) (lf 125354795368476) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111478853765) (lf 918834386655871030) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 1130511268944838682) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 936833390257324052) (lf 3391829) (lf 3391829))) (node (node (lf 127005875298467) (lf 85769021210652) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 7517061178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307430383788) (lf 138004682850378) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473791) (lf 936831191234117654) (lf 3473791) (lf 3473791)))) (node (node (node (lf 106507) (lf 94567329038380) (lf 909831583300042784) (lf 106507)) (node (lf 1499315) (lf 123158993305676) (lf 1499315) (lf 1499315)) (node (lf 14832804037) (lf 1035940071998275660) (lf 14832804037) (lf 14832804037)) (node (lf 141303889002688) (lf 7231979435594699227144) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013756563) (lf 116557292945492) (lf 130854635896894) (lf 12013756563)) (node (lf 105565935550622) (lf 8412634126500250615852) (lf 105565935550622) (lf 105565935550622)) (node (lf 123160269373598) (lf 1130494775062216712) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 7822239228152575868956) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 981884781841825846) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 1130514568150859812) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 936838887815544852) (lf 3408225) (lf 3408225))) (node (node (lf 783720904639398026) (lf 1116978477548781596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 8043735284817523802176) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 765686706262409224) (lf 974931) (lf 974931)) (node (lf 1026906483658555403) (lf 7010555464011580047382) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1138823) (lf 13422362635) (lf 8191246163922941165590) (lf 1138823)) (node (lf 95119232770189) (lf 12214517814) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 7453160220494521352200) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 105557411708939) (lf 855785095276511268) (lf 112711552966797)) (node (lf 135802102669463) (lf 16643981398) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 119853881704534) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195149) (lf 76967961591820) (lf 3195149) (lf 3195149))) (node (node (lf 1543675913) (lf 1026940568519524363) (lf 8560172060188781084734) (lf 1543675913)) (node (lf 4765294659) (lf 9150611975841031946284) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 7453376395475658784780) (lf 3473729) (lf 3473729))) (node (node (lf 3422871587) (lf 864776897878818844) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 1116998268757737530) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 138004682588202) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 999903577189629972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 1138794) (lf 828753601236353050) (lf 2483134469)) (node (lf 4228243499) (lf 15435874362) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1026930673720262728) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 855758700152094728) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 783713206245867654) (lf 954868683179196480) (lf 855785095679164458) (lf 783713206245867654)) (node (lf 136352328261814) (lf 15435907174) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 1008926170412744794) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 9329049706) (lf 8560289158177139441734) (lf 120407060603027)) (node (lf 55530505183301) (lf 7822284278442500816950) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681061) (lf 1130507970141470742) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195211) (lf 936831191234035732) (lf 3195211) (lf 3195211))) (node (node (lf 15369281699) (lf 918820093407363100) (lf 15369281699) (lf 15369281699)) (node (lf 13490495625) (lf 1008926169741606970) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 1130517868430622782) (lf 7315742821) (lf 7315742821)) (node (lf 3219847) (lf 130857453813780) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 954857688331354156) (lf 936845484885409824) (lf 1122439)) (node (lf 11216124826914795126800) (lf 116561655005256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 8265123241897275113548) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 7453250292487068925960) (lf 2056413) (lf 2056413))) (node (node (lf 14026940553) (lf 1026930672914726923) (lf 1071961176730484784) (lf 14026940553)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1117018059967381604) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 1071941383104970764) (lf 3162407) (lf 3162407))) (node (node (lf 14765236378) (lf 136349911810076) (lf 14765236378) (lf 14765236378)) (node (lf 125907840311429) (lf 8412670160794827784246) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238713586335782) (lf 138004682457114) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3408215) (lf 91262015504404) (lf 3408215) (lf 3408215))) (node (node (lf 1035927981061849222) (lf 8412697168098940895260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112163810721930) (lf 7822320312737077985344) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040902830) (lf 138004683014238) (lf 16040902830) (lf 16040902830)) (node (lf 9060401163) (lf 6272631657866327261206) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1155211) (lf 864791188308672523) (lf 130854634897440) (lf 1155211)) (node (lf 12282388627) (lf 13691125836) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1026937269984608340) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 8560145008904202862600) (lf 3227907) (lf 3227907))) (node (node (lf 5704491029) (lf 116557561544788) (lf 909835988728627270) (lf 5704491029)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130507969201946632) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 7305676342096147333132) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 819740901202378780) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 1008906379606097974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 1130507971215212582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539297) (lf 936839987327189012) (lf 3539297) (lf 3539297))) (node (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 882780298318872584) (lf 679987) (lf 679987)) (node (lf 85769423388683) (lf 882806692101259286) (lf 85769423388683) (lf 85769423388683)))))))
set_option maxRecDepth 524288 in
private def p30559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc37dc7ad0d591a1634286fa9a63001c1bd46d780f201ec6a746c384a2018c14a81da85ef1e7c36141ed8cba07b4698807f05ee1b5c12891ad045a06ac0fe51ad8dae36dc186829505e91b5e8f98d8b1a6201fc36b91ff1b5a091c90291f505f20c348d680bea3eb07b4698821b1b3e08f403d805b030e377c8f180ab0d5a1a043718ce9051647d2902cd311ae61b5c0658d0b009246428fad1f505e947fe17b8d791b160664698807f03da07fc32e8257045a09340fe802d2402357c03c920523fe03446b95205849a34c403f81fd00461b5c8f180bf030e377a8ffc23900b602ac8f486ad05fe1a0417a86e30516073a17bcd3103da07fc10f82231b3e36b403d823723fe059c0c381831bbe351c6b991e300b2034405586ad0d021b8c17b8d8b23d233a417f828b05e90bde031825103460bdc0ed51ff9ae6481405d91ff1a1634c402786d700d5484e3de86dea40b34c40f68223009e1b5c32d82f9063648148c88d0a9a6335cc90981831a8e0474698521383da47bc12391f505f148463df86bea3df19741178233010609348f746d783da197405680b101660be413286d7045e08cc8f7c1a503f91b5e0f680b101660be41328dad05fe477405681ff0cb6193c04c80db01ae0f846ed8d730636342c6eb91ef052a015c03e8d8b04721b5a201c3e70c9e468420484031ba2372c6ed831f071e4834907c4fd1bbd1cbe3de872ea41b109402e817501561aa4356867b0d021d2c399843f09c20de2905c7bf0d5507b60f68db6961f196c58746f981561be436852098c9e481e0408144a35b183c301806100c60ac48d65205a40a060c901520585fa0a5c901c1211a8d48060bf91d8a3ff048c69841ed83da02ec90041eda3fe0adc0f6886f1b3e197c17c80b1016a05fc1338dad040208146bc8d21009e057c0505201a3fe0a5c6a381ed10de367c05982471b5a08041028d791a42013c698806b023e342a8ffc1ed10de367c17a91dd235a0c346b98dad040208146bc8d21009e34c403581231a1547f61f383d6a3eb0c346db486f810647d2341c40307c119be04283e483df1a1437241ed8c9e281c0f681871bbe13ac50241ed941e27ec40491f51b3e07b40f7886f141616fc28e8803100a201c3278a0723e60b7c34182f505f20a2c0598251048e362c6d681cf0dc61a04356866f0156031c0668d211a1647ee024806a8cdf478c1e9866f0b621f4c3cac7c50f291a0e6db82ff141e27ec40491f51b3e07b4401880723e60c346b986831b5947e614b8112a3ef1b9405586850d6147ae32791eaa3eb09340fc51f3a3de35ca8f8c3bf00e147be0b3864f02d205ac6af8d4723db02048f54ce9833a073a437c86f235a33a28f5c0f1029147a612e91e781561bcc37cc7bd0d511b5e32780d504ba1bcc33d86a90156108c21291de8d07193c068825d0de61be433d86830d521b5c05591e31bbe13e427f8195029647940a28d5ea3cb053469851e38c9e10b421591df9ba246846eb51ad817202ec17e4ce9a35a33a4305860305be477c1288a130e0a16142bd91e19422163450651df90de477417e81831a8e35cc8ef81211a15477e57c806aa3bb02c405982fca3b7068c0ed51ad90de0bd415e8db680e3017c038486f90de196c30191ad057219328d6c86f0c9636da3d2c5eb0d171a2c3d2486f90de284c2c282df15d92c3e05980dd06360be257cc65d0c16012c026855095db188433591610c7d21be32e860b0a96284c8ee8aed1bc21974305854b0c0616344378579075246b2576c64f15e221dc5928b1306a60d248ed8afc90df193c576886f16422c3c1a9834923b62be28eecde10b3228428edc3e307a2375a8ecc64f22cb02040a447058c42459217bc2951b6d0bd617b80bd05e91a3e3478704835f06b40d786168d1b1a343dc51d78986063428446918f5e1a443e791d58c4219b28e9c277050947460c384faa39f1dec3468721060d473632b8306a39718b433647198e3247263e886fea38f1d5c3e28776a38b186432151c3899e199a8e0c10f051d1b2636487598f6a1d6235dc68d0d751c3e3b6877d0e1d46fe3aa87658fa21d92344c6890e060a3a8dec48123771d543aec7d10eb946e626e809702c146de31991b5821e120a0fac24d03e946ce12581f6a36313642e8835b082d46be28387798f661ed43bc51ad8b3227fa8d5c61d08b211aa8d4c019005e0d928d3c05f01ba01aa8d2c05f079201c28d1c32d07b94686042832d07c9467e33885aaa33b1b7c3de86f2a33702c427c46b98f3e1ae28ccc6590f0a1ed43e341a7834e06a430b519780ca0e0a8cac64b092d464e26a841ca323017c03547718f7a1dc28c7c4d50841463602f83c700dd462e2ea8666a313017c1e0806ea30f10fc39791858f7a1d2a8c1c2490bbd0f7604283dca303340c24d8d06a2fb0214193917c870b01941d38325070945fe02f83b1070945f61ff83dca2f7196418287c30f8a1c6a8bcc1c7037e00ca8bbc4dd0ccd45d63e887c0a2e71864320853522e31ec43c1c7c50f0545be32c86f10f4e1f228b6c5d522d713543335169896e127a8b3c44b017d459632091638cd645863d7915f8fa21f3a8aec6190c4a190a8adc0f90285456630886070afe15e412981daa2af18648aac6270c85454e2308463006545462e18ac4a29f12dc270914d88ba127231fc6190c7d) (ReplayFast.packedGroup 6 0x4b3e3278dbb1b82468424d8dbca59b491424d8d9a87ab4a8c0f683d525463712962c3e707c10f5636c927525460f546cf4d33872601a21ead2a32592349c36c92750dae4b140b38057258e02ac35587bf0dce0b141ea81f103fe4b321ead2a325920b1469386d924ea1b5c962816700ae4b1c05586af0f3e1c4c1ea80b1017a02e40cb9275258e076c1458d3305d94b361ea92cb816202f413552c99a4e357a963c23f1b3d4b16951842d1bbe0614901d2031ae54b0e1f28d96973b14148c243d5973a02f42ee8dac83e708fc162800f002204e41ea81f2973b02f42ee8b9ca5830e6433dc0570cf52e765ce8d72a57f46846ea4b9d8db202f42ee81ed0cb60c645ce92bf24ea349c32e8dc51abe367c95b822d03461b6405e80b903b636dc14d9202a57f02f42ee8dc504b628bc05e85dd1a4e1b6493a9282973b1b6493a80bd0bba07b432d83191a4e4afc5ce92831b894afe1818dc4a57b37442148dd6a5771aa405552b98d0636f295bc303058a2b4295ad29b0476364236cc0bd0bba1b62959c6d71a9e4ac60ce91f6a3eb193c215842d23e94abe1628bbe8df7193c215842d1b7a46846dd46d98df6060c36c92ad9b1609046e246d9a55a1bec0c18d251a4e059c05e80b500ae357c6b98dc51bbe478c03c80ab0d521ef436c92af1b3e07f40fc8197034a07fc6bc8039036d4abe6938d5f00f2059c02b91e301561aac3df86bf016a193c16291e5026604dc00780030936375c8d083e107ca37441f38327244a372c69083930d0648346ed51ffa3fe3752956c0cb1ae547de8fb81d09a4b061437dc6fb017a34923d5c7c50f561802955c2e314292cc61728b30a5270b9494952a98c9e2d0c1738b94a54f17740f652a5858a0bb2951c0bd0bb90e0e1928382a54315542f0529f9b3e08646bc529d8cbe196c03d807700fa358c68a8d97248a1a0c23e85171b321414485529b847e08dc6d15291817a4a4294cc0bd0852373c6ef92978aea1782948c0cb2521495618182609a670bfc1364d279a6647ac92a81211a4d4a560908d708df7048494a41d38df6074a94ac0bd25214a4e32782e316654a462ee8d72a51f02c405e826ca51b0b9c44f4d33817a34ca945c1211ad14a2621580aaa50f091c92d520b802602ac905867c8dd71dcc3755283a506357a10cc1a504314a16030818502294a0e1628d9e8e531eb439447378e2e1cda940c30d04d949fe03f821b03f149f612485dca4f71dcc3625223a44602aa93cc6ab015546160558445230a1aa293bcd8d058a368a93ac0831aa549ce8f7830a8433020c10c81faa4ab047c92a46c383461b0a938c2c503e149be25b845d09c2127a3e7c0630f9d49b60bf824705f149ae03d81f08ecf18643b3526985a60b8c18252658fa61c263e28708a4ab048c69a52498ea61c5c35346a58dd61dcc352426781b2088c133522980fe03641119228a3df1ac438e46878d0e1d4a8edc1b5050d354e0d5824b03f934ce8f58d248c831904697c6590f621f143e14d2d803201240b281468df31be40ca4d258bba351a691c61923dd1a36346875a8f9f09148ed47b38ef214223b3c6210c811c1e3e986ff8f8a1d9a358c7b50f65194635880aa8c8735548f58d3e828b290432d814505be0b8c1738a5714520adc18b4145907e197c3278d2f0c8635248f5817f2402051469a8d270032059441d923b023e33d2321c7071a5e20ec41f865f0c9e1f3c69181230c860a5c6998cf102fe48040a280192491190e3e78a4114520bd4139862d051e1bfc38087d10f8a1ebc38482cb0ca2190c92a4d239a4647ac69247cf9a7a47ac6a947638ec61df43ec47079a5e193c553870705fe0bd46968a9b0c5613ac33687cf0fa21ebc8ae82b9158d47be321845b09721ec423687578f8a1d5a383cd2f14ae1c1c30782849a5b04746964707861a47bc932870724a947be520883b05aa0b5c507895b23de025404d806b0242499e08e8cee8e0f188430c87070fa21ebc32152659482495c15b8a289a5f35a46aa91eb1a7e04746974b4997360b9c1718b48a4c707cc37487ad0dc6498690b925f8aaa176292ec62b09ce19b292cc08124b1496e0bf82fca4b307ec0fc802d017a47628f5c17d23d5495e13982e70595495615e8ac6961f02c45875253a30233ca928c183052e0bf2927c0d72441343e92792511a1a0534687525182a6053c692524f9a4e35240a88d10a3f301840c191f8a49b07b4925c2550bb9492691d8164a46b48d469981691a69469602591a4a48f143c27c52458c9e365c8d08d94a4871eb4371524183060a5c91f46978f5a1a5a91fc061023148f63278d032342340291dc0d700d548e66c291a11b0546b602c80ab235a044291bc7d10e0d48d60b581711a9148ce3df869ea3cf479c12f51758c0219648ba87a8a46319b4917c65922ea1f3a916d15f0f0148ae06d9229809e028237dc6fb0dc5489e02d9216a44b05a40a780ab011a488e35487bd0d39488603f8049014101b6030806d243f197c02481628d0f02ac34386b28d031a04698c6ad015519ee05586a90d5a19ec34086930e6634c4034521d81560dec356921b8f5a1cca90cc05b00ba360a90bc19d03a11a0e03f864f0d054856191847d06fd481632784fca3d702048f551ffa342373a8facd592342356a8f9cac503d2290a8c6c04b23191ade3d686b6a35b)) (q (ReplayFast.packedGroup 6 0x4e416283e2825f193c68c812ea41b04ac0b492351ad20a9c17e4dd38c9e19ba6e7cd63026234426e4cd9f026234826e3c253252d371612285dc9b6b015c9644db39b06375a6cac50f1bb53616042864f07ca0c9c1ea84f907c20f3416f812b0cbe196c9228d93084a0e4c6cf8d990d0617742238d1502c209246b18319029e363418189949aa71ab43d686e31b3e020c6a98d8b05be4ab41ea8057253e090c0cc81fd039e008c016828b051a044c6a34d8384a617726bcc64f1a330f5427e46e988520f8a34ec23b048235f2201c0571b063654041824f03fa065c0e843e3a522365a098c24324fd04be0978ddf080604bc09883e30dae05d403c86e9048a361437482450d391ba66da823f1b661a768f1823f00ae02ac35687ad0e661aa43de874b0d3a193c8d08dd11b5a35e4042864f1a32081496286e89b670f546d991e300ae02ac35687ad0e661aa43de874b0c9e46846e88d791bb50f8e097813107c6021432783e5064e0c7411a91a123c605d403c80571b8a36d40554dc58d5a1eb439991e300ae37446e5839309d60de21f1c12f07c61b5a6d9c0850c9e36ca1f1c12f0262100c0ba8079058a0f8c6dac0c3019e34621f1cd8b033a08fc32791a1010a478c02b80ab0d521aac35687bd0f7e1eb4349874b0dce1ccc0f88db51b5a34cc10283271a4210241f14db58c9e46846e8808523c60f546bc8ddb1b6703846da83e49af3015c1cb80850c9e13ac2718379087e0c741f383e2880704bc20186d783da3712201c131080608d436b82431af2361606680cf1ba61a0c6d44d79825e193c09891a1010a0f9419391e302ea01e402b80ab0d521ef43498d3380ae37446e5803b1a651b5e0978d9e880704c409786d7257e100a36bc08507aa030406180cf0dae07f401180be880704bc16f92ad0262478c0ba807900ae02ac35487bd0d3a100a374c037011d100e042807907aa193c6cf81f903fa07fc01881a507c635e41f384030072023c69041318936375c097c07900ae193c09781311b0a02148d092d307ca373c6cd83271b9200ec1c98db31bb21a0c68f80c30bba08d412482531b563624102819d03e201a434b86e89b6701e402b80cf084a177411a82551b8205cc6a04d85826204bc03c80571baa177411a824904a609541278dab1b1237046cd80cd033a05cc6c083d324c5360602b8db28cf7108c02b83230cf51a0602b867b872e0dea098c131085e17741278253049208d405b849b02ea01e43278d8523420f8434183ff07ca0c746e38dd300ae17642aa86810cf6360a340c057085a1a046c04dd3819a030c68b4d8180ae1ccc371837b0726485c6c04dc7893605d403c80570dae49146c980c3006e10b46e34d85849e094c124823500ae365c6d38d85019a19ea6e6c0cd085a155c960467b833a17642aa84ed23ed04c62ee8255046a02dc24d864f02624b3c6de8dbf07c20f941f3831d253104c62ee8253049208d405b849b02ea01e432781311ba646841f083e507ce0c74193925f0cf5371e1c98d419a8202aa33dc17500f248346d48dcd1b8e033421683930cf548360ba807900ae033c21392992562360a6e9c0571ba636140678427033a36ce92f91f68263177412780bb093605d409846d9810607f401186d89aef081495b46d98cba020c0fc81fd017e069496b41319aee4912097c131025e07ae94a8d44825f04b4097807900ae07ac6d9842f0bba08d41248255049e1b646c886fb1b46030c01b82052446022a6dac025017d36ce0f580790cbe193c32e8db3010a0f841f283e7063a0c9c21080870bba08d412a86d9241a4b3a6d9c49b026235ac34fc1211ad907ae24d864f058a4b1c011801f004a02ec0fe92c2826304c40f58dc104aa49446da41eb858a4a446cd413180c24b1c098924b259d04c603092c7093604c4096812f00f2015c327842d259a36cc217924b0db236f40618037010a0f841f283e7063a0234350869f0f5a1efc33f86ab002607ac0554db389360184963865f0c9e19746d9808507c20f941f3831d064e108404385dd046a095494c86d89b6736f412a8db2a59b4a449258d909b6749446d952c7858a4b1c94892cca5af036c11952d38106093c0fe80310c9e0f92964c55523ed4b1e162812f1aef10b424d807900ae193c6bb842f2522365c6b186d7010a0f84065803707ce489495cc2350bb94a4612785dc9aef10b424d807907aa197c327865d1aee02141f083e507ce00c418e83270842021c94892990dae093c0fe529980f24836067839724194a4611a823b017e07f406c8d8c9aef015c6b68d971ba6032c0418d53049e07f41cb8d85034a09046bb80ab00723506356869700d1349e6ef847d1a8d346669086831bb51b666e08dbf1a32126c95c46d79b3634546cc849b0d06365a1ead2910db2349c05e83d50dae356494b92c89a4b351c6e280e9058a04e236bcd250db21b5c95180bd07aa07b496346d7a5461b641ea92991a82349c93a86d702ce015c05581ed0d561efc35f86d702ce479409b8d9f058a3712359c6b3015535ae6a2849b1a85350636c80bd25a606146a09297240535060c283d51ad604846a052c7a58e08fc6dd92971b894b1e93a8d911b2a4a5c96351e5a3ca35ca96ad2c71b894afe93a8d9ea53302f432785dd23c6373c94c92bea5a70f5495192d19bbe126c8efc64f23bd) (ReplayFast.packedGroup 6 0x1c06592988227044c36b864f025e478c00380cd0196359400380c30196373a089d27d000e03341ea864f025e033c08991e31b45001e00381ed2496001a08cc3031729001e00383d50c9e046437d84fd1b81046608c82c5025e193c51c41f3a5264aa208ccd53025e04646d6864f0cb61b5c18c8d730606293a08cc0072522364408c9245085635e46cd4119885a1ba46c28d9a822736a46c6824f0db1001e00381ed2496001e08986d70232044c399807900ae07cc6a9800724ea4ad405586ab0f7e1afc09792968233044c95f80068227360c003c73300f2015c1f192ad01561aac35687bf0f5a1afc37180070dae4ab46c5873300f204bc162813901ca193c45483d500ae33a414581131a49001e1dd81190e6601e402b83e3255a02ac35487bd0d26354c09783d50c9e001c6df8dbb1afe364403291a10db236f40598383070a36e401d8680870702ac35587bf0e7e182c30185550af647dc1d78d18800f0f8c6c583bb0e6601e402b83e3255a07cc097867b01060e0c20180bb0aaa07cc03c805701561aa43de869323be3744003868180d20e341c4467b87c6367a201c08301561aa43de86f303a647dc1458197252607ec0ff825c8707020c1c181f287771ccc03c805707c64ab405586ab0f7e1afc1dd92b1025e01e48f243bb87c6362c6a9811907c6376c39992ad07aa367c36c80b3025e04646ed836f00f2015c05586ab0f7e1cfc35487bd0d2607cc3278d951a66377c8be8dcd1bae378419183bb0d010e0e0fe838303f10f8e3998d5300f20f8c94d8403115a19ec6bf48ad80f2015c05586ab0f7e1b9c35f81f3025e193c16288ad027204dc006814b03e207fc10282011b02344a201c1190e6601e46a983e3253619ec6c343e387c64a446c843e388061ccc1f181f304764a449228d7b256e0e3403c805701561aac3df873f025e17742ec80b31b6a3466228801123f91cce0b981691ad10f8e1f187331aa64a6c0f9812f00f2015c32780ab0d561efc35f86e71a3235fc16288ad027204dc006814b03e207fc10282011a27344c9158d749a331ab43d686e300ae4982399c119025e193c8f18dbe87c704bc03c80570c9e100c94892b91b2205cc05592b70d560e341c987bf1b261afc39f917d1a3217741f180b30d030f5c1f38450880707cc08c8d871b3236fc1208083049e07f40fc81730707065c0ff8d3e83e749346a98dad1aa6368c0b992911a76363208cc119084a35e48ff4119880607b420181f307aa193c34084030dae349c0418403255a01e402b80ab0d521ef434981190e66374403291df1b16001c034838d073a0e0c6e5400780f2015c05586ab0f7e1cfc35f812f006a001c0018005006e0f5c09a8d3f1a420f9c0a581ff014d349e20192ad1a4d07ce93a92d50dae05cc03c805701561aac3df873f0dce1afc35487bd0d2649d40f94d3f80f2015c05586ad0f5a1b8c09791e9039e0a2c9494d2780f2015c05586ab0f7e1cfc37386bf0d521ef434981f388060464097812b0c9e477c6cf928303e64a9c5e3843707ad1cce6a98dad0807492c6c183d50c9e1a0408c873300f2100c6bf9291047219ec6c8440380f2015c08c8733047602ac35587bf0e7e1afc35487bd0d2604bc32785d908060b149538139178e003c00684371b6a0f5c91c4403823217642aa85dd049e01e402b80ab0d5a1eb43718403256e15941d08d9c8e67354c03c8da31b4a05cc9488dc71b1a35f434e867b833a360208cc67b03da0f5432786810cf61b5c33d811924ea4b5403c805701561aac3df86bf0d521ef434983971b3e0b1495341198cf601e402b92ad023248340554119a55a0e5c1ea864f0d521ab43de87ad0d261ccc371921709fa349c03083d500ae362c6938069000a073c14581188cf7492c6c183d50c9e19ec340c4fd0d0119ee1cb8d5300f20f5402b867b253602ac35486ab0d5a1ef43df87ad0d261afc39986e3254e0b146bf925119d201a42aa828b000e17841bc80bb021e046469f4d3b80f2015c6a9929b01561aac3df86bf03ca04bc1ea864f24ee22a409c80e501d234ea33dcd531b8a19ec34e82391afd19ee1cb807900ae02ac95b92d3049e19ea95bc0791af6497c9284dc59aa6368c6c692d3049e3712958c2c50dad4a9e097807900ae04e40018068a41b05cc36b4d3b822a34ea8f1c2c5147137166a9807900ae1a7433d80aa9aa7354c1228dc50bba478c9584dc59b8a354c122927500c604bc1ea85dd0dae367c327920ca46b02ac93f86aaa41b0b1445680bf01c2376a6e2cd53048a0f546e28173241937166e28d53048a4a9a6e2d2351b8a4ac61ea864f241d48d66a9927500f2015c6e292d501561b5c26f92349b8b37146a952af997e139c64f468182e605d46e0467ba5421ab43d687330d561efc35f867b0d0234646de4d539aa6091c953529987aa091c17c830d1acd074e0e980aaa4c708f46744d53a4c60f543278d5309fa49f48f18dde9b2b193c1ea8d9509f1354e0b9807900ae49f495680ab0d561efc35f8173025e01e46a99297858a47968f28136a52b1cc493fc7bf0e7d0f8604283e0a42f015c1cb9216a4c749f436b51ff8c9e109c21191fea4a3015c05586a90f7a1a4c034800523ed48d6217865b0cbe145c097864f1bbe35cc6a98505255d485e1bc831d0646374c6eb4d1982e604bc03c800f0646))) (q (q (ReplayFast.packedGroup 6 0x33da374c00719e91b9e0038cf08dcb001c67746e3800e33aa36fc00719e51b660038cfe8daf001c68446bf84aa02fa357c07901ce0534099411780c2045a356c7a70de11aae33a916a8d531754116469f84760344181825c8d3b19d48b646818166177a1c5c0650715196e3b987148bc349ec37243e389ce2c121e9c7170e81059e0fc806b048e0c3417c80b104d901b603b80c7041e00fc045406b80da01ac8f580ab800e33c49338cf480d7059c02f865f00d648ec05880aa83f3001c67e41678102197c3278d2c81570594904406d80da02ac6c18d5e82270ed42bc40ab80da044c0368db300da059c0fc80ab257e0b142f0806307a50e160d181c8815701b4055865b0632059c93a81f91b3e0b142f0838500c601ac32783d5816213f21c2c3e3070a0b146d58d7106060f522f0c65f0c9e1974024921f009a343c20f898b131e0f444c443d381be01aa0fccd8300d9059e6c183ba82330e5490e40ab80da49f41dd840301ba091493a80630cba09ac8fd823080db01b405581191abd02ae0b3806d1aaa352c34e8d511a9203440b68d5d23ea357c02d85dd0bb2093c2aa92b280db01b40b38dbd0dae35fc08c80aa83e7093c2f041f180be012c0374119a5464812055cd6902d201e46e0842b2522368c068805b047202ac35687ad0dc636446d1823900b64982036c06d1bae07c405e80b50cb6059c18c806d0232061434081f91ae607fc3078603056a07cc34e817300f236b418180d116920f4c6c5805b23d11a063078603056a196c18c869d1b5a35cc0f9817300f20c0c0688b4907a6351c02c80ab0d5e1e7c38981731b16367c14692a48233059c03681191b590f563278b950936377a0f8c06d1bae059c0368dad240a04660b3806d023203a41dd41198cb60c6432f81611ae60c0c3278ddf1a42126c0a7899680db4a44951816700da365c1628da70c9e196c18c8d6d060613f43278b951baa13ac5c9406d80da193c923811883d71abc05541198cb6059c18c811901d2197c32e822f02c207ac16281f107aa126c6b88d771a3d0f563278b9515aa0c0c1028d1083e3193c6b28d171b56053c24d898a83d7193c6c68d151ac6366c0a783030936265a08cc0070c9e33e467d8cf524a60b1408c406d80da35ec16281671afa193c32d83191ac20c0c5ca849b09fa3622074c04900be48ea036c16703d61a74327865b06320f5427e80d700b605cc03c83e3058a067434086ab0f7e1afc37381f103fe4884036814b026e04cc0748d6a8d031a046d48d6f1bb203449444681884602ac06a80d31ac901b602480d700fe197c32e9221014a01b41df841687c7196c32f85170c9e36346b18d9b1b320c0c24d8505180d0f5632d81670632197c327865d083a058427e865d045e197c327865b0a2e0f5416283e30936262c5d18bbf172a2b54044818f1a210f5632d865f0a2e363468a8d631b3636641f583030a0a2fba0f5c00719f20b1432784fd07a9059e0f581672546357a201c04b234d059e0f5840302ce1a041dd438589360e12340c0b10172182c301806b00e600741db857b0715100e95181ea87c7347c6b88dd9029e0fac4c443d58cb6197c28b80070c9e494c6838d0519ea14145df4167a4fa1b5c93e8dd702ce07ac93e8603016202e430783e3056a180c3058583000e197c3278d0b1b16351c6e883d5051a37842ab8b3716ea4a0c096813102c225f20b3d27d1bae07ac93e92ad0c06059c30783e3056a100c09886030c16160c95e8079000e197c327865d1a16362c6a38ddb1ba235cc941828d01d2034c59c8b33166e46b41e8855706ea2cb46f08b2b0782105a201d2bd2432197c32e841d1b16351c6ed8d210d020a341f582c516590f8e0f5927d017a02e405a818507760f8c2018d9e8d0301e46ed8dc9253e35cc1f580c9007e489233dc3b700dd100e33d81fc83d707ac041824303fa008c34083bb01ba100a33dc0dd0cf51a060f582430bb919ee0118403803601aa1c1d223011d07ae0f5927d1abe0e0c36b8dd70c1e180c15a8403058a193c599849b241d190e4b782e51309100e6c5828d1a8d0f960878d3c83d70e0c93e8d5f07ca0eec36b8d5f058a48141b780dd0c9e35cc9688385076201b40f5898b029e34821c2cddf0cbe196c1c243e587761b5c6eb80610c9e13f41f1c6030c16160c06e865f0cb637446ef849b07c60f541c2c5171bb6193c1628385177d0f8e32782c51786362c2ab8de087ab0f1c2d28af900dd0eee0038d0a870749f46cf41eb80920374030806e829309241364007a49a001a089cd830dad001e08980072516190a089c11303d6360c327808507aa05241c141eb87c6044c327808507aa07ac0a4c149005e0f920f5c69d0706193c8d0800707aa015c9698dd3005e0c9c8ec8d571aa235646a58d4f00760e4c06680690d261ef436f926082270eec6c183e3022647ac33d83d50c9e13f41f1811323d607ac69b811f1a5107ae1f1811323d6100c2ee824f0d3a1a7c2ec8681033a01ec6da842b03d51a7e695811f1a71044e34e800707aa193c6ad8d4b09fa001c9488d4f033a01f46a880cd022635748fa8d808d031a7c6a1467b82ee05b469a4403819603346b243e3a4fa0eee1c191eb24050ebe03d91ac870b14146b94383800e357a097c72f0d25044e0bb817b1a8a47ac6ae4007800e032c0668d650226) (ReplayFast.packedGroup 6 0x54c7a75225851e4714911c68f0f7548863ad87b922ad487e2e18896a43b1a342365219804e02d408d4edd82a6053476e4d739ae619fa6c9cd9308d5190630c86409dab3d440a98ed4a42f05340a78eaaa42b092c0d581dca41f0e7c2988a66a41b0144052433f951229c419f8a5e8367170c0f487a9246e0b220d8c1b10366185a904c6ff0eee1422902c07b046e1942901c1a303b947fe27d91fd8162114a8fdc07d08561cf28fbc3e907ee3c5a8fac17f02814796314866aa3c713542038666a3bf45f425784770a26125a8dcc1a503ed310e2cb8593188546ce2e28daaa34f16342c88589187d46362c9853b231345c431f518185b20c1a29cc51d0a71456e0298d00a1070fac1f48eac9bbf0b6412d917a9bb717ac34587b69bb31c1c24f4dd789360f5a352c20501161a949354dd58ef61f0a6e8c0f722c9373e02980329b9b14a46e5c6390c2d37262a885d10ba6029a6e3c17d01e2046a6e2c17f049a0bca6e0c22704df0364052426984de02cc1344dbf83d24322276c4ed0cd136f6173915722c219b26ddc4dd1b73027c0b24db5848e0bf26d9c7551b5b457c3344dab8a3614d26d4c45908d91d6622c87589b4f139c92e85091b4b1dec3ec4759a4ba11b43ac87d49b4719cc3334d9f89a6352a6cec2df24b9361e1698d868f2f1e143cb436d9ba6199a1b1c363003a0db22f6c6fd0d1617b26ccc0db0149365630985509b271d6c3e14d918ce2199a6b0c5bf1ac136363ab87830a6617ec23544a589d612926c5c5bd0b69362622f84789b0f0b8c1664d8583860a1a6c0c6fd0f2216da6bfc35b0aa11c2e3ac870a9afb19d418b4d7b8ee61d0a6bcc527006535de27184a09aeb1da46b9c75908d935c631091c48e9b0d14393874c9adf10e41fcc5c707f135b629385250065355e2618d569ad71dcc3d44d6988be12b26a4c4b91a9135968f783068427096c1094d638b76199a6acc07d00ee35626b0c07d00f635426aec6b10f2d356621c83f89aaf01e403b82db031e056a6aad26f0ed2354e35891c49aa314742db4d4b8cea199a168c27305ce0b426a4c45b0945351e126925a8e6b016c39a921b03de34c400481d09a1713748dc8d0b017d351626784b29a870c941d491969a7f0144051412f86460e641bd812f00d1196e0a9808a85db08ec18186510cb60bb269ec4d702c934ee77783f7210534de0be80f1028134d62ea841e9a67129c4564d2d81661772695c24704d534a607b81409a4f0374692c04d231134860e482790509347e064804107ee023a68cc141240e03e42564d178a2a199a689c3c500e53446070826a8ad715ac2b886169a1f126427e452d8a5a185a685c07f02c50cc6198832f0c2d3426195836486230c443334d0784ee0a0a682c0192321340e26c86668d7f061c35f4d0186560da267fc4c50cb133f60e8801106f533ee192919699f30fdc0464cf78c960afa67ac2810c2d33ce32585aa99e302cc05882f899df08a43334ceba46e1ea2674c03106cd2fbe0d381c8822311f40884bc384aa177a5dfc183247d2e8e34b806896eb155c5a4c31f06f52ce63918658966717143be4b2d84aa0be2582c74b087d2be68cc853895ab151c1b447d1884a0e0a3e6c0db081e02923e5c6590f931c8c183432b86560ca430b47c78f861dec28347c5a486073a159c64b0b510aae155860905650e0e03b83828f83016c8fb41d380b6074a3dfc2391b991ef603d92708f6b137c94e47ad847649523d3c42b242919ee032867a8f33001c9294793800e4602034c05700d114de30d85368a73186c29c413380f204ca0e7c05b039d023e03b808e826b01e409a413980f204e21bdc05d06f5022e03b808a86f301741bc437f80ba0dfa1bec05d06f904de03c813683ab016c0ea41d180b60742088c05902210f5e03e83d6811b01dc046409180ee0242237c61d08dd11ce30e847288e31874238446d8c3a11b21ecc07d07b111ae30e846a8a77186c29d45338c3614ca29ac61b0a691e3e3da878e8ec31ed43b047038f6a1c0a3c2c7b50f091df63e287c08e8b1f143a246ef8f8a1bba009c7ad00251ad63d686b48e7b1ef495d46798f7a19e2392c7bd0e791c8e39287228e231c9438846cf8e4a1b3a35ec7250d791dee3be877a8edb1df43b6475b8efa1d6a3a4c77d0e911b363be86cc8f231e9c3cc478b8f4e1e423a3c7a70e8d1cee3d3873a8f0f1e9c3c346018fa218023b9c7d10f251d4e3e8878a8e2f1c5c3a9472d8e2e1cb236ec7730db909d63df82748cfb1efc33e47278f7e1c9a36dc7bf0db519663e686588f871f2c32c47c18f8619623d4c7c10cb11bf63e486588cff1f1c32c46018f52180213ac6fd04e9004e33f80128cfb19f400946798cf2004a4bec05b24c51abe0b486ae92df020c8d941f5810607d2053c07f014d029603f80a483b7018c0ed43df810a0f7a0f1c06303c5077e03181de83bb018c0ee41e180c607820fec08303f907de04181f683f7020c0fd44af8c9e12ba258c64f096112ce32784b2895b193c256411b80c2046a039c05f00e5028e03f80a2814301fc050411580c20452037c05f00dd22b6040915a828702040a14141810205020a3c081028d0e1e0328386871301941c448a9800e48f23cfc32d232d1d0606f918c8e7f001c6834733800e341238ac0071a051c4e0038d008df7001c67d46f1800e)) (q (ReplayFast.packedGroup 6 0x4432961d29b22194b066d68774a57f02ec03280630c6a17742c052bd80ca440a155c0bb0172018c03082ab0c6e217c17c52bb860a4a7639187da90fb22440c9887c91bb4a748db48b991ba064c45c52b98242048c79f52b7a10a0e7c84b52b59212064c46152b39c8e42341cc909691f702ec057826c917f23ec0c988bea377120c8dd846aa56320a4087880aa55b174c0e18d9505054aa6031806104ee0ac2953d0031cde048483552a580ca018c94fc5230afd4a763ae8774a53702bc22a5299879201ca94bd1910036076a949c2390f814a2e38c8306a4c305f408a523989a20592915c43f17461d3a820c049208147c602691f0843b092c10e826aa43f10243dec32707b91b16073815102691a9625391648d4706bc0ed42f7858a081417b81330006003435242f78d8a0bdc37586a30f7a001404546a5846e1a92861c05902f2194285fc3350c2d410606b806e9acb35943b350318dfa1e442d84fc58f221daa771c3411d9314742994ec589ae145a6cfc661063133ae5e181ec8eb312fc3ac49338cca057a449c523112524b637e874707f9248e13d8286923b147c2d849138baa027c117490586920d6401948ff85ca4602477c31504ae17aa43bc815003e02dc05a82fd016e203c17385dd21ed219631a885f8ce61932105c20b10291ff63aa87e78eba120a105d219101e21dc7e1820b0ffa21943f3807f0102122442f80ff021e49823fec01f1f8602dc05a808311de1ff40f482fd05ce42fa477c01f11de04b491548ef803e0b9c47781e9010a0204491891324aa132c25884b311fe137c22b925a91df02dc05a808305fa42fa475c4c7111f03fc6d4420b901e082c05b80b5010621e417e85dd2472250243bc20b10ee007c4078273111e23ac92a892710f201fc04088ef20622002477c8f500fe0204044812d1da523ae499894124aa249c25b88790b8607a426c9255124e0b5403f808119d604b40b18800911f082c43b88791266203c4478904912716742a5488f928212fc30e90c2911715343098282910f24b4271892290ef19cc771487390e63b241f48ec490e70fac1f79018909f043c80247eb8c2a0a122d6cdd50a11082e00f8085010218642d682d5109e23ac105921f0fd6224c4398887098e21dc44784cb0962222c26f8625112f36b43d44877910e131c90f82d50c321ea43b9812d110e131c90f82d5112e07a467585fd0b6521ce92a888f025a020c040904103d2225a105d21911de007c2d6884f11d621dc92a88732516082c6cf891c8417186405b807f010600a404084bd025a09cc16a90411da63f1410586590e220b2c14681db207d4a2e3308ee290ef16b405b80b510ee0bf417380b7010617746df50c384e6430a43bc8ff0b5a213c00f88eb10e60b5426386270c3221dc1634d2f8c3234ba944d15f0cd548e61738dbea1870b9c0d948eb9f8602140418d0b09ba1344475891d125a07a41e890c29a8b1d6c235486d898a0b1a427c5ad109e49ec4368873816e02d404182fd0bba0b9c6df87fc90db49ec3f5484f909e16b2433c77d10b71ec43b3484f89860b5430c884f0efa1ec48ab880e909f170c41f45ad803e213c436885f24f61f9c26382d704e6189c2d645af9eca3d3c0a78ea88b5b18640428083238a1ec43be923910b6219c3d588730b5a16bc8614867810a020422b845b1a8a219a436c84f003e486492a88672512136c26987e7025a21b2944d25510ce020468587e7025a3f14087886490db1f9c040886d031a40ca685c07f0102058a00fd219057a212c00f88151a162022941c6590e22495a91cc5c110e5342e4079283016e00a40ed830d24f6342c3f24ebb80fe020c2e992389a17342c77482c51d754a0e03f8083045e08ac2dd85d3108606d441f8835101e14742c9862722e549ee03f808102b949de332822e803f007c40a527180fe0204818c4db02c53f0e03f808111053d867ae814f1d413d1630c82e70e093aee03f80811d763ba2163cd530cfd007e90c82bd1096007c7b08f45058e342c3f242c783d20b1416388971ece043c4894f45815a005c0408fc303d246443fe892d031a3f047a2811f1c513f0e04180811f86020c0409031023a3d2a933c51d0a6948f60f48d0a9ec319d40ff8ee3816e02d4056826b05fa0c62685c083247a342c0a781511ec1342e91e807f01063a940a68ee291df02dc05a808505fa01aa441c4d702c1007e05b80b5003e02044778d0b110523be16a86190b9e23bc8aac67f0d6235c2697cd2f22a923be03f808124cd220e16a861900fe020444191550d6223bc33f9267896a058a477c5c311dd498e22d846ca4ab021404084cd24a949867968e9b029e3cba8e0c6332381496e2638633021e03fc24191bb08d9495622f84b29d9f19940b04ebb9d9e0a347968fc102a63aea817c105051d3b3e03f8081205e3d240a98ecea4a71bf46a6c68b0bd133ae0418081059e353467552518f221c323d2c7a50df9491637e87870a6548f603f808301023b4481881531e9548ee11780b7015a09b2097c429025d48e60e182309ad735ac2d95223851e488c31f5225a45e19aa0d9c2d5036524fe309828690ef21dc49f85c910e521de2de85c310ed485e2c988429dd301fc0408ed59dd23b527b3c62724493ba690b8f6702a23ba2344c6890fa93b5676a9034a45701fc04090331da6) (ReplayFast.packedGroup 6 0x192c1f385811f163fb434388fb862223ea343c47723291606061803700c63dfc02a8015004608e41b983831eee07fc2a381c8888702bc2c041a180be02bc22a8e0481db003c23d842d08160e3402f8397072a38247c9835b01da13fc8ca40ed80be42f42a38df3034201846f6817907ce015483380ed0d0e110a833c43d20cd42f603b807d1bc61024701506780be018c6fa8199034201846f681790f8202ec02f85550bbe382a7c9c47b072e102c1ca805f1c12192c23f4f7185ca4792440c6670c92125a205c881071a102c02f81f9015e115468bc8d51a2d2206032805f1bf63e4c1cb8f9488170194440840b1f25220602f8dfa8817017c0fc8665071a009400a847706ca198c2678881080a102c0078061072e400c884904508fa126c4834e5b88fa20a26f8c9150b3224626d6c19d0f8124ee11e922691ab02bc6d648cf800e199a461c6910ecd22ce26a83648deb1b6c37a4373847206641078383011e0dcc350924303a1218648a88c304b6218244ec0bb01720be402f889d127622cc46a81e905c6396a44ec05f04b6227446781e91cc536b62068450927312e493145598c421562382c0af08021142328c025002a0da42e883648c0311442adc5d10b55156631f8dad0f5d11fe1c685aa801f003c23dc06500be38040308f3b02423daa007d067105e003c1cb806108f6143c95c8f6e88f70184155cf711e81067e2a38df281db034c6f8400f80be381c1c682ab00be018c6fa80611bda37ec02a8df102d6143c70288950ffa10941ca838f01a6192c007837508f611fc0cf81a101da01dc03e80791bc6380c6f784a9243d068602f80631bea02ec0578241047237f49408df881db05ac32881ef01d9067e02f8dfb0c96018c6fa8ced033206840758df30f021ebc2a385370c7e24e2076c10f03a903ae0d0819f0c01003e02f80631bea01846f68ced00aa1f7c48c870504820a3469891ad2436003c07580ed06fe156c2ac90bc8e0b017c6768704a17b18fc30087aea11f0e3494d506789fe37fa742c3911d0940e628e85bf0a6940a6291854ca03f16ac2d485230aa13fb605d80af0b56174c13541078472015432881ef020e073a7d1c0af08aa4212302c51b0a65160622a8fb68afb1604302857c9ddb05ac74d4ed99ffe04848334e55a2020e4c87c4ad5804a005456a4e299c5240e40a88eec9c53054c0a68ed89bff0e34155c2ab0929379603280611faa242608f8f6a91ef188433444f9895213e246dc5d5013e1082448d29507ad221617191d4910302e40109177028521f6266866686770cec6f88de3029e37ba19dc33b1bce0544714433b82a605346f242aba5520cec155864b1016205c43e8193105d21f60308fcf021e20a23fec06500be38241ca8e00855737fc3fe887d021e0aac245888085571ff443e810f1caa047c09082ab085e019402f848f07960ce444888db2552221246dc45908de22fe3ab8777117122469548890917312fc284487d9caa1ff408f81211bfe0aac217806500be236c484848b079623dc19c84bf0a12471c23947fd9caa37fc19d82ab085e019402f887d1f4622e4091848b079622fc19c92b50c6611643fe846e9f4702e40308fa290fb02e419d806110fa3e8e27d8fd89cab3954030805f017213ec7114e558676395408788c31212423c9624e558172017c72a84fb1c91395619d887da55221f26ffc0b9055613ec80f492980ca018402f8e25072a3872470c06500be392c1ca8e4291330d14393869491034aa4440433ba5520cea44ac065112a0e5c1ce8fa2912b019402f875f9c020e3c6ff472f80c2017c95f4679896e48c219dc33b112a192c0308f3486770cec24588950cf2220439788da8cf3225432582ab0cf210ec48a88990e5f043c325806100be385a33cc8910e5e242219dc8950676192c33c472f80c2017c0878e168cf3018402f92b11c2d0cee15588950e5e238402a80cf091e0e342cf8829104a116441784bf125200ec3ee880b106620dc03491b706760734349875f0cf21d5c07e8da89253116425f846b0eaa1d748db880a820f042c083920a91c34b1c417472f912a192c470806300c23fa4090904a86f31a4c397837891c3018c02f8e4c912b19cc155842f00ca017c15d88e109160f2c19c82bd0c9a187c31a908f257a395444a85572225225644a88fd1252243c25f8459021e46ea15dc6370576217a470cfed11c1407e032805f1d2e44fc1d08e8c9d2f0e5c1ca8e969fdb0aac03282bd211e42f41cb910291c319cc032806300c2220496482bd0c9a18d484788e11fda407c2ab9028a59b174c33352c9821e236a963c5a1103a10ec42052a98c6e0ae495452c580be064c72442aba11e0aaa95fcf35257e37ec030805f2587047470b52bf80c23cd4886c05f1c793cd6886812102463cd2886cf65023e3f3a3fcd1770ff1423e05c84fa85570aac84792c2a17b017c738508f8556017c057864b211e1154749508f857a019485e81212136423c1cc881ca17b01940309029203e3f641cc88b89ee3047c0908f70a09b018402f8e231c920474703484f905e064c40b42ab817213ec8868061217a413415592bf112a213c487504d817213ec02f8061209a388c7ec81231e81413615c92b09cab018c030805f1caa3fb4090904ca17b02ec03280630aaa177c85e91410aae452a886c64b0786)))) (q (q (q (ReplayFast.packedGroup 6 0x192424b844f8a2a391a202c05f0dd10dce031805f06da0dcc2ab8e3886e723f407f87f886db017c72541cd823a001a0d0c66922c24712021c007023a010a033c1992525010e2c08397071a1cbc021844f11c1010e03385810e5e010c003410b8a8616aa021c38d0c0210941cb80af00c6017c01280151c721ba44708de70c96068471d80d50472042c1b380a50a5e150c2a381ff1c6e199c02181990a2206e472486dd08fa1f7c861410b80be0e5c6f38409071a2384325842f0b5646c424940678b020e5c217838d000e1cbc02f803d0192019c23b81cd06da12244708e4507d6042c8d885aa8217017c37480631c720e3402a8025002a0d9c2a185471c6e042c47d8e3a86db11dc1cb838d00be009400a86e911c2192c1b683670a860dca1b6c42f236210120e6c0070b021cbc0338477004a374c1b681cd06b6199c3248405872e11fc47041cd839a23921b9c015071a00941b3808700be23842a381a11c6e08cc71d820f10d210d442c436d804a101c1ef41cd8b020e5c47080070b021cbc0338489004a374c23b8087072e0e3402f8015039a0d9c2a1854706da19d428881a1080a39221b6c02506d9073603380251ba60e341ad919f23c5042e0cc8239039a0dcc350810b0f8910161198e3b08fa2182033c0c9007a021c1cb838d00c6017c02a8025002a0d9432883e71bfe374c20288811ca2192c56a8e391c6e394c28881a11c92019c71d4e53804a374c8f14e51872e2382440c38d110137fe1c68651004a00541b2842f2326125c32588e09bab3754286492f893213da472c581125e239423e8dfe925f10d421b892e9c9f12a40a146eba4d61bac9024df1861a0bea6f4c30b0a1a1dec3904de58ba245da6a6c6070c2a0ad268bc5150a26199a48ac20f0115233e12d82d9061522ce459839d073e44f2459d133074244d22c0c5811bca001c0918580912b13fc2828dfe8ffb054c062808c8c03009400a84d31165160602f8065000e018470e811d1c85003e2a5800d8c2211e2003c38d015e003c22a8007001a1602227c64b0929102e05d85de86ff019402f80cb9c82391c1c78e42801f001c006800f00ca017c065837f1c86017c720805f08160e44725864b0a2a11ec3fe838d0827199c26f841288170e3c02f8e4686ff032c003910c8197032c003800d001e0e34032805f02de102c0fc8e6b1cd210b41c7831f1cde144c1bf8601089e37a2300c6a7015e017c02a802100ee031402086b30482114473383e7011a052c0a791f51c590dfe02f80651cd6018470b847d085a02ec39b837f0aaa177c73a440b800e019402f840b1c01113e28a88950ccd102e0068007001e102c244844f020e11f46f8444f8c02113a44ac0af08221142300c40b0912003c26f800d000e1ff4300838d0825102e003800d001e018402f840b0722396c70d440b871a001c20584928ffb144c2c0479980c2017c70d8705871e3882343c3951d0918060068007001e11ec33385150b03017c44a8e048ab710dc2e385e888f7137c05c806100be0094010864f0dce374c8ec847d0f32241a209c6610cca104c28b444f800e017c704440b80be192c7044107871a018402f86e71c360e3c1c88e211c4a144c28a864b020d032e003800d071a0194031805f1ca23934727838f0722394c72b85130a2a192c02f80630de2041a003c06500c6001c0658f7c820f104c33340cb8196041c20585150a26233a205d08f020f041c1ce800700ca3e9a065c40b020e00ec1ce8007001a003c1c680bb015e0194030805500463954800870502f2114487f906907ce1754208842b019607dc78690c1047a0e0c102826b219d102e083839f000e0194030840b20420484848440b801e0e34325840b082702bc300440b8cca198426f851709290736107808e820f0194006800700c24054090908081db148c2a54007801a01841c98ed9072e0e4c007800d00c2001c72d9018800f041c28a80ed09aa0e641c98007001a07343338393001a0e6409090890c9603b41c6855a839b0e34030901b0c96156c3334107872e0e4c006838d00c23e8c090929b203103b61c6800d07260e5c057806101da114480c40ed9cb6003a006c00f00c211ec00680ed020e0e647a181211ee5041e02f838d004a00541b280af00c237b43fe8e0908fa381422784891be103b6205864b0b0a0e34006800f08f602bc03080ed072e114479f847d11ca246448a87670b8e35343db40ed801a017c23d800f00c237b423e88e5071a02bc02f8451122a10dc702406782f20dca006c47b071a017c37280ed00ce135400681070732345c7db41078176017c2ee8e0a801b003c23d840b01da019c083847d06721614325800d074a1cec3db876712310036205864b001e11ec0768067020e11f40bc84d5085a0e3403181cd0826110c20784091efe3e2c7d7807d06460032221c1211d3d104e1c683e709aa041c32581cd018600dc0bc838d00c601542d58547082604847af83731eb9104e0908f62839b017c37281a19fda23ea083c4d500be1b941c680611a2e3cfa033c0ed08f60e34007806100ce11f494d8f3e80cf03b402f86e5001e11ec216840b071a018c03081a10732110c94d8f3f1efe05e42c08eb30826102420a8faf064623ec7c5807d001b08e406680551a62019c90d810706fe00340e691ac8b03017c372838d2536) (ReplayFast.packedGroup 6 0x46bc8e24365803600c41b24dcb8a46372a97ad1970af94bce28f85b2858f186416352f1814a0592977c66f083d2bf619383de95f72bec2e085c30b7a2bf2588cb111992170c5894b118b7a172458852dda5ba170c2de8b28964f2c9c2e085c315fd2c9e59385cf18f54bb62738c00a5774aec33552eb89d623da974cddb0ecd4b9e2c685e8a5cb465c2bf51a78ba2469a971d1bb05ca4aea970c5b125bf17d4335524fa49e0f2a96ecce70b922c9a592c4e723ad2bee57d8c790b9e2c9296dc4c3098226f23b4c7690ec246da57dc5c70b922bea66ec7610ed12c6e66e85c90b8a2c6a66eccdd0b9a2c924f1c4c3096e278a6ced15f1b39326e2718c9aa5b318e42958616a5af13ac2718caaa5ab4b5466184bd13dd4b5625b84c313cd4b46308860725a14b4e25b89529333265c25b8998a5a3075c2c152cf89d63292964c7b323894b1e19c8478a2ab18648aa52c5a58a270426089eea58b13242618c6ca57f13244aa52bd899a117c0298478a31316fc8c48ec8a56b17343be51138972444a954c341254b3b246a2cd450f11444e1a19112a5370d0c1a08c229b27172c1a18d92a52f0d0c6c64f0d81ba3c32033c0671d45356e6ad8788a52b139c3344d798aa615341af8d789173139c45c4d938c3a364a940c04f014d42fe19990be95ef16fc57b4c3b8f0a30ea627cc4f0b9a172c57d4c4f9636173c6374af78b86170457b49c7a502313c4da84c1138d313e26184c9189d4a0626284bf098e26ea939c9cf09923152935c2e5060d356e3ad8472917f139c45f8d5aa4c7139c2d65261865a0f7a3e4c7c90fb5496e28e85bf2333466429a50318a3a16fc818522b8c6a160a913c62b09d648c2902cda50a0d47e60c6899aa3eb13ac6544c9b89ce326a8eac625058d471e017866ea36702f48d951bfa4e647126a8c5bf1aa146ee31682e50cd53f1619a866e9ca3093c8d94d819b0217c42f985b71f8a128a6c0c7a91b021d9472851b383fa00c43374cdb8c46336c72b50c38b1a461486187d4a34f0d4c44951958b36148c8a051938a36161c2e2924481db166c076513589d644d28c2c6290cd1450631a8578a26b0dd48a05133821e4022889c45b1a9246fc2354ca789d6329a691c0ff1a45443601180bb03f91de63bc87668d231a448e2455d86ea15722dcc51f0b7144262c98558917349746d288b89f5b0dd47d65103a2be479287fc3530aa1433e3c887d70cd507161af81c50aa1430e3588766a183155c2ac50bd8a3a419a3cbc7970a69423e2de8ce0a0cf18848b950018f6218fa7f6cd5d1b153dfe30d8f7e9f5f16547714fa387860eb42be4f93a4ca19aa7bfc5bf0a3a360266fcce70b8a337a7bec0cf24550bde11d82f69b7b18b46de436d81a20db27bbc6290ab930ee2df8c3a92df18944b748fd885e23f2786c245252d1a1e1cc86869dc716fc7714c438b12310a67cc0c919f13a1607084509bff116492d465b807a196a252c45d094935de25b8d769ab3171c6ac47ad81a21eb23d3c05d0f4d06b60d68dfe8dd3108c37444f9830213e2727c1811c9d1ff601e87fc91b7137446d45398b7e14e272dc0f124c1395e2de891c9cab161c8d94d5f85ca472a6adc4bf1b5119ee06e867a9a9f01e403e8d5b00f6353c9698d5e9ca7193c0a3802f240e19bc0bf806a88f702e402f80650e26193c23d84fd0e7d1a960c086a49a6706046994e518bf6128a722c25706311a36346915c91bf068c0ed48d9891a122446f834311b137fe14981de9bcf068c0ef4cdb9aba4712638c6130afd3116100869e925312e44944c3b868614e256acad51876171c2e28c6e98772b5466e85cb18f12b562de85c10b7e31c24b7c459090924a626384c5137122562ca8894922b16542c7859919b523f61cb88b291f718e4291857891cb29bc2c68a6891c3037413648d594ce22562cc8abc91030d0c1a08a5c90d3161c2ca85931889218662091a718751a9607c86a490b3066412081ce8ff3132c3efc45f095d1f1630b832b0f3314ac01946e986420fa41eb46dd8aca0e1a328c1ab12dd011e023839b0a620d12300c0f123f1160612281dc8a2b08ec06a85e7230911fe06e9298882701c400e9196820f172c29940258b9645ca003c06100be00942c08107000e383c1c680af08aa0e5c0308fd6800f001c0918412889f13740b2441380be00940308107211e388444a882e86db054c48a4107804a1604003838d06da041c1c985130a2a018402f86e70cce23540918fd2820f0db4030805f004a1b9c3978581020e345a1b9c49b1c3d041e1c688d5020d0db6030805f004a1cbc2c0838d06da0dcc71089290c96042c2c0872f004a0db41b9806100be3884494864b071a180437386670cea467c15f84058a8e0dfe13b828686e716040128061072e4ae47eb436d80c21e641c983972031010e26c8478804b001c08f8025000e1cbc2c0838d00be0474202804306e60dfc28a850f0a260db21bfc025000e04741bf436d9c9239041c8841306d90dce021838d0929010e02f864b06da0e447204025800e047c39780250c9616140218339074a1cec3db8767108d073625c845b08d50096021872f0b02001c0e6811f071a017c1b9802511aa391a1b9c0af00be113c22a8e46804b047c1c6802508ee10143334025880a017c012801506d20d94328847f06e64a94323849288ff)) (q (ReplayFast.packedGroup 6 0x1ff4023872d0d4d4fd67bd8f751f2e3e647d085310aae2ada689c0df1a2542862e9854aa13b42742ab90a10a62446284ed09d0a6242d246fc8df00964fce0599190817b02f408d4735865a0e2a008c73506f6002c00887c0a7e317a43749344a7df094c0f053ed898e0b1a9f5c42308814fa630d86410bea4662935c2db24d54f9e2c68f44a5f723dc97d8b8091df0b7c3d188ee862b2bb418a92e8a7cb19ac18ac2df06294f8e26c8420a513109c0bd9288a7c31e2c3eb4e55a3ca48b472a53df856e474a9eec2d70ef9219e30c82d70992219a9edc2b71a0d4ef606a842723d11e1e28e87870f224ef429a51c38c9e470a9ecc053271d1c3e387849ea7734ee46b853d78b8e29f29eac5bd0b8229fa344c62d0d12472a6a0c0571a814f4e1f48046a7a3037c02f8187017d4f3e0738169026904460bc8110a79b048c0908f32a797418482d847d1f991f7e26687de8e731d5c39c53c9819a01a29e3c64b1fb541361aa85d311250aae030904d0556047c0918fd8a78b18ac344925ca7874a749c15137872644da483c82f09ce138c48352c9897e4b229e0c11f023a392a9dfc3bd08f1487690e863ea77b4c740da81e504594eee26291aaa7731ec43ab91aaa6b7148c032806326b50c5612b8314a76f0d5444953a3836207f21b6c03d06d9058e26881629a6b027c69a53458b7e4d1298ec5bf26394d4633a8ec4838b17540e24ec98b7e3b226bfc5d11afd196e062865a9ab313046ac52c189a24d42886c5d327452276886889ca3bf18a4960441b8772477a176c16d05d9106620d866508314ad630d92b49b4b141c6d2866ca76b12ec33f53b38c4a18fa9d8c27b0509339e0da853a98f74ec467385c718f54ec62de85c118f94ebe27191caa75b0b8c95d441f80fe021420f53ab8c0e182407d4bf781ae02925f5c525069e152a17bcbeb17da13145fb40c7818e0bda70ac123023a38529d4c5730c2d4e9e31c857ea6e70d849b9532f89824cba9d2c45f08c645929d1c527037a1532904c4592671330e96b920919851f1e27387c6996f06cc65b537d838e4df2961c2771b993cd60f48d8697d712e425d8bea9bf73cd471e92c31bf54e861ad8420a73f0d3c2308478a71f02149c7539d85c60b2a9cdca33098a28d20b1c13f02c54d4609f9350a73307a41645397809a01c29abc27b26ad4e569198cf9808233e29c9c1a503f54e460bf9164a71f0c9c019538d87ba14941938550849b09340fe5201806200b4900938b9ba601aa9c4c33307b904ee09d815ea70f45940af53858c32219a9c1c2d305c60c1a9c0c4d108ce04fc1ef84b2a6ff04f4257537da6ea0a129afc63926e2185a5a5d35f16954dee1718b2aa6df2f3c2738bbca5574dbc9558a16a6f30ac48a3c0f50c2d44fe89f8e97228d39ae1ca83a11cd54dde49f854ca6eb09e413d8032a6e70d3c9b2537184fa4dc23e6c0510f994dc613f8032a6df0b941738a2ea6db001c40e536b84a607728b1c62122c5068631081a0a6d317dc2354b4b973e0b9c5a5536785c60b4c336926505994d96491828704f200ca874d0e9225a0c0c84d536385120a1c13b82bea6c3070c1194b3185c62cc25c8c4e709c62a4a59fcb9105ce2cfa9afc2e505c62cea9acc63726b14d7626b8d90a66b188499a535b8b3618d42bf535984fe0ab269ac4dd1a694d5e8b2815c91cb2394536535585c647922f6c4370bd9489e25d9226a6a710dc1fc535188ce12ba2f6c5c70bd94d3e262917a90db1864436534d89ae352a80cc45b09724c2a80ad0191c360e5c80a4cdd8c6611741e884bb09d64cf466e849ca69707949a4c3cd0b6d0bee05980b105f54d1e1928386a68b14742d84ce58b1633929a1c5970b2629b299ec4eb2679391657692e905be39129a0c6390af54cfe64584bb18a54cf622e91b4a66f18b41729336a6174c2c3d4533b821e4ce631587630cd14cde12d92baa66b18ac3168b70a6670af418b4dd98c5613ac22e8dd90cd14cc6172922f23c9112622480bea65f18648ea532d8bce479a3ccc5290f312c1e2758b06a6570d2c23c53298b26419a993c05306ce4c9601881c8a55318ac0878d5f0ec71d8c241526fa5f249ba348c6210d214a2611d80d523d1499e25f8a848fcf1f9c3d751718b7e45c2250c53907a21e043b284a0a4b7014c5f7520989ce328a3cbd249087d081e2c985cd0c36081c3be87a924b61e8c3b985eb04024c72103c7970f461e0c3ca9267040e4c72375c2370dd530ee30d8c3aa2e318fc8b89266a3030afc1424b3985b22ce48c047a1a5121e828a7c5bf0b2a4aa26eac4b72412453a58ec4391ba91e5e28e85eb040608343cb931c96372c6c2de85c30b7e2c72991c62b25821422990c62b112d4c7e315862d16d10f8e27183e2a5db138c97650cfa19e4c7628e85b28d7b1af43bf531b821e3fea85fd0bf0cdd30ee61d867e989f0cac1b34af795ee313a3b4c45d09c21da493752a586864a9298cc2530d45458e8b191c4a62f1d6c3dc8d709aab18946aa531581ea045a46ec8dd0a0d4c4e66e914ea6230474284530f84b6293a3d2c25b0f494c3615c91d2a6171d9424f5309832616b2983c1c7050d46de22e84e1236d30be3148c2ea60b096c2f5530386b2153a3a9c7530f414c06504825b14a14bfe0d1857ea5fb198418d52fb8c5a19a297cc12b02bd4bde291854ea35f) (ReplayFast.packedGroup 6 0xa6c7178e2b02da090437c408b818a021c33a82ff09fe38843738e1d1bf61094045816d02d23864706830d0102038c0468e1f07d61ff43538717087e001c35f8e26811b478c25487bc811700f406281950da64844919808d07ce0fac70f87bd093212a43628e0c80db11d42438003018a4ff40aa80871a7a00f427f82ff023a00dc24480770cea134c28b8cfb00da388c3738e1d02de017421681950da61b4490892330e7a02341f3808b1c1a2bf40778e19047630dc70a40ef82fe3462045ce2302564f3c20d837280db121c33a84d30a2e33ec23a8003018a4ff40aa803d09fe0bfc01b848900ee396c20d806d02d2065436986d1242248cc9e786af011a022c085813300ba1cf40778e6d093639c2099ce8d09363a22085c3cf1d2210b474440ef83fe1e4c11a81e701de398424d8e5e81df07dc01681b1053e045a036c0c527fa396c0018037007a055417f84ff08d238d4716816f032a1b5435a810301ca0adc08b40378246000e06293fd02aa0bfc26984ff0006121c6a180ef00da00dc09981950da648cc0468d43010e34f401b8133018a0bfc27f81950da648cc045810b08623e9c1b88950826705a40b594051cb6501c79f410b83fe0f9c02b86750a2e350c062807705fe13fc0ca86d30da2484439e82352572396c9429405005a039409981f7026a079c7c084990f7902467db83971f5501b626993fd02aa000c33a848701de145c27f809100da37b2048ce051a8638041ca8e09084a0174062807705fe396c9429405005a006401780e502d2065436986d1242248cc39e81330216024404583e7007e067c1b3410b846a07fc0f3940080db134c9fe81550006121c07784ff05fe03140b581950da648cc0828e051a8638041ca8e091bf633cc37285430a8e0c446f9806d1bf103be0438d3d1295000e287800302d205bca048e5b1eb1000e06293fd02aa021c69e800301de00dc17f84ff032a2e8c36a40ef8a1e381c243848908ea33ec4d38e0108fa37b472d8def0ff2106c68889a8800710bc06293fd010e34f40aa867505fe0ce426984ff0006396c24484750a1e03bca04819502161b543688ded1c0e486c3b8842d08fa276c2788621093247148be87b71c061cec3d385910749042e0778399006e017472d838d0dca031403b82ff032a1b4c3689233011607fc0908f41085a3d3439e810b1e8503be72d838d19f638040908f3a80070e3467d80c527fa021c69e815505fe134c27f821d02d2065436992112466000c7008037011a022c2e7850f0ff23ea4244917d05523e92001c2ff018a055427f84d327fa08740b481950da648cc93f921105d20b7c151850f19da1fe4703917d085a380c191849b07b204d409b83d7000603bc1f881b301150a8e17482ff018a055427f84d327fa08740b481950da648cc908838d0dca021c69e8037011a022c28787f9091245f409084490546060c29e811501ca04d2224c5cf02d23d041548f3c85d3017417f80c502aa13fc26993fd043a05a40ca86d324221b441c68cfb010e34f403b850f0ff211248be8f490a7a274409b837105d21cf229ec53d0732381c688c49b1c0514f67dd849b1f65112602e82ff018a055427f8169032a1b4c91986d127fa1b9403b867509a61fe4244917d0a7a381c7d880370852022c224873c8a7b017417f80c502d2065436886e500ee10b439e82350a7a37f4120823f1bea382c6fb8af38356159c0ee453d85fe03140b481950da648cc01b808b089307fc08542a989360fc44f3813705aa4552085c2350552042c18c42a99a220c4a10ec38d19f61b9406280770cea0bfc27f8def1eaa015c1cc8f5b0a1e3d640b7842d032a1b4439e93ff05463d4410e831682ab05546b18af3071a33ec9fe8fc70296053c620815309a611d42878f4f1eaa0e647ad82a302423cb2151c06103062efc08a8297054e0a8c15482ef004e00640179379089214f41b3540982de05ac7a04f4f82963d360bf9207095a055e1ff8afc82ab358c579838d19f603149fe8fc70296053c620815302aa055c7008def1cb637b40b584890a1e381c23e8f4f071a33ec700850f1c0e10b402e807705fe0c3468b8df90b7610347a691e90112455462e4f4d846a08dc11c8df71bea06ac0fe4f4b8cea0c627a4cdfd1f320e647d0410b82160c4210ec23b048208fc7a68f491e96038410e83109f8f052c33a84d31ac62bcc1c693fd029e310461b8318989305b47e34c419ca61b7a61bc667081a3a12619c3a719f52bce0a993fd0cea134c3728af30ccd2bae2e485c515d52bce2438af30b7605540ab9154984b02c42284af38912358c206815502ae30940448af31866134c23a850f0ba6310430d8c49281a13ac61b903126430f342564d6382aa055c9fe867509a6145c26f84870912358ca0485bb281630cca068af3011230941ad9320a81b16ec2e993219882186c990540ba7fa134c6a18487091250240a78153280a396c95c8e011c0a0e540858e08a813054c3728d4aa573048495c9407872e3cea9fcc01927f150167aa8f57072e37baa01c27305953d3e6fd8e5b1e9d358e9fe81530cea134c372815502ae358c8aa540183ee37da9e6c185247d38569e68e151bf14ffe79681211bdd4ff6026848700e14fee03d80791da13e0e62e810f16b53e067c183eb1f014fe60178366a7ef0474754404787ee))) (q (q (ReplayFast.packedGroup 6 0xb145cc8df5827210a424c866f1d61133e33783df099e12ba6f9c021004e1bd406080be8aef07f4752456f8ade15dc30b4d258dea48fa11fceb301be30ba11ec02d03b900e675c823d046a0084013802d0dea02fc0fe8ea5047e3aac0ee80391a4937c60ee8def8ada4ea211ecea3047a3a9411a802d03f937b637a8114973b05bc5ce4ddf82d63a7a13ec27d25a24b6233dc6f50492344400b826d0cf63ada393c23903320744370872707121e7c6a191970aca3ac4756831d27a63ada159c5550aae3adc1e482b29b9f095437a8df09b7f092405f4d7f81be01ca6bcc0d31d3d2dd61c683c9077e3adc5ba8eac985f110c6f1492f89a611e237ad2a31d711a6614581da854f033c6a041ab83563a94018802900463ae415386bf1d6a11f4757857507150a9e11b8d791d4d060e0c1811a84bf0e5c6174135876204d48bf41b987623aca097c2531d71015e0b5816d1d360a9c755403980f615d4757805d0ace3adc06080b1016602b401c8de301be34447598e9f1d4e10942f38237040224bc8f34039833606d42ba8eaf0ace3adc2aa80c100720e64034812f0d261a5434c8eb100ae1b6c3428ea7046e08040dc825f0dea179c1938eb307fe0f7a02bc0e11d66015c2128d7f1d5d015e74f80c1016201ec6868057047e3aac75c856d0ae636b40908e9a9b5b0a9c08d8d8d81e6451a02bc05702421cf474d816902da3a7475582a71b8d35fe2ba8eb89af33a7c06e8d758242378a5e1cbc31d710bee14582ff05f5358e12b842f076a038a5cec4271739349675486c31d41019e00b8085015a09b47588eb700de0f1c75983b700ce3aba688c05f01ba02fa676c07b047e34c2674c32b1b9d019e67680d300ba108c03e847f1d4e2bcc033892f1a611ba6078928480cf108c191921b06f61554069805d00fa2bcc0338eb502de141439e874b0dd233a2033c067125f05ac0b48e9b1cb63a72033caf300ba01f421180d324f249fc39e80668dd31a0475c4067884601f41e491a51d42019c7578d1109fe47c40398ead016224bc3744067871215542b480669a23108c3a591f11d5a420c1c7843e95e708d411b82391d4a3a8c5798eb899db0e3c756804d071a01c2674c425087e34948414c7180620ed48cb4b37885a2cdc75a4c3789b63622617c0cf00d12fde06a85e708892e8e100825e973301ec6d64b47a34a378a59bc429084a3ac4759808527a103460688e9e963b3a740b48e9e8b5f02540b240ef81de16ba0d8c1b105ca0b8c59b4209963a08241008ec0963b3af41028fe095fb13449bf49e387d24faa24ec45b1aea12724ccc4bf0986253a4b3c967032606344a4496794a2062c4aa48d385ca4dea464c2db05a6261a45ed269146122ce3158c2e91630b6416d896690af0e5c1c78e86907f037403948159d260e6489d47f18fe2215a404c62510d91f962608b1c84db09b475d881500fe02040ae87e5101248f441f48918ba22242450c45b01fe11b23f8c7f111a6232445e88a103d22266042807f010602040448f011da20f4409688b0912313641ad841e910f196441ac723270509b641a921704d921f630e889690ef193c26586669097186c818480f8baa45da3fcc6090c2615e23d3c5c91bbd1e4e83281211ff91e1e08f8f908ee316141cc88b284db09b442547639ec23d1a39dcee1205a05447ae426d8ec60be43b1873b0c6e161415c826d0c991cee40a876324f61f94407881b016e02d417082f31dd109b605b80b5015a021403f80830102198433186710bba13ec13684b1045e02b405b826d10362054404873b10851d8e2c282bb10ed0be605b80b505f1127e22e849e819310a419180c8821738a4085473b85c6020c12d8dbf110e436a37cc60918e11bd675085311d590466191842907220fbc448837a8193017406481188dcf17446bc46d58ba2152a006c4d906b600346bf46d38b8213243be46d1a78e3f3a362c999098612f460345278a4e06f46bf46b593c627ac25e8cbe8d5f16f4163466d85ba130c3be41958c56043c1728305032a1c722c4c3431d9115762e2918c8a8708e40e8453d8c720ad2278c62d05ce0b5c91244a18cd648b481c449b84ae1e1a156c2ad0562060c9bc8114889336348004431803633a220dc03103b50fc62e981c320510f662e9854c87af163c2ae436b86d6121c1b343cf80ae0f3a066c0cd01a2035472343cf80b2017470e425d819a08dc0cd80390402097437a81b6874b193c43e437389c623da1b8c62b0ec619b2174c4590c5649742738762809301245fb421d809e3662081d1ab08b246f2077c21d01de040a154c6e10db606da151c5d10aa50a7626d8478843b054c08141e78472155c00841b197320b9c5a340c380760c841f78899018601a20d7c24f03f9067e2de819f0f2216c497085f1245d067e3eb86fd0bde19aa0cac7030ec20a3c2ff848482ab1874263877c826f04dc0a8814d1dd504de76b8153206d042e0858eae826b007403741339ea6053c7b4410b9ed6053c7aa41039dce053476940ef82a240ca046c08d157a2b242c38ac2811b023455d858d156d02362c485931581022e0f081dd053a06ba036c02b06cd00de25d84a08007000c06293fd02aa00f423484ff05fe047401b807700da143c6a1808b1cb64f3494280e5011a05a40ca86d50d6a040a046ce311c5a38cc02e8425052e) (ReplayFast.packedGroup 6 0x37c7598395084a037475380c100ae155474f823903a204ba02bc0d11d5e019c75b8e9f00ae3a8c2ab816d0182037406f8ea71d6604bc11c8425072a07460b78eed002105b60338eb700ae3ae4136805f0dea05b40dc8dbf1d4d06e675180671d6e09b402f86f5017e019c75b80d11d5e155c75c8e9f049e09547528eab127646743d6416d80ce3adc09a8ea70bce05e209aceb900ce3adc136805f0dea36fa02bceb91d3e094c9f7921526d6480c02b8ea500363a848c8807b01a23abc02e80671d6e030406e80df1d4e3acc11b8201084a4cb2068ceb9037203447518c7126d503460338eb71d7219ec753813501be3acc2f3816d1d423a7c0e887510d0a1eb4755874f2486034411c819904c20bec0e741d18372019c75b8eb90cf63a9c09a80df1d66179c06881d1076a0e1a0e8c325065a3ab4758839b13c506e60dc8ea51d7219ec75380671d6e15d475185710aaa04d406f8eb304da00846868d631d5207443938ea083a3017c02581a500660a0419841b99d7219ec75380671d6e15d475182390aaa04d406f8eb30bce034449d92430dee2e8c750816d809637e209aceb90cf63a9c0338eb704da3a7c02f86f5017e08d4129824f04aa3a8c7528eab033a04d42aa81d124861bdc62287ad1d42179c0dc81f0826b3a7c75c82551d5605b41278ea500f619ec75380671d6e094c751805b046a034409a8eb30bce1eb4379873d08461cd4758413581be04d20bccd131d6504be11c8425072a155c5fb874f2436490c67e40679d72019c75783b70dba0074038406780ce3a9c57981d31d6635e474f80e51d3605ac02c842507924fdc9cb8ead071e207c698921b025e04e41598ea282230edc08840679d3e019c75c86f502f1074e1e38d7e82f30924688416f9d3e008428292851d6904e6212838f169104be212807323e201c40598ead00360e3c18f81dd0aaa0dea088c569071103ce22884d508a903960108dec807305bc8fd4021805e03cc74d8d251d5e04e474e8021085a10a42128eb51d623acc25483dd09f23a7c2238d7f1ae9008674f8021047a37cc0978ea31a4a3abc0798e9b00b200e400c816b024234c46f1921b03c500860888eb9004204bc75180f31d3600e40728255049e3aac7528177051a0eba088c0d10221008601080d11be6044675382491d7100860798e9b1bbe074c755802104aa3ae2010c02102220a2c0e98eab02f204bc75181391d3a03cc74d8059007200b45cc87c11d4a06640fa8dc51d4208640ff82ff23d23a9a0bcc555178504460bc8eb9047a4a8408841d39a4a3abc0798e9b025e3a8c02c8039051a05e411e8d310d2e490c088855706ea3adc42c8df5168e3a82088c039025e074c751402182223ad409c8e9d0042009c37a807d1d6212a41ea80be82f3044475a81391d3a1bd40bc807d1d6212a427e4179825e3a8c0798e9b00b200e469892431d72093c4be8ea4825f04bc75c81391d3a03e407b802d1a1a37c2088c02d03be3a8c08882510d32077c751811104a203cc74d81791a4a3abc23e803901ca37cc8d6807b24ea3a92088c1df1d4604440688ea7048a37ca088ceab1a4a3abc07280f31d3607ac08886b703be3a8c0bc847d00b200e48d68ced1d4a092c11e41eb83be3a8c145802d025e076a0efceb903be3a9c124823d03d63a7a11ec02d00f615da0f5c1df1d4e09246f980f31d3605e46928eaf08fa00e407291ad27ee0a2c1468dcf1d55077e0798e9b02f2349475780590072006406884431bc63ae40ef86b30e6e078e5ba807083bf00b403d81af1d4904e60f18eab047a3a9c09c80f31a4a3abc74d81df166e30ba0efc1e31d5608f475381390dea077c14582fc83bf01e40ef8ea301e63a6c0b8823d1d4e03440f585550072074a0f1c23d1d4e077c75180f31d360a340f1423d9d7203cc74d80270dea092458e41eb9d4e04e475c8021004e1bd434080be83c704e4068802d03c60bb42bb41e39a4a3abc0798e9b0042009c37a823e8273034475c81df1d4603cc74d81711a4a3abc01c80e50dea09541278eab1d4a0a3416285e105da04e4216842509323ad49238eb283bf00b40f581df01a2160475341df825607ac0f1802d047a092c12882451d4a3aac75381df05d908f60f5823c83c7349475780f30042009c01686f5085a3ae475a825303c602fc13f80fb08ce0f520f5c1eb1d6e159c75c42ed81e63a6c03c8059058a0bb474f41eb8256349475780f31d36008401386f50b0a37f412981eb047f109411f80be83d703cc692812b0b0a37f41298df30ada3a6c0b880791d5e016401c80e5005e00640108027005a1bd468681eb0d721b040888eb509fa119c9af81da9bfb4eac3fc85790c2203ea2b7c0f701f215ba6fcc3b500e1110e07984431d3534960178d25232d37d66fa80689bef4f246fac005039d34960798e9b076a30ba58ecd11185d1b06016869883bf0a2c0ef45e18d82490c0ce856b851a073a079c02f01e615ac1c58eae8ad737e475c82531d4615ac1278ea512fa0a2c692456b9bf23ae41298ea300b603c474e82551d56093c75282c504923a9c0688b1d00f200e4072802f0dc2490c9088df51a6103ce6fc8eb904a63a8c1278ea5033a092475380d104aa3aac0788e9d01ea03cc01c8d0d0aaa15ac7578df70bc2074258ec0f1163937e62ee8eb89bef05cc01c80e5005e)) (q (ReplayFast.packedGroup 6 0x32ba0b8d0e508fa43820b4c16902e205ac0bb903482d31e1c0b481731fa11e1e6248fc08cb7143c22645b18f0e399a22acde3137e130c63543f58b3a23ea18ec46701f500e621180d300722c12102c17f1a510676058845483070fd41f485b08237455c8b091ba81cf132426289a481af49cc26384c5138102f68658f29040a439a009cf951c0e382c69b904501ce01e48e98289050a486413d80bd21a248a410c87cf1e1e4314857819d00b6004c965811a802700f403081ff03824dd418e80130d42196c83540bd850a09ec70591d3017a060c87840bd850a09ec14491d31f2a381c7058d37208a380c06b8f0f02a2031c86280bd2371380e142827b0512474c7058f950382046c05891911c05035e703804f01ae0282705cf95200604748354e079f2a41ac703811d2005381e70580e91c0e0572705d06b1c163e5270fc15d02ca13449c84e0da3a60bd206bcf9501ae380a705c1231cdd381e91c817c9c0739bc091906a9c0301ec03b8efe8f931f248f24dfd830247640178dd29bf337e463985cf163d37e62e685cb15fd1ce62e58a00874746ac39c83a29beb186c2e293dc9be7079416642cb8e121bfc16585ff22d101b600b806c9acb1674814497185c63592387c70f2805190e32182e305ce25c26f8c3eb08460e0a6f6c0fb0f31336617187a9246248dc2fc8cd89bc7130426489ec9bbf064c9c14ddb831e4e0a6ebcf7327823f6a6eaca790b8a29fa6e7cb850b7e2e2a609cc130b7e305a6e2cf9120ca04747fe4dbf85220bd26d6c2e30d2112ce35c84b281ef03dc0a3448188ba13ac2404d9585ce49726c1c2e7239535fe2e4930495e7172c57948a1897222823d0c5870f4131160c98c448887163c221456b848215aa6bcc62b2529127625c849c90af0e5442b4d758b7a16ca063c173018d35ce07084549adf012c1c24d6989b24caa6b1c4cd1ad1349603b93fa82fb05f48f64d118c06182c2ec857f0c9e4684925806a9a1b18748ea4cfd84fe4de267ac5bf219d33b62df92a49877172c61d4ce78b7a4b82672c62b26793366169939c993b13046b74c35864a0cbc23c4c2b9856139c61a440980a20c9c204836698e313542e8844718970d4c20b444989820d0c22447798ef2475a622d38323de35c212cc2590bd5310e1708b469277139c49d4245821e0912617c52f0b452dd60878b748f671ecc8ae4c29834a06ba5fbc0ff02512f0e22c8625097e471496487b10f5e1d5c3ae8da9023a120a04ac09501c52e8e2cf88649733425c325906a96eb0b9c13993c49277063c49d437d8b8e0df25a4c523253e360c2bc4b4784e647025a0c61d1ae51f9e3f3863e966f12f4096930a963b376c31f4afd83164e0a579c4c5252d08f630e823c930b03fc90e497d85ba172433f468d898e03fc3468da892c7062c8ae91ef270524ee6af929d24d52456327845f257a2fba440c5bd25d11e4e3c98e66855341c480481211ce900fe0cc820f007e0aa210bc2dd011213248b7821690d3186c30e8c2890c314ac0fe485983864d8a3d0c51b230a4f847bb46b78f4217a2104c6b704123afa41ac24704d602c46da481f85ea43323e0c2b91a0d1eb616b8d728ea3440c3c0474f84e61eaa220c42508811d2e17191551ae21a443dd8503106917f62fe93488e7b0b8c92e473789b60592393c4c524611bd633993328de70d4c15146e78dce259416989628dcf0b6416a89848d830b7416b8ada8d7305040a38181095910ae4399016867f10ac19f8a788d6f021c1048fdf041e3fc234cc331232d1a5e016803106ca1b9c1b4433f867e10ac19e8a668857220419f43798856375a12fc25f084a0de20f5c1e903d51a162d99251059119ee6b681c303c50fbe84983ef1de1178613d81168b2f0cc41c3458b8386160633293731b2a0a1a2bbccf50c9915ce233846522f115c69ba938b0c2d15a65988b4089f313e42c3858f14cd13e65348595156d110e2c58aba80bb017448a84430b2e164466c4443922a110c67044f389e62bf2221c52f122a33921e3c02d003207221dbc04b00e10ebe16b82c686fb10e42f4437b866a0f721aecaa70a3a2a8a17dc93f0a9d0bb61a18106858b185498342b386ba010a130c5230b3a4c0a127c6630841092e2fb84c71ae509163b381250d761ee211ec4c7047908fe26389a8847b03fc6b9423789c2375211ac447231d07d664e84e7197907c62ea845083d716f497941e38ba615420efc4eb034105e651d817905ce458a0e8c2e704e6043c7b341b983d209cc17382d5059106ae3048607053a0a1c19c8ce682f318e4511416f87720a720b6c45906861314235413586a21252079c1c1050d039606d80a081a3187480c40678cc6059202ec861188621a4625400b81ca002a02bc28119d1008622880f308aa17546a5400b9d3630bc0058021026a3a9a010c17900163ae40338eb704da017c37a85e70372094c05f400b80ae3ae40b68ea30ae615b40338eb701ba3a9c06f8eb30bce03447578395084a3a7c37a8d0d00163a6c0b78bf70ea21a143d68dad1d55002e0b68ea300ce3adc06e8ea701be3acc2f380d11d5e0e5421280c100ae155402e8e9f00be00840b581d117ee1d3c3a8874b24361a141bd813906fa1eb400583231d5a3aac39e8eb1009a06ac9c741d181be3acc74f86f509fe141427d8eb482db034475780671d6e) (ReplayFast.packedGroup 6 0x130c27387b28adb185423c4539800e207441d85390ada4d6c41945398e5e205c29c87d30ada0ae48dd880a8adb15b442345398b7e186c0318065000e15b444786f900be1e0c3ab8895105e12342438919120605b4479844707960ce48ed8538912b15b444a877d097e211c2458824912b205c16988108adb1cbc31e856d22c5223e423859f1039222641b859d103921862ab912690af16f48ba47f98c2a0a1a3f5c09f0baa08ca3e8c5d326b905c6032806109be4f2c28281711ff111262e584488f5b131c8d54763a2ba1ec43dd87570e4647346d4473b8fd60a72348c8290fc220942638da88ca316f42f445af897a4f722d6c28b057d15b616f806300c20afc13b853c8a67146c2c385328a2b117c24ec3510085119e30d919288cb18943138888887f0b5416b896c877f0efc74a913722790fd630986090c1e18542bf93190ff10fae0298d20877f23f442b8e8e870717441ad84d9001d0cce1a986d4860303e40af4183830617a217bd06f200e0484739411982321d8a10bc21702a2053c7b7421780160534778414393ba13ac4e941198e76054c0a68ecc8227044c9a188d51575044e564889514dd00f601e83b6819301dc03e8eda8073141401c40c193ce13ac4ed403d8346380c01e93df11bd023e1e89112807b237c31c81d907920ed401e89b680b330142758c0c807b38ac1e48113020a03a415c83b50c7207640259191015a100c686808f092234f4058803d050206d402f85230ada37b4430838502560ccc716822f00b2137c2dd80d712be03045ff8b9f17ea305460c82d71875030606382db19b20302063c61b0c3a3252060cbab176a2f5461d8bd8811f38ac0d183bf08060a04025805f22a60fbc30b8861070500f601e804b05ee0e1402cc5d5080603a46f1403d80960bdc1c281ff042e18f40638e2b03460efc1e482810d8615540898105071a017c1da840311be46440748639015a030471481191bda05a421586172712454c24884ff007a002c02c80c91f0e3e24020808e819301dc181823b1ed63dcc0648f6c80b305742178ed51f42050c7c285e7137d00f60ae810502d200f402c8ed51e363c1c78a85e723ee26fa02cc059060201f4211811d1dca145477943019dde0c0c784403d80b200f408e808f060241da047c42307d610fc924808e860341748458d3b04761f4208cc05f0096068c1df81131c561b0c1e48281018e18f41da840311be03a48c880ad01620e1471480c103b218e40ff86190aaa0e3419983f50ada21841c18ad50b5e0fbc68c920709be1264180817702321a420bbc07b00ee01f478041199c16046408e817700b23b9477984650a2904660bb8e0b00b200f408e84650232145411d8df12129046682d905d20c6046482c446589fe1242180ce0b001601dc23384651f1e13fc1808303138e16b2233cf991f423e5c08c8f9a88cb01640bb8f8f0a2a0c0c7b943f58856119217bc3b511be0a960ec85dd07e908d612d8942842f1864063842f1c560efc1e48281009606d402f8467090e0ed420188df232203a431c80ad1a7a343411a8d6f0ca2224c8d38dcb0ae60e0c2dd866105ee145c26f82a5111e25242f38a49042e27f2152cbfd182e302c5f9899f01fe0f4424e423580960f2423383b50806237c31c8d0d1c56068c1df80e91a7a464405880ad03b2121c31e80c70502044c082805f038608d43d682a5085637bc9618ded07be38b4439c4df03411eb68c880b1015a017c9038ded0c2e115c17b888f14b2252443985e30f59223e3b387b10eae2934525888f129121ce2c98a588f5b18645fc8b9701fe1eb2233c1a3077e012c02f92750806464407480ad07060fbc214c63d09210fbe8a9847887070efc3329277112635ba063c04b2322037c06080b1015a38ac0d183bf0792237c15c863901d2100c14086c30226017c1da8d0d018e12448a98def08cd031e9ef8639020a01640d18d3d08ce15b46f7842b115a05a443990851ede3bc483c908d20be40ec0228151018e08ec8278e510ca20fbc84981ff08520e0a439c11d1f163e747ab800b0606053c4a44467a13204747dc446590e64592215c64f0c2e0a9623384650065050e0058f9d07ee3e5a089c11311be0a9463582848227237c02591910166480c31c81130b3e0aec13b82b919e20aba089d1a511be38ac14986c30096464405992030c72037c05680e908060efc0d181b500be044c7178d0d06661064215814322a637545404143877e03a4025919101be017c20188df015a02cc9018e2b0d860a4c8d281130c72068c7178d0d066610ac20c80b1036a2a046ea80f9006611942488d3d0285375631c86171b96146453c8dd5265229fa199c1a3066607f41ef91a7070a1754117433386664b0a717c381271615be1c0856f006538b631c857907ea124443083851a7a49dc68c411380964644696805f0096464405680b32406237c71582931bda469431c81129bdb18446f64e298cba378a439c02f01f215c2215c873085638a47634e2ba3a6237a714c3f7204508d62ea82349a1b4644059860b136f17742bc49b5936a27044db89291a19388e17282db0f95382e21284232271380e0258e029c0f2b24509825b14b5380e9f981dc9bc749d41174c6b8536237a624d24d00d52c7631f87b10f2a2c7410085b28f9f06344c9478789824afa0b9cccf09ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e3c16c8ad28b17371c0af43ef82fe057a000c00107dd10ae000842a8adf00042b745818002162a2b9c0010ae515c6000867a8ad7000434b453980021e62290c0010b01144e00085708a17000467440578002015a27bc00127b113a6000935e89cb00046b644e180024df224dc00126e911ee000937288e700049b2446f80024dc2235c0010f89119e000890488cb000435f4445800245e205fc001017d102e00091668067000401943d78002454a1dcc00122b10dde3ca878c86170b6c0c5830a861f13843d943098c4a354a161c8b1132a0b7456e42ab8686268a153c2d305ae265213ac5cb0b7e308a133c4c7098a268a12cc4c5068611242fa85f71a8a041a122caf3200108fe2e685bf15dd082625c823e83fb04b4450870b280507de2ea809f0461073e34585c5093617aa0e5c1930f9506de579885a832310bc26f935083130b541698adc82e30b4c233416f8b8e172c61f40fd84b627fa05dc4f914d902be8e7850c80cb17448c7406383ae4d02002cd8d022900060008005057a1cba030c2d70479017e28f83d6808b37040b240058e5e01149b68005090e209402f87e1108e000423480ff27be202c910869080bf000423d80bb015e135c69e80fd06210116423800127be0112011c459168100560e185d3111500169b68015108e0014217800100460adc405862722ae1ee43bd83b9092220bc03084c3096e017a030c829105e211c28691af031a138402fc7e1186e20b2011c015105e001400083b9004620a40b783131b3a1dd2011c491002b211c002936d105245743d88757088e208c000867508f602bc00a8513090e2094475816d0fc220cc96692f0800b000423d806500be4db442380050cea008c1e5848706722094414845922ba1ec43ab846b0f5a12d426287e10cce208c20a844e80470014423936d071a018c419888902e2208c01184cb105a210441d83d119b5008e0b880010cea11ec05d80af00c200540118667259a151440280a503ee4f6c958820882e3000423d81298ba21aaa031d36d108e00142c280010cea11ec00a80230a5e21042e2806309aa199c41d85d50a3a20140e493db08ca2c748b940638b0a0004411806302520adc23291891075018e1a18487104900164238001000a0adc022c80b22ae1ebc8af8188800b4db4002882f00c2017c248835110464a9c21c8840800b4db402f8065079616140008847071a124441493b30f721dec0b782b710164ac40228005053901169d987b90ef61f74417806300c2017c3f084c323ae06340b88fcb09ca13a428682451fa6383c11c8045054d0626414882f1b2a20420b7c82f0e762c943f041498b964ed2094c001024f19d418d410d8ada0a1a05cc2870c2a0a72002c0b908be13dc00241099c7a39c42828e6e8203457c6c140fd844e09aa075c30f0ccd03362e88c4a80d333bc69e405585ae0552003c4cd1b11001648382aa800320a49b68069090e20940008005023a048429c881d26da01a406687b10eae1be405d806500be11646d4846f098a0ce4411844711b60f2c402883b0bb621042c2889d110100169b68069090e209400088290212043c40e86250a72205c06687bb0e461ee435d87b10eae1ebc0028619000e015422c80fd023e040441b812901d615ac37081270fba19f41bb810d0176019402f8023058607f472e41278ad61b8413a80550ad6049c37041298a72000441b8817000e207400280cd0f5e1ec43ab87b90d761eec3918829021e03f408084590212189430c8055060e0c24169823901d6073c3708275024f1eac29087dd0cf9043629087aa81fb189409486190ec636a422c82410cae03ac23781cf061600ec9098693279103368e2915d0c46243a034c0cd102e20bc0c980b90002207431e86f926da12440b7882901fa117c03440cd902e20bc0c98001103a20a48ae87b90ef603f423e80cd0a1503f6032805f1212390a066c81d105e205c0c986f90c7a20a48ae87bb0e46000408680b90922136c0af800526da001c02f842508fa1ecc155865709ee129c1858479019a0ef40f393c11ee501a627b847d0555001600080050242018c02f853908163962002c00100c6001408f8f5e800b018c02f8e388003018c030805f0002384c2ef81231e61000629c8837103a4db4032806100be188c8e287b90d76177c0008e1d024e155c7138e2507860ef47108e1b084a011418f936d102e064c41784870312064440e91c50f5e1864057806100be01543ee8829104a052407e84591c2a03ac11c920a8003205c2ef8193031206440918001103a213c21690c0800320bc0008d3d0df10006417936d090e207440b8623238a1eec39187b10eae01a40008005007606dc1208239060a195c2398824836f207431e872f00aa34c492185ad039d01a64278557103a205c00380690d261a5434d92130db61c5c0db8d410012046c0e741b7a6da207440b8623238a1eec39187b70d16001c05d8061048208e40e583050caa0b6412c81b7088a223c1338f32911f3f941e18fe6909f01940308f3a8bbf14e405d80610bbe3f7240ec539106e211c9b6848d0916213c397806500c6018424882b925623f2c7ea85570da11be63f086f926da2074417848d1052211c3468824903b1cbc40b806109fe063c24882b92562209407f8f2e8df34db4243882f091620a442788470fc2) (ReplayFast.packedGroup 6 0x25d697f83b8921300740504907a5b627aa481c903169e13244bb4903898e13144ba48fd9206131c47e454f92122664543426784ce153a2ccc6250c4e2daa133c0050c7a16142cc826707e21a52133c599136e001431e826d0d2a241c13384db15e24e7c4e94ae7837e0f5a4a1c361069e00ca483c267136e16142cc80050c7a1a542a9891d04da2ba432b8943092a189c8e286751a7a1ec404386ef15de2b9c57881b5120e0852578c26d0b0a11ec97b4aef874a001c2a4847a95d3166448e89430c4e0b1c4ff82d51461099e2c289b70b32001431e86950aa6099c2cc8aef15d2189c48e82c695df27fc16e894a95d316644a14ae795ce12ec5744aeb8baa340a56ec3d50a2d1666002859915a728ac568ca4303a22a723b8c4c922a9154e29185528d0f1dc43438e8307363a2a545ce6b1cde0e648804a638c4219aa4e9c2bf09c126de31e8492935717448e1499f92ba0b74508491d923a311c2e18af09287001450c491d8b7a17245774919898e13144df4909898e12fc4aa48f385ba0b6c4fe48df899612ca46dcab11482256c1658aa691170b5c16a894290e7000442dc4d3092920962a0885a8fc30d3436a45e583ae16344474591809e05922b9c523253e0c94972456f85b20b4c4fd41d783ae1642007c00f0b1a4f54562400f801e338c2e08c768aa70d6c36a4453898248bc6bc42c597e6173c57141df8ba6352a0ebc5bd0b922c82007c5bd0b8e31d2002c45303be0014243854e800b1f8422981df0a46134c1368585001e197413b8dcb08c20b1441681d70009003e3f085230c7209b42c293b717d6003c2a5855325ca11bc1ad81d71066209444541df8ade18843f081df0ba617442dd8619120a24642c68a0d14f613146a9867f05aa28fa0efc56f08a61f8448288f30c4206842b9858d154a077c54c4573953a077c55441a191b6071c2a781bf10e6070c136864f099615cc6a588df238a1ec43ca89090b1a17944ac81a109be4b02484cac1111e068448e84df264123ce3f0858526ed1ece4ae858d12b115be48482770fc218f432e8665092609b42c2800503ae0a1c47d93df07e217440e3856f02be1b9c2dd88f30c420b1c3d9939a91f707642ee88fa923318645088a8f153a29fc26283090cfe0b5452149098fc2148c31c827704da161481481bf038e10ac4848a8303be2a12484c7e11212161481481c7037e469c31c827704da148c215854b06724c5c0e6c1cd15264eec53a490f898a3192484c6390fc2161481481bf04ee09b429181c70856152c19c890f0b32297c531890914c1243e5548a8f153a242625c93b8920f241c2cc89ff14d607a45184907a3e62842482ca8b0b1a2a3a002c5230c7200142bd490394e213244a748fd898a2532479ca491496202452648d58ba64d82229c4530a9e1f84136858508520d5447281c3037e071c1eb91d3056e0e0c000829d096a235246fc8df14b123962c282fa91bf163452a48db958a163455f48d595f61b9c8aa48c9912a1634450caaf097e2a2a44acab3097e2a3a447d1511421164667185c31645153e2a7863d11c9153e2cc85911581114e3f085850c72148c44a842906aa153c45087e1112a10a49db865d0b0a148c1aa863908a615ec0028615111d114e44a87e108520d54229858507960e04291854f276e197413681d7038e20b2002c6392546492c002853c91630b544fe48a18096464401e8d2d0af520961ee8824913b350c5a448958c7a1252447c5850a96199423c488b8a460d84416449783b21772229c5850fc218f424b91a708a634b41d688fa892f148c2c2844d0daa0d6c24b4889946a0b54501400f86c21614007487384da161423384e50a95210642084bf098229c2420c841150d0eae1d5803d253d216e23a8616904705fc5964553876e4e5c2a946e78dce208c16b82dd15a1213e4399350908f4b3c65d42b190520ac2420c4bf098a29da41dc4bb138920de05884fa9067193c22f8616905f47d4957482d87ae13a2414c277052e0a12412c06b052a07e2411c2db0dcd1f869ef87e0903b16fc56247e18fc2164c52c8a9d0c42290c8ae87af22be205e171866a9023139c5e1480594861d8c50845e583160b6c26385e4847b116411e45e5a37e1794163468d8d1a2012405c4c70972277a3f0d3df0fc2294a402c48715111f863d98a3c8fbb075c9d3431d827e0c723e2cdb31b511ece17191628bc7178c2f28de885e30bc405f47ad89ce0682187c18f061d1eae16d815484cf252c2648a5c81cf099c0738c1c85970b5c17393af09c604b416587d28f330704019478d8c9e132c6a5477585ba4ad23b1c2d525691cbe61584e309d630b2385c09f09ba0582344c10f04e60b9c34491c08db70b9c8af92370db6472a37cc10f27891a2638086890e121b6e26f86db280519e627186788dc3043c27586888d2b1a5453746db82561f7a35fc12d097a4a0a34bc1e926391a560898a191e8a28c2348c6751c890826104869113491a4e17a81130b560afc87a423f847e2bac61f4691898e12f4613467d91a62cf446982e7171d19ee30d92448bef03ec15980328beb17d426484c3183d17d64d584c11345158623c810d08c611840e081bb00650a9e46482a7171d0ab69fc850a84eb159c2b082ac82df05bc13a8c208bbf092418c42e185c2064c9458b468b5b396c0af41898312)) (q (ReplayFast.packedGroup 6 0x2524517805514951b4e4a486d314910fae14483eb0e752c8e2de888115da23dc94485e893e303fc4fa498d931a27c2580cbd1048a2e9a571c5c30b7a2b8a328c43b0ca12bbe66b8375187926de0da8339136d2ba62e1866c8ae32c8c4dc41e3924615c40f1861301e5266e4cd818b23f2303a159c61505650b8616982e0890318ac240456b805215aa267c611099d11ee23d886da4e221b256cd27115dd018e29580628a6717142994ad1805e4e023f0c65f02c9149629287e0819301e406440c78c32031a53dc4611ad129ce2e293f0849717bc125425f872e097a2b5c01b0ad5287e11c8df6899f0cd42674a15898a33b22c0cebb0b0115c675d857080bf18bc02f44e189c20a224e9cdcf0b8a16f45c149b783ee4d2c69a499b9336064c4f4499da762045a23dd27108f5263e4c78b9b05ae26724c7c2db05a6263a4c6c00f137a09144e5496ba24a39fc1c9911e921f03cc6274485890a2d92483cb1719a62dfc0dc8bcc920b49c4458c0b915d20a1a44ecc8f0986272a445c1b5258e14ea444c4b70986277a427c6151ad20aca36ac97b097a2dca2c6cb5f097e2dea159c2b309350c0612d926884cf0b9c5a341a18f461f4c9f285ea82f34b6c48384c918d1003e0d0800f0ba616140e1854d0c263612007c00f02f2478416a8a4302f2003c8f082d50b1a28fa0bcc00504ce06841808585109e22740028267034209845d28179039b06fc1434179801e099c0d0884f000a0cdc8ab87af22be09845d2852304da073421581790daa0b540e88a048dab35e451b4337942a0b544fc41cd84ce003c0d086d5111200141308ba50a4609b42c281cd11260cdc01982c716de05e43d7875d11160b544fc8a05236e281a445ca15147246dc51b4337a34e148c1dc8336839b469c19c81cd0eb61ee45b7484f8f66003a3f2c94f05ba280a3d9c88b128e0b744fd46d584c209b41aa93b711ca15be33281bf00010c060d080050b0a18f415f80150602003a19bc38107c20cda180c56f116228ba163c6650cba0c0430b41a183422d3c0d082c68d5f1abc4c682dd15b11abe16a82d712d506860d08ad08613074452141a18b262a5c0e88a3c82e711643a787b0801f001400781730b1a289c002826702e6003c357858d03420c2424391a7143a286c2628b968613001400781730b1a289c00286d5001e1abc13391a7136e05cc2c681a10c3219fc1848a1e8dab1abc133835502e616340d0800f000a09b430c886d14462514513818d234e1f9450d46af801e05cc163c593000a2892007c6d50d5e003c0b9859304ce0b1c55684b709822a8c28a8a788dab099c24386af8d5e003c0b98593058e2a242c984bf15591abe0078173058e164c1338a89098e13144ab8a79088e046c4278a52858f003c31381730b261abc55c400f8daa099c1638355234e05cc2c681a1001e09b44368787000a2e5a36ac267058e469c007884104ce05cc2c681a11a5d0b1e0b9858d04ce06840078aaf0c4e09b436a82c706aa130c43687b2834316f455f91a716b9003e0078267090e189c0b982671a5e06848d3890f120a2a0a487c4c514e624160e8939a834316341338585120a12e42628aa514f61bcc2e881a0903b12e44874485992e2c040dc8bb282e7001459689d302e6121426d826704da207456a8b1b15cf0d442b0481d84ce121440e8a9d15660b1c99784b714fe0d440038aa893a709b40b9848504ce0d54436c0b9053a071c573481d903a1212355c93d1ac224da242c1730d562a3c5a78627090a2acc25f886d058e36ec58d4485890a2a72436cb4f0c4e2b544368a7e890b2d3c133817322ae1ebc3ae86270c7a0234002858508b2043c241848509be0dbc1fa89d3088e4d448c049d395aa202453f48c98b2209be111826e8d57188413386ab234e003c1638a7f098a2a3a355c905169e189c00786ab0dab232416346ab969e189c133800504da161431e800f058e131453f83530daa1bcc2e8860b0a4a1aac4e9489d89ae2fcc6a588930c0622725f9c26107e2469c5f94bf981f20ee42224bf39a7a02946e080b301620bf46cf43b980620cbc1dc4bc386b2164417d45e586a61b5426a85d10c16199a0b9c1730bca099c1aa88e5037e071c13683d717860014596800f058d2f0e25a84788bcb05cc00782670c4217943d991a712320b1a2f2c62102e6003c2f293ed120917960b9800f04ce469c48c9154801f099c2c28bc3001e17940e186f29787469c1f88afa82e725745e18173103b121c1334173969e189c55984c322ae0b1c3dc881d0ef605cc8eb4beb977e0c5a59bc45d09d62cda5ecc5bb1a062b525e1c62112ba2a3c26382c7103a2aea5d2c26d0b0a2daa5cbc6190cfe1ac48ae82c70c4e287a5b7d15d22ae287a130c1c704c12dae1fa8381093520ee494883b099212f46264b23896e26ea4dac9b5139613144de49b5898e1324628483b8cae24a441d89b4923324645914b5d8b7a4f5a5a9c2d70d7d2d3e0028a2a8a1b06342864b49969227342618c90969312fc26389ec965b18943138b6e9647314c26489cc9643062c71148479936211a579c2bf00292bc65d784c517491666311859883eb07d42718ca68e6b1cd49274205840a0a12577c73b050a2ba61ab8347093526de4db8b53098a2d724dbc4c1097e2d3a4ccc49b05091e1e3c38a77098625324bbc279050d) (ReplayFast.packedGroup 6 0x176c54f8ac306ea450a001c0030bb2450c361c3972291038e26989790cea199c4bf898722da08a4112806d0a2e038c18c84650d8615f24c3c0530cea0e142be85dfa496177c2ee497f850219d415b897f22da18ec487497f856e014c23a81c90c76069a001ce4b000637aa4bcc3b712074e5c08643e5804216ac24a84d305760f94306847887cb134c33a86670a8a043215dc34f06c2151c42f4021892a0aec15881f90cea0c6c18b80e1048e008413542bb8562240c15d8cfb07ca25e41d0839b1cd125e6739839d21f5240e24a867509a60ac40fc86670b5615141444865996213ac66242bb95160aea1a5d3350d6d0ace1a582b290bf0adc00f847285630edc14442058912081415882bd0ce64a8c37a831b27be36d2158c489057a0ac4432898727be267415442b18bb2298437a82b1057a267480486f523a244541c4883588fa441a102c6f5057a0814432898727be0af44ce924b0551081610286f4857739cc88783972209081615e82b1133a19cc1028389063620d4132858100e6169415d42b1857a4f6c13b863705de480c158449b8c260a12030c48f00c2124a1a0ca2d021e2a7a0d0ca8107a22aaa077c58f1585018615e8377068229849ef80ef0682297c22c85bd034225cc0308b2a834319d415e93df01de0d044f5859b14be16142de86330342275c24d4341857a0d041bbcbfd10bd0d0615e93df01de19d41bb89eb0b3618742c285bd133a240c1a081a10f063ebc5db8b8316d213c44ea43418c5a4c7c1a089789207261c0fc85bd0cea11644bf916d13a6043c481914f166a01844bd49eb8cea0af49ef8bf30b490dde15e93df133a19d41bb859b130e07e44f5916d12fd27ae4e98a1d021e2a0a4bfc67510690dde2d2897f15de2a0c087837693af1d5c4754341898e03fc1a049d386c60cfc7ff437796c22cbc565805f06ee07aa1a0c3411ab63b8a077c95d057a03ba4c3d1a5051125fe2ec90088e9f32ac0c689da8da307a4581456f898e12e44f3449b92e6269c4d2898710d226b431684590a3a1d3c0d042059ae60c6a077c6730dea03bc18d410994ae081408442f786aa167413093b70ade4bda0fec2d703f90816563848b091a4f7c1028cd313ea2e2c65a8c9709ce37fa102c2bd1746176424593df133a123417b820512fe275c4e5810f08b2139c99c4205857a2e8c339848d09164f7c4ce85d905ee081424d883488ff441c8598557222d0bde654913316f9081654693df0ce60bdc54680ff04090bde2dd85c515aa274c8e18cad193637fa102ca41040a116454d4205898e0b5c5a040ef8512081491480ee85772a2c17b410994ae2b1c00acac5057a0424618801510ca0aec2ec899d22662d3200ac58527be26bc00a8c39031a0af4618899d169a043c3684109a7be0af4339810917fd0f968878e6f073e43e21d1c95b05ae2902084c2bd0ce60e8c4ce8c0d0212274c2e28bd907ca32b2084cc0d002a0e8c08489eb17960b5c60741098b0a0af4339899d002a10ec18d831708fe36d40c3819d02122e640909002981f33344f58b7d179632a430d8b370d1232fa606c2bd0ce60e8c2c0883497e720d4577c1c305110e8e2478015958a122454682bd17e6303424489b5181e0e8c9ef867315de005441ac31b106a0c5a577cbf30bb20af49ef899d0ce60c6c23f82a88747335c6378cad187a2bbc2c78437067a0e8a607c52f253616941b184f921f5303615e84d5181a17446a585d91b6d303633982bd0b4a2ffe3268bfd8c120a125f9c489151a0af4432859b15720af4432859b09122fcc1b193df133a19cc94d831b08fe3b647344bf389aa0af443293df0ce60c6c18b847f03f2462c41a4bd18eee2c925d2cc8b097a27325cdc64f09a24b3240ec81d267d149e293800c972f130425d84c913b9149e448835b09b217449cf92ef009e000429380a101b619bc8d849c992a612e44a7480b9016321c25e89c8970731fc26389d4937712f425d89ba96df255425e8aa0969f373429c84e895c71fac0fb8243274504d609a80068497092c320489d913a12fc26389ea80ff020c03f923a936f14748c489b720712b862e193849077194c41d435f8c2609ec13c8551069a0d7c0194a17a73e04341b0847293d332ec25e89e892df410469382328937070c75d92ad05060d241ac849a91ff06ec23948f386b6001a42cd39f088916062c08ebb0386078c6c2939f06c2126a151c5d1203e0a8a159c2b3050913861ad886c8237070c1aa81e280ab0154514811b09c11b4e55c85c51589138602a8a5687d72d741f5405589c2015400786d300aa285a369ca2b13f2096c44044e18c7a216400780550c7a28942df851d20ce120e0da936280ab046c27085bd09062d3c00786270c7e1ec45cb80550c4e18fc3d886b10c3225244fe88f312fa1b4c25e835b000e293a40dc18d15c1138652c8483172e003c313863f0f761c8c4ae8a11031623fa241c11b001e2d3c5b78b83172e296457184ff0c7a0afc40d84e1005e292c313863f0f5e1d743db868b0f621e5431e82bf022e29340878459092625bc8038483071a0ef42ce83c3079210b47ff8a552006385c28f803b03063df25cbc63d10b22d3a5c1cb6f08512dfe1db936296df2d3c31e82bf16bb1cec938834f09c12d3e5a7811b14a52d3e00786270c7e1ec43c19039036a2cb631e936280ab))) (q (q (ReplayFast.packedGroup 6 0x3e5c73b812320e5100668b850f080212b20d0c4071652171458f40a78342029c704478b9cfe41f40918fa08dc71e2c371490f8e5e217a464c8c912d50aae4d282ab135923264648e7707324462464c39f072239e245bc5cd0b8a2c5a42fcf9f20f6048c73e46b99c9e1ae242dc39f0742446a40ac165014a02c48b2478b85aa0b645cf46e395b60b4c57246d1a262449c1cc8e8089c332643688bb4887f138421f91190736448a270d12509c244a22edc5db0dc633823afcf1b22520fdc88f45698ad20b9c5988b928e7720541d08e971d191c1616d896c8dcb39fc894839722491b8e2e285cb18f915be2b78c8d097a273a36fcb3f05c60b9459746c390f207a445b46c1977a32dc585469585ba0b644d0461f831a062c60846058b8a4cc22edc5c70b8a31ca290c531133513861c7911e887f0e541c8911a832b096c0ca443d873a39fa21ac4c318bd10ce30d91988863415c2f39078882b18a435b440d89f612ba203c5c90b9a33821f2ccc322950f3e30783a5876e0a1a1b5d1dd06310d8614481c1133103be2d580ee85d710fc3608992857727cc6628bd516a62e1a159c5470b4d08868a186c31d31081620a8164839b36140e1861307b1068e84b8397212106866eb812302423d0a077c1130dad038e0778ac88197038c0d080cb023a07320a7c10b06760e4c09b800b0346053c7a941a1823e06840d141cd8ebe38120d1cf6907263daa0d0c12302423ce41c98f3a82a316fc2de8aba817b148450b4045808a10d421d8a7e808b2acc21b8a76803f422474381212035000e00f800300e201cc820801901ba019c70f8318803f000c00f82bd008a13740a880bd091d054693882b30e750116001801f057a011409384d70512232469e40458006007c24784db0ce60af4142860f0cce1cec010804512fd007e001801f092a135c05ec1271afa474c943815e803f000c249801f09c2000c249801f092a136c0af8d3d0cea16ac08986d7269a105420880430d4a145a00fc0030926125469e867509b6007c05e886d0b02285c0e387cd014a152428b80b1074a13f205ec0030926136c24a815f1a7a19d400f82b70b56044c36b934d0b7602f4028836b02a233bc99341518926136c61a8339022616ac6e382870d2a2a2c0d086210c0a18fa05ec4db0172001c2b08591043a2b74052401589b613741b14003802a1c1415e800310b625e2053d3c11c49000e0a882210006005438282b7014e0af434a910d06b602f40cbc00f14dd02f648e80bc82a3029c13c8705057a07342d540bd94ba27fc537894b09920b749c24003802a029c0a881bf044210c426c83390e0a0af42d581130dae06940dd82b708ea27ac0d385bb081a101c20a80030c3e05dc31f87b10f06222c08985ab034a068c0168117032e006c3028a0b15762a5c5128555040a02f4087843d08663fbc7fd8aed05d64a4a110c1510e0a0af405381bf0b5600b42ed41518e0a029c018801b10bd029e38282bd056e088434a80150e0a0f94110836100a60aec15e835b0386152405389eb1ca61b7c37186e50dae003c0a889b286c30054382801f057a0adc49189430d29088600a878b0e0a007c1f2805307ae11dc15d82bd06c2044c36b89eb0b760a040e485d5121e187c001863f0f621e0c44587af22be1edc34582b727f2045c1b38325079e125433a8cef044213dc0bb81ff05fe275255fcbd3170a074465749d593aa2ae23c5c0150e0a0adc491811707ca0aec15e836102261b5c19c89eb050e2a2c9a3878a9517350c1fa478b83421e2c2cc863e8f1716ec302c7b70f161ec43c18a8b0c0a3b2455f4a8b956e2aec54b805f15710d861b0800f00050d861f280150e0a0d3c1b0885f0a920aec36b89eb8e0a0af400a849508ee352a15dc2bd057616aa4ebc7f900850f9638282bd07ca005424a84d3021927565918aba8dc30b9c13986e087cb0f9438282bd002a007c43981c70032176e00a8705057a12542698113056e176c23c8975022e1764084cfbf2056047c74c400385fe000c08443e58e0a0af400a85ab07ca1252382c2b113a90a8e228815681c7405407187051c3908162d581c9070a00c4151820493ab4f7c4e9c99d1bf5261e4a580ff14bd25fe15e8673063505ce0b98a0f0a3e28320b9ca13140a27ec4fc8a030c3216640b9863e91b7236c51440618b32190200ac061002a124a343d32506d10efe3d986408547092497a4205839209ac0188d2d25e9055e34383be81c70e741c9901c8043014c144400380c2081424a84d30042000c1518157021a134c07182b70bb611e4231811712ea068200fc2b7003d25d6308860712e9055e151815712fe0d3c1b0885e92ff0adc49181171866044c0d0834b87ea0a1a0d0ca9f145a0d2c087902082af055c26981a10a9231246a541a182ae134c4bc82b70cea044c36b8667081a309491f850f1ac62a7c51681a1021e40921a5ca9f06ea2b0a151c2b70b560aec1f281e305464b745648e850b0a10bc33a831905be0d2a1f2c4d30a8a11e43068d4a80070184102849509a600844bc83e50006038c2ed83be91cb2a7c516810f2055176e61a919681c709b408988e5037e071c000400389a625e400186d70e66044c1ca834f232e1c4a001ccfb0cea134c3338003069e0d842a4885e8007134c4bc82b70226038c14383f5003e213c0018d3f0166) (ReplayFast.packedGroup 6 0x1ee435d87af22be1edc34587b10f2a1e0c310820d138e4e141d7851d1d9240e433592e922124c740c1825d04760b049a285e917422624451803917ed0ebe4e3862116020ebc4c64259956229f412c8a8c86fb000c243837c877f2e2c5eb81d119690df60308ad50d2208363b387b10f06186448c820d06fa219c5eb858917650df64fa8589139909c63108a8f048a29fa12ac7670f5e457c3d8861908aa4e144f6825527ba260413889e484ab2f1c2718778842318845e38bb31a462642106c9bf27ba2ea20b6c00f27b6018453c816d0ece1edc3458061147a0df47a28b7a82db05b433a80611c8a2afa0b6c06115a9041e262834326d20912024d3db001e184c024810710820184310816d04aa0b542244107809221040308a0b02da0b5451e40498006121c0308af70cea012412a81071c8a29fa083c0610ece1ec43c18af7041a1d8c083853b068628d2106c675098a3914547410780c20efc3b387af0eba1edc34587b10e8a1e0c3108af702da08441068107068617ac5474107820e0ff42fd842f26a2137c1228a1d236a2a0a1dfc7670f62188447e816d0eea1f94122894c84ab28040db8a0280930184505806100922d7c63f81d1175d01260308049098a27ac62b81d115e10126001820b04aa0efc030938505aa2cd45db810f08b2189426f80c7009118ce1a1853a8c27000c10588b1077d0df61be8aba8093135c69e815f0092371c053425580c22bda042c255063102060408085096115362e485c715bd11ee2e78c64861b01ac18681f888cf135c0af42bba71a01aa0c2c1850fbd09c617393ae83af14042f441738ad219f41ba81b080c301840f180611d76075c59640c787864d42030c37f0576018402a8003168e0a1a030c37f0c7a24fc2a68467018e0bec23d800f0aa2198433282870c7a1d9c3d8870908e609c457d8055000601840b9815f02560f0c28b84df0c260b549c282cf098a07a453e4613947e430c521456d94422a9c50381b91471119e1bf846688e728745018a3503722a32233c2bb00aa075e0018359069211ca063c0c727b62cb2063c2bb0c7a003c063800d00aa000c8d386210a9a182c094863f0f6218643d9854f16824e1444781d70b924f9c4fc42bb841601520b6c6210ece19043d8856d256a1ce206bcafb2709031e1df846705760a1c17580c71bf2035c3e1875b0c2609c417580c71bf2035c3e1875b0cb21a3c99a8b15167e0b9c14789791f0605b4360461393262ed44758bbc8683132c25742bb88ce0efc1a08003090e37e417582bb0c362e1c6588bd50d121da215dd2c50f521f0c3bd861305761b6c4328b71164a2e02309c993177a2c945e74341877e0a1c13d8b4b05ea045c15f834088cf0efc23380d705d60a1c35f8003168e18ca233c3bf050e119c35f456d9416173c53c43bf877e273c1df8b7300a90efe1438055077e119e309827b04f2000c23385510cca15b258acc8504ce2d9a4e7c8fd15ee1ecc8aa4865939e260a35fc2f5057e09a47038b4b21990aee59582bb13e6279c4c189db1382186c173922685774cd415d861b0f52472435f8b71166e2de235fc27305ce1afc58a828e85770aec5c38cc510ca17cc173812d0e1d2dce00187b315ee4554243878686830d047fe43bf95f6188400788fd077d0b2e4ed8bbd05962dc248ac28716a6245247fc3c7102b057c0b2804f10291f9e50484bf14051b4e195852c8c4b18943f3415182a21b4a2a6c5d111fe15325b5c95f1502022450948ffa1fe16a2296c1a70a59215e268813f02bd1666641810f16c90d1e938856106ae0d1c47f803280c31664007863f0f6e1a2c4208857001e018416a8172942f136c50b8b6102ca2dac058938696d702949068b6a84df013c1374b6b809e02e25b0c3c712452d562438002942f11ec26d8a1696a711ec5ae886d05022092224ca35147611245194779979a1de44c8450d8c4e09cc911443b88721432057c43b015d2cae59589e709762702595c4c9097a319a4e1cb2b138611744e24b4d8b3a0fc24f6cbcd05ae27b25a3c2610b3a2daa5a2ca0f156219b44ad4b4193f628ec5208ae9128d2cfe5b888eb13052ade28e851f156d2c060078b011761215e5218a3b06fa28ca319c633158e2b0c5168a45153e2a44564851f04e6116430e88569663172c6294b2b88b611644e848f381e62662187c889168a2dec4bd8b73061e2da2319c63316e218bc5c446338c6218cc659452791e6149a577c4d3273d27a6585808918b91da63b48cc517aa04b44f949c9939212f42638a84911322244f44a17837e071c00083550929268657789a105ae2e7a45bc8b7142d1e962e487a4963f337c2df908e962f25b42618b18962b043c6514af993e6130c66848b39bba22cc44b41378c362be2009c437002504ce09b813300152bbe16d82d313251da66688cc519621da45c34add9c2a3d8c71d811f1f9925a60c98968959700149c2455f8a36157a545cba5098e12e44f24a17999e172458a49eb96be13145aa49d5897e2f224b4c18b12d1273e34489da8c3f187c4e7819313dd1c1671f811f1fa102460488e088d2b1a5457286950e09273e30f89a093670d449f149ad82aa1c6a3d2c2d90f4926962628d9292f32f545c38b47196113ce27980be92d739ec807812120f10e7673f911f073a44a24a1cfa1095b404c08e907c880f)) (q (ReplayFast.packedGroup 6 0x44c485d90df1d021efc893412f89fe176400181e304d2165c17d8de705ea19f4898912b2176437c09791268a9b176424480070a4e17d427a872f116514ce2e8916a8a1b03a40b24501876e4e5c17d42e194ca28645238a3105c22982216d0ad085a42c2279c00515d913be361894089db166c32644cd9416096c55d42178bb20eea085c13302160e3c10b903b042e3b747ab447189c611c202fc4f5099a256c4aa895100be2562011c4c700450b162a682c4899b2a745608a6d226a2aa2259c6370ce21932242d1a7088e31c42e883530e6a463a239d2e70a024612224c51f1ad510ee39d913e80bf163c02f4435911e17242de8a0e881b02342d18e0704d2176487543d392be0b5c52243bf956a12fc54843af875e2a1c25c8aa0875f12dc93343ab949612fc52843738b8a1734508436b963206344b6435786ae0a72105ccd5098231f20c2ce5b030a082a18ec7510a65017e02f865084df139c3d042118c5e084212cc04f01c9017e3a9805e8423139c44b420b899a082a0e0cb970381082e22f840c83830efc1d78434833745c435a416d8c1e203a09dc055020f003c012816d0072066c09d81830a5e2b545aa81b50ece419c3d887af0a3a1d5c3ae81068307135c33a864f19de48e2083c183020e2d5c62c8ce518c5060e5b18c8119ca322209dc16d0072066c0e081bb036a000c012820b15b249c426d834705020f5c000813b0672188491f91890aba0c7407d812b0305082e0b68039036a1d9c3d88783207209620cdc16d007200940cd84d70b2219d469e80a504de0daa0cdc0250c7a05b42978af7041600e40da90670ece14743d887830a760ce412c8007142d05b631e802502da081c001819b0921081e04f86750fc245b20cdc4dd24e22b9a0b6c52f004a000c1038675088e2c6c9a884df1186009426e816d05ce28ac0cd8a28840f009431e87670f5e1d743d887090f06000c1038905026a06d481c82108583160c1d9857a84232a6c2b68ab1236e28a2103c7670f621c241038485120e12fc40242078a5e2c6c3b387b10e120f9c001838d05fe11cc3d8821105821d8c1038a40858312fc25c8449156108463d7915f0f6e1a2c507880710062c8a0cdc76715da0b7c0cd41cf89ba057c9d2804283371ec43c18ec906721edc3458795268a17a42f583cd085e095c6cf8416828b18040af402580aa003c01286210ece1ec43c18145207246240da833913ae00940cd81450ece1edc2ea81cf05821d9c3d885bf0c3608445a493dd148508463c68a8b27ba0842160c025033605143b387b70baa073c4ae4145804a066c4ad81450582236c3b387b90ef61ebc1b983ab17962c945dc43ab85ae1b6a1b9c89d0ece1ec45208df515890b060a2876716fa1ee43bd8b2516d9051600185d50ece1ec4310867522da1e340a28487058204b46918bb0858333245e28c89098e37d20cdc7670f5e457c3d8802507ce186c2978b1b0582000c1c683ab0876066c50883d30b5e0dcc56b43d3a2121d9c3db868b0bd2109c31087af22be19ac0bd92e9047603543d887951ac2462430d844914e6130c1e993dd10a21aca0cdc7670f621e0c21d90390a3a0eac00182c10a5e2c6c3d7915f0f6e1a2c3ca86210c3612cc2d784ed142244249748d750bd213bc06a885103361baa259c02509fe0e342978b1b07ce2844224c62123121d9c3db868b0f621e5488492e90bd229cc06a84270e4a2c1221dca0f0757000c160852f16361d9c3d887830c360b7433681550876147481c83ab151e121c559443b8ece1ec42978b1b0c362d14160852f1636000c24387670f620b740aa8a8c875718841d542c18ece1ec438489470582256c0dc894485833d144b0417996de130c96940258a5e009422483fd036a05e432a852f004a0b0431091730a3a31a43d68c5882f314bc1fe81b5058210ec0bc93e8887714bc56a417987fa06d485e8178804b003c1fe81b50b960b043108767004a1ee428e877b02f2256c4338bcb08762f5a238c4e713a10b06238844900aa000c243847107fa06d456a862122e617ec28e8c51058226f2238c055001e11c431380030b960ff40da80250c7e14743d887830a760d0c25993e9090e272c16b8bb08967121c4da447180060ff40da85cb0c421d9c01287b10a3a1e0c29d848706862d8a1fec37f07f911561a184708893164c53f43fd807201521e0cd330d710efe5cb857084ab095400143af896e26ea0f1c1c303c50eae2e18b1c874729ec2fb42758c7209d21bec5bd1c890b06263898484e30b4c3a5425d81a62e7212ac6750bc909161e083aa841b20a45df418399a632d46aa8cc882db3914521410d9f8613ca024cd471d9d00e6007800302da018401c8905009204343b387b10f063b2428e8ad50f5e457c3db868b0f2a1884420938504e24c743358183058228ca086c16d00720124001890504b10126001890500c22b543b387b10f064f6c33a80491c8a04342c48b591752074462d410d97662d942cc82e70a19012633a8003120a018456a86211c8a325c1228c78807301840b68ad50ece1ec43c187b700060e349ed804905fe0df401c8923041a095476481cf06721994086425580c22b541be817907464e12106c7670f621e5430c845504aa4e1422f84cd13da12cc1e683bf1aa2083427389d927ba2eea106c8c305821de201ccad50ece) (ReplayFast.packedGroup 6 0x80400180e7255634f4051841112d60e6c21e40e7822e0cfc95580a39cee402c090907280af005c00182bf002a0a1c011864907ea0dbc6df805702da06245368a19148e29840ca89fe80af000c33e828704f6045c02f4023800633da00bc003057e005431a864b0c92015c04886110a4614a400b802300a60d9c5758bee8047000c15f801500ae0a0431a869900060afc00a864b0c92015c04886110a46005c0218489000e07041db8bd9089a055c0114091850218d42bb869912e9005e02b828100060afc00a863522b6015c1408003057e005431a8699002a000c15f86350c96192402b8975091e0edc00182f501460a9c33e8091002e132c43b85bb01ce02ec20083c717de045c02782ad0a2d039e4348003054e039c3e5818b0361024600182f5091e0a9c434867d0122082400b80bb078e2fbc11f917b028e013c76a823481470edc001810a81230a9c43482090cfa05bc05181730f95015e02b8003057e192c07b801480af015c00182bf0c96005414383f51a8618542448003000e010c0b4809080af000c15f864b002a015c07bc4130695015e00182bf002a192c14383f51a860a1c13d848f0c2a005400182bf0c960fd43cf88df01ee045c0ed80570c920b1c001848f03c6135433382e10822029c4e48205023204cc907833a85c313543cf851708320f544849196858f000c15f848f0176005432581db03c70bd419f92ab080d076e31a82fb0ae615ac0ed82531a86465202bc003057e192c00a828707ea350c001867d04f6123c30a83f50f3e237c10482f510d2078c05d823f00ad0ab6134867d05ea0f0476a8add046b08d44d842ab8c2e0ee49724205938625744a78957229e256a0fed08107323902070c26901c207c20b9c17312e6269c4d189a919ba26ba0b9c18b167a2f845ee8be319ba2f9a00bcbe517d22f7c4ca8be10b8a08f200ac003002a183c1d282f500d60f3436c81731151005600a8003004e045c00b807104da0afc32580a683630aac20340918cfa0bd4048419d87420e5473c410b85ea4aac46440a3967a2e3c5ef899503fa2f8a048c4f5121d017e50c8a61067e043c8054057929628645908a468047299c4a58a19148e259c30d8e22802b015c00182bf0b4a008c051801500a601140858686808b0a040dd86490c8e203c15640158046015c0518003057e017c143827b022e16949cb9347050e039400a86490cce0674247884f008a113474a9027023e02420cec015091208141b1405f80060afc143827b022e017c6dd836309120b8202fc26900bd028e01180570b4a000c15f80a3076e0a040d886470b2e055c0ce8229a6ba0b1c1148d3c833b123c226819d039d0b1e9ae8d3d082208720d8c02300ae028c00181b503610b0e26d85608363299c5368a19148e29a41728e54814716940018201036202e400182bf014619f417a848f0176176419f9120840303a4039850d050e02c426893568147000c134828704f6045c02fc9ff0b4a29b450c8a4714c213e412d931a8047015c00182bf0046017c02982810146191c68040a380be0a04011805300ae169400182bf040206ec1eb80a28403000c15f8053021707240d486490c8e11d42bb405f80ae017c0119397040102ee338916c80bf000c02f40a38c8e1b4a02fc94b1432291c53482db03160b943e4402380ae169400182bf0c92191c02f848f00460edc14085970146055c05d8117247e0f1c8b68c2481770edc2d280e5014d028e1db848f00060afc32480bb1b8e4f3408b923f248203d433e8019078e02c41a0916d01463b5442f89a909d6269a05dc3b70b4a02ec05340238006015c2d280231a2603a4039841300e202cc058801905e60504085867d025d008e02b805f00060afc3248201004506c6143827b022e0e2417a88c9014e110c0d842018b4a0394143827b022e029a097ced51295008e0018869091e008c8b680e7025d078e19f84068047261c161823f1296297c0118a6081cb110c27c8ac080bf000c15f86470c92015c2d2848901ca0edc14080070b2e078c0ab844d033a340c90384110bb2053c02f41e380060b82072c003057e122402b85a5000e0bd40728d1301d201cc209807101621a0400c814103c6042e21f810b0c85078e17a84f50e5e19f489740e580060afc2448057000e16940728287109e05a62268967008a4adc72340e585ea13d4397867d01ca428c88e8521225904be56a894b1432291c53482db2661039684390491c92483c84d405781ca4d1c9cb8003057e05a432586490c8e07346f28b5306ca46a402b85d905ea07ec09781e282d3000c15f864b039a039400182bf0c92191c3258169091e08040e382810a663422100c0030bb24d1c9cb856b05ea07ec0f186d10c8606c436f856901fe3eb20f1c2f504d2176433e89ff214a432410090de82d34d1c9cb800309120d6c0b4896705c20114959412fa5561b42072c003057e078c072886d0c961924323848f05f637949ae84d7038e06fc140853f058e10ac40a40e580060afc32586490c8e140417d82810b2e0bec0df81c703c6000c097815701ca05a42478d170a6614fc6128577085622b417a814f0c8623220b4c4890a4e1132097c5d90006078c134859705f606fc0e38de7058624742a6848f0a664a040978d17184a196c29f923f0aee10ac45683e105ea19f4064816910be)))) (q (q (q (ReplayFast.packedGroup 6 0x18342e9811906a60d344b78c4100b608cc0b38e510775016e93a86f100b6020c32783e7243e0264207821b00d61c5439986fb0846035411c83bb0dba1194389873f06460de40ba923482d7182c0e2864f1b76174c0e182311b921aa490f8d2702cd05768d991d882a718b41738678808318b40204139896e1f0c3b6926e82670adc9ed81a504320934189412fa22a20d480441198aa2197430b411189ce48146bc40df88ea0da201ac03501be0e641ca8e4681bf42341d08e4281bb126427a40c5a5960c62058c2c90e221f6c96f8684811718d42764051a7861cf2026c1c300c1012e15c8014808f0b9c342404183720b9c7c9403f8b7a003c974403d899a294a01ac1a31c9500b600182be8047296c1718a4480370fa44f183210e99005e129808b1bde159c14983f4801703a400b83c9253201c405880190016047400d81151d85006e00b83c900e2006494c80b1022a008c00b803d253202c41e4807100320074005811d007e00d40e991f10036061408c900d201e0db41fb802c807f0f240888115070e04bc08c8555007d002e00b80e9004600f41e48071006a007400c92990162074c8f882570036002c7ba8f971f3a083c1fb8d1f005a3e6408883870aaa05cc08a812e805b0e3c016403da34a005a016c6a10e52486c18f8139068a15546174017805a005c6899129000a03a46898f190046095c00d8f9d023a054c807895f00ce057418c86e914b63b140c98ab4805b006c01191f1085e005c01e8dc301d21d7c576825701d22a04016831914b6064c55a916d1c0d00f62f380051591008e0748d1323e201041c683c9076a008c201803d21b23c1c86a90dd21ae429c06984250aae014409c818d272a1cc2020c83f00e601c47c280b10032047408a8ff68047008c00d93628047005c15b8022805b198412740178046006c15f80170632198c330800301d2019c68991f107920ed4210802d008200f414383f50359010685a8ef9214e42dc7bd90b902a6179c1fb89be805b008c00d82bf00060ed41e48d13002e0c640748067071a00b44a180411e6e3b0c8078ff70bce054c4ae4041823a05ac0058f9d1f323e14062842503cd00b60828dc71daa25144af894704e63d9a00bc02300360afc201828701ba46440268f0d00060f241da82fb07ea4fd408e808d0792005c809402381d23c2c0628d1323e243c4876804107ee37147c887fd0d421a9c90d87290e2e008c03980710162006408a4023871a0f241da90f521de0c7c011401b8036011c05880b31b62371400b8115005a09fc9ac80f503ba37bc87b4047803603a4785804b213e01cc8c8804d21da3e446899299076a43c487a90ef063e011a025c01b01d2100c025803d076e46441c680df0266123441b90f1219a3c2c85490f30bce01dc0c441338036469487a401b803604cc0259191076e167c01e83b5032b34b42be418980b608e412e41338572006c099858523e24bdc6898017023206142988189091a104c21f8a668313005c08c813323e20614298801b0b0a4bdc37a899b02de0a1c1da83f4830b402c08e8f968267192c099417380163e1401f8f748267250c15c8016807f066401f8542803703a400d864b23e20ae400b816d02de0ed40c286f502ba0a1c0b2894305f606b42688dd1030204cc0b9819325d9061600d816f076a192c0b682b9002e03a4025803d232204bc0b2894309a2466c340817310c207d20b9cf9f023a40420b7c3b70401008e09c83450b0e008a0b6c0e91a7904ce557909d155904be7bd811d1fd5006e09980e90c96191c68991f1091a01cc0388389016602c400d8019087e077408a8015056a34a409741698cca08c4119824311c104ce37a896682333dd408e8fe28217091444940f783fa0e441cf8e4281cf2d3400140918c3a1c9a02fc4e7097e11646bc93390fa61f643ab877b262236a202bc35510d901461fb9187027101160278cef039100460488a6b00a216140228a6f0aaa29b42de876725d21edc838855915da08ec34585650ace05ec2f490692096109c06a801080a30114537800f20dd01160228a6500a2297c53084e720da20dc27a8073030a37ea028c469091e01160228d67091212cc5308a5f1432043c7b28fcf01fe015c72d893312950116022848914be01444a580ff1ec901460228a610912297c22c80e714ce16146b380f700a20bfc02f40f78ce2203c5358a1514b90116532804514c1039e2cd809080bf291c02f8a6c81231764838405f84d227fc12d905480af03fc9ae894a80a3000c5234045a0e2011427f92a309f50116273906c80470e3c2204017822e48fc00c80b12321005600182bf002a18d400b860b05ea01ac3cf864b228215fc129841b1ba5005e00182bf002a18d400b927b00462d4c291859b008a0a0404886170cc62fe40af40458b36076a011c003057e005c93d80150046192c028864b24f618d4140805700a601140e4838503520aaa02bc29d0c2219240484051850e02e4491827907ea0c9401980510e6d008e247800305ea0afc00a863500ae0a048ad8023076e005c33884d7012208a42c5805f2556039a02fc61109ae18d402f80bb0b222fba02fc0030cfa0bd402f40a3844a09a202bc015050e008c1fa8d4300ae005c00182bf050e008c247935d1b7e028a073c39d10b639ec1cd8e768147123c143827b022e) (ReplayFast.packedGroup 6 0x2acc54e84e715a608a43d7915f049629644428a42807b00f40a8425d8ba20d7a0aec64f02b9042e0858d6481bf0ca406f40e5871a0392129c4c508a9093e26d8346836f0b640db423b8a561f72109c4d5080108263278914836f1724109416f8b7a1ada01ec03d261a08ea01ec03d049e296411c91d3145500f601e81519456093c11c8a58807b0544508803d151e135c1278a5905722b2411487b10e121e540b7865309722aa45628a4305b236b417181e91e6a137c9cc812b0bfa12c20b7c005049e296450882d9086a4e120a8c2b91592013415c8ac9000a00f45478abb02a206dc53f415195760ae456480050c4235c43d887830f2a2b140a889b6807b0ae401e8843159200140268abb0586188419c9189158900f626b824f14b2210c5088269057209dc5648287153a00148ae87b10f5e1e0c8af825300ae071c0df886d15de05bc019821b0a8e057c078803d0411094e5648a9d09ae2aec1b9888b08be4bac554424f84862b24125ca9d27be0c245154243891a000a11dcac912ba090c54780ff1ae21ec43c1823b157600940028ac502a240e43d581b527b62962121cac904862b246b8804d142201840df81c70c32257442186b1038a086c53f424392ba2aec012800527be29640c582db12e2290a11dc95d098e0134007899f086a092a11cca9d04722a3c1278d5f0faa1ac412181931566457411d423985fe0a2c54e805504722b22127ca9d09d62aa452182d30d11091637c85ff2551090e54e8a43047f4e0c38c8c4284771224564423983ee2964172828b08b2043c95482e909d62acc55484cb0332123400a82f51ff908d63aa915f237507de54e8003091a017c559404785aa011a0cbc64d01730ae42468014802307dc00a8003148e07dc469819700220edc05c8a5f09b603f670685b10b163ff205cc1f70006291c46980b914ca064c45c8a60817302e40cb81b501fa29b45338003148e07dc4698e5514d218d450c862d0ce219342c284a114d507de98680b8832f29b405c87c103ee297411a80fd14ce171450c862d0006291c4698197244a0b4c51841f7847227fc07e801101721f0450c862d0006291c4698a6703ee079467a8a6a847302e43e08a190006291c16c9336846b02e426284c114be1224532418985b2062207ec0b901fa1f0400a828901fb02e400881730006291c0cb81c313fe08d411c85850a8a29b407e82691b424d7405887a48473208400881c7046a26640018a47038627fc16c80b902e6297c0cb852514ba13142e786590e4603f445e4235809602e20cbc0110172186c30e8a6714be05ce0258b5c8023252c05c8173009600420b9c0030316291a05cca6f02e629740018a4714d6170405c894b05b61dc205cc17314ba29ac2e08a6f001e000c02a80b9036a08a43d887832072299c02680fd25d229b205cc17314d629bc007806114ce18848c4833901720cfa0b9c00314de05cc0cb89ff14da03f411a4173948e08e44a582db14de01340b98a66847336ec4ff8a6f01fa003c53682358b924ba2118c5bf136d05ce0018a470a5e044c5378173129629844b18a3082e728c452387670f761c8c0b980fd24d108a60028766843f0b9c0d4421b86b61364000403d83fe381c3b387b10f061ac412d884305b2186457d8a7f270a4ed40e284b51552257401e806110ae216201ec64f007a09dc0d58914841f029c14b878a84133fec732811f1f1903f653680fd148d071616e81c4840b166c1f84013889a004a010c2b90c6e09dc9cb81f900423402100c9e913b501961a9806483fb2ef40878b3a83d7424484483931c95079e98991b6826f147409b41e3800a04ea0eec48b057e2b620edc35109b2121c2458905070a0f1c09a80430b5a35349c8815e83af000c9b141d393ee279c1e889c0838b13242e7867e83832b6c1718ae4837b0b5c37e41b389ce4c8a0d8c62b09ce21f20d4c1e9035206ca0d7c18705f90676372819d22460e6473d41ad831630120d2c4eb1811068e26a8d90808f147c02341999b8e4f3498a84ae808f170c0f48273008d053627486a281a7198497e8d2b062d01ce82580731fd204747bc40739cb6069472681991a0a47c4855903f1ef2053494290b100e60e341e283b5215e10b40698505034603a477b4073833201ca0d2c1231ef1068e1fb879719f1066669690b282cf00ec18f825e8233186c2e287a88163059c08c86530cae22540cc83ab0346096c17181e9016217e495d41898c620b9495d411990824f7c0d68107023206242c641198232469c0014119835a04640cc889527ce228208cc119035a00140b386530332225445086230c7e1ec43db87af0f2a1a2c8af81eb08e62ac20c4c16703120b9c0d68a630fa6069438481b8835b0efc42082bd261a06640d1816703d2000c5d184b5075e193c6d185d10ca6195c08c8ab704e61a1416f86f48353194c32b80b0834b333425f8c9283472ac425f8a8c833328ec25f8a34831327545d741858ca6075c47b4175857a2e8c00141738ece0b8c3d887bb0e121c8c385830504ae04ac6f9891282d70a2c02a41678fce153c6dd88408233287425f8a2281ab1474329865719ea17e43424099a4fa1fac61489128107095c354405b8c16016c0e183d880b7197c2e9816b00b606f42a3821f035e10843a083ba80b705ac6dd8e531a9e193c307860b0c06)) (q (ReplayFast.packedGroup 6 0x5cc3fb8d610ff501d605d82c700f201f403a82db118e35dc3b5879111a22124163807d00f635842dc88cd0193081441c4075898602ec163807900fa01dc03a88c71aee1dbc367818d02b501d626180bb109201e403e807b1aae063c36386cd0eca1c846bb807502e6247c7bf892080eb01d418340bb817624f405d82c70192058e03c807b116a361c46b40c9817601f403d870d0f2235842dc88391092081449b40bb801201f403d80bb01921fec16181a6819301e403e807b098603246ab86cb0d8e1e4491b8d8b01ab361c45740c9858e212403e807b113e234416b819f1efe0b9c0648173119902ee03e807b02c6362c3ce86cf0e2202ec0d3815d01a9069e00482c700f201ec3f68d870fdd02ee0d3884900120b2416388bb0176232a0d3c07d00f6362c3ce87111092002416480791b0e28ec05d88a482c70b1c4248009059201e403d87fb115e23444958d870e1a1d1c24688e302c602ec476416380fa01dc264935282bb01e403b82db099203b60c5815a81ab0b1c00487ef0992170442482c900fa01dc03d8d8b03b61e6c46587490ce2132c1fc83fb259a10dc46c400990920b1c06a800881530b9403c807d1aee1c1c9d7407585ca2232004c00900f201d426f930d0152215444f887f05aa495c9328d8281534c3403a84df001201e403b807b0152204c6c393670e1a18b435681b7113502a603c807b05c2214a03ac00900ea01ec05480ed20a205740c9889e82bb01ec07680a902ba4c3417a887f05ce431a0aec00901da01ec054905102ba0b8c0d3415d90d6064c42a40ed801201e403d80ed10d621544298d870e121c6c6ef40ed81da01f403b807b02ba227c45a81b70dda457c3b98ce7115d0576004807501da01e403d82d5059a1c2438d870d0f221ab4388816302ba05da0d3c07900f60b54166870d0d5a01dc0db803c82ef01dc03d893d036e23420b1c07d00f6140c18388d71b1623420aec07d00f6170c2db85f10cb103b6076930d019103b6172928c819321fc171887a815300240fd407580f201f403d88cb147621ac4958d870b8649442da400980fa058c03b815d1e4e057403b807d02c603244118f1700ea05f476381771e4607fc138847d1e3e350c78e80a90012211c2e980ec815301dc03e807b03e63c02004c07700fa01ec7808009015215542ba85651df63c94146853103aa3bd492182190dee3c2434f8eee82c705dc03a815d034e058c692807700f6208c77e82ef12264a3c14442ef80f601dc692817d1d7e3c0c8d18e0108fa09c2144d165005e36ec1ee416382ba058a0d3c0751ca20bc40ae807900ee3b7a0bbc07509e9058e03b807b1e0901d60bb815d0e1601d4327809902c6203c14484ab07b60d843228ae3034e1e62144c07d00ee3c9a138c8c505c6229a0bbc27105dd057603c807d00f60a2404f815d02ee235c45a807900f6361c38687110e8e1f6c39e82f31ab2245a179c09f02b909c60ae807900f605dc46b88b51b0e0b8c13842ef80f201f403d8289919624ac4988d8b0f3a1c446c38a3a82ef01e403e807700f632743a1923703b605c64578d8711a1057603c807d00f622ec47888ed1b161e743888d8711490356163867109ae0bbc0ae80d519de1234025828881ab19c40ae880f0fa201f403b807b02e234940bb92611c020bcc2548f031cb63afc23e88c5121a229c48b891105a60b8c06a819e85e70f840bb417182ba19c440787d100fa01dc0b8848d09120d8c19f8f1c82e3220c338815d101e1f4493a82f109524a4472d848924c201dc1ef8335245620e479581711d9601dc23e8f2082e3231448688a711ce245c47c8343098a05c2178d1b3238e45920aec07d00ee01ec3278d4f05e234540ae8d1a85e3353c900864f013e0bc412683e100d50bc66a791eb00fa01ec69c8d970f6a37f46cd42ef8ce201f403b807b05de353c92c8d151b2e1a0c6fe8ec485df123417741fba72625dc0fd42efa6ba135c338804b05120a14304864d0a8a164469042e1909a18b49b342c7858e090c424415da38e0572164ce531a9d0b1e4248003091620c4413805f10550b0e9288d8a84e31c443ed925d122d076e03e807700f632746bd8d8a804f009c01788f3078d06ae1698a34813b041c16381ff0c7a09c416181ab09b614bc0b2809d03b612520d5c2c304521ec43c18005058e09c426d85cd03fe14bc31e827703564d8c10488fe858709c416381ff0c7a0afc1f542718586252416185cd12aa09c44a34135826a05e2163c2c7020f4f7c08342c782760b1c16c82d5145d0b1e00280b10b9a4e12161c14b004a173416182dd000a06d49c2814b09864f6c4b38a5104521eec39188cf00790b0e0a58025000a0b742e693e909861d9c3d8878320722ac2119c2ef05e105be316816e80df07e4587806e84572c2c0838b08809308cc024822a855b48943be88ee85572edc1718c02854f322425e89ca828705e400786190ece1ec4153814305560b749c285c3105d0aae5838b0c854f11c427384e307c62ba464f42938b262b0a13fc9691036259213ccfd31c82047c7b4425f959a041c56741b3831a06ca125d271058508e630d8b3283ef16840e641eb898a17b20b9c1c30f810546245817281ef03dc0f540518326014201ec03d14b2054411c8a2a807b00f4564800303ee122c5474151807a4c34564403d807a) (ReplayFast.packedGroup 6 0x29a02ec5230a8a23ec9d34053a3a600c4014802700420ae400b802b0926134c23c846108c601742d3805302ae158468b80ad03e1017622285a9015a224415140538006474c15c802100de005c249800709a600c401480270056169c0ab8d1701ee038410780a702fa057c12c814f00a60c0c4a440338c0e00ca02cc0031c0e044c029cf8d0246399201ac5790c2200ce49784928063474c15c81d68053474c15c800316fd009e32f860d23a60ae400b8479092500868e982b90929005e010805d005618e400b91d30536101494f402180ba00ac01080271a0e00a40104027804e00a615c85aa804f014c31c939704ee07e41958275004e09f4014803280430174015801704ee4e5c01081130c7203bc1958285053615f49d385190c220a5c001833900e2075c0da805322b600a4235836708ee03c404c8aeb0baa12542888d170fbe10ec267819d006a016420e8d7104461ec43c185370556069418190e300623992038c61104ee01c2010c639272e09dc15c802103f211d424d861680bb09dc143827700f216949cb80e50dae005c8e9829f22b600a402e81bb017a1b4a02cc0590316030202ec0530b4a4e5c07286d700b901e69cb807f002e4c348e9829b00f20a5c14f802b04ee000c04e80a90c2d02762a080610bb2008c368407f8b52151c3e04071a4b60a1a036c61f04fe02744cd4031872e439a00bc37f00e20ae400b8639006201b400b86390bb101b62a480710572005c31c82b30c064e5c01584951a2e01bc110401780064e5c038801705720acc0368493037e15040298277069e01fc15a9203016e0f5c289407f837e09dc17c829507ae01e430b406d802e01c415c803080bb037c5f7403180ba0acc9cb80a6802f014c03882b9272e09dc018801701de340200bc03100e2014c15c802b272e09dc01480ab037602f403f84f708120c9c9fc80fb07fe038c29e81d92716053400b806c81c71754001824d24da08ba055c053057207242d5823a80ff01c4018802900a64e5c13b81bb00fe4fe4624850a80ff09dc05e802b00060e8c03f82950156182c411858281570b7c15c849515d6467c08c407f8572125453d85d5005609dc29e806b03b2053400b8d1700db158c08982208053014c001802900da07242ea807e806301c401582770a82151c9d38295006220cc2a987bd00d62092018c03100e34e5c6fd406f800a038a015ccfb005500c615c84928057465c018827700560074196806f00d60cc431b8873092501be8cb832f003a00bc015827700e202ac0378b4f071102ae13b8299052e02ac19841198226083a079c5d300b60aea076c18d0316301a06aca7506862a12064d30f140d02f607983d68177289c54c8aaf021e1be427385ff06e102a623a84928087126402184871985010e24c8043090e13d2021c12d208e0b5c25e814b000240f40c68043056e121c3a78b8108ba0b9c3874043831604b416b84bd182a06b424f87650232306a000c11b00ae000492a889110f2200449388f509de2262000c355017a071c0df80010cca4edc56186290236015c1eb80432502197c243800719864b5427a8b2701760a0406482b70c76185c1bd85d9228a02a47de8f2b112e05640e940c98c3e381c13490608177015c08d8355090e001c27a8cc3037e071c1eb804325022dac78840a996d6347203dc61d19fd01e668883ba80ef170c97940758672092a004c0a9001201dc17f805500ea002403b82ff00aa01e403d82290f621c2406a40a9801201dc17f8055015224d411487b10dde05dc02688708153002403b82ff00aa02a4004807705fe015411487b10e12058a03ec5bd0ef901de0048077238a1884004407790321ec43ca807d0d5622d400487b101761bbc03b807b009a4f6c0da887505aa08542e1893c817700240268709116a032405d884c819301e403d82d5059e09cc44d40bb80f201ec168407d8f621e5403e807b1b1620f2054c00900fa01ec7f6822880eb08a46ae8d6080130b1c40c80a900ea00240c582db109201e403b80bb10d6122442e8863098e03fc22c846d0d92056a05dc075001202a46ab86cf0efe2c9443140098152062c05482db109201e403b80091aae056c41884c702b9002636687210012203493580a8801302a416d807510920024163807900ee01ec31b803d04b606dc13486ad0e3e0c1416f82b904ee410c69b82ae815300243f1407580ea02ec03c807d0192246c05486c70eca129448540a980ea032405d80a9123612f416388cb05b601e403b80ec82bb122441340c9815202ec03c807d00f603243ce879b0e221db40b8815d02e612f4252818f05b636047bf85bd126d063e16388c482e702ec163807900f6231c6c388aa82bb02ec05488490ce203243ce86cf00120b241638173118e057429988e882e702ec054884901921e6c3b681710ee60b1c03c807d097a352425185f30912230448082db0b7a1ea2064c849017601e403e807b019205c46c5892509123524480417180f201f449084a51221032603e807b0eca03240b88d8b0d5505c605d82c711a2248449a82db097a046449e40c98ede1c44163807900f605c4424807d00f616e406440a9801201f403d80a90ed61e443fd8d8b0ffd02a605d80090fea01e403e84a50fe501d605d8009058e01e403e80750fde1fd46bb80a90ed61fa43c888490012))) (q (q (ReplayFast.packedGroup 6 0x18b402580310a46166c1028333140e021c5428a7515f60b640484031891a00c2025c04b144201dc17f8aa5007a3dc43eb868b00f6020c0c48a0680f7006c0128dbb039a07dc53a85850ab6004203bcaa30027004c02eca2100974c3400d40138026186c5038a39154e09cc10f4013807a004c2e282e50c5a186c91282d31471004e012801b05ca0a2c17f84b50026122c03d804b01f9004e25a801300360b9414582ff016219c453a848d05ea01748c5401380360f9c03b84c1098a020454283e70916004402584890025020600d881d0912330203bc3e700360b94316803d010201dc2ca8011091a2a8404384391b49020601283390496035203bc5cb0a5e28e4169835d0cf5016e2c7801080372aac02d804d154601dc5538aab0036015411487b10f06003c81c81b51d920094029890501a901de55586210036016c02a82290f621e543c1800f004a08c4553405b955600f400d800f01062204553401b9556041c5518a3901022aac00787670f621e54384805b001e2c4c66481e90372000c03b8b770036331a040caab001e02145538aab001e1d9c3d7915f0f6e1a2c02d8aa1140e0614040401b856e006a042c67506fa2a9a02dc04d1555005600b8014805b2fac8024025815a009402d848d02ea022c01689e516ee302c660893b194100b60568025091600b42e280ad00b605d4012848d0116186c058895301da293c7118a2080b700b40568025010a016c15e8673007a122c24680b104721ddc05489e1197a07d48eb40a98b8a186c31485870559016e056808b005a0094042805b091a05e2045d30d015900b60168aa280b7186c01e8a4f144218145524025804a016c555408797222a82041c0c9155101ee0019041076e05a4481405b802e012c15889d2805b01ec2c0803d00f6070c0128085010e00b45a686f30b0a16842b78c8d1586332c30e807d0b7a11243d181e5010617aa016c07b03863aec043825d0506005c02d82050059016e03d808700b6174c04581a30162000c00b8011010a293c5108aa112ce0b94057408b8006005c2d48af2810f01ec055808b0022005c00180b50152021c54240b58b0a163c1f88aa4810f1874042877d0fa601ec0568205010e31845a88f7117d9021e30e8437067a07ac4968257010e2352056c0251555022e054808b150902a62de85c718c5022e03d8025010a07342d089e7047a328a03dc025155602a404285a1091601ec8d38485162202c4045861d1509022e549877d0fa6022c6bc8cbc81170844550407b8152122c04280ad00f627940458c8b047a3282056c5a1057a0dda03dc0a90916021403d82c5132e292c11e8c0080f70324054848b010a01ec57a89b9189a17244d6830a80f70324054808512a6171c2458a8500f61c8c18540ab9252313426489c48153021404ec003002e00f45108a4f01924b8a012c09d004a021401e8a070b92455204ec179139202662438052811711ec5894025804a026404e85c504521eec3918bc701162bf44f24099804a021456580991392028e2438016813b01344ef8bc1004a08a43dd872327be2bf46044025809a009204cc04d013200960128aa28133013411487bb0e4602645e089df1976376c9ef8c088133026417f82290f761c8c05180ed2706027451d40a3931631144ee409d84521eec3918ddb147102660028621010a022c56586c527b606d40cd408b8b8a4f7c605408592a60b5c51c4081801e0b54570407f8002005a03cc587052501ce55e8a9106862a02038c2d3110d01be0c5823e801318a433f92250472494c44b878f0f4605ec2af85eb0482002202ec3cf0db1016612d93ac80a7000c00b805480770924042403592f6097c36a897c80670d4420c40318ce2012c045402b89aa016c0ef40278a4618e4002802b00c2005c82691a70b3a009c9db865d04ee2d4c15b82f7014620cc05a87f105f2121c0a184fd21d100ae214802b05be13ca015c639000a005c2ce802b0cba042c36b402b809a01840188017004e469c13081bf04ee148c31c82290f5e457c0158033099610ac04084df11ed00ce15b863d10761b9c5654031802e469c57d402b84ee372c00b84d702be342c07c8e5b088a353419782a4805317449d0400980124ef2013cd070a46167401490a10a9619840458027000a00ac1528575006200cc15082848067198418b40319c0e028c869402b8b3a148c01480270a961974683826d0c7233f494f8381088900a61a4802704da0d642378284804f167401385230041009e2ce801b234e49848858027221e148c1d4854b21f619841f4808b1501009e2ce91a7071a148c29783b1074e39cc97b90a121f608740618f128037009c00d85230b3a125c9d3401b8b3a009c29191a7070215d41d68073221e0e34297828b07520ed42a590fb1ce616ec1ef803b019e442c00d832107d21d9c1a287b70e561cb434581ef0d36287c2f540278b3a445a00bc0170021008631c93a7092e15e200bc029004e00848e982b9002e00ac13b803100a600cc68b815719e6071c0df8dcb0a46032c07a8115092602d4230882c8067014c8e98031057200ac02e85ab0056005c01080290062014c02e86650cc216ec8e982b9006606d4013800302ae08ec0708045006a03dc69e811300de4e9c2ee86110a3202cc497845103e2084c02c86e720ce202c9c2406f8536) (ReplayFast.packedGroup 6 0x1c01e8039155a013450485c900ae01244aa878705ba4552024c03d0072001c556804d1412172400e804880af28242e4800d009302c48aa82d5147500e602980070072013400f89570d1a2a5a01cc053090e003c01e8039153619d41be4039807a19d4003803906fa2ae201cc03d0ece1ebc3ae87b10cea1864030803905160744672810f00261e3426581991356151452089fb273607ec440807d04063fca01cc6750072095457d8049143a286c19b8808809300f415b8314807301843b387af22be15143c692eb0025001e083813b000a08a43d8878300ae01241fe81b520721ac401c800708be004c02e8619131e0522024c049036a01a2024c05d027608a401c80490f621e0c00285cb00ea14ea034c7f9000f04ec01c805d0b96001411487b10f06015c1fe81b50a760ce429a85191b5609dc3d7915f1116001c32f80130c2e18e49758a9880bb041c09d8277007208a404c87af22be1ec43c1805700ba164c034806b17e101b6003801280d73164634873d174d017602b806b18f100e609d8057000a14bc56a82290f621e0c02e93df007214d40da83fc807300e402b851d14f900e611487b10f06001431e84830071017602e805714e1017602e93df0356292a02ec05700ba08a43d887950f06001430c877d151a3b241f6934480d3476c81c4057827608a43d88783000a01a402b406b8276001411487b10f0601a681c81b506fd015e024813b04521ec40298dbb001a1eec39185d50c3201b402b878d131e01a4329895b02aa01aa034c98f0f761c8c35887b10a5e19fc11c8c1313ea2bf45eb405780a60124006813b04521ec46dd801300d24f7c4c78057097208e44f8406d80a60034214406b97622bf45fd40698f621d5c009893900af0a9c5d889cb1bea325a024c1070092015c0f1813b04521edc3458d7f0079018e3ef801280af012409d82290f621e5452b8697145d01264fe89fb05c6078c576404589b6082447f82868073172c3194035809a2832010d24d00d6193c1f0865f1b71007e0018675003e2e6c26b81df0ba600846b28ceb01e500860e1801f82da00d47a58003091a0b7c1038fc3003e16140228039004210bc2258233007a28b40b78ac6808b00d4022867509ae01a2010c003091a015c01a8f4b003e02542d181872496081c7e184fd046602fc56882510306012404d853905821824143401f806a3d2c02b818700061234103801f090e13f40c1803900e5007e02b850f0006123401a8207003e003c54080571e96492c046818709be3f0c04a8487046602fc548933504a213142be836f02062a7a00fc0351e96015c0c384d72496049c0a28fc30a1e025401080bf04a215f46a1801e804300d404a8f4b00ae061c7e184fd046600d47a584d7000612340938145040e060c01c802080af135c0018035091a3d2c093814526a2031c925805704a23e8c046810880af000c01a8fc31e964d4426b83ef081501167a586750bbe07b201ac207006a193c1f0830c806b135c6a582270006121c132826302c200d4009812b044a081c2468039157a2a44563808f150100860468020806b3f0c09e810d0816129c9a8402d837625da00ec05700a50036245801d090e011409d807b0a2a004c1a884d90c4200344448077238a1ec43d786ff22be00d42ea8063235e10bc20b83cd229a00b45b440639476360c5bd40358c4247143d7875d0d621ec455f80631112186400986af006a1df401691b7116d0036448800d037e071c10d4045890e01ec28a8013003a0d4426c92d50002330c04082cb010616ec2ea82eb00da186c022408388ba020c1e68417085e141c46e8777171a2e1c4c18df51675020e0f38237031a260a03dc48700ae13641a8847908ae007428a801300ee059404f807b034202040418b71170e2cec567861b05aa04e2041c1a1267632c45de8b0b0c360b540a9408194762e043708caa80f704ec6b887b10f5e1bfc3ae807b194a33945bd407ba5f245a203bccc30276211a036c67f0efa1d843bb87d325f6475c4c18ce513b5018e0b5830e809f08ac1b58b1724c62c62022ccd1196227cc57c81b280671f3c51d40218bb2239200ed30d009e00749ef9362803b4f7c00e8447008a00cc1a884d904b211e41d683c30c2201b4010840c809f4f7c00e844706a2136498684790cee1834681841102c9011600e83c30705007600e80338baa13641a8841f0ac1007628a801c8053398c82981211fe9007653d84d9003a19bc066401d94f619bc027835109b2105c019865d0cc20074014849d09b201141d9827c808b01143fc4029803a0d4401984d9082e198432e804f00c601144eb401d86a229ec00e848b0b460e2c1e5401d8916013c243835101d21064337801d2322466c26c83c91f8a46840148021011a445c03b83e4809f122c9ef835109b211e4303860d0c2a42fc0199363254634b402781cf014101de1a880e900ee175424385d1056e0f24036c0050c7a001c22784f500da050c84d4077878a26ca02ec5c51661012e30a80bc805b36f45db401b80164192009c013149e006c00140258872044200dc01b091a004c0128c01180e006c986801316862dd45ca402580364c3415e8a931442006c33984f5021e021c01640138026009455140318c6a19c40cb4025804a006c0258205140e0b6404e4025804a006c0a8805d05ca)) (q (ReplayFast.packedGroup 6 0x30c02082d50c56024444b82b70266363a023c62b0f8900a602b823d013900960128075004602c4057800300de4f7c223935109be049c012c023003e02c40578059000601bc9ef801d088e4d4426f93350cd21f4c38480290faa1c0c3ca80050d2e099c039401f80ca0184057803d0046015c0238005003e0064012808e808f00e4011805500be023a00fc03908b20284026806500c202bc02380230136094c3aa875b22be1f0c07a8069003e365404740a1a7be008a032c047004636ec2ea80650146026c034809d00720b5c04780f100ad019603283cd00460284624869c814336ec04d8069013a00e409682d7011e138c068406b94760b5c04c4065807a36ec03780230136019400e806905ae1bf44258791000a395c05040659b760272024ca3b087201ea01fc03f00922dd40354059800604a403291a701d2085a02ac0e70055008e01c8055013a014c04d87ab0e36008c16d818b060d0156029805505a601a202ac055015e01640298055014e026c01c8061002e18743be87c30fa61d6c034935501ee2d3400283432356015a02cc05300b2015404d8087015603e406b861d269d0166029801d05b200f402c806880ab01a401e801d1b760384029805900a9029e0348053009a029c05680af80c2131401c40ad84e60b4c17a80cf01360afc6d7877d0f961c04005862d205e1e4a053cdbb01ae0b4c971409b807a16f400e4065888e019204bc4df00c5022e8328e6702463e4202dc19305c62ce2023c61d007100d66ec80a8805700242e980470116121c04b822d03ca00242e980a30056007c00c803501ee007428f806f0bb2016c2d9809b015e01ec3c8861d0379025e00485d3014600ac00c918300c2016e00e811907a23ed2023c0f70b52016c023408b83860022023c0190bb23efa004c0090b460234023869d0bb23782023c0f7003a4f7c0268055008e01a2004c0e5000a023404b801f007a022c03781ff0c3603dc17f80f50011025e04680e501ee001428d861b000600f40308055012e0bb42438038812f1e043c1878522be1e8c0e291850bd2064404e40079786001a049c073011202b2014c0bf00ba06e405e4019800612345aa80390006123400c80ff0139006633a84d71a7a007c0af80290a2e036c062809323b2006405284470005024e33a84d71a7a034c15e867509ae00a428b8d3d003e4d34208821d01d21f340af8003018e396c053809305f60012049c093012e047472085311c6d025e70885311c35024e091811f04f214c47e440298cea34f401480d9063202cc0d7801f09ae057c33a8d3d0052036418c831b026a4d3404b809303023f0c14c82910d4a185c0988d0f021904c627285d68053007c098886f09ae057c5aa8d3d0262090c37480e9003e3f0c23284df046600a209acdfd189104c669e80e90dea2d5400f8675063209ac26b815f049234f437483190262137c9ef8029803a00a4071812703d2017403984592675049e05e80fd2411034e18d866701b2089c069412589ce0b94122405b80b600f2090c4b70976027a008c3750021046e2ca8010823312641f041158932051a009c4d10025044626181b28003122c00040f1897e06c2062c17f0189016602c82e30bde17e40d440cb802e033a051c78d0025028607380f680df01bc04e84c90152032c0788111096a028c0568199021e2d5405082bf03163f3a037c111001a000c00b8069013a015c029806f0099044604e84c70071032e06581350161010e0218099007e2dd4024410d827e004a002c005157900ce002803280ff001403f404f800a013a085c0050595010e0028042800300140004109800a4dba083c0050415040e002820081fb00140fe40f9800a070207bc0051585008e002802281eb00141e940f3800a0daa078c005165503be00289a081db001434a40e5800a176a071c00509c1038600286e281bf001417540d7800a381a06ac0051bf1033e0028b4a819b001496b40cb800a4b12064c005163d030e0028c848183001465c40bf800a2dc205ec005177902de0028caa816b00145cf40af800a3152056c00516b502ae0028afe8153001462e40a1800a2fd204fc00518d90276002895e813700144e04099800a27ba04ac00512d902460028b66811f001455a408b800a2112043c005160502160028b288107001458c4081800a335203ec005170101ee0028baa80ef00145ed4075800a2ed2039c005159d01ae002899280d300145224061800a2a0202ec0051615015e0028a9e80ab00145094053800a296a026c0051459012600289da807f00144c14039800a2a4201ac005006a00ac58f4035800a31ea013c6bd024900760028ac6801f4b0400940079b3234f2002c007004e013400e87b300a6003400284ff003a1e1c007804d01ad001e0038a3d000a2a5c62281d114a64f7c5124027800a001c0138a8910222a5a013c027000a28d44088a36804f0134002802705aa280c4088a04804f1884026800509fe02c400784350c8100160038039000a2ab4026803d260200fc558400580aa014c024803d009a186411487b10f2a00144fe8a2f090e172416a8a4b0efa13145248c71234e295c1e68e5714a9001611487bb0e4600f40268005004e00d41808a3e800b08a43d7915f0f6e1a2c00293551afe27ea024cd71000e188452987af22be205c51e403980a6) (ReplayFast.packedGroup 6 0x3002a0004004800f002200ac00b80b1003600640114001802200ac004800f01fe00f400880051b8e0834082861d0002057c25a84d7002613743d3845b00164f34003907a8017064c51d8a0914ee0b4c0e689a5155900060088945128e18b4139828f0d1e1c0c3ed871d23ca4e0c4ac8001004d00160048011000a002c00f800c8017004401540058022002c01580048017004400f4005800a00f4004800b095a0f142188029049241fa006c705023a048c006400f802a002400e81cd002200f4544801500422874172801f146a003c11f8a82801f005401081230326002c73f8a87001e046a00ec017002a00845438193002a00b400e8011004a007c82b401985d204746d34009802e00540048021003600440158759004500260048011002a2a1c0588a23152a08d46d44009801200540088019165e04945d64019802a01445414009832622fc00a80b10022007c01e80090c3a064c51b82d300e2178c83e40038032000a016c0211406096c01e400180620002004c0090ad100ae00492aa8053002447040278012259a012c0090dbd008e0048a4c80430024525401f80120bd200ec00904d1006e0048a508033192c00040158002122c00a8002802f000405c8002801b002c70c400980020af4001c0110012000c00b800d05ea00040ba80ba8013005c00440038036000c00c8017254243da00dc01b001a497c4ce801f003a4744097401f802e43da00dd25f133a005c006801b23a243da00dc01b003b0ed4154401b803215540f0800d08fe445454a83c9077a0f0c73a801b0a0a444200dd06921fa059c888401980020064123897f05ea0062001c00305e9006600b801b0115005e00082df002e19cc18b4017a55600469868000801b004400b800d25550046008801784860002008c00d05ea0034004400f891a0002006c001091a005a004c2850bc23712003c4eb09c62a52002c0150561000600380050b02001c002800100fe002406b8269057e008c40f40058012003407080c9001e00b401b80210022001430d8007090e048406687a926121d7424080b6801f0084072800f0012006407680050c3601bc32c8723003a02540168009004d0066007802d003e00ac00c808300a2017200cc00f006e002400f802b004a00b417180e1000a186c3d38029003100960168021000a186c083808100b6021200fc00901c200dc0038077090e02f401080050c3628ec00f80490f8d003e01b802d000a002400782d3006a03ba007c007006e0094037802f090e00cc01c91d1001e093a01cc02d05c6004483a8193011d00ce1d4806c803303dc0108011000a186c083801904de0c7403c809f07e61052017c007006e0084243801e804b0094047802b800e121c01b40258042001430d802500f6114c05e4025805a0b8c01680050c36072a00ec02d000a00ac0124011805e001c0088033001b01a4003802f09b60014004824b067200dc0068905090e014c12781b505a6057c086801d01ca048409b40378046002400b8692806b001c125833909b600344828487049e01ec0da810902be04ac086803700390046003800901ee00d405e80b50022121c0068a3b0212007c0c991df0a1100d607b80070012015c008848700a60144047403387d60054014c009000e24140ee83c70c7200a2017c021005a0274034800901de0394002861b00de19643918afc805b0024029402b85c601a2013c0d70615009601e806f0c3600243d380528047002406540218042001c006811280430084003800d0b5500860048007001a005c06782f5002a43d200fca3b098201ea00cc0a9016e0304260843900f2494a004d3df0006006431d8021005200240158026801300640038003000200240018007003218ec010802901be000400680d5000a186c011801f004a023a014c00700020034482824f15b20a040224021800e006431d8003000200bc5b0827b08c6248c01480210a5900a60038003001a00040728005003203dc28d8923036a023429a87890ef6121c0378023086601ac16b8b250179009e003800d0002001430d80e5004601bc08b80270066018c095814123fa00a416b93dd0f521ddc91b9257005900ce011806f09be47fc01482d727ba1ea43bb8101005b02fc592807c805303f403d8033147601dc21c8fd6804f001c08b80cd01ba045402180fd00663f62012c18d00de001c3d487c322be1b343bd815b164a04ac05e810b017e025c6c14023807e026200fc0070006000400680d5000e000c006810300de0004002801f01121dd45e8809e803f001c001800d0206024c0878001000a186c04180f3009e2c940ac8026803300940038003001a0004072801f000a186c2eb802309b6241456c8281008a181c3018357053a4efc18880eb070a0ea40ca8018804b001c001800d0002039400e801f000a186c016802309b649c4482824f15b2092c2c5804b036a0a0407d8339025604340668121006e00d2011c06f004628ec04c84f100f9008e037803f022202f427880be803f2d54003c01f000e037c04d80290071006618c80670b220292003c4910046000c00f86751f86135c012844708ce0314205803b003a006426f80c71a260eec33380070bad0096011935109be007400cc02300320094020804700ad01060348025003e008c04d808701c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30559 : (runProg 6 (evenMask 217) (s30559,get4 s30559 0) p30559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h103 h107 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4116,(R Z7250 u28 28),(R u1 Z4 1)⟩,⟨Z1077,(R (R Z5062 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1953,(R Z5617 u107 107),Z1953,Z1953⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6741 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4322,(R Z7461 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1316 90),(R (R Z5146 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2210 u44 44),(R (R Z5757 u107 107) u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3322,(R Z6855 u55 55),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z455 12),(R Z4579 u120 120),(R Z7749 u28 28),(R u12 Z455 12)⟩,⟨Z1608,(R Z5274 u120 120),Z1608,Z1608⟩,⟨Z2456,Z6004,Z2456,Z2456⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z746 71),(R Z4963 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,Z5492,Z1794,Z1794⟩,⟨Z2664,Z6420,Z2664,Z2664⟩,⟨Z3775,(R Z7112 u74 74),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4144 u20 20) u84 84),Z7276,(R u65 Z25 65)⟩,⟨Z1109,(R (R Z5094 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6759,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z294,(R Z4372 u93 93),Z7532,Z294⟩,⟨Z1378,(R (R Z5165 u20 20) u84 84),Z1378,Z1378⟩,⟨(R Z2319 u61 61),(R (R Z5793 u107 107) u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3375,(R Z6887 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z551 12),(R Z4635 u117 117),(R Z7775 u55 55),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),(R Z5303 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),(R Z6100 u55 55),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3618,(R Z7021 u55 55),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z827 1),Z4989,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,(R Z5532 u93 93),Z1837,Z1837⟩,⟨Z2706,(R Z6496 u28 28),Z2706,Z2706⟩,⟨Z3826,(R Z7143 u74 74),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z7333 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z5696,Z2053,Z2053⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6785 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4431,(R Z7645 u28 28),Z334⟩,⟨Z1449,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1449,Z1449⟩,⟨(R u62 Z2362 62),(R Z5820 u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩,⟨⟨(R Z646 u93 93),(R Z4716 u117 117),(R Z7831 u55 55),(R Z646 u93 93)⟩,⟨Z1726,(R Z5434 u107 107),Z1726,Z1726⟩,⟨Z2596,Z6208,Z2596,Z2596⟩,⟨Z3670,(R Z7050 u74 74),Z3670,Z3670⟩⟩,⟨⟨(R u90 Z907 90),Z5010,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1860,(R Z5560 u93 93),Z1860,Z1860⟩,⟨(R u62 Z2780 62),Z6592,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,(R Z7173 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4218 u107 107),(R Z7441 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2117 121),Z5727,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),Z6826,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4494,Z7713,(R u71 Z370 71)⟩,⟨Z1554,Z5240,Z1554,Z1554⟩,⟨Z2402,(R Z5860 u120 120),Z2402,Z2402⟩,⟨Z3500,(R Z6932 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4922,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1758,Z5468,Z1758,Z1758⟩,⟨Z2640,(R Z6300 u80 80),Z2640,Z2640⟩,⟨Z3719,(R (R Z7070 u74 74) u80 80),Z3719,Z3719⟩⟩,⟨⟨(R Z968 u84 84),Z5031,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5589 u107 107),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6712 u55 55),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R (R Z4050 u20 20) u84 84),Z7204,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4124 u20 20) u84 84),(R (R Z7256 u28 28) u55 55),(R u1 Z13 1)⟩,⟨Z1082,(R (R Z5066 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1957,Z5626,Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z6746 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R Z4334 u107 107),(R Z7466 u80 80),Z267⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5151 u20 20) u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u108 Z2280 108),(R Z5764 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z497 12),(R Z4594 u107 107),(R Z7754 u28 28),(R u12 Z497 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5279 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6024,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3591,Z6986,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z764 12),(R Z4968 u93 93),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5501,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2668,Z6440,Z2668,Z2668⟩,⟨Z3782,(R Z7122 u74 74),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7290,(R u65 Z29 65)⟩,⟨Z1121,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5666,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6764 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4390 u93 93),(R Z7588 u28 28),(R u7 Z309 7)⟩,⟨Z1386,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1386,Z1386⟩,⟨Z2336,(R (R Z5798 u107 107) u117 117),Z2336,Z2336⟩,⟨Z3382,(R (R Z6891 u28 28) u74 74),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4654,Z7789,(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u65 Z1694 65),(R Z5310 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6120 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z7029,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z847 65),Z4994,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1846 108),(R (R Z5539 u93 93) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6516,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3833,(R Z7155 u74 74),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4183 u20 20) u84 84),(R Z7408 u80 80),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),(R (R Z5116 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R Z5703 u117 117),Z2071,Z2071⟩,⟨(R u108 Z3116 108),(R Z6790 u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z338 7),Z4440,(R Z7659 u55 55),(R u7 Z338 7)⟩,⟨(R Z1469 u61 61),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2368 62),(R (R Z5832 u117 117) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,Z6912,Z3454,Z3454⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4908 u20 20) u84 84),(R Z7848 u55 55),(R Z651 u93 93)⟩,⟨Z1741,(R Z5439 u117 117),Z1741,Z1741⟩,⟨Z2605,(R Z6236 u80 80),Z2605,Z2605⟩,⟨Z3677,(R Z7055 u74 74),Z3677,Z3677⟩⟩,⟨⟨(R Z913 u84 84),Z5015,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1864 108),(R Z5566 u93 93),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2787 62),Z6620,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3877,(R Z7188 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4226,(R (R Z7446 u28 28) u80 80),(R Z164 u20 20)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5133 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,(R Z5734 u117 117),Z2136,Z2136⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6840 u28 28),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4523,Z7730,(R u1 Z398 1)⟩,⟨(R u63 Z1568 63),Z5250,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2408,(R Z5950 u55 55),Z2408,Z2408⟩,⟨Z3521,(R Z6937 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),Z4930,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,(R Z5475 u107 107),Z1762,Z1762⟩,⟨Z2649,(R Z6316 u80 80),Z2649,Z2649⟩,⟨Z3737,(R (R Z7074 u74 74) u80 80),Z3737,Z3737⟩⟩,⟨⟨Z1032,Z5036,Z1032,Z1032⟩,⟨Z1925,(R Z5595 u120 120),Z1925,Z1925⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z6721 u28 28),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,⟨Z4063,(R Z7217 u28 28),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4134 u20 20) u84 84) u93 93),Z7262,(R u1 Z17 1)⟩,⟨Z1093,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1093,Z1093⟩,⟨Z1966,Z5636,Z1966,Z1966⟩,⟨(R u121 Z2961 121),Z6750,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,Z4342,(R Z7472 u80 80),Z271⟩,⟨Z1368,(R (R Z5155 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5771 u120 120),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3341,Z6871,Z3341,Z3341⟩⟩,⟨⟨Z519,(R (R Z4607 u107 107) u117 117),(R (R Z7762 u28 28) u55 55),Z519⟩,⟨Z1650,(R Z5288 u117 117),Z1650,Z1650⟩,⟨(R u108 Z2486 108),(R Z6044 u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3596,(R Z6998 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4976 u93 93) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1821,(R Z5511 u93 93),Z1821,Z1821⟩,⟨Z2674,Z6460,Z2674,Z2674⟩,⟨Z3789,(R (R Z7128 u28 28) u74 74),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4163 u20 20) u84 84),(R Z7295 u80 80),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5103 u20 20) u84 84) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2031,(R (R Z5676 u107 107) u117 117),Z2031,Z2031⟩,⟨(R u57 Z3033 57),Z6772,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4408 u93 93) u117 117),(R Z7594 u28 28),(R u71 Z320 71)⟩,⟨Z1391,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1391,Z1391⟩,⟨Z2345,(R Z5805 u107 107),Z2345,Z2345⟩,⟨Z3388,(R Z6895 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4663 u120 120),(R Z7796 u55 55),Z618⟩,⟨(R u65 Z1701 65),(R (R Z5422 u93 93) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R (R Z6168 u55 55) u74 74),Z2576,Z2576⟩,⟨Z3644,(R Z7040 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z4999 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1851,(R (R Z5547 u93 93) u117 117),Z1851,Z1851⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6536 u28 28),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3859,(R Z7160 u74 74),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4197 u93 93),(R Z7431 u80 80),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5713 u117 117),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u62 Z3190 62),Z6811,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4455 u117 117),(R Z7692 u28 28),(R u7 Z342 7)⟩,⟨(R Z1473 u61 61),(R Z5222 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2384 126),Z5841,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨Z657,(R (R (R Z4912 u20 20) u84 84) u107 107),Z657,Z657⟩,⟨Z1749,Z5456,Z1749,Z1749⟩,⟨(R Z2611 u122 122),Z6252,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3694,(R Z7059 u74 74),Z3694,Z3694⟩⟩,⟨⟨(R Z940 u20 20),(R Z5021 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R (R Z5573 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6652 u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R Z7193 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4239 u117 117),(R (R (R Z7452 u28 28) u55 55) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5138 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2161,(R Z5740 u120 120),Z2161,Z2161⟩,⟨(R u126 Z3302 126),(R Z6845 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4543 u120 120),(R Z7736 u28 28),(R u65 Z424 65)⟩,⟨Z1585,(R Z5255 u120 120),Z1585,Z1585⟩,⟨Z2423,Z5964,Z2423,Z2423⟩,⟨Z3531,(R Z6941 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),Z4953,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1770,(R Z5479 u107 107),Z1770,Z1770⟩,⟨Z2656,(R Z6340 u80 80),Z2656,Z2656⟩,⟨Z3750,(R (R Z7079 u74 74) u80 80),Z3750,Z3750⟩⟩,⟨⟨Z1044,(R Z5043 u117 117),Z1044,Z1044⟩,⟨Z1933,(R Z5604 u117 117),Z1933,Z1933⟩,⟨(R u57 Z2935 57),(R (R Z6733 u74 74) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4072,Z7227,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4139 u20 20) u84 84),Z7267,(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5090 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1972,(R Z5648 u117 117),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6755,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z289,(R Z4358 u120 120),(R (R Z7482 u55 55) u80 80),Z289⟩,⟨Z1374,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1374,Z1374⟩,⟨Z2295,(R Z5784 u117 117),Z2295,Z2295⟩,⟨Z3357,(R Z6883 u55 55),Z3357,Z3357⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4614 u107 107),Z7769,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5296,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2507,Z6068,Z2507,Z2507⟩,⟨Z3614,Z7004,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z5516 u93 93),Z1828,Z1828⟩,⟨Z2683,Z6476,Z2683,Z2683⟩,⟨Z3806,(R Z7138 u74 74),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4171 u20 20) u84 84),(R Z7300 u80 80),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z5689 u117 117),Z2044,Z2044⟩,⟨(R u121 Z3059 121),(R Z6780 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4422,Z7603,(R u71 Z327 71)⟩,⟨(R u90 Z1424 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),(R (R Z5814 u107 107) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R (R Z6900 u55 55) u74 74),Z3427,Z3427⟩⟩,⟨⟨Z625,Z4686,(R Z7822 u55 55),Z625⟩,⟨Z1712,(R (R Z5427 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2585,Z6188,Z2585,Z2585⟩,⟨Z3653,(R Z7045 u74 74),Z3653,Z3653⟩⟩,⟨⟨(R Z887 u20 20),Z5004,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1855 108),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6572,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨Z3863,(R (R Z7166 u55 55) u74 74),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4210,(R Z7436 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1191,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1191,Z1191⟩,⟨(R u57 Z2086 57),(R (R Z5721 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6817 u55 55),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4475,Z7700,(R u71 Z363 71)⟩,⟨(R u62 Z1515 62),(R Z5229 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2391 126),(R Z5854 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,Z6925,Z3488,Z3488⟩⟩,⟨⟨Z669,(R (R Z4916 u20 20) u84 84),Z669,Z669⟩,⟨Z1754,(R Z5461 u120 120),Z1754,Z1754⟩,⟨Z2629,Z6268,Z2629,Z2629⟩,⟨Z3710,(R Z7065 u74 74),Z3710,Z3710⟩⟩,⟨⟨Z961,(R (R Z5026 u107 107) u120 120),Z961,Z961⟩,⟨Z1897,(R (R Z5582 u93 93) u117 117),Z1897,Z1897⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6680,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3885,(R Z7199 u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,(R Z7456 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5142 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5747 u117 117) u120 120),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3317,Z6849,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4555 u107 107),(R Z7743 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5263,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2451 u103 103) u127 127),Z5984,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3548,Z6962,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),(R Z4957 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z5486,Z1787,Z1787⟩,⟨Z2660,(R Z6400 u55 55),Z2660,Z2660⟩,⟨Z3760,(R (R Z7097 u28 28) u74 74),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5058 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1948,Z5611,Z1948,Z1948⟩,⟨(R u57 Z2941 57),(R Z6737 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4102,Z7243,Z4102,Z4102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4121 u20 20) u84 84),(R Z7252 u28 28),(R u1 Z5 1)⟩,⟨Z1078,(R (R Z5063 u20 20) u84 84),Z1078,Z1078⟩,⟨Z1954,(R Z5619 u107 107),Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R Z6742 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4328,(R Z7462 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5148 u20 20) u84 84) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),(R (R Z5758 u107 107) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3324,Z6856,Z3324,Z3324⟩⟩,⟨⟨(R Z465 u26 26),Z4582,(R Z7751 u28 28),(R Z465 u26 26)⟩,⟨Z1614,Z5275,Z1614,Z1614⟩,⟨Z2458,Z6008,Z2458,Z2458⟩,⟨Z3575,Z6979,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5495 u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3776,(R Z7113 u74 74),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4146 u20 20) u84 84),Z7278,(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5095 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5659 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6761,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R Z4377 u93 93),Z7536,Z295⟩,⟨Z1379,(R (R Z5166 u20 20) u84 84),Z1379,Z1379⟩,⟨(R Z2320 u61 61),(R Z5794 u107 107),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3376,(R Z6888 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z557 12),(R Z4636 u117 117),Z7777,(R u12 Z557 12)⟩,⟨(R u1 Z1672 1),(R Z5304 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6104 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7024,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),Z4991,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u44 44),(R Z5534 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6500,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3827,(R Z7145 u74 74),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z7343 u28 28),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,(R Z5699 u120 120),Z2054,Z2054⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6786 u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4434 u107 107),(R Z7646 u28 28),(R u7 Z335 7)⟩,⟨Z1458,(R (R Z5185 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u62 Z2364 62),Z5821,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,Z6908,Z3446,Z3446⟩⟩,⟨⟨Z647,(R (R Z4904 u20 20) u84 84),(R Z7832 u55 55),Z647⟩,⟨Z1729,Z5435,Z1729,Z1729⟩,⟨Z2598,Z6212,Z2598,Z2598⟩,⟨Z3671,(R Z7051 u74 74),Z3671,Z3671⟩⟩,⟨⟨(R u90 Z908 90),(R Z5012 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u108 Z1861 108),(R Z5561 u93 93),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2781 62),Z6596,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,Z7176,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4219 u107 107),(R Z7442 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,(R (R Z5130 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u121 Z2119 121),(R Z5728 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z6828 u55 55),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4499 u117 117),Z7716,(R Z386 u80 80)⟩,⟨(R u63 Z1557 63),(R Z5244 u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2404 63),(R (R Z5863 u117 117) u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,(R Z6934 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4923 u93 93),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1759,(R Z5469 u117 117),Z1759,Z1759⟩,⟨Z2643,(R Z6304 u80 80),Z2643,Z2643⟩,⟨Z3722,(R (R Z7071 u74 74) u80 80),Z3722,Z3722⟩⟩,⟨⟨Z969,(R Z5032 u117 117),Z969,Z969⟩,⟨(R Z1922 u117 117),Z5590,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2890,(R Z6713 u74 74),Z2890,Z2890⟩,⟨(R (R Z4051 u20 20) u84 84),Z7206,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4130 u20 20) u84 84),Z7257,(R u1 Z14 1)⟩,⟨Z1086,(R (R Z5067 u20 20) u84 84),Z1086,Z1086⟩,⟨Z1961,(R Z5629 u120 120),Z1961,Z1961⟩,⟨(R u121 Z2958 121),(R (R Z6747 u55 55) u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4336 u107 107),(R Z7468 u80 80),Z268⟩,⟨Z1341,(R (R Z5152 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 Z2282 108),(R Z5765 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3335,Z6864,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z499 12),(R Z4595 u107 107),(R Z7757 u28 28),(R u12 Z499 12)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5283 u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6028 u55 55),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3593,(R Z6992 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u12 Z770 12),(R Z4971 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5503 u117 117) u120 120),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2669,(R Z6448 u55 55),Z2669,Z2669⟩,⟨Z3784,(R Z7123 u74 74),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7292 u55 55),(R u65 Z30 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5099 u20 20) u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5672 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6766,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4391 u93 93),(R Z7589 u28 28),(R u7 Z317 7)⟩,⟨Z1388,(R (R Z5170 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2339,(R Z5800 u107 107),Z2339,Z2339⟩,⟨Z3384,(R Z6892 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4659 u117 117),(R Z7790 u55 55),Z599⟩,⟨(R u65 Z1695 65),(R Z5419 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6124 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3639,(R Z7035 u55 55),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5540 u93 93),Z1848,Z1848⟩,⟨(R (R Z2718 u84 84) u120 120),Z6524,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3835,(R Z7156 u74 74),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4184 u20 20) u84 84),(R (R Z7413 u28 28) u80 80),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),(R (R Z5117 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R Z5705 u120 120),Z2074,Z2074⟩,⟨(R u108 Z3117 108),(R Z6791 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z339 7),Z4443,Z7680,(R u7 Z339 7)⟩,⟨(R Z1470 u61 61),Z5212,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2377 126),(R Z5833 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R Z6916 u55 55),Z3455,Z3455⟩⟩,⟨⟨Z652,(R (R Z4909 u20 20) u84 84),(R Z7852 u55 55),Z652⟩,⟨Z1743,Z5441,Z1743,Z1743⟩,⟨(R Z2607 u122 122),Z6244,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3689,(R Z7056 u74 74),Z3689,Z3689⟩⟩,⟨⟨Z930,(R Z5017 u117 117),Z930,Z930⟩,⟨Z1867,(R (R Z5568 u93 93) u117 117),Z1867,Z1867⟩,⟨(R u62 Z2789 62),(R Z6628 u55 55),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3878,(R Z7189 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4227,(R (R Z7448 u28 28) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2157 u44 44),(R Z5735 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6841 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4528,(R Z7732 u55 55),(R u1 Z401 1)⟩,⟨(R u63 Z1572 63),Z5252,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2413 63),Z5956,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3524,(R Z6938 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,(R Z5476 u107 107),Z1763,Z1763⟩,⟨Z2651,(R Z6324 u80 80),Z2651,Z2651⟩,⟨Z3738,(R (R Z7075 u74 74) u80 80),Z3738,Z3738⟩⟩,⟨⟨Z1034,(R Z5038 u117 117),Z1034,Z1034⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨(R (R Z2900 u55 55) u64 64),Z6729,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,⟨Z4064,Z7218,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7263,(R u1 Z18 1)⟩,⟨Z1100,(R (R Z5071 u20 20) u84 84),Z1100,Z1100⟩,⟨Z1968,(R Z5640 u120 120),Z1968,Z1968⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z284,Z4344,(R Z7474 u80 80),Z284⟩,⟨Z1369,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1369,Z1369⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5775 u117 117),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3351,Z6875,Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4608 u107 107) u117 117),(R Z7766 u28 28),(R Z540 u76 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5289 u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u108 Z2491 108),Z6052,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3610,(R Z6999 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z777 12),(R Z4977 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1822,(R (R Z5512 u93 93) u107 107),Z1822,Z1822⟩,⟨Z2677,Z6464,Z2677,Z2677⟩,⟨Z3801,(R (R Z7130 u28 28) u74 74),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4166 u20 20) u84 84),(R (R Z7297 u28 28) u80 80),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2036,(R Z5678 u107 107),Z2036,Z2036⟩,⟨(R u57 Z3034 57),Z6774,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4410 u93 93) u120 120),(R (R Z7596 u28 28) u55 55),(R u71 Z321 71)⟩,⟨Z1392,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1392,Z1392⟩,⟨Z2346,(R Z5809 u107 107),Z2346,Z2346⟩,⟨Z3390,(R Z6896 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z620,Z4668,Z7798,Z620⟩,⟨(R u65 Z1703 65),(R Z5423 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6172,Z2581,Z2581⟩,⟨Z3645,(R Z7042 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1852 108),(R (R Z5548 u93 93) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6548 u28 28),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3860,(R Z7161 u74 74),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4199 u93 93),(R (R Z7433 u55 55) u80 80),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5714 u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u62 Z3191 62),Z6813,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4456 u117 117),(R (R Z7696 u28 28) u55 55),(R u7 Z343 7)⟩,⟨(R u62 Z1504 62),(R Z5223 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2386 126),(R (R Z5847 u117 117) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R Z6922 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z663,(R (R Z4913 u20 20) u84 84),Z663,Z663⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨(R Z2612 u122 122),(R Z6256 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3696,(R Z7060 u74 74),Z3696,Z3696⟩⟩,⟨⟨(R Z942 u20 20),(R Z5022 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,(R (R Z5574 u93 93) u120 120),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6656,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3882,(R Z7194 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4240 u117 117),(R Z7453 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2162 u44 44),Z5741,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3303 126),(R Z6846 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4546,(R Z7738 u28 28),(R u65 Z427 65)⟩,⟨(R Z1600 u93 93),Z5256,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2431,Z5968,Z2431,Z2431⟩,⟨Z3545,(R Z6944 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),Z4954,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,Z5482,Z1771,Z1771⟩,⟨Z2657,(R (R Z6348 u55 55) u80 80),Z2657,Z2657⟩,⟨Z3756,(R (R Z7080 u74 74) u80 80),Z3756,Z3756⟩⟩,⟨⟨Z1049,Z5045,Z1049,Z1049⟩,⟨Z1935,(R Z5605 u120 120),Z1935,Z1935⟩,⟨(R u57 Z2936 57),(R Z6734 u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4087 u107 107),Z7236,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4140 u20 20) u84 84),Z7270,(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5091 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1973,(R Z5650 u120 120),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6756,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z290,(R Z4359 u120 120),(R Z7486 u80 80),Z290⟩,⟨Z1375,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1375,Z1375⟩,⟨Z2310,(R Z5790 u107 107),Z2310,Z2310⟩,⟨Z3359,(R Z6884 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R Z545 u107 107),Z4623,Z7771,(R Z545 u107 107)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5299 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),Z6080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7007,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R (R Z5517 u93 93) u117 117),Z1830,Z1830⟩,⟨Z2694,Z6484,Z2694,Z2694⟩,⟨Z3808,(R Z7139 u74 74),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7302 u80 80),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6782 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4427,(R Z7604 u55 55),(R u71 Z328 71)⟩,⟨Z1427,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1427,Z1427⟩,⟨(R u62 Z2356 62),Z5817,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3437,Z6901,Z3437,Z3437⟩⟩,⟨⟨Z626,(R (R Z4710 u117 117) u120 120),Z7824,Z626⟩,⟨Z1720,(R Z5429 u93 93),Z1720,Z1720⟩,⟨Z2586,Z6192,Z2586,Z2586⟩,⟨Z3656,(R Z7046 u74 74),Z3656,Z3656⟩⟩,⟨⟨(R u90 Z895 90),Z5005,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1856,(R (R (R Z5556 u93 93) u107 107) u120 120),Z1856,Z1856⟩,⟨Z2772,Z6576,Z2772,Z2772⟩,⟨Z3864,(R Z7170 u74 74),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4212,(R Z7437 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,(R (R Z5125 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u57 Z2089 57),(R (R Z5722 u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),Z6820,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4478 u107 107),Z7702,(R u71 Z364 71)⟩,⟨(R u62 Z1516 62),(R Z5233 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),Z5855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z6926,Z3489,Z3489⟩⟩,⟨⟨Z676,(R (R (R Z4917 u20 20) u84 84) u117 117),Z676,Z676⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨Z2633,Z6272,Z2633,Z2633⟩,⟨Z3713,(R Z7066 u74 74),Z3713,Z3713⟩⟩,⟨⟨(R Z964 u84 84),(R Z5027 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R (R Z5584 u93 93) u120 120),Z1902,Z1902⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z6688 u55 55),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3886,(R Z7200 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4315 u93 93),(R Z7458 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5143 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2204,(R Z5748 u117 117),Z2204,Z2204⟩,⟨Z3318,Z6851,Z3318,Z3318⟩⟩,⟨⟨(R Z436 u74 74),Z4562,(R Z7746 u28 28),(R Z436 u74 74)⟩,⟨(R Z1604 u127 127),(R Z5264 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z5988,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3550,Z6965,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),Z4960,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z5488,Z1788,Z1788⟩,⟨Z2661,Z6404,Z2661,Z2661⟩,⟨Z3762,(R Z7098 u74 74),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1949,(R Z5613 u117 117),Z1949,Z1949⟩,⟨(R u57 Z2945 57),(R (R Z6738 u28 28) u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4107 u117 117),Z7246,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4122 u20 20) u84 84),(R Z7254 u28 28),(R u1 Z6 1)⟩,⟨Z1079,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨Z1955,(R Z5623 u107 107),Z1955,Z1955⟩,⟨(R u121 Z2955 121),(R Z6743 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4330,(R Z7463 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5149 u20 20) u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2213 u44 44),(R Z5759 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩,⟨⟨Z493,Z4584,(R Z7752 u28 28),Z493⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5277 u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2463,Z6012,Z2463,Z2463⟩,⟨Z3579,(R Z6981 u55 55),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R Z4966 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u103 103),(R Z5496 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,⟨Z3778,(R Z7119 u74 74),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4150 u20 20) u84 84),Z7281,(R u65 Z27 65)⟩,⟨Z1115,(R (R Z5096 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z5661,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6762,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R Z4379 u93 93),(R Z7538 u55 55),Z296⟩,⟨Z1381,(R (R Z5167 u20 20) u84 84),Z1381,Z1381⟩,⟨(R Z2321 u61 61),(R Z5796 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,(R Z6889 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4639 u120 120),Z7780,(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R (R Z5307 u117 117) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z6108 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7025,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),Z4992,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u44 44),(R Z5536 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6508,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3829,(R Z7152 u74 74),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4181 u20 20) u84 84),(R Z7357 u28 28),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,Z5700,Z2055,Z2055⟩,⟨Z3104,(R Z6787 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z336 7),(R Z4435 u107 107),(R Z7647 u28 28),(R u7 Z336 7)⟩,⟨Z1461,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z5826,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3447,Z6909,Z3447,Z3447⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4906 u20 20) u84 84),(R Z7841 u55 55),(R Z649 u93 93)⟩,⟨Z1735,Z5437,Z1735,Z1735⟩,⟨Z2599,Z6224,Z2599,Z2599⟩,⟨Z3672,(R (R Z7053 u74 74) u80 80),Z3672,Z3672⟩⟩,⟨⟨Z909,Z5013,Z909,Z909⟩,⟨(R u108 Z1862 108),(R (R Z5562 u93 93) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2783 62),(R Z6600 u55 55),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3875,(R Z7178 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4220 u107 107),(R (R Z7444 u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,(R (R Z5131 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5729 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),Z6837,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R Z4518 u107 107),Z7724,Z387⟩,⟨(R u63 Z1560 63),Z5245,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2406,(R Z5866 u120 120),Z2406,Z2406⟩,⟨Z3505,(R Z6935 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z4924,(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1760,(R Z5470 u120 120),Z1760,Z1760⟩,⟨Z2645,(R Z6308 u80 80),Z2645,Z2645⟩,⟨Z3733,(R (R (R Z7072 u28 28) u74 74) u80 80),Z3733,Z3733⟩⟩,⟨⟨Z1023,(R Z5033 u120 120),Z1023,Z1023⟩,⟨(R (R Z1923 u103 103) u117 117),Z5592,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2891,Z6715,Z2891,Z2891⟩,⟨(R (R Z4052 u20 20) u84 84),Z7210,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4131 u20 20) u84 84),Z7258,(R u1 Z15 1)⟩,⟨Z1087,(R (R Z5068 u20 20) u84 84),Z1087,Z1087⟩,⟨Z1962,Z5630,Z1962,Z1962⟩,⟨(R u121 Z2959 121),Z6748,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,Z4339,(R Z7469 u80 80),Z269⟩,⟨Z1358,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1358,Z1358⟩,⟨(R u108 Z2285 108),Z5766,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3337,Z6866,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z500 12),(R Z4599 u107 107),(R Z7760 u28 28),(R u12 Z500 12)⟩,⟨Z1637,Z5285,Z1637,Z1637⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6032 u74 74),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3594,(R Z6994 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u12 Z771 12),(R Z4973 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1818,(R Z5506 u120 120),Z1818,Z1818⟩,⟨Z2671,Z6452,Z2671,Z2671⟩,⟨Z3786,(R Z7126 u74 74),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4158 u20 20) u84 84),(R Z7293 u80 80),(R u65 Z31 65)⟩,⟨(R Z1124 u94 94),(R (R Z5100 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5673 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6769 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4392 u93 93),(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨Z1389,(R (R Z5172 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2342,(R (R Z5803 u107 107) u117 117),Z2342,Z2342⟩,⟨Z3385,(R Z6893 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4660 u117 117),Z7794,Z609⟩,⟨(R u65 Z1698 65),(R Z5420 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),(R (R Z6132 u28 28) u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3641,(R Z7037 u74 74),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),Z4996,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1849 108),(R (R Z5542 u93 93) u107 107),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2725,(R Z6532 u55 55),Z2725,Z2725⟩,⟨Z3854,(R (R Z7157 u55 55) u74 74),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4195,(R Z7420 u80 80),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5709,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3119 u122 122),(R Z6808 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4447,(R Z7688 u28 28),(R u7 Z340 7)⟩,⟨(R Z1471 u61 61),Z5216,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2380 126),(R Z5839 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z6918,Z3456,Z3456⟩⟩,⟨⟨Z653,(R (R Z4910 u20 20) u84 84),Z653,Z653⟩,⟨Z1744,(R Z5450 u117 117),Z1744,Z1744⟩,⟨(R Z2608 u122 122),Z6245,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3690,(R Z7057 u74 74),Z3690,Z3690⟩⟩,⟨⟨Z932,(R Z5018 u120 120),Z932,Z932⟩,⟨Z1871,(R (R Z5569 u93 93) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z6636,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,(R Z7191 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4228,(R (R Z7450 u28 28) u80 80),(R Z189 u76 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5135 u20 20) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2159 u44 44),Z5736,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6842 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4539 u117 117),(R Z7733 u28 28),(R u1 Z402 1)⟩,⟨Z1574,Z5253,Z1574,Z1574⟩,⟨(R u63 Z2415 63),(R Z5957 u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3527,(R Z6939 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),Z4935,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,(R (R Z5477 u107 107) u117 117),Z1764,Z1764⟩,⟨Z2652,(R Z6328 u80 80),Z2652,Z2652⟩,⟨Z3739,(R (R Z7076 u74 74) u80 80),Z3739,Z3739⟩⟩,⟨⟨Z1038,(R Z5039 u120 120),Z1038,Z1038⟩,⟨Z1929,Z5600,Z1929,Z1929⟩,⟨(R Z2904 u64 64),(R Z6731 u74 74),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R Z4067 u93 93),Z7224,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7265,(R u65 Z19 65)⟩,⟨Z1101,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1101,Z1101⟩,⟨Z1969,Z5641,Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z6753,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4350,(R Z7477 u80 80),Z287⟩,⟨Z1372,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1372,Z1372⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5777,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3352,Z6876,Z3352,Z3352⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4610 u107 107) u120 120),(R (R Z7767 u28 28) u55 55),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1654 u94 94),Z5292,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2497 108),Z6056,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3611,Z7001,Z3611,Z3611⟩⟩,⟨⟨Z782,Z4979,Z782,Z782⟩,⟨Z1824,(R Z5513 u93 93),Z1824,Z1824⟩,⟨Z2678,Z6468,Z2678,Z2678⟩,⟨Z3803,(R (R Z7132 u28 28) u74 74),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4168 u20 20) u84 84),(R Z7298 u80 80),Z35⟩,⟨Z1129,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1129,Z1129⟩,⟨Z2041,Z5680,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z6776,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4411 u93 93) u120 120),Z7597,(R u71 Z324 71)⟩,⟨Z1393,(R (R Z5176 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2348,(R (R (R Z5811 u107 107) u117 117) u120 120),Z2348,Z2348⟩,⟨Z3415,(R Z6898 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z4679 u117 117),Z7801,Z621⟩,⟨(R u65 Z1704 65),(R Z5425 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,(R Z6176 u80 80),Z2582,Z2582⟩,⟨Z3649,(R (R Z7043 u28 28) u74 74),Z3649,Z3649⟩⟩,⟨⟨Z864,Z5002,Z864,Z864⟩,⟨(R u108 Z1853 108),(R Z5549 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6560 u28 28),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3861,(R (R Z7162 u55 55) u74 74),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,Z4203,(R (R Z7434 u28 28) u80 80),Z88⟩,⟨(R u71 Z1175 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5715,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u62 Z3192 62),Z6815,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4458 u120 120),Z7697,(R u7 Z344 7)⟩,⟨(R u62 Z1509 62),(R Z5227 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2388 126),(R Z5850 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z6923,Z3471,Z3471⟩⟩,⟨⟨Z666,(R (R Z4914 u20 20) u84 84),Z666,Z666⟩,⟨Z1752,Z5458,Z1752,Z1752⟩,⟨Z2613,Z6260,Z2613,Z2613⟩,⟨Z3707,(R Z7061 u74 74),Z3707,Z3707⟩⟩,⟨⟨Z943,(R Z5023 u107 107),Z943,Z943⟩,⟨Z1888,(R Z5575 u93 93),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6664,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3883,(R Z7195 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z194,(R Z4243 u120 120),(R Z7454 u80 80),Z194⟩,⟨(R Z1256 u26 26),(R (R Z5140 u20 20) u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2164 108),(R Z5743 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3306 126),(R (R Z6847 u28 28) u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R Z7739 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5260,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z5972 u80 80),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3546,Z6953,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),Z4955,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z5483,Z1773,Z1773⟩,⟨Z2658,Z6352,Z2658,Z2658⟩,⟨Z3758,(R Z7086 u74 74),Z3758,Z3758⟩⟩,⟨⟨(R Z1070 u93 93),(R (R Z5051 u117 117) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1936,Z5606,Z1936,Z1936⟩,⟨(R u57 Z2939 57),(R Z6735 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4091,(R Z7237 u55 55),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4142 u20 20) u84 84),Z7273,(R u65 Z23 65)⟩,⟨Z1106,(R (R Z5092 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1974,Z5653,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6757,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,(R Z4370 u93 93),Z7492,Z291⟩,⟨Z1376,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1376,Z1376⟩,⟨(R Z2316 u61 61),(R Z5791 u107 107),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3372,(R Z6885 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z547 12),Z4624,Z7773,(R u12 Z547 12)⟩,⟨Z1659,(R Z5300 u120 120),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6089,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7010,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R Z4987 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R (R Z5518 u93 93) u120 120),Z1831,Z1831⟩,⟨Z2695,Z6488,Z2695,Z2695⟩,⟨Z3809,(R Z7140 u74 74),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7304 u80 80),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,(R Z5694 u117 117),Z2049,Z2049⟩,⟨Z3071,(R (R Z6783 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4428,(R Z7631 u55 55),(R u71 Z330 71)⟩,⟨(R u90 Z1433 90),(R (R Z5181 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2358 62),Z5818,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3439,Z6903,Z3439,Z3439⟩⟩,⟨⟨Z629,(R (R Z4711 u117 117) u120 120),Z7825,Z629⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨Z2589,(R Z6196 u28 28),Z2589,Z2589⟩,⟨Z3661,(R Z7047 u74 74),Z3661,Z3661⟩⟩,⟨⟨Z897,(R Z5008 u117 117),Z897,Z897⟩,⟨(R u108 Z1858 108),(R (R Z5557 u93 93) u107 107),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2774 62),Z6580,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3866,(R (R Z7171 u55 55) u74 74),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R Z7438 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z5127 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5723 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),Z6822,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4486,Z7703,(R u71 Z366 71)⟩,⟨(R u62 Z1520 62),Z5235,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),(R (R Z5857 u117 117) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3495,Z6927,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z4918 u20 20) u84 84) u120 120),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨(R Z2634 u55 55),Z6284,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3716,(R (R Z7068 u74 74) u80 80),Z3716,Z3716⟩⟩,⟨⟨(R Z966 u84 84),Z5029,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u103 103),Z5587,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z6705 u55 55),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨(R (R Z3903 u20 20) u84 84),(R (R Z7201 u55 55) u80 80),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4318,(R Z7459 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5750 u120 120),Z2207,Z2207⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z444 12),Z4570,(R (R Z7747 u28 28) u55 55),(R u12 Z444 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5265 u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z5992 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3555,Z6973,Z3555,Z3555⟩⟩,⟨⟨(R u71 Z742 71),Z4961,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,(R Z5490 u117 117),Z1790,Z1790⟩,⟨Z2662,Z6408,Z2662,Z2662⟩,⟨Z3763,(R Z7100 u74 74),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5060 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1950,(R Z5614 u120 120),Z1950,Z1950⟩,⟨(R u57 Z2946 57),(R Z6739 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4108 u117 117),(R Z7248 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4123 u20 20) u84 84),(R Z7255 u28 28),(R u1 Z7 1)⟩,⟨Z1081,(R (R Z5065 u20 20) u84 84),Z1081,Z1081⟩,⟨Z1956,Z5625,Z1956,Z1956⟩,⟨(R u121 Z2956 121),(R Z6745 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,Z4332,(R Z7465 u80 80),Z247⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5150 u20 20) u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u108 Z2279 108),Z5762,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3328,Z6861,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z496 12),(R Z4590 u107 107),(R (R Z7753 u28 28) u55 55),(R u12 Z496 12)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5278 u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6020,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3589,Z6983,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R Z4967 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),Z5497,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2667,Z6432,Z2667,Z2667⟩,⟨Z3780,(R Z7120 u74 74),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4151 u20 20) u84 84),Z7285,(R u65 Z28 65)⟩,⟨Z1118,(R (R Z5097 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z5664,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z6763 u55 55),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z298,(R (R Z4387 u93 93) u107 107),Z7579,Z298⟩,⟨Z1384,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1384,Z1384⟩,⟨Z2334,(R Z5797 u107 107),Z2334,Z2334⟩,⟨Z3380,(R Z6890 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4644,(R Z7781 u55 55),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u65 Z1692 65),(R Z5308 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R (R Z6112 u74 74) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7026 u55 55),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R Z4993 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R (R Z5538 u93 93) u117 117),Z1845,Z1845⟩,⟨(R Z2716 u84 84),Z6512,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3830,(R Z7153 u74 74),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4182 u20 20) u84 84),(R Z7359 u28 28),(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),(R (R Z5115 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R (R Z5702 u117 117) u120 120),Z2067,Z2067⟩,⟨(R u108 Z3107 108),(R Z6788 u80 80),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z337 7),Z4439,Z7657,(R u7 Z337 7)⟩,⟨Z1464,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1464,Z1464⟩,⟨(R u62 Z2367 62),(R Z5829 u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,Z6911,Z3451,Z3451⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4907 u20 20) u84 84) u93 93),Z7846,(R Z650 u93 93)⟩,⟨Z1740,Z5438,Z1740,Z1740⟩,⟨Z2602,(R Z6232 u55 55),Z2602,Z2602⟩,⟨Z3675,(R Z7054 u74 74),Z3675,Z3675⟩⟩,⟨⟨(R u90 Z910 90),Z5014,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1863,(R (R Z5563 u93 93) u120 120),Z1863,Z1863⟩,⟨(R u62 Z2786 62),Z6612,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3876,Z7179,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4224,(R (R Z7445 u28 28) u80 80),(R u12 Z156 12)⟩,⟨(R Z1229 u84 84),(R (R Z5132 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6839 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4519 u107 107),Z7725,(R u1 Z392 1)⟩,⟨(R u63 Z1566 63),Z5247,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),(R (R Z5869 u117 117) u120 120),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3519,(R (R Z6936 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z705,Z4925,Z705,Z705⟩,⟨Z1761,Z5471,Z1761,Z1761⟩,⟨Z2646,(R (R Z6312 u28 28) u80 80),Z2646,Z2646⟩,⟨Z3735,(R (R Z7073 u74 74) u80 80),Z3735,Z3735⟩⟩,⟨⟨Z1025,Z5034,Z1025,Z1025⟩,⟨Z1924,(R Z5594 u117 117),Z1924,Z1924⟩,⟨Z2897,(R Z6716 u80 80),Z2897,Z2897⟩,⟨Z4056,Z7213,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4132 u20 20) u84 84),Z7260,(R u1 Z16 1)⟩,⟨Z1088,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨Z1963,Z5632,Z1963,Z1963⟩,⟨(R u121 Z2960 121),(R Z6749 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4340,(R Z7471 u80 80),Z270⟩,⟨(R Z1364 u28 28),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5770 u117 117),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3339,Z6867,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z503 12),(R Z4602 u107 107),(R Z7761 u28 28),(R u12 Z503 12)⟩,⟨Z1639,Z5287,Z1639,Z1639⟩,⟨(R u108 Z2485 108),Z6040,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3595,(R Z6996 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z774,(R (R Z4975 u93 93) u117 117),Z774,Z774⟩,⟨Z1819,(R Z5509 u93 93),Z1819,Z1819⟩,⟨Z2672,(R Z6453 u28 28),Z2672,Z2672⟩,⟨Z3787,(R (R Z7127 u55 55) u74 74),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4162 u20 20) u84 84),(R Z7294 u80 80),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,(R Z5675 u107 107),Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z6770,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4407 u93 93) u117 117),(R Z7592 u28 28),(R u71 Z319 71)⟩,⟨Z1390,(R (R Z5173 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2344,(R (R Z5804 u107 107) u120 120),Z2344,Z2344⟩,⟨Z3386,(R Z6894 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z4662 u120 120),(R Z7795 u55 55),Z615⟩,⟨(R u65 Z1700 65),(R Z5421 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z6136 u74 74),Z2560,Z2560⟩,⟨Z3642,(R (R Z7038 u74 74) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R Z4998 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1850,(R Z5545 u93 93),Z1850,Z1850⟩,⟨Z2726,(R Z6533 u28 28),Z2726,Z2726⟩,⟨Z3858,(R Z7158 u74 74),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R Z7429 u80 80),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u103 103),Z5710,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6810,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4454 u117 117),(R Z7690 u28 28),(R u7 Z341 7)⟩,⟨(R Z1472 u61 61),Z5220,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2382 126),(R Z5840 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z6919,Z3458,Z3458⟩⟩,⟨⟨Z654,(R (R Z4911 u20 20) u84 84),Z654,Z654⟩,⟨Z1746,Z5454,Z1746,Z1746⟩,⟨(R Z2610 u122 122),Z6248,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3691,(R (R Z7058 u28 28) u74 74),Z3691,Z3691⟩⟩,⟨⟨(R Z938 u20 20),Z5019,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1873,(R Z5570 u93 93),Z1873,Z1873⟩,⟨(R u62 Z2792 62),Z6644,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3880,(R (R Z7192 u28 28) u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4236,(R (R Z7451 u28 28) u80 80),(R Z190 u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5136 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2160 u44 44),(R Z5739 u117 117),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6843 u28 28),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4540 u117 117),(R Z7734 u28 28),(R u1 Z404 1)⟩,⟨Z1584,(R Z5254 u117 117),Z1584,Z1584⟩,⟨(R u63 Z2417 63),(R Z5960 u74 74),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3528,(R Z6940 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R Z4952 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R (R Z5478 u107 107) u120 120),Z1765,Z1765⟩,⟨Z2655,(R Z6332 u80 80),Z2655,Z2655⟩,⟨Z3741,(R (R Z7077 u74 74) u80 80),Z3741,Z3741⟩⟩,⟨⟨Z1041,Z5040,Z1041,Z1041⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u57 Z2933 57),(R Z6732 u74 74),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4071,Z7225,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4138 u20 20) u84 84),Z7266,(R u65 Z20 65)⟩,⟨Z1102,(R (R Z5089 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1971,(R (R Z5647 u117 117) u120 120),Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6754 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z288,(R Z4356 u117 117),(R Z7481 u80 80),Z288⟩,⟨Z1373,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1373,Z1373⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5783 u117 117) u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3353,Z6881,Z3353,Z3353⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4611 u107 107) u120 120),(R (R Z7768 u28 28) u55 55),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5295 u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2504 u80 80),Z6060,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3613,Z7003,Z3613,Z3613⟩⟩,⟨⟨Z811,Z4983,Z811,Z811⟩,⟨Z1825,(R Z5515 u93 93),Z1825,Z1825⟩,⟨Z2680,Z6472,Z2680,Z2680⟩,⟨Z3805,(R Z7137 u74 74),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4170 u20 20) u84 84),(R Z7299 u80 80),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z5685,Z2042,Z2042⟩,⟨(R u121 Z3048 121),(R Z6779 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),Z7600,(R u71 Z325 71)⟩,⟨(R u90 Z1421 90),(R (R Z5178 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2351 62),(R (R Z5812 u107 107) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R Z6899 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4683 u120 120),Z7810,Z623⟩,⟨Z1706,(R Z5426 u93 93),Z1706,Z1706⟩,⟨Z2584,Z6184,Z2584,Z2584⟩,⟨Z3651,(R Z7044 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5003 u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1854,(R (R Z5553 u93 93) u107 107),Z1854,Z1854⟩,⟨(R Z2744 u61 61),(R (R Z6568 u28 28) u55 55),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3862,(R Z7165 u74 74),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4204,(R Z7435 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨Z2083,(R Z5719 u107 107),Z2083,Z2083⟩,⟨(R u62 Z3193 62),Z6816,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4459 u120 120),Z7698,(R u71 Z361 71)⟩,⟨(R u62 Z1510 62),(R Z5228 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2390 126),(R Z5853 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6924,Z3472,Z3472⟩⟩,⟨⟨Z667,(R (R Z4915 u20 20) u84 84),Z667,Z667⟩,⟨Z1753,(R Z5460 u117 117),Z1753,Z1753⟩,⟨Z2623,Z6264,Z2623,Z2623⟩,⟨Z3708,(R Z7063 u74 74),Z3708,Z3708⟩⟩,⟨⟨Z958,(R (R Z5025 u107 107) u117 117),Z958,Z958⟩,⟨Z1893,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1893,Z1893⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6672 u55 55),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3884,(R Z7197 u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4244 u120 120),(R Z7455 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5141 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2173 108),(R Z5744 u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6848,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4554 u107 107),(R (R Z7740 u28 28) u55 55),(R u65 Z430 65)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5262,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2449 u103 103) u107 107),Z5980,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3547,(R Z6961 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),Z4956,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R Z5485 u120 120),Z1779,Z1779⟩,⟨Z2659,Z6380,Z2659,Z2659⟩,⟨Z3759,(R Z7090 u74 74),Z3759,Z3759⟩⟩,⟨⟨(R Z1072 u117 117),(R Z5052 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,Z5609,Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z6736 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4099,Z7239,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4143 u20 20) u84 84),Z7275,(R u65 Z24 65)⟩,⟨Z1108,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1108,Z1108⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨Z3018,Z6758,Z3018,Z3018⟩⟩,⟨⟨Z293,(R Z4371 u93 93),(R Z7522 u28 28),Z293⟩,⟨Z1377,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1377,Z1377⟩,⟨(R Z2318 u61 61),(R (R Z5792 u107 107) u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3373,(R (R Z6886 u74 74) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z548 12),Z4627,Z7774,(R u12 Z548 12)⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,Z7016,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z825 1),(R Z4988 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z5519 u93 93),Z1834,Z1834⟩,⟨Z2700,(R Z6492 u55 55),Z2700,Z2700⟩,⟨Z3823,(R Z7142 u74 74),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7322 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z5695 u120 120),Z2052,Z2052⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6784 u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4430,(R Z7643 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2360 62),(R Z5819 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩,⟨⟨Z632,(R (R Z4712 u117 117) u120 120),Z7830,Z632⟩,⟨Z1724,Z5433,Z1724,Z1724⟩,⟨Z2593,Z6200,Z2593,Z2593⟩,⟨Z3663,(R Z7048 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R u90 Z899 90),(R Z5009 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z1859 108),(R Z5559 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2777 62),Z6584,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3868,(R (R Z7172 u55 55) u74 74),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4216,(R Z7439 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5128 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),Z5725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z6823,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4491,(R Z7704 u55 55),(R u71 Z367 71)⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨Z2401,(R Z5858 u117 117),Z2401,Z2401⟩,⟨Z3498,(R Z6931 u55 55),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z4919 u20 20) u84 84),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1757,Z5467,Z1757,Z1757⟩,⟨(R Z2635 u55 55),(R Z6292 u55 55),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3718,(R (R Z7069 u74 74) u80 80),Z3718,Z3718⟩⟩,⟨⟨(R Z967 u84 84),Z5030,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5588,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6708 u55 55),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨(R Z3939 u107 107),Z7203,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4319,(R (R Z7460 u55 55) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R Z5755 u107 107),Z2209,Z2209⟩,⟨Z3321,Z6854,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z453 12),(R Z4576 u117 117),(R Z7748 u28 28),(R u12 Z453 12)⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨Z2454,Z5996,Z2454,Z2454⟩,⟨Z3572,Z6975,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R Z4962 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R Z5491 u120 120),Z1791,Z1791⟩,⟨Z2663,Z6416,Z2663,Z2663⟩,⟨Z3764,(R Z7102 u74 74),Z3764,Z3764⟩⟩,⟨⟨Z1076,(R (R Z5061 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z6740 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4111 u120 120),(R Z7249 u28 28),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30559 ok30559)
