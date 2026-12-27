import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 15570911306) (lf 90117)) (node (lf 26940786647049) (lf 1080990364876013670) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 9150548936441364922432) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074417) (lf 630578716770140168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 614411) (lf 100059450884107) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 136347495776296) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769417) (lf 1008922871877861460) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708339416) (lf 1044925282898968588) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 100060390441014) (lf 105565935485086) (lf 105565935485086)) (node (lf 1004422578034032798) (lf 1130485978969063432) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293463) (lf 8781541974282720559126) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 981884784794615862) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 116553870278714) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 1130500274499485732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260753) (lf 7969786164642314584102) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335431) (lf 100066027552779) (lf 1071978769856446558) (lf 1335431)) (node (lf 1417261) (lf 1116992771199516712) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 9150666030031676768320) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 91268592222216) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 9060286522) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 1035922479140782124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 9150566962934502342742) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636552814) (lf 108861046964236) (lf 25636552814) (lf 25636552814))) (node (node (lf 10537312389) (lf 1117015860944044039) (lf 10537312389) (lf 10537312389)) (node (lf 5033746499) (lf 954863182198407222) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 137998104789004) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 11140382752) (lf 3309863) (lf 3309863))) (node (node (lf 1297089473536073744) (lf 136349911810106) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 119860392116362) (lf 1008923970718318650) (lf 119860392116362) (lf 119860392116362)) (node (lf 61030076801067) (lf 1130500274902138922) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391835) (lf 8781541983078813581350) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 10470121578) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 123151745351720) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 1008926169741606984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 111059801817096) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 131948912001035) (lf 1433759) (lf 1433759)) (node (lf 1458324) (lf 1008900880974020652) (lf 1458324) (lf 1458324)) (node (lf 9224371956382669815962) (lf 8486511200076538052698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 891794094777696276) (lf 3318163) (lf 3318163))) (node (node (lf 14563844233) (lf 136348770959466) (lf 14563844233) (lf 14563844233)) (node (lf 6778560579) (lf 9150539923744552026166) (lf 6778560579) (lf 6778560579)) (node (lf 13134604257418382180388) (lf 1130500273559961622) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 118760007204896) (lf 3309873) (lf 3309873))) (node (node (lf 55528357437477) (lf 10469851208) (lf 55528357437477) (lf 55528357437477)) (node (lf 909391) (lf 1035953265466703930) (lf 909391) (lf 909391)) (node (lf 7315693613) (lf 1130514568956166192) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 107763951239216) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 117654858416168) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571270) (lf 1117019159478976584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 675616912067182604) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 1116998270033264704) (lf 11879456905) (lf 11879456905)) (node (lf 1107986125593821334) (lf 8486484153190006341676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034775) (lf 8855473106447699329120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 855775198732140566) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 94568469446700) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125358554259588) (lf 1026920777712959542) (lf 125358554259588) (lf 125358554259588)) (node (lf 13208400238163494748198) (lf 1130512368456482842) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522881) (lf 8781415881189735350308) (lf 3522881) (lf 3522881))) (node (node (lf 56628540153895) (lf 1117010365802020950) (lf 56628540153895) (lf 56628540153895)) (node (lf 7584096335) (lf 105560230395968) (lf 7584096335) (lf 7584096335)) (node (lf 7449927759) (lf 138002266832970) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 13557547082) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 15571075166) (lf 155655)) (node (lf 1400875) (lf 1117024659453182064) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 8855419045659984740416) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837160) (lf 7453115184498247565320) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1663115) (lf 100060390408203) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 819749695013699628) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136903762043093) (lf 8855464092651374805076) (lf 136903762043093) (lf 136903762043093)) (node (lf 892989) (lf 6494019602851450667020) (lf 892989) (lf 892989))) (node (node (lf 151734014066692) (lf 1117010363385823243) (lf 151734014066692) (lf 151734014066692)) (node (lf 175926223011888) (lf 1026920777309962294) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510338137) (lf 1130494775062216712) (lf 6510338137) (lf 6510338137)) (node (lf 3244315) (lf 93468823470106) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 1080963976596946998) (lf 12819095707) (lf 12819095707)) (node (lf 5973286981) (lf 125351037042746) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 1130525563267301412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 111061815083046) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 105563585773579) (lf 8781541999571487998020) (lf 1597579)) (node (lf 24741897609229) (lf 7114014760) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 1026937269984591944) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13651122103079349665842) (lf 7969741112153366380552) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723245044590002182) (lf 117653516009483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564880016) (lf 864785691287486508) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765561280206010400794) (lf 8855446079352376918102) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018049) (lf 130851279847436) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856606773254) (lf 125353654567012) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 1026920777310076982) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 792710508083281932) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 792726996127137824) (lf 3522857) (lf 3522857))) (node (node (lf 6644080675) (lf 981890282352754752) (lf 6644080675) (lf 6644080675)) (node (lf 893003) (lf 1080981565829988410) (lf 893003) (lf 893003)) (node (lf 13355938164705535279146) (lf 1130512369530224682) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539291) (lf 7305703380186586021930) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 136349911810059) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 131948912115752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748167) (lf 1117012562409111624) (lf 119311441748167) (lf 119311441748167)) (node (lf 991351) (lf 882809989696618504) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 105557948628999) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1080958476085690412) (lf 1499191) (lf 1499191)) (node (lf 761947) (lf 8486529214475047567450) (lf 761947) (lf 761947)) (node (lf 3482023) (lf 855780696156143636) (lf 3482023) (lf 3482023))) (node (node (lf 118757323341960) (lf 10469457960) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042054213) (lf 8486466144289054965814) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 1130512368188047382) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 127556502716448) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565667) (lf 981901277469032532) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 126450951569466) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 138004279984176) (lf 15906676909) (lf 15906676909)) (node (lf 3457383) (lf 15570698288) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 94567060275244) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 1026940568519524392) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061472918) (lf 8043744303011894837332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028512710705334) (lf 8781325796003048243212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1812111379) (lf 123151745351687) (lf 1812111379) (lf 1812111379)) (node (lf 1414163272303001626) (lf 8412724198492798189612) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376087639) (lf 9150666047623862812768) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 855780696290361366) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 963864888726962220) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1116992771199942710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726957799) (lf 138000118136864) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 1044931881579446308) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952419553286) (lf 119857237278810) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7584096329) (lf 8265096213702441074752) (lf 7584096329) (lf 7584096329)) (node (lf 131957436235982) (lf 16846225598) (lf 131957436235982) (lf 131957436235982)) (node (lf 3506547) (lf 15973466222) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 972885284402954308) (lf 548883)) (node (lf 90067113590792198824411146) (lf 981879282806915112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972254741) (lf 8855446067257749012544) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731804336) (lf 7305586267904576503816) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 95118293049477) (lf 1008906378532012043) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645356941328) (lf 819749697295401004) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 16711885015) (lf 1080980466318524500) (lf 16711885015) (lf 16711885015)) (node (lf 2056429) (lf 1044928581433901068) (lf 2056429) (lf 2056429))) (node (node (lf 10537312403) (lf 119853881704459) (lf 10537312403) (lf 10537312403)) (node (lf 140750441922736) (lf 7822284278442500816950) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510321697) (lf 138001461084168) (lf 6510321697) (lf 6510321697)) (node (lf 3211553) (lf 12751945754) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 116558702215226) (lf 14966841503) (lf 14966841503)) (node (lf 12101460469257547055112) (lf 136347495497786) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803301) (lf 1130500274633703462) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359063) (lf 130853024677926) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 116558702215175) (lf 1044953874094030918) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 954868679756480552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48934106587207) (lf 1117009263874179144) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 8781415865796572561416) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 123151745237003) (lf 1433745) (lf 1433745)) (node (lf 3691405331) (lf 8265006130714777223212) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 9150611998930776129622) (lf 122610245066955) (lf 122610245066955)) (node (lf 1157561459784024256) (lf 7305793435686459179020) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12282159251) (lf 126453166194790) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 1116992771199664182) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1130512367516958732) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 1071953475719790624) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 105563586117696) (lf 12013838499) (lf 12013838499)) (node (lf 892941) (lf 119853881704506) (lf 892941) (lf 892941)) (node (lf 7584194667) (lf 1130534359763107882) (lf 7584194667) (lf 7584194667)) (node (lf 3342687) (lf 122057199960106) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 3892641803) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 1008922871206674472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441649815) (lf 1080987063388209224) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 7453367386077380771848) (lf 974951) (lf 974951))) (node (node (lf 2214731785) (lf 963875879145439243) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 954857686116761644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 8855473103149164445786) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 909831588266197012) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 117658213859368) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681115941660810297348) (lf 8412697182392592056374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1044961022799544484) (lf 1130534358420930582) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473723) (lf 127557845057568) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565637) (lf 116558702395476) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 136347495776314) (lf 14966972619) (lf 14966972619)) (node (lf 7584211047) (lf 16845979722) (lf 7584211047) (lf 7584211047)) (node (lf 3457387) (lf 1071961176730878000) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 981879282806915083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 1117012562409111592) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 8855401042256591503444) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 7453178237092054122508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570224147) (lf 126450682888203) (lf 5570224147) (lf 5570224147)) (node (lf 4362575931) (lf 9150593961442522431532) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195735) (lf 9150666049822886068324) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326223) (lf 118757322850326) (lf 3326223) (lf 3326223))) (node (node (lf 120956816408724) (lf 94568469839916) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023109831) (lf 963875879145439290) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 138001997414432) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 111061680865316) (lf 3342663) (lf 3342663))) (node (node (lf 819750800901554310) (lf 1035951070067343456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 8855392024062220468288) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317645164718) (lf 138004280164422) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3424633) (lf 15570862148) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 999910180702109770) (lf 1138821)) (node (lf 783720904639398026) (lf 100060390408232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726248130400518164) (lf 9150611986836148224064) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 90169080578056) (lf 958547) (lf 958547))) (node (node (lf 774704907479523466) (lf 1080963973643681803) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751766673) (lf 954857684640153644) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 8412697199984778100822) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 1044931879968833548) (lf 1941725) (lf 1941725))) (node (node (lf 14295474325) (lf 1035951066443415563) (lf 14295474325) (lf 14295474325)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 1130525561388253192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178789) (lf 1044942876024799258) (lf 3178789) (lf 3178789))) (node (node (lf 1297089471455674384) (lf 125354795368506) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 99740291233317385788735498) (lf 116555346772026) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 1130512369261789222) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227993) (lf 127556100866086) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483101701) (lf 123155772432480) (lf 1044957173836922968) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 1116998268757737512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106488855) (lf 1035945568885194824) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 7969786148149640167432) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 126450682773515) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 8855301941074556616748) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 1080981565830152278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 8191327223218675843084) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551422750854) (lf 1117019160754192486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 137998775877654) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 1900576) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 119857237147720) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 1035951066443415610) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 138001461411888) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 8781541985277836836906) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 9329000488) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 1117009263874179112) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068487) (lf 1080989262411497544) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 1044943974328483848) (lf 7986798647) (lf 7986798647))) (node (node (lf 270353) (lf 1035933474257109003) (lf 270353) (lf 270353)) (node (lf 135802505322663) (lf 8265105209906579554348) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 9150666044325327929434) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 747680004065984534) (lf 3293449) (lf 3293449))) (node (node (lf 10404369013426501148682) (lf 10469851176) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 116561454579844) (lf 8412724203990356328502) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029808365639) (lf 1130496975293464602) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375425) (lf 7305658340891777351716) (lf 3375425) (lf 3375425))) (node (node (lf 30239321546787) (lf 1008923974744932438) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040845519) (lf 981890277923422272) (lf 16040845519) (lf 16040845519)) (node (lf 7449960551) (lf 16846274670) (lf 7449960551) (lf 7449960551)) (node (lf 3375473) (lf 8781623053369664536624) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138699) (lf 1035922479140667403) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 1117018059967332392) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882121) (lf 8855419056655101018196) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185305) (lf 891789696731185164) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 136348770959432) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 1080958476085968940) (lf 106115691372703) (lf 106115691372703)) (node (lf 8265145767599913156766) (lf 1117024657037197418) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162391) (lf 972881983183716374) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 864791194482769974) (lf 1302559) (lf 1302559)) (node (lf 1035945575865442438) (lf 1035933474257109050) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941383) (lf 138004682096672) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391821) (lf 8781415882289246978086) (lf 3391821) (lf 3391821))) (node (node (lf 8486322024707295297670) (lf 1035953269090599012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 8412679173491640680512) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171696) (lf 138004280361054) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3539321) (lf 15570878534) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 122060286967896) (lf 155653)) (node (lf 1333091880732508196) (lf 1117019161895043174) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14430134467) (lf 8265123235300205346880) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363505) (lf 6124949611188743929864) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155211) (lf 100064886734902) (lf 1155211) (lf 1155211)) (node (lf 35737416572945) (lf 1117024657037197352) (lf 35737416572945) (lf 35737416572945)) (node (lf 12691792317210438565960) (lf 8855446078252865290324) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140754200363224) (lf 91268860657676) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 12013756563) (lf 1035945568885194763) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 954863182198292534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 747682203089240090) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1008906382558887990) (lf 6375596059) (lf 6375596059)) (node (lf 5973286983) (lf 117653516124218) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 16845668388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342673) (lf 12752044070) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 100066028249142) (lf 130857454518382) (lf 1597575)) (node (lf 26941055131685) (lf 4832313384) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 963886874261880904) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 855775197792616456) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 4832313355) (lf 385055) (lf 385055)) (node (lf 1080969475564880044) (lf 94565114003500) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765570287955625001034) (lf 8412724221582542372950) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 25636552798) (lf 111060070252556) (lf 25636552798) (lf 25636552798))) (node (node (lf 14295474325) (lf 1117015860944044043) (lf 14295474325) (lf 14295474325)) (node (lf 5570617411) (lf 963870381587365942) (lf 5570617411) (lf 5570617411)) (node (lf 140752589668568) (lf 1130493675819008012) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408169) (lf 891803990382395424) (lf 3408169) (lf 3408169))) (node (node (lf 1335331) (lf 105563585839168) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 1026938369496236090) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076604459) (lf 16845717546) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 96768432144426) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 131951865233419) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 125351037042728) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 1026940568519524424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958565) (lf 118756383326216) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 131950724382778) (lf 1695903) (lf 1695903)) (node (lf 11946721428) (lf 1026915279751938092) (lf 11946721428) (lf 11946721428)) (node (lf 1810525) (lf 1008926170412744794) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 91269397528596) (lf 3326211) (lf 3326211))) (node (node (lf 10067542152) (lf 1117024657037197323) (lf 10067542152) (lf 10067542152)) (node (lf 55531042021443) (lf 8043744286519220420662) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474425541) (lf 16845553686) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 122058542137376) (lf 3359031) (lf 3359031))) (node (node (lf 55528088969221) (lf 131951865233480) (lf 55528088969221) (lf 55528088969221)) (node (lf 5302214727) (lf 125351439925306) (lf 5302214727) (lf 5302214727)) (node (lf 892973) (lf 1130522265537675312) (lf 892973) (lf 892973)) (node (lf 3359079) (lf 108863462883376) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 94561892663307) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1080981565829988392) (lf 11879702695) (lf 11879702695)) (node (lf 8191327264458147414166) (lf 131948912394312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 6493929530858903093260) (lf 16577781975) (lf 16577781975))) (node (node (lf 96766755176584) (lf 116557561364552) (lf 96766755176584) (lf 96766755176584)) (node (lf 33539064422427) (lf 981879283881033772) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338139) (lf 9150621011627589025888) (lf 6510338139) (lf 6510338139)) (node (lf 3260685) (lf 6494019608349008805910) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 864785696924631084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 8855464076158700388406) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 1130514567479771162) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 1008926173768187994) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 794697) (lf 1080969471201968192) (lf 794697) (lf 794697)) (node (lf 110620845065368920025317422) (lf 138003206357080) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359091) (lf 14497071192) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 130856782774366) (lf 155659)) (node (lf 58827831877675) (lf 94561892663336) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 9150566950839874437184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445818464107210014896) (lf 5682272789415183171592) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1155085) (lf 100064886849590) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 8043600165833586163756) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384981) (lf 9150611997831264501844) (lf 14564384981) (lf 14564384981)) (node (lf 761917) (lf 93467883945996) (lf 761917) (lf 761917))) (node (node (lf 1243039678052057092) (lf 1008926169741606923) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 175926223011872) (lf 100062672142390) (lf 175926223011872) (lf 175926223011872)) (node (lf 53332690018337) (lf 1130496974085505032) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 855777398023864346) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 1116992773615976502) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 126450682888250) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404901) (lf 138004279885860) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424597) (lf 118758396592166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 105563586388032) (lf 8191327254005001420868) (lf 1335443)) (node (lf 33538124898317) (lf 131948912001064) (lf 33538124898317) (lf 33538124898317)) (node (lf 990909030104334484) (lf 1035944469373550664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056439) (lf 8191102041038283653128) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 119852807700491) (lf 1187979) (lf 1187979)) (node (lf 1080969475564863632) (lf 7822284272944942678060) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765570287405265141786) (lf 9150593984532266614870) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248952545) (lf 891817189219811340) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256777031044682629126) (lf 1080989264223535204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 1035927976699035702) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130500272888872972) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 1071950177184858144) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 1008911880117026880) (lf 2886000675) (lf 2886000675)) (node (lf 614413) (lf 1117010363385823290) (lf 614413) (lf 614413)) (node (lf 13355929156955920744490) (lf 1130514568553513002) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3162463) (lf 7969786166841337839658) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074084997) (lf 136349911965816) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 136347495497768) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881991) (lf 1026943867054456904) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 891817188951375880) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 105557948629003) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 1116987273641525292) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 8855464095949909688410) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 8781442893991406600212) (lf 3514795) (lf 3514795))) (node (node (lf 14496743560) (lf 105563585773608) (lf 14496743560) (lf 14496743560)) (node (lf 46734143692805) (lf 963870382929657910) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108474179749) (lf 1130514567211335702) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 1071964470836232224) (lf 3359035) (lf 3359035))) (node (node (lf 15369281699) (lf 1008922875233304660) (lf 15369281699) (lf 15369281699)) (node (lf 7449731143) (lf 1080990361923141690) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 130853695766576) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 94567328710700) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 1035947767908483112) (lf 12819226795) (lf 12819226795)) (node (lf 9076798001593970114710) (lf 8265105231896812109908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 6272586616372495335436) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 123154362794056) (lf 3422724115) (lf 3422724115)) (node (lf 1414163272302936090) (lf 8486511174787770613804) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6376087631) (lf 9150621013826612281444) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 7231916392896497319958) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 981879287236476972) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 9150666024534118629430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 2056224) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 12752027684) (lf 3227975) (lf 3227975))) (node (node (lf 88859811120685952352403462) (lf 1080983767806247002) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716473472877395984) (lf 8412670166292385923136) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 131957436235950) (lf 138004682752110) (lf 131957436235950) (lf 131957436235950)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 1071964476205285444) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1035922479140667432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632900) (lf 9150593972437638709312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011597586608) (lf 693629111553441800) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 6346382602072256233604) (lf 1026920779927552054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 8855256905078282829868) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930389) (lf 1117009263874359380) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 8781415867995595816972) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670547) (lf 119856096428122) (lf 117108525670547) (lf 117108525670547)) (node (lf 17181450430) (lf 7896071254737473241142) (lf 17181450430) (lf 17181450430)) (node (lf 6510288929) (lf 1130511267736879112) (lf 6510288929) (lf 6510288929)) (node (lf 3244321) (lf 108861986488346) (lf 3244321) (lf 3244321))) (node (node (lf 999903581552459926) (lf 117658213859386) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 963886874261880890) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 11141029926) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424599) (lf 882809991709884454) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 116558702215179) (lf 8781623065464292442182) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 963875879145439272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775721031) (lf 981902372551442504) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 96766150443016) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 123154631229498) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 8412580083304722071596) (lf 1499315) (lf 1499315)) (node (lf 122610245066907) (lf 1035945569153761366) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 1044942875085275148) (lf 3162371) (lf 3162371))) (node (node (lf 14429708439) (lf 1080990361923141643) (lf 14429708439) (lf 14429708439)) (node (lf 14161600707) (lf 7896161326730020814902) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603)) (node (lf 3326251) (lf 1556512) (lf 3326251) (lf 3326251))) (node (node (lf 15235063971) (lf 1116998271174115392) (lf 15235063971) (lf 15235063971)) (node (lf 6241689613) (lf 1080983764853276730) (lf 6241689613) (lf 6241689613)) (node (lf 7315742821) (lf 11812118576) (lf 7315742821) (lf 7315742821)) (node (lf 3440993) (lf 15570649130) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 9328607272) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1026937269984591912) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 1117015860944044104) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 7969876220142187741192) (lf 974935) (lf 974935))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 8855392013067104190508) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 9150621008329054142554) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 119857237147688) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 981884781439172662) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062975421309026468) (lf 137999044313114) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506491) (lf 130857453862944) (lf 3506491) (lf 3506491))) (node (node (lf 15369281669) (lf 1080980469271363668) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 1117024657037197370) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 16846143582) (lf 62129856897103) (lf 62129856897103)) (node (lf 3539307) (lf 7969876242132420296752) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740205152083120300038) (lf 981879286095626284) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040583343) (lf 1080987063388209192) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 9150548947436481200212) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307144792) (lf 747674506507845644) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5570256915) (lf 9329000520) (lf 5570256915) (lf 5570256915)) (node (lf 4094124077) (lf 1026915280154820652) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 1080990361923174502) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 15570485270) (lf 3178773) (lf 3178773))) (node (node (lf 120956816408716) (lf 1080958479038808108) (lf 120956816408716) (lf 120956816408716)) (node (lf 963883583311200390) (lf 981890277923356730) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526599) (lf 138002265882656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424585) (lf 15570599972) (lf 3424585) (lf 3424585))) (node (node (lf 1035923583015338118) (lf 123155772162144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 9150539929242110165056) (lf 6107619411) (lf 6107619411)) (node (lf 131407076245678) (lf 1130534361642156102) (lf 131407076245678) (lf 131407076245678)) (node (lf 3449251) (lf 130855037943876) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 10469310475) (lf 999917877283504216) (lf 1204357)) (node (lf 95669055742090) (lf 981884780365135912) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311307530437) (lf 9150620994035402981440) (lf 119311307530437) (lf 119311307530437)) (node (lf 958515) (lf 7305649318299359805448) (lf 958515) (lf 958515))) (node (node (lf 774704907278172292) (lf 1080963975456096310) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607917) (lf 963864884029112364) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867454570708) (lf 8486484176279750525014) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140754267504860) (lf 8781442889593360089100) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1220741) (lf 1035951068926492768) (lf 1220741) (lf 1220741)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942040) (lf 138004279656456) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162407) (lf 8781541976481743814682) (lf 3162407) (lf 3162407))) (node (node (lf 1297089473536073758) (lf 126454307012666) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 119860593516738) (lf 1080980466318344250) (lf 119860593516738) (lf 119860593516738)) (node (lf 136355549880550) (lf 1130514568285077542) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277145) (lf 1071961176059789350) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 125354795368459) (lf 1071984269159415896) (lf 4630585349)) (node (lf 97318390292645) (lf 116553870278696) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834326425623) (lf 117654858416200) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 12751798280) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 126453166161978) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 1117010363385987158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 1044953870201716748) (lf 3227907) (lf 3227907))) (node (node (lf 10134659209) (lf 131948912394251) (lf 10134659209) (lf 10134659209)) (node (lf 8338874188302428700867) (lf 8486457137089800208438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426180) (lf 1130493676490096662) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178801) (lf 107764890763296) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 123155772080200) (lf 12013887651) (lf 12013887651)) (node (lf 647243) (lf 123152416636986) (lf 647243) (lf 647243)) (node (lf 925805) (lf 882802291840155696) (lf 925805) (lf 925805)) (node (lf 3424613) (lf 8781623050071129653290) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 131950724382760) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 981902372551442472) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 1117018059967332424) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 8781541966586139164680) (lf 7986667575) (lf 7986667575))) (node (node (lf 401425) (lf 105560230330379) (lf 401425) (lf 401425)) (node (lf 135802505322647) (lf 8486466138791496826924) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803997) (lf 1026943867457142880) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 882787994900365334) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 131951865233448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125357547602052) (lf 8486511180285328752694) (lf 125357547602052) (lf 125357547602052)) (node (lf 61029808136231) (lf 1130500273828397082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 7969741127546529169444) (lf 3408193) (lf 3408193))) (node (node (lf 56627600613411) (lf 1026938373254447190) (lf 56627600613411) (lf 56627600613411)) (node (lf 1071978770998051014) (lf 1008911876090298432) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 61030076833871) (lf 138001864179780) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408241) (lf 1071984266475061296) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106507) (lf 1035922481624170540) (lf 106507) (lf 106507)) (node (lf 62126769446959) (lf 1080990361923141672) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 9150566961834990714964) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315186392) (lf 999876089398689804) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161191059) (lf 981901273039798283) (lf 14161191059) (lf 14161191059)) (node (lf 864796144030826654) (lf 1116987273641803820) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 137997837049864) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211543) (lf 999903580947988502) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 100066027700278) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 105560230330426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 1130494776941264932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440973) (lf 96768163708966) (lf 3440973) (lf 3440973))) (node (node (lf 26940786663461) (lf 125354795417700) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 8486466149786613104704) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107241) (lf 1130534363252768862) (lf 132507192107241) (lf 132507192107241)) (node (lf 3187075) (lf 130855172161606) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 15571026008) (lf 286725)) (node (lf 1333088032240467976) (lf 131951865233514) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14430134419) (lf 8412697187890150195264) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 76974940848136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 864791188308672523) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 819749694074175532) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449987498056) (lf 9150593983432754987092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056411) (lf 855775198061051916) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 1035945571368353878) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 981884780365168694) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690051161) (lf 137997836353544) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162395) (lf 765696601867157530) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 1026920781068402742) (lf 6375596055) (lf 6375596055)) (node (lf 4899528713) (lf 119852807815226) (lf 4899528713) (lf 4899528713)) (node (lf 9076843046387410583718) (lf 138001461313572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342675) (lf 107763280150566) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1204363) (lf 10469457931) (lf 7969885260326791331908) (lf 1204363)) (node (lf 26941055131661) (lf 119852807700520) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217476) (lf 981901273039798344) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 116553870163979) (lf 647199) (lf 647199)) (node (lf 1080961229026328720) (lf 1080958476085575724) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765570287955625000986) (lf 8486511197877514797142) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018097) (lf 118756651761676) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295408773) (lf 1117015862219309152) (lf 14295408773) (lf 14295408773)) (node (lf 5570650179) (lf 981884780365283382) (lf 5570650179) (lf 5570650179)) (node (lf 140752589652184) (lf 1130494775330652172) (lf 140752589652184) (lf 140752589652184)) (node (lf 3424553) (lf 999890383049900064) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 954868684588482624) (lf 2617548835) (lf 2617548835)) (node (lf 614469) (lf 1035945568885194810) (lf 614469) (lf 614469)) (node (lf 13355938164705535475786) (lf 138001461362730) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473755) (lf 855780697632538666) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 131951865454704) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 126450682888232) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 1035947767908483144) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958549) (lf 15570370568) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 136347495383051) (lf 1695919) (lf 1695919)) (node (lf 11946721428) (lf 1035922479140896812) (lf 11946721428) (lf 11946721428)) (node (lf 6510321755) (lf 8855446081551400173658) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935))) (node (node (lf 118757323341960) (lf 94568469332008) (lf 118757323341960) (lf 118757323341960)) (node (lf 5704851525) (lf 8265105215404137693238) (lf 5704851525) (lf 5704851525)) (node (lf 128108474425509) (lf 138001461198870) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408183) (lf 972885277557686304) (lf 3408183) (lf 3408183))) (node (node (lf 10773096719422698307588) (lf 136349911810120) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6375989323) (lf 1080989262411497530) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 1130525564072607792) (lf 16175177957) (lf 16175177957)) (node (lf 3408231) (lf 118759067680816) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 94567328596012) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1117010363385823272) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061571222) (lf 136347495776328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 7231799293808627335180) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 117653516124167) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 8855419034664868462636) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338135) (lf 1080987063388291168) (lf 6510338135) (lf 6510338135)) (node (lf 3326221) (lf 8781415873493153955862) (lf 3326221) (lf 3326221))) (node (node (lf 981871590655615114) (lf 94568469561388) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 47834058006599) (lf 9150611981338590085174) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643271) (lf 1130534358689366042) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 7305703376888051138596) (lf 3195205) (lf 3195205))) (node (node (lf 88859811084653856798556166) (lf 1026940572277702746) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 925769) (lf 1116998268757803072) (lf 925769) (lf 925769)) (node (lf 132507192058063) (lf 122058542325854) (lf 132507192058063) (lf 132507192058063)) (node (lf 3391859) (lf 14899724382) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 15973810286) (lf 548875)) (node (lf 58827831894059) (lf 94562832187432) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 8412724209487914467392) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 675614713043927048) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887652990688889487364) (lf 963870381587218443) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91882494649641645491191824) (lf 8264961094718503436332) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136904298930391) (lf 1035944469642133588) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711431637323710524) (lf 855777397084340236) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1220755) (lf 1008926172627337306) (lf 1220755) (lf 1220755)) (node (lf 141300197744817) (lf 1116992771199549494) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338081) (lf 1130500272620437512) (lf 6510338081) (lf 6510338081)) (node (lf 3326235) (lf 8191120065332397817882) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 105563585773626) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 7114129466) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835916005) (lf 1130534359360454692) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473749) (lf 122056931524646) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 10470088776) (lf 1044953873959813188) (lf 1597587)) (node (lf 26941055082509) (lf 136347495383080) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573102740) (lf 116555346772040) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023651) (lf 8781397851398063046664) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 119856096297018) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 8486529212276024311894) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248952513) (lf 909831587729326092) (lf 17248952513) (lf 17248952513))) (node (node (lf 10256777044239291965446) (lf 1117018059967332363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 100062672257078) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 16845471756) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 104465416192032) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 1026926278626541632) (lf 11208532131) (lf 11208532131)) (node (lf 5033730061) (lf 1008926169741606970) (lf 5033730061) (lf 5033730061)) (node (lf 13355938164155175485482) (lf 1130525563669954602) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3277151) (lf 1044931881982099498) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 94560953106439) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 963886874261880872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881943) (lf 1035951066443415624) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 972881982244192264) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 105562444988480) (lf 2214731789) (lf 2214731789)) (node (lf 1396180759362289702) (lf 7896161321232462676012) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 794717) (lf 9150612001129799385178) (lf 794717) (lf 794717)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567))) (node (node (lf 14496727176) (lf 10469572648) (lf 14496727176) (lf 14496727176)) (node (lf 6778691653) (lf 9150548930943806783542) (lf 6778691653) (lf 6778691653)) (node (lf 1062977070778040516) (lf 1130525562327777302) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391803) (lf 999907975236206624) (lf 3391803) (lf 3391803))) (node (node (lf 11611185285) (lf 1026937273742819412) (lf 11611185285) (lf 11611185285)) (node (lf 7449862223) (lf 1117019159478976570) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 2056382) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391851) (lf 909831590145245232) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740061023700435124228) (lf 954857688331354156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 119853881704488) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 8412679184486756958292) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 84671790792716) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570207763) (lf 123151745351691) (lf 5570207763) (lf 5570207763)) (node (lf 11584825526706189451290) (lf 1008900881645305900) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087583) (lf 1080989262411546724) (lf 6376087583) (lf 6376087583)) (node (lf 3260687) (lf 8781442895090918227990) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 1026915283510263852) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 105557948629050) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 16845881376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 107763145932836) (lf 3260743) (lf 3260743))) (node (node (lf 127005875298467) (lf 1117012564825276506) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 8486457142587358347328) (lf 1728595) (lf 1728595)) (node (lf 1080995317645164718) (lf 1130514570432561222) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3375481) (lf 111063828348996) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 972886383914582086) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 94565113888808) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 1026926275271098432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974965) (lf 6125012661583527231496) (lf 974965) (lf 974965))) (node (node (lf 702640716170477700) (lf 1035927979182309430) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132503030849709) (lf 9150404810258172526636) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 9150666041026793046100) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 96766418878476) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 1117012562409111563) (lf 14295408787) (lf 14295408787)) (node (lf 140750441922736) (lf 8043645207327418089526) (lf 140750441922736) (lf 140750441922736)) (node (lf 12986944728738600517664) (lf 1130514566271811592) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277089) (lf 111061009776666) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293649) (lf 119857237147706) (lf 53330676293649) (lf 53330676293649)) (node (lf 6107553867) (lf 1008922871206674490) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465828) (lf 16845684774) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490135) (lf 891817190964641830) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 116558702665812) (lf 1044953874362466378) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 981890277923356712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232775720983) (lf 1008923970718318664) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 125351036928011) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 8486367059599694495788) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 8855473100950141190230) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 8781541968785162420236) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 1080990363735162982) (lf 14429905047) (lf 14429905047)) (node (lf 15235342531) (lf 8043735279319965663286) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 1130500273425743892) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 13288128544) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 116558702215240) (lf 11476983971) (lf 11476983971)) (node (lf 7315431437) (lf 1117012562409111610) (lf 7315431437) (lf 7315431437)) (node (lf 893035) (lf 16845766704) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 130853293113386) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 9328721960) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 116555346772008) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 1035953265466703944) (lf 122609976631447) (lf 122609976631447)) (node (lf 974903) (lf 1044942874816839688) (lf 974903) (lf 974903))) (node (node (lf 139273) (lf 1008911876090232843) (lf 139273) (lf 139273)) (node (lf 105015642841239) (lf 9150539918246993887276) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 1080983764853407834) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 1071984264596013076) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845061103626) (lf 123155772080168) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377182341) (lf 8855419040162426601526) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062977070777794724) (lf 1130493676758532122) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522875) (lf 91270471270436) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 1117009266290393172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 954868679756546112) (lf 14966972615) (lf 14966972615)) (node (lf 7584211023) (lf 2056424) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 8781541988576371720240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 1008900880973791243) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 1117015860944044072) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 8265123246295321624660) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956300009) (lf 792710503452639244) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10134659219) (lf 131950724382792) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 9150611975841031946284) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162911) (lf 1117019159479009382) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195157) (lf 882809990636142614) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 1116987276057837612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177349128326) (lf 1008911876090232890) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 138003608223776) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 130852890460196) (lf 3162443) (lf 3162443))) (node (node (lf 1035927981061849222) (lf 1080987066341130336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151123) (lf 8043744292016778559552) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 1130525565817438282) (lf 1974385) (lf 1974385)) (node (lf 3473785) (lf 111063962566726) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 94568469331979) (lf 127557845893208) (lf 1335429)) (node (lf 94569476931722) (lf 1026920777309929512) (lf 94569476931722) (lf 94569476931722)) (node (lf 117112149942421) (lf 1080969471202246720) (lf 117112149942421) (lf 117112149942421)) (node (lf 974947) (lf 7969732104954111623176) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 1116992771199516683) (lf 139275) (lf 139275)) (node (lf 132503030833297) (lf 1008900880973905964) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 981902373625217110) (lf 1794139) (lf 1794139)) (node (lf 7986864223) (lf 12751831052) (lf 7986864223) (lf 7986864223))) (node (node (lf 14295408773) (lf 123152416636939) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 864791191127326774) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095064) (lf 1130534357481406472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227943) (lf 1071984264998666266) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225552) (lf 10469851194) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113263322349706) (lf 1117009263874179130) (lf 113263322349706) (lf 113263322349706)) (node (lf 136355549880548) (lf 1130525563401519142) (lf 136355549880548) (lf 136355549880548)) (node (lf 3342681) (lf 7305793449980110340134) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409392645) (lf 126454307012619) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 117653516124200) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1080981565829988424) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 107761266884616) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 7114014731) (lf 1433735) (lf 1433735)) (node (lf 12013838485) (lf 954857684640268332) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 1071984264059142156) (lf 3252619) (lf 3252619))) (node (node (lf 14563860629) (lf 131950724382826) (lf 14563860629) (lf 14563860629)) (node (lf 1613893) (lf 954863183674900534) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426148) (lf 1130494776001740822) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244337) (lf 108864402407456) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 125354795368520) (lf 15235113123) (lf 15235113123)) (node (lf 647239) (lf 1080987063388209210) (lf 647239) (lf 647239)) (node (lf 7584194605) (lf 1130512369932877872) (lf 7584194605) (lf 7584194605)) (node (lf 3457381) (lf 1044957170749915178) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 136348770959400) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1008923970718318632) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 126450951569480) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 1044953869933281288) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1080969471201902603) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161190) (lf 963864885371519020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008927827197329564) (lf 8855464099248444571744) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178765) (lf 891795194289324054) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 136349911810088) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276495052932) (lf 1008906379203444790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 16845586458) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440961) (lf 93469494558756) (lf 3440961) (lf 3440961))) (node (node (lf 30239724216359) (lf 1035945572509204566) (lf 30239724216359) (lf 30239724216359)) (node (lf 794703) (lf 1026926274868215872) (lf 794703) (lf 794703)) (node (lf 7449960527) (lf 138001998397510) (lf 7449960527) (lf 7449960527)) (node (lf 3441009) (lf 13154893892) (lf 3441009) (lf 3441009)))) (node (node (node (lf 221195) (lf 94567328989228) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 1117019159478976552) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 8412724220483030745172) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200477928) (lf 1071933684510359564) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 10403111059) (lf 10403111059)) (node (lf 105565935550638) (lf 9150666019036560490540) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708908190) (lf 16845881461) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 8191237156723686408214) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 954863187030343734) (lf 2214846487) (lf 2214846487)) (node (lf 4899528773) (lf 1080969471201902650) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 1130496975964553252) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 855780697364103206) (lf 3178833) (lf 3178833))) (node (node (lf 22542605918217) (lf 1080989265364385892) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 963875880487796800) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107185) (lf 5534653800828964536328) (lf 132507192107185) (lf 132507192107185)) (node (lf 3219847) (lf 118760812511306) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 130856380121176) (lf 548869)) (node (lf 1333091880732491784) (lf 136349911810154) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 981890278997311552) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314353) (lf 7231754255613330292744) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1400971) (lf 100060390408199) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 7084369473998944649260) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709622509781) (lf 1026937270387376212) (lf 123709622509781) (lf 123709622509781)) (node (lf 893021) (lf 7231871351402665394188) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 117657073172566) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1008906378532044854) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 1130493675550572552) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 91269800181786) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 100066027978806) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 123151745351738) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 108862791794726) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 10470121530) (lf 1044943978355015748) (lf 1335435)) (node (lf 59926672416811) (lf 123151745237032) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573217428) (lf 1008922871206674504) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 116557561364538) (lf 647215) (lf 647215)) (node (lf 8855301943827497320592) (lf 1116987273641410604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765570287955624935450) (lf 1008923971389489238) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018081) (lf 15570403340) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 1035953265466703883) (lf 1237015) (lf 1237015)) (node (lf 6644392003) (lf 1008906378532159542) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 1071947978161569824) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 963875883843240000) (lf 2885984291) (lf 2885984291)) (node (lf 761931) (lf 117654858416186) (lf 761931) (lf 761931)) (node (lf 13355938164705535475754) (lf 1130511270018580522) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490139) (lf 7231916403891613597738) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 136349911810055) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 7114129448) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110882003) (lf 119853881704520) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 130851011411976) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 136348770959418) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1343636) (lf 94565114118188) (lf 1343636) (lf 1343636)) (node (lf 6241869909) (lf 9150593986731289870426) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 8781415872393642328084) (lf 3449251) (lf 3449251))) (node (node (lf 14496743572) (lf 100066027552808) (lf 14496743572) (lf 14496743572)) (node (lf 6778593349) (lf 8412679167994082541622) (lf 6778593349) (lf 6778593349)) (node (lf 130307766132933) (lf 1130511268676403222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 999906875724562464) (lf 3424567) (lf 3424567))) (node (node (lf 11611185315) (lf 963886878959517780) (lf 11611185315) (lf 11611185315)) (node (lf 7449731147) (lf 1117018059967332410) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 127555160940592) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 122057602613296) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 864785690750451723) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1008926169741606952) (lf 16040468655) (lf 16040468655)) (node (lf 9076770979996205891734) (lf 1117024657037197384) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 7305586270103599759372) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 117657073008712) (lf 1543675923) (lf 1543675923)) (node (lf 1414163272303001642) (lf 9150566939844758159404) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338079) (lf 1117015860944126048) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 96767089967126) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 954857689472204844) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 9150620988537844842550) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 137999849668640) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 7969786163542802956324) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120682653817520134) (lf 1035947771532460122) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 925793) (lf 7896161332227578953792) (lf 925793) (lf 925793)) (node (lf 132507192058031) (lf 138003609010270) (lf 132507192058031) (lf 132507192058031)) (node (lf 3424627) (lf 1900734) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 891820491110137924) (lf 286739)) (node (lf 58827831861283) (lf 963864884028997672) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132995625029) (lf 1008911876761583680) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837104) (lf 6124994647185017716744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 95118293082253) (lf 981884780365135883) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491159056) (lf 8412535047308448284716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101272279) (lf 9150621005030519259220) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 7453250294686092181516) (lf 2105595) (lf 2105595))) (node (node (lf 14295408787) (lf 1035947767908483083) (lf 14295408787) (lf 14295408787)) (node (lf 12953567408) (lf 864791188845625398) (lf 12953567408) (lf 12953567408)) (node (lf 53332555800609) (lf 16845438984) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 8781415875692177211418) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 10469572666) (lf 14966579351) (lf 14966579351)) (node (lf 5973286921) (lf 131948912115770) (lf 5973286921) (lf 5973286921)) (node (lf 136905372803303) (lf 1130496976098770982) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490133) (lf 15570616358) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 10470121544) (lf 8781560015069509140550) (lf 1597603)) (node (lf 59926672416781) (lf 105557948629032) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 1080980466318344264) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 93467615510536) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 123151745236999) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439179) (lf 1026938369899003990) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248821441) (lf 1071961174314958860) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279781031942) (lf 126450951569419) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 1080963973643829302) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 138001461116940) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 882802288551657504) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 1035933477881299008) (lf 11476967587) (lf 11476967587)) (node (lf 565261) (lf 1035947767908483130) (lf 565261) (lf 565261)) (node (lf 1941613) (lf 138004279935018) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 12752076842) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 94560953106443) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 981901273039798312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415303) (lf 123152416637000) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 7305793433487435923464) (lf 8121147447) (lf 8121147447))) (node (node (lf 139277) (lf 954868679756480523) (lf 139277) (lf 139277)) (node (lf 1396180759362289686) (lf 8265096202707324796972) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 761941) (lf 1035947768177016922) (lf 761941) (lf 761941)) (node (lf 3383707) (lf 15570468884) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 116558702215208) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 8265123229802647207990) (lf 55531042021381) (lf 55531042021381)) (node (lf 1062977070778040484) (lf 138004279771158) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440955) (lf 1071965570347876384) (lf 3440955) (lf 3440955))) (node (node (lf 15369347237) (lf 1035944472997576788) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 131948912394298) (lf 13893198023) (lf 13893198023)) (node (lf 7584211051) (lf 16845946950) (lf 7584211051) (lf 7584211051)) (node (lf 3441003) (lf 127556100948016) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 963864884028997643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 1080983764853276712) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 963886875604074580) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161204) (lf 855768600991186956) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 123154631229512) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 8855446056262632734764) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 1117018059967381604) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 12751912982) (lf 3293455) (lf 3293455))) (node (node (lf 86321998758028) (lf 1035922482765021228) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023044291) (lf 954868679756480570) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 138001863180320) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 108862657576996) (lf 3293511) (lf 3293511))) (node (node (lf 127005875364007) (lf 1026943870812586080) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 954868681233039424) (lf 5839167571) (lf 5839167571)) (node (lf 131957436039342) (lf 1130525565549002822) (lf 131957436039342) (lf 131957436039342)) (node (lf 3408249) (lf 118760409858116) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 999907981678854214) (lf 1106053)) (node (lf 783720904639398026) (lf 1116987273641295912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726246480931749908) (lf 8855464081656258527296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 9127067656) (lf 958563) (lf 958563))) (node (node (lf 774698310208405636) (lf 100064887128118) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607919) (lf 94562832302124) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885013) (lf 8265123247394833252438) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 7305703363693911605260) (lf 2105565) (lf 2105565))) (node (node (lf 1286293) (lf 1117012563684425818) (lf 1286293) (lf 1286293)) (node (lf 17181450416) (lf 8265006136212335362102) (lf 17181450416) (lf 17181450416)) (node (lf 123710025212121) (lf 1130522262853320712) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326241) (lf 909831588668850202) (lf 3326241) (lf 3326241))) (node (node (lf 1297071879269629968) (lf 123155772080186) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7181393995) (lf 1026937269984591930) (lf 7181393995) (lf 7181393995)) (node (lf 131957033582820) (lf 138001461329958) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178841) (lf 972881984257458214) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409359877) (lf 119857237549146) (lf 1044957172897398858) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 1080969471201902632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65426915254343) (lf 1026938369496236104) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056371) (lf 7305703361494888349704) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 125353654517818) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 864785693569187884) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 9150621006130030886998) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1117019159478976523) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161633475) (lf 8265096208204882935862) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130488178931875862) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 13556596768) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 117658213859400) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285399777292) (lf 1026943867054456890) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7315742765) (lf 104465416757296) (lf 7315742765) (lf 7315742765)) (node (lf 3375461) (lf 909831589742592042) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 126453166161960) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1080980466318344232) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 125351439925320) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 7969885227341442498568) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1026926274868150283) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 8043744281021662281772) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1117012562409242714) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 6125012669280108625942) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 125354795368488) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125358554259650) (lf 9150566945342316298294) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892455) (lf 1130494776270176282) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 855775199671664676) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 981902376980660310) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 963875879145504832) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 15972868206) (lf 7584210991) (lf 7584210991)) (node (lf 3342703) (lf 1044953872617635888) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79174032212100) (lf 1008900883859898412) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622121) (lf 1080989262411497512) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769431) (lf 8486484175180238897236) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 9395503116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 136347495497739) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372719) (lf 9150620983040286703660) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973774) (lf 9150666050922397696102) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227925) (lf 891817189890899990) (lf 3227925) (lf 3227925))) (node (node (lf 120956816359564) (lf 100066027585590) (lf 120956816359564) (lf 120956816359564)) (node (lf 1035945575395639430) (lf 1026926274868150330) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 16846225440) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 93469628776486) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981531652230) (lf 1117015863360159840) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102157552558725185994768402) (lf 8265105220901695832128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584210993) (lf 1130534361910591562) (lf 7584210993) (lf 7584210993)) (node (lf 3506553) (lf 118760544075846) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 94568470110252) (lf 127558248546398) (lf 1597573)) (node (lf 95668988559498) (lf 1080963973643681832) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510599237829) (lf 1116998268758081600) (lf 121510599237829) (lf 121510599237829)) (node (lf 974931) (lf 6272640657369000624136) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 105557411708939) (lf 253969) (lf 253969)) (node (lf 132504104607889) (lf 1026915279751823404) (lf 132504104607889) (lf 132504104607889)) (node (lf 51133398278171) (lf 8855419057754612645974) (lf 51133398278171) (lf 51133398278171)) (node (lf 210014640652382) (lf 107761535320076) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1745045) (lf 1080987063388209163) (lf 1745045) (lf 1745045)) (node (lf 5570601027) (lf 9150449851752004452406) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564942040) (lf 1130485979237498892) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 765703198936973344) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225552) (lf 131951865233466) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119860593516682) (lf 981902372551442490) (lf 119860593516682) (lf 119860593516682)) (node (lf 61030211084331) (lf 1130534359494672422) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 1044943976341749798) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 10469851147) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 119852807815208) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426780905495) (lf 1117010363385823304) (lf 65426780905495) (lf 65426780905495)) (node (lf 1126035161941164210) (lf 108860778528776) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695879) (lf 9329000506) (lf 1695879) (lf 1695879)) (node (lf 1458340) (lf 963864884029227052) (lf 1458340) (lf 1458340)) (node (lf 9224362949183415074970) (lf 8412724223781565628506) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 882786895388737556) (lf 3285391) (lf 3285391))) (node (node (lf 14563860617) (lf 136347495776263) (lf 14563860617) (lf 14563860617)) (node (lf 46734143692867) (lf 8855392018564662329398) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076771388835266596) (lf 1130496975025029142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 111063425695776) (lf 3260721) (lf 3260721))) (node (node (lf 1351717) (lf 126454307012680) (lf 1351717) (lf 1351717)) (node (lf 778319) (lf 1117015860944044090) (lf 778319) (lf 778319)) (node (lf 893029) (lf 909823889604427824) (lf 893029) (lf 893029)) (node (lf 3506533) (lf 12752126000) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 819749693805658123) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1035945568885194792) (lf 7449468967) (lf 7449468967)) (node (lf 135804116066455) (lf 1080990361923141704) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 81373255860236) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 1116998268757737483) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220161174) (lf 8265123224305089069100) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 91269531746326) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 819749700650844204) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276495052932) (lf 9150593966940080570422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219110) (lf 138001461231642) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473729) (lf 1044928583044513828) (lf 3473729) (lf 3473729))) (node (node (lf 56628003282983) (lf 1080981568782991446) (lf 56628003282983) (lf 56628003282983)) (node (lf 7583948873) (lf 1035933474257174592) (lf 7583948873) (lf 7583948873)) (node (lf 7449960495) (lf 111063426048074) (lf 7449960495) (lf 7449960495)) (node (lf 3457393) (lf 13289111622) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 1116987274916986924) (lf 352267) (lf 352267)) (node (lf 62125695672361) (lf 131948912394280) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865737) (lf 8486511196778003169364) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477912) (lf 90169349013516) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013723795) (lf 1117009263874179083) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550622) (lf 864791188308705334) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926440472734) (lf 1130480481410842632) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277079) (lf 8781532967083465801750) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 963870386285101110) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 1116998268757737530) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 792723702222815268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 7305703377987562766374) (lf 3244369) (lf 3244369))) (node (node (lf 26940786663433) (lf 1117018062383415396) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 8855401031261475225664) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 5682227753418909384712) (lf 141303419363561) (lf 141303419363561)) (node (lf 3375485) (lf 122059347443786) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p33808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36b46d480e5030a44e28a2c0dd2289465e07b9102851b17ac2f985f507720a326a9cd531a6e05ec69c519582f235a40bd817d1ab2059c69f45e180be1bb438f80a90bc207aa8c9c2130152449c396472b8ff61caa8c8c6851b56427c6d45133810e09ac10d821f0442068c899518f8356156c0f55149a29243fa8c6c7eb0e39462e38991898fd61b528c3c05d0152452c0975185901e1d2a8c1c0c306094606342917f81120e7a6a9c17d0302354a8becd9b0ab637b236fc7fd0dbd43ee87d828aa0c718a434690630fc545ee35191798d1a418c4065177a09a1eda8bac051012545268a4871ca2e7017c8b2515f87aa457a8b8c053012d4516041804701251b162e78bc88d831dc405486c50de11ad638d87210d6a1b04368876f228945be37580a8a2db036c12c8685228235646d48d0b079617dc6688bcb02a21af605486e70dd61ad435e86d10ed645168a28070a2d702a41b586eb22d31fac3b55167847e086a679c07f04b21a141e085f719e633445e5820b05161cec35a86e70e3602a48b281511aad45960d581e4a2c71a141cf51618d1e18dc31582e1062e0bf28afc68522b5457602f81e321fe068c6d0826b043d456e22d8500a2b31a141e383cb1b82427c6de51578b460c84250839882cf02140b35137a13e37ba3a0c741225a441c89b8da281cb039407791031ab144de6ec826f0d1e01fc6da831705fa0c0416482d702f206440c49136a2ab03bc35f515380da000c0945135809641ca146c28d01511d061378dd90d1e1d040bc8191031a062418b82fd059244d28a8d14b01511afe35f80a8a29f1fac37e5135810644d48a091371b69453621e8d42a26f09646a18d6b1aba017407780d7025244dc8a5c6fd22931fac37546bf8d7e1bb23a0c26f0d1e439a146c6ef051a1b043a051478302060c6a65145800e0daa8a1c5a31a95450603e807f1ab144fe6ad81811a8144f63fd86f8a233017488c513b80da43e605490f90da144e621e812ea26f350c6e9805d079a02a2385c7d50e15284e50a85d9142544d60da821e8d7f1afc37f8128a267095c02f80a921fa1bac18386bd05fa1c7416481e2a2630c1c16482fc85130a2484c81e2a25f1ff4383512d8d220934128808704d644ae0d7821ea2531fec3b351278ffa1ba2892c6b522471c3c0cc46b981de017435c50e98d1e43a2890d0f90e1d05960428164a23f1a3c17e830504ca0c5a88ec6370c56019403382e121e5446e05782a0a23303bc05486b98dce1ba437586b50d721af438787070dfa06640ab84e10255440e0c490e287bf07fc06b910300be065c38787130e2a1ad435e86bf0dce1b5439f80a900e60f7c1475117825201b488ac6f90ff61b42889c1970212444638887fd0de9441e0439106a21f1b04390510d9022442e40187cca2131c8405486c10ddd059e3428166a20f09ac10d51058d7a1bdc084510382f21a140bd817d1aca3544880c08502cd43fe0d581e282cf03f40b350fd851243ee054873b21f31fec37350f78d0a0f241e290f59be6427c6fb50f3817602f418250f1815e02c418250ef80ce09bc876c1ad03e143ae033826f035a07ca3efc8150bf21b2636487dea1d302c407090e7862e0c02872c649209f1a84827866ca1c71a14828c08502cd0bfe324905085fb0bfc06082fca1c309cc2f9874981860c02366c6cd0e91437e244867ea1bb06dc0dc863e8d971b2c3fb50db8eb20c2a86cc13505c1435e32486a2a16342c43a546c78fe21b1c3ae8308a1ab195c1b38440a1a70acc16050d18cc219fa867c661216942be35290aea19b421401846cf8d9e1d62865c1af00a20752864c6550d45431e18582cf218b1d643a1c80f0e85430e08c8170a1830fe424590bf89b642f608c8426a177031418150b9823e0b0285bc65f092242d6354867e8fcf1f9c314478b8fe61e2a859c7a70f6a1d4a3cfc80f0f3d42c640787eca15f163c33d50ad8d8e1d1c1674791901e1e42855c29f052e031a2fdc5fb0d3542a632a82cca14f191423883ef0825429600d802d06b1428e04381af214309ac10c509f81120f3c19883a2a13b1a9c341509b8d4e1aac2ce50998e361fec39d5097815e02cc27e509587063962849c76d21231f5437f508f80d20f3c846c375211715942b7863e817f02e405f8030a113190c2a090878d1a1eec3f98804a10b06c40d9863e88c7198c2318069079e0dd2841c069079e0dca840c6090c26099c83fc3d9018d41f607d840aa0f71aa434150798cba1a0283bc32d065e0af431f47ab8ff61eaa83ac06301c201da839c06300ed41c63b3906f8ff61df2836c2670be111a6234862f08c5346668a84a11a3113ee034832906e913de27d80c309ed41ae20184050c7a419c15f50698d1a0c2440088030eb5419e0e981cb0061419626483970b6a128c346879f20c7203c3ff506184da086a10bc1b5042d417e320866f0a7a41763f787b990061ee282dc68d0e6e1f8440350598c7a18bc0c3818905bd415e26483970951415626284a4a0a703ec0828170a0a319bc350904f8fda4136407880ca0971a9c24c867ea093412464184731951412623b847d18e119c6320864f0ce1411e1fe83ff0061411615782f105cd410e0da826903f14106820847708f22f6a820cbd709022fda81fd03f164612045a2503f88ee11e4593503d83c2080a336c6410cd9) (ReplayFast.packedGroup 6 0x1fac3ea86bb0daa1bf438e86ed0e7e0f7c03681ff03ba07646ad8dc500fa03bc0548015078a0c648ed43df81a205e4061805b0002000c09583df03fe07746e280a9078a46046e043df885e030c06080bb00b60f7c6c08dc504b6459421e855706f236f21efc005000203440bc80c30182016c12b828f015207942fa85d30bde0f7a6d7c0d102f2065a6c5c0d102f2473c3984d838e26065a35cc19101a2478c0bc80c30176016c6ae8dd300fa03bc35c8d830072069439886d10ff61acc37c801502560c64217843d06e6373a35cd1e31aba01f40688179018602d402d823b1b461ae412d80a9078a458c6e84d2ba3c61b646ae473180b607f401c806c8067079c8f180331abe1b6607791bc8067079c0198d9686cb03bc03e873102a900ce8f180d102f2030c06080bb00b61a4c3478d5f1b1201f4077803302e205cc6958197009e0c54389871523b21fac3ea8da50d761b5437e86ed04b604ac054842f0db201bc00a836506320dcc6ee46d9815e02d401c8d850486025a0f3c30703ce0b2417e86d91a5600ca6aad0f900e500ce6aa91e31abe03bc093819301a205e402d8685006601bc36887fb0df204ac21784f70a06362a019c0af016a00cc01a80951a5d362e068817900b601bc36a87eb0e2606626c4c0c1016a068c0d5919a9aab049c8f18193070a0e3c6c48ddd0896378a695d1e305920bf46af80ef01a205e402d8d5503321c4c3f586d50dfa34ac095842f1b13030c05d8385071637746ed832906e535568f182c905fa357c0778127032605e402d86850a0613dc217812b0df21fec3688d2b0a26378c22583851bb934ae34991e302e60b2417e81270326137c068805b00de01cc01c81ff1b1236e2398c6850e121c1c3f587fd0dfa1c44095871f833210bc28184f68db30c1c0f382c905fa365a0f3c30703ce36522f0c08d1a49176e01a808c83cf46740bc85db1aaa034402d807d239a1be437f87fb0faa1b44376871f03ce34ac8ac803503fa01b22edc0d103fe095c36c41e780b605e48e686ff0faa1c7c37c87fb0da21b746aa80d1018603042ed85e10db201b412f800500721cc40f38d7d8aae17ca2f0c0d1015e030402d81fd05420aa41108d7d0bc2097c39886011b5e08ec6c54d7d80fa030405a81a3000a087c0468d268bc301f40bc871f018603040f585570be61784398cdb1047636322edc05b02f2473437f87d50e621c7c376807d01a2030c05780c10356096c05481eb0aae0a842f98221042644ac2ed81911bd535560688179015e030402d8d5500fa473437c86ff0ff61f5436886ed0e3e1cc48f381ff03fa45648ec82a1055246e41108d7d1b1606ac12d8601042602a40f585db1b1945660bc80c3018236040d5825b015207ac8ac85570be6372a6c4c0c1237236240c88d84a3cf03440bc80c30182016c36c806d04ae096c12f8005007236040f391d90aae17cc6d84d5581a2478c0bc80c11aaa1b6412b825b1ab647646ac4d55a3c603040ff81fd1aaa356a480c6930d0a18ac347863500fe02046b48dab2322427c21e846b0a42143448051e584aa36e26fdc0c301820f0c1e38def1bf6454e2bd85f2a22f155c0f950f78a1a0faa380c0c3018215b42f946d980b61b643d7872103c6003c00291168db3016c36c870122a535e61e690f69aef35dc3008d78a3c7053c8ce51e18a1a44860549121033d477e34283c50792352c84f8d48a257096c0d5807f0dda1c7c05481eb0aae176c2f990f71bf5283e1328a0ea24f005405491270d6d36066c08da1010e44aa8eec2670be508ee0d7823aa3b70e8c6e047718eae1dc28ecc083047a086a8ebc6010bdd41be05483eb20de1b9a8eac2670c11474e01b805b01a201bc37ac6f5021146ce04391b2a3a3037c150423b810e08ec10e51cfa316065a8e6c0ef025143b603390eca39701fc10851c9a356080c39387f4a35719048d551c78bca1a3c3488608a38b0bc418451c38d22094412791c184c2087a8dfc8110e9b200c3a651bd80b603440be81970252453c38951bb84de0c026aacd552373037c12182a0a2eb020c06f824322e946de3f8875ca36b06fc16251b3836a09a410f51b184c607c28d7c66f235b1a343f7880310011c9e3f087268d971b2c3c750ed84c643b28d5c6490cdd46a640887a190061e828cec637233a37328d3c285061146968a7872ea1b70bf46e6474b909a1d2c40790da8fe31fcc3f851a39abe059c6a251a18f2a1ed440b478990061e228cfc1170581467616091971ab9466e10f8da48d9f0c24367874aa33317d42f551618ca6139435150e7a3023782509cde1078e37aa505c0851415283e0c483049417087410d802b0182438a427c1a30439059e0c38166909b0abc174480d901e203486b46f58dea1ff436945dda20e09d434286370c6618ac5078dd90e8209648738a0b14222854427884d1426173c2ee8589213e46648b09197058146660a880db21f545866ac85a31ac5439e13a8a0f0e8244746ca81fb03fe360c68790e721d302bc87450e7809601da507c2750d1e09cc50790e69a3334646814a0f84e6441c13a86850c561a3c31a80c302f206240c681910be6450418b91610af60bf423582c92332373c6e9919b142213a4507519b879209dc1418d431aba10f48c3c0ef230d46663428aaf155a13a46e9513984aa095c6c740e580ba)) (q (ReplayFast.packedGroup 6 0xe8269ec17b1ae91cee1dd805b06421cea509c05b0e770e141b5471ba1fe1c6c35a828f8ff6155c39d828f0bd51cfe11091708327064c05446bd87021af238fc4a11ba11bfe88e90aa851f17d414743659ba6128434283651ba11ae6043826d043e00bc34283d307450d9604483d3073d064e375918900e100ce01980bb81a235aa019d19d03260d948f18033236645040bc80c30182016c34280bb0322063c1ef86ff0d72427c38f87070ffa1ba450980a88e3f055c0778d44817700cc8d980bb0dfe376412e8da281771bfc01983650e7e064c8f191b3228205e402d80a90e3e06346ec91e3006646cc8a0817900b602a437487fd0eee064c3428d3d1a8e427c05d801101de36bc6a540bb9a8e34f4342909f23c600cc8d9914102f2016c05486eb0fd61bf437487fd0eee064c6a18df9085e02ec6d78dd08177030c05d831906e5351e1b28dce9a7b00cc69cd1b31b451c7e37487fd0eee1c1c8a081790d0a055c0088da51bba37ac84f8daf1bc1085637880a883270d9401980c301821a140c9819107be085435c909f22a6284a35cc19106ca37721efc5d304ba37748a98dea842b064c0c7819106ca478c01991b3228205e406180c100b61a1405486e90ffa1c1c3968ddd213e454c1ef86b902aa003c07782152286354235cc1930dd61fac37e86e70ff61c3c0c884df02f21a140a9871e87bf064435c419386ca478c01991b3228205e402d83df0e7e34e40c986ff1bb2097405486e70dd61fec3f5870f0dfa34f46a68d891ae934f601991b306ca0f7c8f18d390dfe376412e873f228205e434284a11a7a427c6b991191a9534f61b291e3006646cc8a081791ae244646a44d3986ca06342ef473f81860304342873f1af237bc6fd8d388e7f454c1df8dee8e031a1487a46ff86ca00cc06180c10e02454c6f845df8d0a37746f3909f094237821efd191094236b21b2d19d1a7a00cc8d986850e7e0d945d883df032236946f590990b4637821efc36521f2357c69e91e3006646cc8a0817900b6177c88b80a886cb1cfc87c817900b61bfc0c883df06ca351237fd0f91abe34f48f18033236645040bc805b1bb2351c054825d0dfe03bc69f473fa1f2357c69e91e3006646cc8a0817900b61cfc88b80a92212177e1b186850c5618d423585df1bb1445e87c91e3006646cc8a081790dd21ff4383815701de350a39fd0f91abe34f48f18033236645040bc805b02a61cfc05486ff221306446d3cda504ba37aa37fc033236605e406180b500b61a146ec825d1a7e36b421e84a11bf236ac37f83a30faa0c64195876d06d20e046d3473f82f21a1437386eb0ff61fac38786fd1a8e137c0c8871f87be1cfc38f8df89a8f1bac3f586fd0dce1fec38790f923c605e402d81931ad6351c6c4c197226247326a3d0f91abe00cc06180c1017602d43428d4d0942352c1d18d890656351a87ccd5f1a7a478c01991b3228205e402d8127031a1cfc6d28deb04ba02a437487fd0eee42648ab8de0a133478c01991b32282357c0bc805b1a7a37ac6d2825d0152030c06080bb016a1a14837c3a31b120cac6ed45df84ba34fc6d6843d0bbe32726fcc05b025537d600e81f29b9310f46a54daf8b460e626c4c6eb0fd61dac18c802f00b60e0488b836a9abf34f41e58dd89a7b0ef469e4d4f8a1a41ba69ed1e31aba030c06085f30aae00cc38081791bd206340c883851a9e37e40778d3c9ab746243bf4d3d80b610f4095909306d934ee8c08dec8d7b016c35e4d39a13e37d23f2c7411b991cfe39f8de68d7300cc2e9d1b31b490f1637380a88067174c0c680331b2d0a2e6e4856b1b7900ce69c80c301820a2c2f985570ba606343f2803302f2016c8d18d6d1b12379c03e80d1078a1bbc0ff86b8878b1a141e283c91bc2427c6ee4d398516174c0c68d3904ae1ae66dc86b91bd134e62e9818d1b2d0a2e2e9818d051634de6f5825f1b2d0a2e2e9818d1bd6174c0c687e50516379a695d1371be90a2e69585d3031a34e469b8d3b1b2e030469e828b03fe07f46c04d3d831a3622145c3cd02f2016c03e80a90dce1fec39d818d0dde030405a8da51b72086c11085d1051534ee2e9818d23c6357a69bc5d3031a478c69b8d5e9a7346741e68d2b02f2016c03e80a91a6e1b9c3fd86dd0ba6063403e80c1016a369410d91d90442176c6974d37879a34ac0bc805b00fa02a437487fd0eee1c1c2e9818d018602d4342839f00fa0f340bc8de10942168c6d74d2b8ba606340688d6c8ba700cc8f18d370fca353405a80c30d0a03042e98d3f043e00bc1d18d4b094234f40d78d3b03fa1a4c3478d390a42143453346efa21207922e9c0330fca35348ef8d3d0ba6478c69b807d02f2030c060805b04b6356c6a885f30aae42640f287210f5e1bbc695509983fe350435c8d4e9ab700cc69e825b0fca35348ef91e31a6e01f40bc805b1ab6352c25085a31a72034405486e90ffa1c1c3bb8daf8732362e00881569ab7478c69b807d02f2030c05a805b0d0a427c1d18d4906320cac2ad8d4707020dac3b587eb0dd634ae05480d11a711f9601981910e7f063c6a246b9818603048eb45d3818202d40d181ab043e34fa0f4c1e921320a3a019c0331ad50f7e0c88d6c83cf048c21541d990061f94314403383ce00cc6ca819101a2478c0bc80c3016a016c3428d2b0d72362c6d787130e2a) (ReplayFast.packedGroup 6 0x5441458d311bb20f048d9842f00fa1a4c34782631a8e0c1416482d719e63526292844b1b52352412e91869a8f054c0a8828b1a6237641e083df0f5d34c687a8dce8517054434283650066054c27e85010d261a3c1458dd90782351c5e48d310bc31a3c348860f0c6618ac6cc8dbd0b1207fc2fb85e09a8f34dc3d74bc98d0a13f428086930c6e18ac3478265060a149422682e08f5f05441b286850066054c280842f00fa016c390cddd22be351407781810de302a48a5812a851705440a983650d1e1a4436c86f104a617bc2f986130ad60a2c12b8d988de30d940a986d902a21a140f48ddd0de2427c1dd8de083d300cc02d868f0d2209cc18083050bde17cc18382c90bea184c2ab856b051636640ff81e88de305441b286850066054c280807d00b6365c6ee8db903fe457c2258d451bc606041c78d548db31a1401984fd0a021a4c3478d311b0d1b16037800706d10e6e34786911b19054636c868506ca00cc0a984fd0a061404217807d00b60ef41c2839b2366176c6ec87411b4a36e412e85f707d61dfc3c187eb0eae1dac378836d015205446a345db84e22f221cdc385077a1b6434283650066054c27e85030a0210bc03e805b03ca376469286c502a202a42ed839a8d8b18ac1b186330b1235d436241e5870a0ef402d8bc904a609cc1368da51b2e36e40d581ff03ca0da418c832114f637820f2c7670ede1fec3d7877d0e420fac0f285f50aae17a2679c14f02f6354c6b68bcb85ae0c1236cc6d904c600cc342836502a613f48c091b30a061404217807d00b60ef41c28bc91bb22f2c6f08dab060a09746b982c905ae05ec8c38d4a9797016c0a983650d0a00cc280842f09fa140c36c8263070a2f246ec83bd00fa0c841b487670ed61fec3f5877d0dd60fac1cb85d7015205445c64bc9877a17bc2f985f514ff155c53f4a7b8d0a0e8e04483a28db30d8c0a98d871bb20f2c342836500661404217807d00b60e1436c839b14f6156c5e4825d015205ec6b34a7b80b6054c1b286850066140421784fd0a060d8c6c38dd9070a1b641cd83cb0c5618cc2c4807d14f61b125e4c3630d0a45f42ad80890746363c01791c08d8b0f2c3628a7f86da41c41f5439b87960d8c34286eb0fd61dac1b4836d06320e6c8be46d9870a0d8c0a98d871bb20f2c31586330b121a141b2803309fa140c280842f00fa016c19083690ece1dac3fd87eb0efa1bac1f586d914f70544054825f1b291b662fa85d11795178653d85d914fd054e1b283d502a6373a2efc05b1b82366c8be81ff19e5176e37587eb0ed61b9c3fd877d070a016c34283210e760da42ad842f1b2213dc2fb8dea82a70d941e88dd102a60d941ec8dd90bb60e142d18b8c82a7177c1b283d1018a00cc0a985e11bc20c1418082c905ae0c1c6b991bd1a9517861dc807d06ca0f646ec85db04ba016c0a880a90dd61fac3b586e70ff61df41c28685064217822efc3650bb60f4436c8dd106ca0f6431583d50c6616246ec85a30bbe2f2236cc36507b237642ed825d07a20ee4062807d0066016c0a880a90dd61fac3b5871d1b2a06ac2ad873b03d61b646f045db86ca0f642ed910923661d046d2510986ca0f6434786910bb6183c1c28dd907a20f541dc80c50172053c319862b0b12348410d8221038a05445e58d758ab6351c6c84bcb8d8a2f2a0e2cd2500fa016c0e28dc11b3607fc2fb90fa9a4b096412f8d909a43016c0358da11b1e07fc2ad916c8bb734e41b283d91bb20f441ea83b9018a02e403e803300b618cc31585891a4a44241d585db0e3e363c12f8d75232a1b022edc5db02f63482884cdab22fa378410d86c506020a6c5e54d2582a244241d585db0e3e368a2edc36507b237641dc8d270bb63492884c36507b237641e883b91b56366c2edc25f0bb543fe0338263018d361e319862b1b0d43e6347869107821c046c6c2711b1a17ba87ac27122a542668c5819e9be3098c8a985ef0c0237c26fdc05b0aae1bbc0ff828a9bd7140c1f54d8d8be615b430947cd8f9a200c6c4c8110d3d361e13385ef0be618042c2439f81120e7a38cc0890d0a0e7e1e8839e8bc31cec1b4842f09ee140c2e883ea838b01f402d80a90dd61fac3b580330d0a0c842f08d91038a0314280842f070a0da20e2c0870dce1fec38c821b043e08840d181af1af600e410081c48bc3016c05486eb0fd61dac6ba45db810e01f402d80a906ca00cc130823b0e3e086c10f82210346176c2f08d798d261a1434783d50a0213f4698c44b0a49178637387fb0dba01f46c38d31007202322edc07d00b602a437387fb0dba176c01c85e11a47016c2ad81fd0ddd176e37387fb0dba01f42ed8d229aeb156c39d4d3386420e14043803300b61a141b48071085e00d401c85011a66363406291669abf1a3c348826d0bde17cc2b586129a8f1a3c34885f70c1e17645e7471f84c247621b2c3651ba51af605982a88bbf156c6ca436581aa0d946bc807d0306177c6ec825d00b602a437587eb0ed61c7c342909f0d7a373a36cc2c906091af602d838501121a14274836906320e822efc0330bbe46cc6d2826f060a0c0416482d7060e34fc36c8d688bbf0d946ec871f011235e40c1807d0d0a368c6a380c504a609ac13083a30bbe365c6dc832b0ab6034c0ff86bd1bb5351e6d1871f0d0a02246a34d518a7207526a3c21f005e))) (q (q (ReplayFast.packedGroup 6 0x1f402d828f043e086c0d181af04420c9c1ef82571b3635ec01c820100e21b4436a87fb0fd61d9c39e873b0522155c8cc43df818a004c03e805b1b2237046c08321007207f403886d10ff61d9c3598369002a10f421980e91a82370c09e8d34864f031405c838500660c04183828f043608841e9805b01521bac3f5876b0e3a0c9414690fd0aae07fc39d8d9a864b00cc0628305059202e46c88d8103fa4572147c05b1b42363c12b81ff0152001414786e68327031405c8385002601f402d83251b4a087c0d78d971b72361412b81ff0072064a192c3d30166031405c801300fa016c8f280a9063a155c2f585f51b2e37846dc83ab074a07fc87d8d2f0e7e376a009c013064a0ee41de83c107761c0487a8d3a864b004c131803319e60c9c0098263236601f401986930d0a1a3c192830505920b5c1ef85db1a623764362850109fa10bc6a446c580fa016c6d686c504ba45422edc3df064a004c0198263060a0b5c1648301064e46cc0a886930d0a1a3c26f8bc90a42376487a85ef1ae21bfc286890c87bf004c019832702a201f402d8685070a1ebc1ef85db1bb2374c12e84fd0152140c37387fb0df2311a2edc5db1ba50f7e19287af06c6004c0198263060a0b5c1648301064e46cc0a886930d0a18ac347863509be2f24290846b1bb21a742f786ff0536244c1058872864b00cc39083251bce35e46ee432580fa016c193801304c61c841ef80a90dd21ff43bb91b302a21a1448b8cfd1b4a37646ee909f064a378248bc3271be2004a390c327002646cc0a8807d00b61c8468f8da701521ba43fe87771b4a376448b90e69a3f004c6f385db870a00cc02d86850a0213f421785030bb51c86193801304c646cc033815100fa016c34287211b4e02a437487fd0eee36946ec89171bc202248374721870a0c9c00982632366054403e805b0bde17d46b684df0e42353a193c01304c646cc0198dcd060a33cc16482d7064e0ea45e48dd88d8b016c3624bc980fa016c6d1825d01521bac3f586fd239a350a1d4c3d71b9d0c9e6e680130066098c18282d705920c041838cf32366054403e805b0d0a0e141d48dd9064e374c1e887af04ba02a437386e90dd61fec3fe87eb0e1e1ddc3b586fd025e10bc27b8503122e067c6b94917864236ba097c36900220c840978d4a8f5f34e40094327870a0d8c0a8807d00b618ac31a84df064e11ac12e80a90dd61fac3b5914d0d0a245a1d4c3d91ba618d46e680130066098c18282d70c560d8c1ec846b0d1e1a4c2908cf32366054403e805b0d0a0c9c1d480a90d3a083466184e519391a763428bad09ca2e7a1d4c3d31b9a004c0198263060a0b5c679805b0dd61fac37e83a91a9603bc21e812a87531bac3f5876b070a3734009803304c60c1416b8301016602e4033805b06421cec1b48557087a0eac2f58df51a3e0e9e14d8096864f18d4315836308d61a3c34985210d0a35a469f850d087a325a192c5a30f5e2ec4192832705ca0b8c34e83a70752418a48bcc9d0bb20db23b4c1831bcd1c86349868f0a1a14843428bad198608346d246c5a39a353218ec6eb0fd61dac39d8de0802700cc18e801307720ef45e48d2a86cb168c6d1401380260c7413280330602054434986850d1e2f2429083651ace36742868cc3121a1bfc2f78cc50b9e37621b2c36504ca00cc18081510d0a18ac34786c51bb217bc30086ff0cfa245c36cc64105fd1b166b5803304ca0c041838dd300fa016c12f91e08027004c0bd8d6a8027004c6ec8d9500660c741328301060e01f402d825f01521b9c3fd8d6b0e1e065a009c3d906ca0f5c0098dce86cb060c69e40139b2a0f646e9831d07a601f4009825b1ba20eac6d1871f1a59004e1c2803304ca0c14164805b01521b9c37587fb0fd61df43b5871d06ca284c00981ea86cb172c13285570bd635dc2fa90f6863b0c741b283b9077a0f041dd86d90e010d966cb831d02a201f4019805b0d0a1b1428084fd0db210bc2818d371bb21c8434286330c560d8c1c283650ab616243b38ccf0ff61be62e7877d07d51b160a8807d07aa0f641e88ddd1bb237842ad83210e761ebc3b487fd0eed0d9602d83850df10c760a8807d00b61a141b28d471a56379c6cb8ddd030601a484f8de10d8a34dc6ec80a90dce1ba437587fb0ffa1fac36887770dfa1ebc18c8011063a0e3c1b98de3085e11440958d448d8b099c36285ee9a571a141df83bb1a55001602d80a90dce1fec3688071000a1bba6a9c29d018d351e1b2815100fa016c34283b91bce37740c1909f07ae378469b8dd901521ba43fe87070eee362c3d7cdaf1b4a0eac38f8d2e863b1a1484f8de100b60c64003831d00e2376c0fe8de91b0a152c02c835a86cb054403e805b0d0a18cc3158363077a0e141b28d871a6e16246f38d971bb2060c2ad80a9199e1b9c37585cf0ff61fac3be876b07d6139437cc36306d20db418c832114f645f46fb4365870a0ef41b1815100fa016c34286330c56379c6cb818306ca376469b85890ab602a466786e70dd6173c3fd87eb0efa1dac1f584e506d90d9606283bd00fa016c1e98de106ca1cec2ab85eb0d8b18046f443658ed61fac37580a90756096c697871f1b490a2e02d86c482a303540a84153a24a1be20a8c15102a60a2c6988dd907820d943a08db904b21eba1b2c15306ca1a14019850109fa) (ReplayFast.packedGroup 6 0xa2632f867a841b011c06e907281cb01a41bd40bb8d2e0c4203bcdcd0c6e18ac03b8167017501de6e6828921e243cc132830501ca441c05a91c1003a02040bc818d032208ec38f822100ee00141068d0081cb0a240728dcd03c6011c87990f100ed0396146919d1b9a099414486930d0a05cc4f480e51b990a3614481e3051a0a3c0238dcd04ca0c1406180b505fa43c41d385ee851f0d946ec428d9aba0a243498dcd02e60a34132830501860bf43428da30b4637642f7829b132a082c4b5428d9b9a0994072c30503220392144c1e30c5618dc1708637042304ec160420d800a340c6828d191a0e33fc077803f019a02340ab86dd03d31fec38241e581ce04a20f1c0051a1d07162898198834b06b40ea4193800a346a0adc08720c102a637680a882a3008400e8076825f001468840e58942374a05dc2e1141d00ce1cb8a3e800b00148ce4013a2521b42007c05b01021b0439d40058176004c34280050772029c1de83c107761c0487c81e9001e427c6f0400f877a0eec69587191bd9001600981510d0a1a3c348800f0c1e03943a08dd9000a17dc53781ff1b2900160028013001e03943a08dd90bc2071434786910c1e01f40a7803300b6364409780a9030644fc8af8dc4825f00cc02d86eb0fd61c740978da1010e09ac10f83051b02068c16481fd03c504be342909f1b8205442d18cd507ca311a072c0130d1e1a44007860f000a0544072820d03ca0394009868f0d22003c307800502a200cc342812f02b606040d2876882b7003c69b80e500261a3c348860f000a054403e805b1bb2365c0ad85f7032607fc043855721f61bbc110884e83cb0394009868f0d22003c307800502a20794106d1b302b71a146ec8ddd1b4a17dc84f815a83cb0394009868f0d22003c307800502a204bc1ea87690d0a0544002800f00261a3c348860f01ca04bc84f8d37018a02e403e805b1bb2365c6f085f703fe335487d85a30442086c6d2412f8c6618ac6f985890325003e0028013001e04bc1d4839a825f004c09781e503d244e412b8d5f1b3107960198273060a0b2403e805b07b20f5c6cc8def03fe095c0c19133015245246d4412f9b7a0f5c6af90f503d20f7c6d0400f800a004c097800f073504be00280330d0a003c09781810ed237740d2d15b1a8904be00280e5001e004c03e805b1bba365c6af81ff04ae36940d58dfb0be617a405b80b10bea43ec1108225044634bc6c28051012d003e1eb8ddc800b004c0a886850c6618ac347869106c604bc30780050e8237642c48193051236442ad85cf199d0016009868f0d2204bc3078005070a0544019805b0d0a36e400787691bb2140427e85f7032610bc2818a7e801f04bc0d291b31b4e0544009868f0d22183c0078db8834b004c3478691025e183c1b181510c6618ac2c48dd91b72064e2fb8288825f00141c2801302a21a1434786910b9604bc13985ef0be6184c2c5858f1886312432182fe825f004c002839b00661a1409787690a0213f4217850303c904be1c2801300fa016c09791e501521b9c3fd86d101ca365c0ff8072825f039409782571b2d04be002807d00b602a46d286b904da35f418e40e5802636e2002c01302a21a143478691000a46cc07287410c1e36e409787691bb236941e885f702b737842d18cd4825f05440098005236603943a0868f0d22183c6dc8da7001f0e1403e805b0d0a02a437386e90dd61fec3fe87eb0da21df4383872d0ed6369400782e505c6376467e85f719aa0fac2d0859f0bb21334509836d0ca60c8c831400f82a201f402d868502b62ecc001800f00e209fc10840e5800a031401983d901ca1da45e5914681cb0f4c1ec8005236603141c2836300260544019805b0d0a18ac31a819306020c1418382c905ae11ac072812f04aa069464e820d173d04be1c2801300fa016c05486eb0fd61dac37e812f034a374c1468dc8834b371421e8d4081cb0d8c6d68dab1a7e0c84072843d0e061dc41b4419387a60f640628385002601f402d819323ca02a4373831d0ff6155c3be85eb0bea0fac6f386eb0fd61dac1c2805b1bc20c8427283688327174c002c38506c6004c0a8814f0d0a18cc315868f0d22064c3078589038a00140c18dd9051217dc6dc8d911b8a06942ad83d1199e168c2ef42898d0a33542ec8cd0834b031402d8d911b020c942ad81fd0d6900160098193038a031403e803300b602a40d286eb0fd61c7400283051bb20b248c78d94800b004c0c981c5070a36e46cb807d03fe00142ad8dd8838b34946ec41a58026031405c814f070a064c144821b043e0884017836300fa016c05486e70dd61fec3f586d10ed6069414783db038a367c6fb81ff1a650a3e34283a085130d8c31586330b121a3c348860f1a4236c20d2cd911b02372c0d28d22832703141c280130066016c1ec81930146060c3b48d9d1b8a0c0418281ff060e0b24144871b1b590a2606280b9043e086c0d182210511064e1ec80c5002601f4019805b03260c14164828f1b3a37140ff825701524524193428f80260a3c104829122720f7e12d8d9085230a3c01980c503260c0418383d3002636d46e8828d80fa016c05486eb0fd61dac37487fd0eee1b9c3fd877d070a0544190873b07320da42ab842f0bd60a342fa820b07d6140c34e428f818a00cc0c98301060e0f4c05c83850026)) (q (ReplayFast.packedGroup 6 0x22e449b86a71a3523663d28707117224dc6cb833d0692249c46c8d8f125f1e94383808100fe351c4974d97898e1e8c3c588b91b2e24da68bc8b9126e1a5c26183e31232345c3d1878b068a365e85389031b23197c33f4d8f926616442a6862d0cf535a66b484d71b1b0f8c48c4d699b0a243c21383f91ad2240c38d865309d2362e40b86a29b0b134c1fd8426917322e46c0c7ef235522e645c8927221624bc688c5b31a2135f63c487b90a76188c2094d79899e0d341db4d7787ca23c26b4c07d01020fb41fd83f9121e240c6a4c4e90955351e2d88d469a870fec21548b9a3561fbc88588d90e9a22e43458d4291b3020403f85af0b8a352449948b9a3561fbc3d08d771232345c39c87f11a9a1904040807b1ad21acc1db833d1af21a6c35788d905e222e26bdc1cf058935e603e80810c6a1a14215890f1a0e23f26bbc3e311e135d62db86b70dfe16a26b9c1350cce11aa6b6c66705bd35ae1fc84289ad316d44974d678d6a1c1c2d54d5f8c72153c2a68059065a0d626aec3f9084d355626788fc9aa7199c09a82de9a9b045c41e4d439a8622e26a5c7f10cdd35264978d478b9e16a26a2c6ab0d35350e03e807f05d5343e3578312894f138c25347b39a1e1eca6a0c7151a7b1fdc3364d3b8f16105269cc6490cda34de3f68d35a09a1a8a699c26b060134c63f7866c9a5f1ab434d4d2d8a6614c40184d2b87f61282692c2951aa5341e2638d069a4746dc1854d2185e622e268fc1bf1a3b048c1624d1b8d3634362d78d0c9a330a0411a4d1780fa020426184d109ae243c68388fc9a2b46b43364d13835e0862688c08100fe342a687c7f10cd93436040807f0b8a249c4978d0b8a5616aa684c6af0d35341e1f884a89a0b02041e383c49a070ca41b946df832e1b7c0464d0180a602520f2c03d00ba033404681e5227a1b7267fc4d902ed33f601d838106d633ee009806e8a47061c07e81608a3b148c34b851c99e7023436f8198999f040c0b04c9d81c2310e02690729797100426884f109412f2609c844d02992e7e0ea82b505811f56194845b0fa929fe0c884fe8ae715cc2bc863e947f12742804a13810605d2507c4db0d3525ae19a83330c7d245e197835892270fc42514901815e0bea3f5c0df0fd5213e15982be901f0a94405c6ad062520261e08eb6900f0efc1e2480580ca06340634803a18a0c22400c04f012d1ffe13382a08ffb011c04a47fb84ba45ba3f5c0510fd51fce027809482ab055488287088fd7090c04b47d783221f5a3f4c31b06d11f9e07a81388dbf1b7c38847e3865e0d72036c03500d91f86267868c8f630f643d847d784e641fa3eac3d506e51f4605880af06011f2e123869a8f93461435b47c786520d623e1c02f06b51ef684281d48f770f1489147b58822042a3d8c2730be11ebe22b87768f5b0f5c27d47a786360daa3cec5b90d751e6e13983008f33421c29f47958e3218a2370c0ef02f61b84371914f0d8a04a40cb82c9060e0bea3c9c68d0e520c2a197c32f065a18fa3c7c051048e025a3c2c18307891e0e13983028d071a94341477983064462377c05f0ddd1dde034908c801f0f0c007446388c611923bac331211d1dce1df90f68ed7137c480476980c2463a3b3c0e923a507960be81e48ecb05f46fc4763877a284a3b0c38f212901c602d807080df016c037407380b601ca29fc6430a7d055603e8154842701fc109415780fa055a1b5c06106d5023603d808c86d301841b4436d80c20db20acc07d02b107ae02f81ea82570174095412d80ba04b2094c05d025110663228418882f191420b44158c8a10521ccc081073119be320866e8ce7190433944138c8a104a2a0c6430a8114ee321853a8a7b190c29e47578fe61f9a3aac7f30f8d1d1e3f987928e831fcc3b9473f8fe61d1a392c7f30e491cf63f987ba8d77200c35d473990061de239ac8030e6917863f585e08e6f1fac3cc46f78fd61bda1e2c7fb0789176e3fd85da8e5b1fec3ba47298ec61d82390c7630ea91c7e3b187388e3b1d8c394471b8f6a1e9a38cc7b50f291c563da878e8e0f1f843e847058fc21f22380c7e10f791a76407869c8dff203c3e546fd901e1f0a1fbc75707ed1be63ab87d68ddb1d5c3d846eb8eae1e72374c7570f051b9e3ea87ac8dab1f543cd46c58faa1c522efc7fd0bbd1b0e3fe87648d1b202c34646c190121a3235dc8010d191ade3ff868c8d6b201c34646b3900a1a32314c7e90c511a763f1862887ef1e141fb40158d8600522f0c6bb0029177e35b80148bb71acc00a406d81a2016c03645d389b6430a2d0c0672361130632f90de897f021c850409b8106026a04bc083012d07c603381f0873b02241ce43a181120e820fcc06703f107d603381f483e7019c0f941f780ce07da10fc087043d086604382188437021c10d4217810e085a10ec087043912ee34284ba897b1a1425e44b98d0a12fa250c68509710dd603483748273019409c409581060252049c08301250266041809882c702140b14161810a05821efc68509810dde034837686f301a41bc437380d20dca03bc39300ed0f6e04391c08753197485743a78662420a1bdc04b20e90d960339042864f001468e4325800a345a191c0051a290c760028d1285ff001468642e5800a342a171c0051a110a460028cfe851f001467d406da39e01b2146c7e10e6d) (q (ReplayFast.packedGroup 6 0x8ac89b80b90bda02dc01381f110ca21ec80648838e7a1f7243dc5cd112d21960f08f8e90a71974411c6a90cf9207e11591371186220c86f811f1046449445b88a70112020c0148019010e021440f81bf049e0afc34c863d09720d7c45f88ad069a0e5c7f648278d52125c33f48239046231a40fc5b90c9e0d346fb4429867a10a2115c81f1046231c43d88830c9e19bc413864110ca451c3f786bb1186219405b80ab0106021c42982a504fe3a541158fa2904f23e441388b2a2bb0974378487b903e208c4638641110621948a3887b22ba22cc8a488f90fde1aec04180871f6608ac753515d903e209e87a882691f3132c26288a7204222b245dcfb31d4e08947e4487b903e219444180b70032009c0f8885310f6078445d858b116e07540e080b7016a0c147b5487b90ca02240418019010e009c7bb8e831f1208a47aa81d50a960e947c2481f91f21abc40f915d093219fc43e80b9016e02d432e887b0be60c142ec8fe8a2bb43d405b80b5010e210410583051f5d207e47c90f5103e212a439c4cb0c8a21ca47cc81f104623e28a5c73d0e9d24962a7863b057d23e649283e311f143ce0e0854080db05ec03648778c7a0b0241bc48d1b21208e354914a903f43cc40f8822906b19342398d14903f207c8798835204220dc43b864f05e6190426491aea2b71fbc3374835903e43cc41a514b816e02d41828312906b20d41578641099e452a8acc623058e041c20b46298c52455e38a8412a2a7171434d514ba11e210243bc5b7108121ce157908e90db1aec430c7ef0ce5207e430914b10da207c32790f510ee11f4265866d0fde1e24439514b810602148a584db103d452e8a5881ea23344643464873810602140b9816f09aa041c89c8872a2a316d443e51258106021c2e49124a26f020c043829b226d4536041808509b6452e0918174a293193c33751478b6e22fa87dc4d7090e357225ec0b9016a022404290fb09fe12f28a1c641235d4506295853ca27f0e5c251513987e21052810c089010a134c81050e7872e16aa810c3fb097120e641c90f321ce009405a8139216e212a41cd0e721e6009405a8139016e0bec41c48458b2219ea2b1c5630c7d20e642580b9016e02d42488d910d2e1a9c35290fb09fa17bc41b8839108a210427185cf204144de2e3824c85db16dc10582ed0b4e44ce3838750a2631ad4380853aa257093405b80ab055144960e7824ea1cf43cc87381271046193c15782cf221219ba891d1790d41423e179908ea23b1a5c1894929925216e42d9893c925324a42d8892aa22f193c88b50ada15a204a88cc7211099445e167866d22131b343fc510586f60c5a87ec4e3094943ee044808521f3100425c50f78d3205ca87ac083010a13640b950f38106021408b816e8d971b2c20a50e7904e045c86fc827010602140b747578eae204a862c0b701560a9269dcd3b0d651dee3bd8412a17b190468a41b584d206d40f950af84c6420a850c053012d294e5298347147542562db85d90d762044837508f8b6e082c35b918505cd42360dd81bd0c7d420e0d681f2a0ff0cb41fc8358a0eb03bc3785071874a0ebc7564f459e8a14242898f469e8b40ac2868f44847b037c11e8096a0df1944350506187163fba821c3d706f13ade753803d1d9d37ee2dc8da0901b20343f64df98a56417a6fbc5411beb41743374df385ea0c2a6f8c4d9090e0fe485e4def8a5614fa6f6c0590fc537ae320867105ea46b26f3c2f5050241a26f1c5f90d921fd267dccfb06d120268d484a48dd7121437586da8e670eec40446f98df21cca6f0c26505410c0e13283028f6b010c3da4ddd810e09ac0634ddb84de07c26e9c10320a11bc602e86f09b9f01640184dcb8a6a3726332863e9b8b02cc05885ee82a30314059815103e5370e0c380fd027137062258dbd87aa0de26a6c3cf1a9936e638d88170f4a1c1c2e785a50c3a1a7a155c0df012d0a8e15580b1054534de69b86709b6309941824d9f8d16367c27287871b5f413434f4da78d521984189831704ca0c140c88da71b53126484e4da78cee14726d2c4d70a49368e3ef86a09b4314a429e4d9f87de11bc20a4d9da09a45826cdc6fd0f6d36663458d9787de11bc8b084151aef1e2c4094d558932348626c851e9a1b1aa434d493789ae1a6a48cc4d71a11243e26b84249207198447ec59111e31a9433e48b9880212ea0b0c0f702c121e62e786a0907b18c416043b7907a0edc43c890f117224dc4788499123123c623688b9126e01f404084c509c6129c3d1878b0e8e125c24888fd11e2240c1f890a70ca624ce1be844090f3045c43c492787f6109243cc8b9126e21e44938919099623f424b8d84924f21e445c89371b2e355243cc4d50d0a22e449b8d7712661a9434d85af0b8e17146868879124e1c1c69086430d69365e2498d849b1b0bc41754d4d86620dd21dbcd4d076d35a632284cf0d69345e352869a86c31714309435786ae007c1b043b791e20edc6c648d980a60cac1ac43b791e235a447e8d17117224dc03e80810d4e2364683890f0d0a0edc34d4d8f8c76154a3bdc7150d810ede4788d6911fa345c040807d11b2341c48784cf117224dc353807b0b5e0d141db877b0f16429c4818d1b89e2147a497c6a70d35236645c89370d4e35a447e8d1711b2243c34287a50e0e346c49789329a37) (ReplayFast.packedGroup 6 0x418472152678b66303205ec7e70295008601080bd043d15761b3855c8b5b14b42ec85aca4cb06bc2a952638692429a930c3730b11497e9108c62a4bb02f4018525b8b9e439292cc47b08de30ea691cd230ce1485614d9214a4af1aec6c0525588f611f44e2525388f611f462d52518c92450a927c47b08fa3192416d1d71059493623a8c6ea49711ec23e846f187d492632881e12421491e2ec8bb8a487173c36c523fa37e1a82914ccf90b7233ba903c4771a2934de32a8d3699e703346794bc9831e2f228fbc3d30739478606b91f6a3b319448f0428b81aa0a2a176c2f305d9367e3298d9e801f0354007519d8b6648a2222c64d08890e061c091d890b7173c42d48bf8b6622fa6f7c03d011935261f98d48894f1314253477381b21dca3b5c1270ed51da612e87689acb062c8ce4d638316481a6b0c6ad232135662d98dee8f0706443c14d578922364235cc07d0d0a02046b1909f1ac201fc6ac91b31aae1ae46b286330c5648fa0b2c68502ca06246e6410583160412907c567241d20de3538836a2a3170c8a84269822e434a10bc269042d09061209243012e007400f8219018a0e72922c6230951490e05880b304324906017839ca47f156c2c483b6a47b0f542258d02a0b706b40f84235a0b608d291dc735046948e60e085c11b4148de13181f6a46b06b40fa52338b7214ea918c63d05c11f9e3f3814c8bdb0f4c13685eca45f0f640c884fc9323264417889a4a45b0bc44d3522ba00240342d18fb2a4530d346f74ced8b7616d42df8ceca44f2b442de8c90888b11cc1f78444a44b135c21352238cce19941bb51f5870a47d2910c5d10b9e31728e0c6650a5e15fa3b0d1c10ec239728e0c385238124f6333845b05c1220e44185f8820b041449e47fd81ba1ff290fc96d069a259a90ec1af03a9486e1fd84baa43318fc19792178a6e00c26d7c6491b5d4856356860e9ecb15ac74a4f599eb207fc7b2519d87a24672909c4d90bd71aac8e945e98bd203142f552118ba21a84409873f0eaa0b34312855ea41f18b4319863921ba098c0f9520d8b7e14ea905c4c707e2104a904c6c70ce5481e25a8162a40b05f406b86f08dbf033436f52038d4e1492900c4df101947fe18591fd8eba3ffe3f891aa9f63402c7ff85a31f6147ee0c2843d025547e66c28358a3ef08b404651f58716409a00bc0ad002e025a8f9c40d06b134f622087191a7947c612f825b1f713d960fe8f64a3d305f40cc4e599cb20df472a51d7a3d2475c03480631c7e47be1be8e3ca3db01a403386630b0947ae713837d1c4947a61c5838523ae01a47f551e78a5e15328f2c6c90e5217e43448308a3c7082c82251e18ba215728efc5d120dd475e011801706b2475c2108064a3b7193433651d780d2475c1c2838f1fed4766813838d20610e061c0838720591bbe0d586eea2e7096c8b9480d901a46aa8ebc06900c638fc1c18e42a3a7171c34d51cf80ee0c8a89cc4c722713cd61c28f34a39b16242e590e49b5f19b46d787eca3830e3c81851bd8eda45a4848916f001604aa8dcc52b0b6614f28dbc52f0a9d46c631c862d08cd46be2ce859b0a5e154a2c3c5290a75160e2c3862d0b0546b60be8f02a347192434f519d896a13f28cdc48b06b1079e26d81e6a0eb060483a519989a61a6a8cad1871c7d43ce2e090f2a1ab0fbc86a519185360c5a032c06300ca050a8c7c4c522f50d3e1a785dea30f0e141c58feaa3031984411517d8b921a6a7bfc3ef082533f618d8cfc9eb33d641008f7ea2f307ec0fe8e38a2e343248b6c30922cf1ca440c516589aa1a6a8b1c1ff03fa3d8a8afc5c9039e451e6c782bea1bf14bc2c250c78cae1e5486a428b8dae1db41c2828a9f3706048634f9989aa05da7cbc31b06fe0da27cac9db08ee27ba770c0bf06e93a561eb83749b7315c48414da7816602c42f94d9786560e8a49ec4b320a124d686e81f092630ce431f4611896a427a306c60d0d2a1842495c63f12530f4c19c839c92371ad438385a48f4b1c1c3d24907829e0ba247cc3f911eb199c31f48958b7e2252461c3fd06b522fe1a488b78a5614ea456c4d90a4122561a3853a90b716c4271885b0c46187c3e6c7cd0b49224e6ec82730bd5216e27185b11b72216a445c4cb1b2d200634c8173100205c243dc2b7022a0b1242dc4c509c6128a42bc5c105ea070413e8238907312546c24595845602e405b80b510b6165442b83050be617447f445958456216c41c8895115a224c2ca85290b7214ec1a3888a8b2b08ac2ca885b107222b444985b9112a21ec35487b90fb602dc05a8305062209d42fc48ada24a08aa453cff31c8e0e047fd48398456449441c8595016e08ac89b80b9016a42dc48288a71b4e0c1427f891b113713947f24839845644940f0822b0b2a226c1159137017202dc2f6859510b6009c0f88839016a00a432f80e5060a3e6433b8ee11f363e547cb85cd0872241a44dd137114d216e89b889b224a216a453c5971045216e89b892b126a24f4296892910b61edc29d834711e9216e49a893d0a5a196442d81e10dfa21662ec855e8b2b08ac89b8859224a165244bcf771f12168c7c84859816e009c0f8822b226e216444d885b10ca24d242cc22b226e225c42b80b9016e21642f685cd2019225e1159137017202dc0448087112e3ecc80085ed1262168c8064897816e))))) (q (q (q (ReplayFast.packedGroup 6 0x21a68eb8868920302c44804f5d9eba3dd42d18f70a7770ca41bb45a58a5616929dcc6650b014ede2648c7897eb0fc41f78bf4a76b137c28e53b381a20f0c67e4b4d822e05c2404c6530caa2d3234fc65309d20fcc404869ea76302cc28053af8992133c63d4c7387e20fcc63953ad899e31f29d5c4db084d4b6e17a92daa75311dc63652078c82481a9d3c4e30caa4324408917b0f42186482a53a5966e131c5a753a38d5a42ac18b53a18cc618fc90bc535242d4e7e97b8030a73b193c964539b805e07528d0d1a1088548663319218a0bb16cc0e0905ca59314ac2d992c8959b11dc23e8acca7330cf4216534985ea4d229cbc5b320b94e5639a875aa727100c29a92e4a54f100c6e551a98b8216cc57d50fd8996138c87e91a921911b2e3658672a283190c953505d8cda41748a0538d8f721e248a0938d082940f62d5919c8e3b1f0438e903ca583173c96046e781521b9c27748838b660a144419140a72309f452852b98d4a198495c538f82460b029c6c10723694e2e02a81a4a7130a142fc5387837e0afa29fc33d0a7d327e27184e5193d4e1608c8497084d4c4e2719312956b176455a53838a56169a843d087116d4d9e9b38308a70314b432c85cd0abf07842af537f87a213e23d2c7a50b494df6017840aa6f7105c2d588b6a6f312241d452a7a54e1aca9bbc32f06b54a962da92a4a6eb0d3490593738b5615029b8c34d25ad4dbe083846d08294db61388934a6d702cc27f5369822e0b129b3c6c90ebd4d962019066a6c70a145544a35850209fc51a536184fe17e29afc4030c7d4d762e7930ca6b704849acc1d305894d5e354846f08f6355c61e535587ce0f8c5f1535387ce0f8c6175351850a28429a7c5cf24f54d363288c38a6970a042fc534984fa45c29a3c695062d4d162e786550d3d362635d8d88a6870f441ce5341868a429a8e5c14f02e117860d385e10e5e472a99fc52f0aa14cf62e29298a67717142aa4c75899e31d299cc34525994cde1a2920aa66b170c2da8ad0a6670fc482b5331803a00bc1ac4c75899a132463a4dc98a5e3722997c4cd184d43f61f890fc95db16d42e18aeca44f489c2d885b715a5484632a921096bf2d7c23d8b30a497492c5f4532d84fa0c22925c48117a931ae59b847f164d308e635924b18464cb2635cc6b26624cba635cc6b190a11e4613533188e611fc61a532f98a611c4655532d98e611d4618532b8a5a17342d353298b9e36ba993c0b309f14c9605680309e8714242898f429e833d04286901a94270214509532382ee03740a253218c9e1934589531f818a02cc152531d84c20862085c10b2222066298dc32b0739216e1cb885a8f4716d43d1515580ba455298cc3e707c6318a66accd50b6e2b9257ccaf90b6e16c457e53178b6a170c57d53158b1a1a02549c5b70b622a4a989c4e517e94c462e28d16a2db45b4350530f8a6614bc770530d9bc646aa985c5850b020f5e1eb8372a613139423b8daea60f13245a753058b9e169430e86a095f333e42de8afa8f4716ec2e18af88e8f11043a387a2a607013c0495301898a27a297fc5cb0c154bf64fd85c112e14bee13e91c8a5f313242668cc6a5ef199429b863ea5eb13a42718caaa5df18e431792eea5e7430461b52f1935213144d552ef83da1622976c4e919454bae19e8df4a5d3417433652e78b8a14bc2c5854ca5cb198c31f52c78b6616dc4b649f98b664b1a287c4cd13ed14164fc850f0a0a4b8e1859167219127e63388d230fda141c4fc52e1899a27ba96fc4cd13554b7626983fb00b2015421552db84fa41a2886c5d92552443483752ad8b8a4ab2932d265043148562e39214a5b3172c13a860e9beb16cc6fa88b6a5af1efc45b52d587de455e1a488bf0f7f455c3df52d387de3282968c1f10b1149962999264a59f1cf43ae52cd87e21dea965c34d1af94b260e0905ea58f16dc55952c5803a1682961c5290c96417a2aec52d0bb21572958c5cb256147568ea8612a58345b493d51dda3ba184a95fc7190e2a194c49952bd88fa26ea499c3ef09ca24ca95dc66505c10a262488288908b197c35288448ef719143bd52b98b1e19f295bc47f0ce14ad6325866ea567014404d52b184ea1832498c33712614abe9548af6a55b1a942c88608a55711cc23e8ca2a55314b42ec85a4a54f1cf48ce52a58b7e170c57952a386b2154a950c4cf099a272a94fc05101294a7613a824aa53707ec18448619afa218294cc52f0b16153a94bc3d30c1d4a561989293879e0e72948c47313b123ae8eb88eaa51f421c29e528d84e6183a48dc52b0b66246a945c65d0b111ece32984e922f514563d98514a513120423c8ca6a40f19349035287805600b410f80c5074549de06080c324ed4a16135928383120c02940c5b910d949fe8df86a2a4fb053c0b94d0b8b66342a37fc6ff0fb149ee32a86a0a4f3198c23052458a5a192c0ec915aa16742cc68345ab8e2a1efa254d2450c2e18642d587a50951491635b8d670f3e49120dec1bd035e153a93bc21f005e0e8a7ffcfff102549d623e847f18a149ce2e890e4a4db1634297926ca3cf16348f352718ca2174434f526f9bf617e40fd855ea4db19742bf526b8b9e176462f4ce18b9e17646704c2388ee120461149339266104a202c4050c7d49a62748ca493f34134864495792ae27e44328984a0c3) (ReplayFast.packedGroup 6 0x8c2e280ad163601440e5808318e64c9404b4b7384e617ca548c3d506e919a621e9074815b2de402881bf05d6345401192e7041a020c2e283a1012e02b405880af0166032406f87d11b4e49941ba84fd0c1e373430686970a8a419ca0a811120a605c431f814f01fa21b43348f35279611a44068a9116ea138c5b9486d88da11a461146698116191c27e82690cd221b42178ec91ae64fd46f2c27d0bce29d26b9d31718ea37948bd941105e64f825bcc0230b8a2c6e2a9863b26d12a8658a8df315412c56178830a85d7345401192e70b8a14c42a9854d162a1a1426a869b0bfe0834175846d156b045c0a64a8d85e2213247ac2b311e90bae00f80970fa2101c17582691ae613548d5880d0fde137c3a684bb029e1b6455a8b1b16f21b1e179884c85d7101c26a801f037e022c04b80af01662d340a7826905d64c5c36393cf07262a3482793f727da404a827c65505e221343a887210e9a0a3438388190eb61a8c18590ad209e4aba856c50d19cd2a365b4910d16cd1b1e20384ff096a0cec2258fe285d719248d5880d0fde1fe43a687290db21b1c345830b0a0e491c42682eb16ba082c546504f841608da6b9d0ad15752c5668a85c500464b9c8274a91a3561fbc3a68d73022e20340b88b15029e1b6442682f3156921b68d5880d0db21fbc3fc874d0e521b1c345830b0a0e491c42693a48d8f190454882f50d8e21b499685b7044e0bac5144a918c822a84178884d05d621b42cf8a90a09f007c0168097015e037c6d390510c1e1a5c5a64f358936051258acb1509c62c5a70bcf351c2d345668a863b039e4da274ace950c1931ce26a8c729a2b171401191a298e710240af8c73268612e2639c4d5279e12ec1ce815f017d2f2663992d318f521a634b84d50d3f4a5c8bf45e787c6292a0aeca3b11162902089cb21164e11f459840238b8a21a494c858b00461aac0e791d0804721a42e2929900a6020c68a822102ba044c029835902ba345411088690b8a4a64029820d0106008c0168329065a42843e88dcd0bce308c7f145e78cc6119c90c8461057a0acc5e4415d9a2a0884434852f0b16171494c8053010611b42f384db06a6108420d90a1015a02bc05980df0c1a184c2e5868f263605c40a7815d006250540af863f1b92191c331904f25f24754600869f181547569e982f30d424f9c408820b0e9a506a68ac8690b8a4a64029808327c6475468a811386a6428405681cb0225458e833941522c534569f191d510d2162c029820d06b20ca43b08ac115522af45638acb152e191423e84cb0b6a19241788d14a7c721a4297858b0b8a4a64029808308da179c26d83530842106c8ea90a1015a02bc05980df0c1a184c2e5868f263605c40a7815d006250540af863f1b92191c8278abb154e2bc498b8ae725f22a5417893a682bb00ac0d8905124320574a1051d5a3aa21a28f6c665057618fa8eac5c5039e4a622f3c8690a5e162c2e292990936198c8ea824301be0a842f382630b014756434849b0cc614bc2c591ed0b8a4a640298083039609a417e860d1b9a179c0f8858506521124a0a863ea3a3184c8ea91d0a2c70444160486990d2088402982ab10d20884029942522c51b1e17a86c706121d6c3ac87350e9a413411c93e30b6e4fdca0dc84d16d11b1e17a86c70cd9458ea0d860ca15b458c5f94fd1806e01ba796c64521293ba632a90ad21913b267d28fcd1dd23b247968fd100fe09741dd80e702fa1bc2a12c54b27d5508e1949414a2c72c7c6098b7f10e6307a719ce331c32458c7aa542187f64f3a118c27d0461507e2408b8090d3014ca0382ab10d15076333840490d321a4a03860d00a6506e6d38096a833153c31d85310a660b14a0bc1110061504e560847d157921a6a0380530106152c43488d9214202b49fd48698a96501c02980830b8a21a49fd9412a82b0ad415b8030a827014c85080af1b4e183c34b86ab28260d64852832d279e41445a6541389be50464068acb07c62bc2a07c64110d90aee15c82baa81b2b2c578847b15a9502e0c7814a95432a842ec8aa2956b2ad455b52458c824912a04c401279d4fd657884e315cd38ce9fa8e3282bb13dc1fd815c85770aec0185407839e4faaa02c27103e5500e8708dcc82bb13dc26a84b902ba13fc1ec860ca803144c79953ff89ca32829fec2f10d4646fc17553fb86a604649fc53e7a7ce4f4a9fcc87b058a0ad40184b1b963a176458d4b7996f617645bc5247a48e2eea9fbcbd10bb22f329fac20103f638829f9c4e510194fc67228fc903fe3e3a089c4db208e00c408984269a8b13646a253cba796304a9f7c1cf04a14fb65ce83451721436633390d8a7d7045c16353e98c7a0b726b9cd7309354f9e178923f05d52d7e5af8b40a7cb492c5f28bf308f6304a925d24b08fe11f45ed53e3a4f61a843288b669c673dec8b18e32a7c32efc9efc3e317214f4e9e98bb4a7bb1cfc40953db89b224ba9ecc0f901f618fa404c64910114f5e26d8176a7ab41440b753d38d3e2eaa9e8c69702e14f3e26a84a0a1530abc0f090a8a79b0a148b853cb87c62f929e4c40909754f1e2dd90bca78b16ec2679068a347073c2a94fff9ffe468a975d2eb08594f0e9e0847f08e630ea9e0cc2d08f231ba9dfcbd508f22f9a634cc6908fe11cc6194c6998d211e461253bd9b8605127b8c52b1129)) (q (ReplayFast.packedGroup 6 0x5092708c05b00ba01847085477830205ec70640d380b6034c12a80a8a3331a148cc51a187de194c8b084e508de4682085c0e702fa042a0b1c4d109b2058a992c047264951d645f847f25d151ce87d84d7090e015c2125471855e0b9aa37c3f3227d51b61ec9464a8d7136c21553e98c5e4fa26edc1ad05ae376aa34c26d043d1b3e3679044875b0eb493d5467807201baa32c2730bdd518e077812aa8c303bc0ab545fa11a0862a2ec3d1096a365aa2dc3d11b2d5166335859ca8af125428f5455806a01baa29c64f0c9a2c8a080c1010271514616b830e9cd701fc03e8e6a9e8726ec27189b8838b03640e24f419e863d02a27c98312aa07844f8544d8a5e16342a740e5879e0cc4072544b834a479615980550581477e2e891df050a20548f28818a41f483c857855285a3017402f82d0a8931a5412554478b8e092a0fbc27103ed511609a814a891b1a9c24651d1a82a00c408682c08d970fbc23986ca89730acc8e88b1a867318e425d84b906724d0a3abc7570d45510e34284d51a2d51061e883a2a87f18f43188464a87b048c6c2538f85664e3aa1dc705102937ee8ef91771bf54e0e29587010e0e4e0c29e543980b234a2a0fc473283e19caa1bc5bf19dd50d60b48162a86743740fa4023830a10d40114f9787923e5aa18c3bd08723e5aa17c3c306420da2a16c0e902f6055a90dc4d32435443e88781ea920f0abc48343f581ce0fd4221542b81e2039c20a518b81a2065c8c5806e8a2b132c23e8514a8530ab434e5427887a33eaa12c2af05994e0e9c181bf0412092aa10c5c70d5a0a6c305541f8fde1e247bf526f8ba2477c29485b91022204c40a87b90eaa1b24937541d84fe16f4986541b8c9619bc3f69411a09a477a9ffc28523894fee846821ea7ef1aa418951e1807a4782145c3bd0515123632f848c8b4b16cc2d2538589b64e129c1c5b327054fd635788ac916f16cc45b4d558d4e35526f7c0cd1bdd37ce2688df290d3135443451c38b92470a493c4d3124d4fb6330904a8d7f017435f4f9b82f63e6a9f3c6af1b491de603e8778a37b01748de53e382fa008a9f0c38b007601ba67dc28b070a42443b28011000633ea83ac07d20e94f5602590cca7a7190c35d50c3829e430a9e5c4c90d651236246867aa683133c9a053c9823e4e9a9dfc05706b14ec60df8540a74f125491251dda3ba18229d2c5b50b7633e29b2c251049e0a4c10f535f89c6432299cc0c1018617ba1c0c3811cb94cbe15d941ca64b037404b52f58a620d4c2a652cd8652153292ec5550a9e14c41ac4b5f898e4b322a1cbdf0bb22f82176c0b724b90a5626f851e837b06441804113899e4cba010c11316bd005e00b85c505da073c1279125052a150c0de802115430d549fd454389b6171417681cf002e2a8414a85431ae6495a903c4cd240d470e29981c90a9d181e97a93ff198d06f62e2824f052a181c0de92568c0f1714127808704a2150c3038d7323861a6a969c5331ae54a8e201833a852b171412782510aa60a54299821ea533199c9af5257849e094414a821ea2c7074c8b151d1835a43628cbc2b31b95440e10582329f674efc239847f17ad37ce27888b89bcb3dcc75382291f650bfe839814485cb0bfc17282909b8f046441c4dbf84460c226ddc35307fa10aa310c6210d451016331840495432a84298854e9aff133c2668c849ae717148814d2981124742176c2ed002e334e08b817698d7137c45c42a1815602dc1504aa18a9e155431d935b06b121a60af93c88bcf098410d45dd818a17721d6d1671be50bb66bf92a3232e136426d84d509861a5c00b85c5075a4f942f386131542152ca069317022e09a417a816f05fa48d45af814f19a64e9c5df8ce319ce0abc29685d905d9179e2e29246875b171495188691afe465c26c84db09aa005c6f29317279631ac2f38d7304fa34a46e3854b075934a626c84c325b64f2a1d6cd291b7e0eb46dd52478b16184a6f2c5c52546439434b92d29aff4a8c8cb80170b8a4a6499284db09b24f942618aa1281a4c5c6f28d7e954346ac3fc87290c821b644068aa10a162bb492382f124ad4c9626a84d909b6130c99293cb262e31ac2f38d7304fa35fe17a830920d21d6c322861b1afe34a43a68b9d04520b9a992c6970db24b4e2e5860ea55f3efc74e822d1ed53e4e02c854c99a731246698a7118f62d5c1a281e11f254a8e26a9197002e446c8cf8117056e4f5288dc0c122354a5e3e88de0a4cb369c3ff510785ea45b22eec0b305410b9688385dd044a0b928cbc6ad002e1714932869b0d5a465a0d7c1af0439465e0b98177232e0c4a932c4d50d5a005c8cf8117056e05bc1899219831241428eacca1072e32ea8e8c32b0061468e8d18b8708fe2e528d1c47d283d440e00e802f2545414e52881e118fd008e073812a802f008c82981cf00a2020c00b8097015e02cc9d150538046414c0b682c6a15b09ac10f50538b8a1ab410681e30d35413e2d182129f8b00ac8818dcc815b0cdc1d14023804602b479ac4db024621dc2154c6b95e20bd479a411398d612040894ec99d9223d279acc7518a6321466385c3267108c617a82309d9350749b24d7387c62b2a6b6c2f5265934567218fc503fe3e2a056c20d0b8a02b40f18d4496f302bc9d840fb881603ec1604b1b826a43646b682eb84de07ca056c2eb1a2a) (q (ReplayFast.packedGroup 6 0x409228dc4d709261a9c28d554f8c5a18ec3199504aa9b1aa4a92554ba36a1502698c4cd069a11f46985549823e53c233dc4cd0b7e1aea244c65f091219eaaa3c5c7141d551632d83670a52550e0f085609b0707cc85785330a9d1456272917a8887197493690df236e09c482d410987de193423e84cb0cda14543f787ed0f121e44a588f7f08860fd4021817d0212036437b8d82a57f132c95f42898d4a0a22aa0c4811a7134ee3228d3aaa7f194c8e291670d4554f635784d90a4954ee08c814caa73125485f4de39bc619ba965c4cf259554de2de9250a66f11fc99b52dd8cba19fa2afc5290abd3e7e0f08f9e90c311fc43047bd8d0a0fec96e87bca9bf1ab4a6f4fb58b1a4602754cfb51d5208947e55535aa6a33dc2ec8cf8aa6b173c2e88cf4aa6716cc2e08ab6aa6353d48e848598a5a2162938c6430c8a30a28ecc52924e250ec8ec519380fe464aa51c057294554be278851ca80350047f1552d8b2254aa8dec2df05c209bc8de552b8b8a153aa94c265054a02bc6d85527a7d62592a92c2bf0c6219faa91c14f0ba5548699281429d930acc764538ba7163d7aa8fc2af03b154760df884eaa3712e44275519a716213aa8bccbb0916324aa8ad40f0ce634e43fc85070e522c527b4cf690b0150d62379434aa270d341a38c2ea45f133c8bd498d931a334a67dc3bd19f5263626a84d9245d180e30185fd0d3507de2b681f692c326344b182f112c1263617a82f31319508e03494229ca30eac7284a5392d60dca39bca530e6e0d1452155118242044490b550f80ae1f8a39bc34d14a5028624187970e6e44a43898369014a02840cc5111838a44443da417580aa01440ba550d89e614728c8c6ab2321169e2d3913305cd4e7e1599197273d542e35284c0a333171c8cc55099a5a073ca765507839e4fe2a82c96b06ed540e15691b48847073c34c84231b1f363c16255018812101c83354ff8b862b9a974d2e90a8120062e38800a9fb00ac00d81d4a9f729b42958a68a9f3505416254f7869a48329acc63d26b153d68f2884ea6cf0acc08d82c29aa70acc6a950d9826a123c7af81ed109e4364201836f08cd436686c80550096052286cc031021a434a7afc2b321b13a66159852f1d924cf2748c33d22bd3a069b385f8932b0bc44ca42239ebe3a6474082231d21330664d84e51981327e64f8cc4a6ff062c9bf54df85360c4272bcd730716395a033c06729bd1bbe12d86eea9e70fec3248d85085611b419e949aa9e3122c6ae442386a60d5421193f8a9df0adc0888d7aa65716c499554ed8b92154a6a5cd4b0eb953ae1678435219153a610582af05e60b9a9d8c6310c5e048ca3582c5067a4ec2a73c47328694f469e88316a86b0fbc1a684cf08253eb60e6812505893da631d862d05b903de07b94348de3035c3784f5f9ebe3eb41148f689ebf08b41128f5ea9cb1a5c0bb54e3831205ba403c0d9100d538686990eca84f0344a1341f1816207c2a6fc1ad1b9d537623b847d17cd52fe85790ed0b16512a038c38500e146f686e81f282a341cc0a894be8de309648b7400d877a05f41c18439237a003437851bd870605f421c91bc8f4f0ef41be87a6a9b70ca47b254d9896a140297bc3d1096a0e8a334c3c90cd14bbe2bb857d0c7d353e0bf8d4e85730ae497792f6a9af0f2c2ad836aa9ab0344037504f84ba413a8ded1bd06d1534e1be87e8a9a3453c38981c4a22b445403946cf85e21b3aa67c7030ee20db2a66d0930259532e21e836ca993063409c54c785920c1c4804d4f877e353aa62c57102a20dd26e7c32f1b9d17c605880b30be14b16059907280e3035403846f9a58a41ca2f1c25d04261be42f144b187a212c2377c07f0ddd530e217812a8ac715a42b14e53811e05da6b9c37d070a394a1afc44f089218fa0dcc02f037235cc1af54c1877a144c1c183eaa97f007c1ba4d5b81aa0e3c1f58d5b00dd1bc637891bd297b00441b454bb9ee63e3c0fe8e44846f170c11b54b985e2263aa5bd1c514454d36329934ca96b198433e54b385ea25926bbcd77241512b6256945aa5cb0fe497254b187de11cc20a50b18ce242c482249378d5624da486c4c9099a24323d2c3970b6a1e942514d898c8a3622a57c68509a21a6a48dc643123552b6318863b0afd379e2de8de6918f082c46354ab816e02d418054a98cc223c2a53d12505410bee05b80b504560beaa52c02900320d6aa51c42106b90f7e20083dea943173ca0e453f87da188c29f946aa93f171c68b549d8c9a526a85dd49d0d6213fc33090baa93b197c358549ba5d222daa4cc4cd0992330aa4bc24f292b037c04a5301a60227caa49c5b12179524634c8608a91f0d3445b548da26e08aa6fbc0e7030a04aa1fbc5b91bed004e009942e802b0fdc00a548b8a5244c29f0c0d527c1421e2d99086a51308340a25177989e4a24673465990f245dc8dc455f8cb2157a305c1f7246e182a94ec2f1208a0c24104929ca9130bc4834538384ea4e0a0dbc1f1036e0afaa43c44b074d5216137893489630cdc25883a2a9074f64018510385e6440a698cd7d1a61520631f858921ba52023e1c01d0f85520613782d303e1026e027809aa8ff0ad415f547d854651ee2e481cf236d51e62e4854e9fa70e2c7e9532fa65e00c2884c64f28f244248d54861868a133c2df8860815b1004056547983c2) (ReplayFast.packedGroup 6 0x12fe223820d1d42111c25f80a7009641cc058908300c602ac0d681f12a2e159c33282c9019201ec6ed8ec11e9e35c407383c10d7e061479e8d6f1e99376e22384bf009608340d681f106f641cc05890830cca018c05595170ace1dc405382c90192376c1d78ed29bb705f403d80e70d7e0f047a54447809641cc058908300c602ac0d681f12a2e08341bd86650ace1dc42234d6f85a6102480a8b788ee3152c0d2955122dd111e02581ad03e2083422390d302823a92223c1ad009607c483980c90162420c05384bf077a018c05595170ace1994164807b075e3fbc0a087711ade3afc07386bf030a3cec7a382d32902111c2048b788ee30ef40be86bf01ce3b3225fce930e063bc2053c37b014e46cc7d4412da08e556c61140a78ee212fc10b80a7025912fe031804b035a41cc0589083015607c4a8b8771225a152c1bd820d024e556425f80a71bb6097412c8e89075e3e9a6edcddb1fb209547dd44bf835a12fa749c04b035a07c46edc14121a51dc68d98221009606b40f882c906f608340538ddb025b04b43b8813f200d376e6ed825d04b23ca47448fab03ca05047624ddb9bb609547dd8e931e5605040f28ec69bb73f6474d8f3102820794765477186f604b43b840a7809641cc0589083035a07c42ab837b014e04b438187719dca09547764703809606b4aaa81f0825b0dec12e82591dc6376c7d240a7814e028c1648439025a1c0c3b8838306d93ea67dc8fd504ba3ea27dcc25504b23ee2a65c185087a5334a654e7180f60204738515580fa45527a5d029075e3ad273ecf4b075e39f2aadcb790a394cbe1e5836ca363199c23391b10c6a18f480a529984fa0a1457e516b8c861914645501ba08e10aa80bc31b22d5405694c932e8cd301f43344435a02e10f421a9014a02f405c21c901aa2d701841e5916aaab31994aabc2b305bd555609d90d2aaa7022419b953088131a1431f84078812101a8cbc4d902e1101e2038030866f0cdc8cb55518d2255068d9824c825305f40944a5d88e611f452e55178cca06b42bf85352a6140be1de83c1077640baa67c3cb299e04b2a70ca83142e0a0451c511381d2033401e9112a98b0f642805477878217dc1f551ad883a41f2109c1ab04b6084a76ec17b03023b7276bced702f6060476c4ed7a35a3b5a705d4771c2605f47055115a22a04aa0a8d4c50ae200bc0a880b103e51e1603e8784a93b06246674ac188fe11f456041f183e241caa41c0630092520a994c7371fe14a3626789b4a4cf133c4ea521980962e7a407c0c1015e0634407911a9f333e640b751d982de05dc26a9218a353434c17e4f999f3244028b7c2b321a618fc20e87e2a1c701fc12a916ea0bb11b41c1851d09be476277bc433086a3bda82ac18b07a2438c0168a7aa06f46a457a85b719dd3ef62dd86b6912b14a444a4daf94a61622401c8032151189e321908685d31d343d082e90c4e415269ecd3d0fdd18863d4871b0e42205c3104d8b86020994946490f87f2243a69ec789227118863109462998713344fa4caba09a41ba654cfbf0bee3fa2231c40108c5327e4d284cb1355325e5f685d917dd216e19c85528e331d34483460da4ce303a231c4a1080222e4291846289c318c431b863d27f5110607f94c886c70ad4034cc97092a122c24b806906e602e408e871906c634f4236844106ee0f5c2708c350c921d1c651860d07ca32a23a3c34729351386324837707ae11b41f184e110b630f2270c60d242a30dc55f905d147911066618ca71876138caa0436388da10341b184e12a2e110467344e1874e0dcc1ea8d2b08da0d8c3a384e119551c662368363193e1c6423684e31a711c6622084e187c630fa220c4e107e6194c22087191b15327e1d3837307aa34ac2368363193e339c65587478c0e194c3a34c9f88da0d8c6d78c9f194d36be2368d3d17ee13242da8ba105e2503a69ec46d19870d8c64fc64d07e613a469e474787e61d1ca374c97993e122c1b983a707aa34ac24b846d192e34e4624460d8c7618c499e858b0b0253843064c97993e122c1b983a707aa34ac0628377092e125423683e3192e331c6958cc3206e36bc9948cc49b5f330c2c58fbd1b5d40de65f955329393ef681b85a3043e3ef264fc48b06e60e9c1ea8d2b06ee125c24a8c3308da0f9464f8c3307c65554aa8801713c5555619e92e72aa70d1c65f411d821e04740185551997e181c64b949d198548c60bd9230a69716f49a552cb8b7e4b2a42cc65110b14afe23892bea9970f24a65400d81b20032a69c17d0259530606c94c0a20716dc881546f899251ba069c07f01a5006e015801aa5bb1aa496e4d218d5e34828ccc6ad233151ce1de94d2a6b304949ac50cb847e432a37cc0e10df144b602581a485cb44b41725455819651527cbc4331f2d34ae2698d2a9cd701ec73553e787f251ca880c18722014f1e32593c6a7ab018c9ea48358c8a20d2314c6450c51495e2e39256a6e316cc9b8537b8b664dea8a0c5bf22814c162d89304a5af16cc96b4c73892a4f9a00dc01b18e54f5e08c93d6a6eb16fc9ba546385e20ba2987c531261d31061948333085530ce61984e518814dfe25a937ea19b01548665231819a0662812c18128c5395e029832b06b537760c48ddc861b0c3434d4e4f8c5e48c26b9ce4f070635ca727ce5707120e3c7274e579cae)))) (q (q (ReplayFast.packedGroup 6 0x494c6254e758b8216cc563410f821e46e2734d0d126de434a733c6c90b724e0c2fc47c1850a290a087c10f0f8139961f792d69cc74d4c6134e6181b6449a72cc34d099e0bc48434e5180564df2714c2f305e22aa2703c5bb0b7e3162153c0df054d3796618834d18b5376e2458d849b7f0a045064d71850a3a026b7c34d17a935460328121282d350e0f693b89a6339447034c7387de34ea620c1cf0b9224925cfc6af062d2bbe26f8d2095d736743f6449f893e0b1256cc1231a3a18f4a3541a18246347431e842683372b64162409f8342027c0cd4ad98c7a4892566c4d31a852a460a78a8c92af0ef41b443a3893a0e8a24fc63d0855005624f801491d70bd46df90449143048c1cd487d8b6a450a21ac4351df520b63279142904f42fc31e8d1c903f19b43f2d2cb0fdd1be62e493da8d7f16fc69846078b7e522a20fc17f033101960328117105910762d9938c881708047144363886a3be205dc11f107101a637c86bf21720adc31e840b023e0b1c034842b00b200c46dd8b9e80d302ec37c8577091611b408f90b90c7a4e9c20e8631104e18ec869840b058e1a6426184db09a6107c2a681d5003e01a438184f7254a20241b190bd0c0e40221b1c2f312be25d44a2910912dd02ee37c90b90c7a047c1638363017610aa1b1c0590a962e7a05dc11f058e15dc05d90d32172122c220871f0d2e0c5a05dc11f217218f415b840b058e02eca1c911d085502ee205811f21a60b1c85c863d0c62209c05d85a10d7e0adc31d83630fca16742cc86010b111f962a5833b20cd02ee05d831108561ab43b8c54b0b390d8e2bb811f21720d8c88e8c408df31afc2bb848b217218c441382b70816047c16381cd039e00c437c8c410ee2537c3d3c59d1fcd1dc634b90d3058e110418b871f86f6050a37cc11f058e1dc412193d7039e42e431888270aee1afc37c871f28420adc20581cd19da0dec8698703246a122c23681bf060e050ca6481390a460c4c0bc869720360cf43d395351daa3af478e91131ea51e9e33987ef0f7215044ab4771823e15dc24590b921a60c5c18786950882050c106826b04991c7e35f871f0ee202bc05993a30bdd1dc608f90d3058e42e431888270aee073c37c848b226a1dc422081428ee31c0ca6f85e88e3f0a4c139830e8e0718ec31886370c7a16149b694ac8df335842ce46bf8aee42e431888270c7618dc31e811f21a6102c01480b7045601a449a8595224a44dc2ce85848aef047c16390b90c7a15dc213457d80b22e7a2bdc2f312c915de34b831706f60532135c26b09c111960628304883b31cc85c863d023e1194a35841d07c6263a2bad1f51cb112fe1f183e7171d119620e90b90c62209c9ef811f058e434c23281cf067a12fc5808b890c9e37d45c644bf87c61072232c11f058e0164869881f21720adc20584650aea00c48eb84be8aeb0d4c2238998897f22840184465823e0b1c20580591aa1111e08f90d309b643040b881771b86548220ec40b083a0cf408f82c7037e42e415b88eb21a6207c02c803106a62edc2df8631104e2efc2a087010fea46aa20ec11f217218f4a35899688170ad485c439b89b610b21b8d3d9083a43321b6cacd15b211cc5674365a0123fe41e48ff91e723bcca138e4485a70124839422389a2135c20541f9a6ce41ca0f8c49b02a3308c80241298382043e38f9102820333342718cde80c70ca40268063025207c408081ed20e602ac098803082030134194812903e20d640878373027604fc061813901fe0404213869325dd043e37c812903e201340a880a700c60dc408741f186524eec1ba845f08ae031409d813503f24cc486e869329e104a61948151014e04a437c81f106ca4eec54883751d2a031406181f926620fe424590c108ca0c1432f950d0f861ff48e18f411bca2bac578941b15dd07c609486f9009a05440538063258a043e19483590afa15ec1b983f9091607c408787e521ba00c4694808701060924111922b10f907c61ac8d5d0d3246dc1ad4129809a41cc1949223009a018c05580b305760dd41b982df03da15dc8749014814f012c0d6907303e202c484180a70cca02ac03190d3056604ecaac953121d225aa053c1ad009607c483980b121061c0c169804b20e6018c0d6837b0166029c1cd80ab03e202c4841857505664054332840916f218fc82381290ada06fc8698141290641dc18b851d0d2a153409690391866138c9769375184d0b4e02590730fa25562096d02d06fa40c2094c37b009641cc05980a7073602c484185750ada06b40f8846d0cca02ac03182b30812405431f90790259029e0d6804b03e241cc05890830cca155c06480b3015e02ac1bd820d00c6545c2b380a70ee2111c2368703236204a4030838306da12fc35f8eeb1db639942fb807b1a9e3bf42808ef505a6102235fc3830f4e0ebc8b48e631cc21dfc2899476897f39a41d78efe86db0ef41c182c9001a10e4a65836d22d21dfc35f84bf1cf91afe236850309fe39ec1d78f44897f51dc79783af1ce904a6031804b20e602c484180ab035a07c4a8b84470e0608341bd86650ace1dc405382c9019212fc7338e791d6a3a5c758805d02fa144c1e0838928ee1dfc3be914f078a002c09444bf809608340d681f106f641cc05890830cca018c05595170ace1dc41d78fea888f111c25f81411fed) (ReplayFast.packedGroup 6 0x346e26c86ab022e05c40a7884d0e9e1c843f888190ce6435c236829496bf0a1c17e83f70c9e2e245c08b5f1cf6207a5afc4d90d56193c5c68b4d152e4b245114b4d8b8e22266e6869a87ef0a1c5948b0107ee222459393f321822c8a444cb0107ee221e3558f4687ef2c3c5968b210c823962143c28707ee27123f2c14f10221d3442647a7a09a461486484df0bae213238cc4e3231d0fde14387a702462e441fb84db18b6319c2dc8643166219542ea83fb28d605dc0b88e57029e34ac42684df24fd1bbe971874b09be175e0a7921a8bab048c62490c1203613146298527892a3fb21fbc2f100d22f92143c7a700d2175414387a70a4e26f44e1811f08da36141fb8f4310190fde26b9225085a18f419e864f236a0fda293c5d50c9e0a1c3f285270cda1fe439489c324e6268c8d386ee8bab25ec143c2870f4e149c3f2812316be193c26d87190cd90a1e3d385270fca2d342ea8b2f0b7201a414345d58246136c236943d1aba3fb481f42878ce61fe439490e50bae175469c8b0f1112221c80a9515238a05fc14387ba969b048c26d8b2923561c663f7871902e11f964c78b8f0f4e2c043278b891a3611b492d8b8c8a4f1e9c29380691d61149e3d387e50246149c1788b4d16bf11b47d34b4d969a01a45f14b4d8246136c3398d3924b61fb426f904d169a311c1fd8d2b28d6395c0bb4b4da6be13a46278df11875149e3d387e5169a048c3278689171e346c236867316be1fbc5c287b907f64ec4a35833d0b0e14ec5c585270c4a19cc3f687430c9e439469c82cd0b96137c0eb8d2b0b120e9c1f38df1170d346e09184db03420e6c0df8fb896bf19cc3f6904d1a724d7c2748b871be22e0a5a6c0691ea51f963d38b0105e201a458747bf986237945af47a7a4e21e9c3df87e518b6319c5988b91138a30c42dc87e10e4221340a784d516991f9668d89b50f4e346c3df87e520ce11b49388473137a42046f992751a4630f26f9c5b91be61c843f04df388fa21340a78f451be626ea840c46d00422c8c691c4d11a45419e2368b81234611cc2688b831a4737cc2788bcb08c6148c19884688fcb26f43f289b48ddf0abc32490e50ce2348c3f787ed0ff234dc0bf874d0e861ca41e69471059a471406b86ee9a371e9c26a8d1b08da045c0bb820d0299346e68d87a70f7e419c26a86730fde1fb43a6904d0fca2c8442690c9029e137c25d863d233d3afe33990e51a720abc69187ef0ff20f3488b874d0e522134a38830904ba035c3bc4d1b9d7e1e9a3dfc7bf138a1efc4bd8eb10f4e26d44de8c2508da3d1423e89bb09a21abc68d47bf8f7e4202843c46d2a79420662d8c310b3a0d5c1a68ff09ccf173c43c8e671029419e62c925b18ad3afe5c48b811d7e11b423991a32a5e2e0a75fcb01184b193c40f47a7984a271461287a71d7e11b44da8f4524aa26ec3578d0f062e36c427a851c9d7f30944bd8d218c9e26d440f89bc984b1e9c9388d21184a30c462d8c671662312432a85b907e2131c8bd84e318a61abc75f4c259a421e9c84090670c9e30943365067a4e22cbc594906725014206236811727d605340a3837b22024f42690c68b0d121efc6188c5b18ce2cc462483f11a4220443dc8789069a150420b81bf020e0b1a690c65510f231923dfd1ab0fda1d0c3d387bf20f2193c57782af059e049c900846d1a42308ca1f919e95df11b457791a2a0f311b40108aef95de20323dfd1ab0fda413483c87bf0c9e46ac3f6904d0fca30bc43c8c2c8fcb1f948d5507998b2192443c8c568f4f0bf43d3506b85020c22833cb21098e2c92612c7f10fde49c470386bb099e4f2c612504797020bc45ea47bf96421efc5975039822e3fb280dcc490f6630fa7a2cf451369405659891ff161d3fb626c8cff02e2083488081449fd7423410e4fd98c8644c27eac4cd211d3eee02c8ec09f730cf41fb4fab823e434a7d4c4cd137510ae215849f07fe0ff40e681c700613ac6a5c8eb116d938667028e2f04523862704ce0907560e9474f4e099fda0ebc7514d319a620e941d78e089f4f136c213842d07fa0d6c02981768dff136c09181a10736489402c88c28b9b082c2e6932b0dfe4d2a7a9cb8905e22f727a6c20b0d9d38a67148b6d05ea2a5a6d7c6390c7a36ba7a5c18902e13d1e26d95390232125428f810502e13d164e28473136d1c7606f809886e3070491c827d0e390196032837088130194204440780ca101a79ec06520293cee032955280d301940344f3180ca433208ec065023937760328ddc9e5f0194a984f2b80ca541a211c06508453ca603290d89d33019474c4f1d80ca53e277fc0652a013bf603295089df7019490b4ef980ca4e8277ac0652a213bc6032939e9b9f01946e74eed80ca50e2775c06523d934b60328d2c9dcb01948e84ee380ca5062694c0651a513b6e03291629d9301947644ed580ca5052550c06515413b4e03293f88577019415d4d2580ca34923ebc0650fad3b3603290aa9d9701948404ec780ca419a762c06520d5031e03280c6806301940184ec180ca411a75fc5bf1bca13643bd846d0a4900ce0198a469d7b16cc2dc8c629d6b52cc4d14eb185e2268a74dd4e717ad3a5e26589ba8f7f1a2c1a6881f0c3a187c3df92329d2b09a44de4e938566294a744c4cf069a1afc30e861f0f7e483273ec499240539ee8d18b909cf3)) (q (ReplayFast.packedGroup 6 0x48b44c94b6f8d1651d430f915695574a4455582f316dd4a4617a82f115311076295841c95434534550441d87de50a420e4b7ba5022adc1798b7aa5030bd41788aa29ccb3994990881f1349399629c868b05ea25a490f8e6512cd49fe4d882f512e149d61a2934124163262939c81f132149a65cc82f117dd49765cd82f117e136be3178daea4ab0bc44ce52538cc618ec9298ed4a3af31d4a07506b9f5a4dda81fd06b23ad2cfe85e882d207d103e320852b1bea103c34e4ad397e22cfc6488ad320f22e6a929c36f0b1148ce92193c2a437508c77c4b47a4b62d1a90cc4cd16b1485e4088878a0d7490c8f64b4792e241ac4d849e9899227a24a4c6410d66450c39e861d0c9a193c29d8b46928b25144a4520da7ba21e24ccc99905e226b2901c4cf099a2942866c12315b251ac0e990cc85571764872424384860aaa900c14b236253228ffc6af0a4947d626789cea3db133c4e84d7d899e35f28ebc4cf13a547464e984cb13e946d659c8473168d46c60a680f50295469608f82c49d3b3f841d58e9c9567133c5cb4a9f953e2aca8ccc4cf139934869558d20998333042719268a27f0fc489f4b5b899a4eb24b7c96f05e6266a59dcb5b08fa2cea8c8d49d031205860b082c0a31f0bcc5ba401b80363b1a8bbc4cf162145ce26684cf166d45be4078313032211aa090c2bf058e048476a4d519aa20b1257fcd511daa0b02543c191031a11a2542ca8705ea0bc45424a8795fe0bcc5435163899e2692282c68b0a0944de33887f90e524394958830893f354cc4fc8c14a2634b1c97e512d899a260a893c4cd13e5444e267897ca1bf133c4a750d9805a3b9272cce590495435e26b9548a19b072c76041a189b6048c6dd81a1084e0ffc76350c38b8616d456350b98cd615ea855c6b7209a43242858792a11b39d456185b718ad421e26489ea96fb13244f24ae9899a2ba255cc4cd176d2a9655c82f105ea2a9255ccab905e62df2840d33906092516179894498db11e423f8c6c953f0bc417a8a9ea0f3082c85850679df6160252ec1b514b9411e0f682dca03714bc86f8329261540561fc852f11e93f567608424880f101c2504fb9899a133c63f4fa7899e13346414f479d823d1a7b4c5c927dd29760f982630495293652e8a4c9ea7440c146878c9e5704747954f47823a4e9a7a1c5550a9e497431d80571af52e4e5c9847717293afea6e8bf708e62fa274bcaed08fa4cd273dd291139539e626689f09cb34a7c1264df380d2126a5bbc1cb1e5d25b617a896c95672acc1798b769b0300bc00f81d49afb13244e44d5d815e4daa69bc33d1efd34869d48c7c949b293423b8a509a3f00740e682c5009e495a68dc2f5153930cea8c82c096bf30dc2398c28969b1aaca4849b9a7962722487d3e7090e0d6c487410989ca0422465c27d23892326332826504ce3da23f2c4071de11efe2de828129111bbe93d92d90611100e2018ef88bab3a5c4da453f899226e21a7c4cd189d0d0e19e81bf15b10a1e2bd89c5050e0d3c2bd8c5b16622e441a18c530d5a0abc32185d51862319429f8c4923323f54565453f8baa30c4632852b0b66048c15786430caa13149af84e3211e20443ab8acb0f72171c507853f0c6e347a2eac2af0baa312434284d523a631944398aca8bab190c32a84e307e21d5c2958c6486870d0c1a7c57b138a15ec3df8c5317ca2e4462d86431662232461885bf0246136c5f28b9105e22cc41a785d50dde141c0b887e52191232632184cb0b7e0d3e17886550e32145435b917b189230fc8c284df069d1efe2bd8c5b050e16fc32187bf08da27143558b9117ca0bc4598865509b20a542678f4718610a5614a917a8f7f15ec4e282870d5615ec5f28b91166231947a38c5b0b660bc4157864318621efc624868524262b2c267908e8af72324034857a8df7121c487457b850e232417786fb136a26f44c788cb099e16fc92891910af51bee37d82ef1a41232617782871d6223244bd8b4d16be268c4dd91ff0a1620325afceb10ce634e44c787ed0f4e3d0a5a6cb4d09ae1aac23692010a3d2d3669c84df15dd2c8626b945695df125435584d70a3d232617788c891974af44da48c99d6226f42df928d24a122e68c691728df70bbc4bd44e78b7e49421fbd1a520490d0e5cf8d0f1b6206449fa42ef85de01a414382ef068611b408b82c71ac248640a64343850e0bbc1a183f7055e445c0938117058e358490c814287ef0fdc5c48b811d122e1a1fbc2ef050e0fdc3568f4687ef0bbc1a183f7210e0abc88b8127022e0b1c38f8b9e87ef2bbc69c84df27e90d0e1778b290c922c8483c881e85df0fdc177834309ce1bec45c8bdb27e643045eb48b98c9e22e446588c8920f30cc27184e91869232e236811907360cf4860880d23fe37d4285917691930abc26d86710fde1d3486194629173312c9f992f28df7139c1a182ef05e22f6c09193f31f4e122c5eb44e7850e221c1774343850e0bbc4438b8727e643045c142ef87ee2d7c5a68d1b05de0d0a1a7c4d5120e22e21a1c6411b0216fc08986ba85df0abc32786890d16411c17888cb11924f945ed8d370cda445c9f984df09c6139c3f787ed17ae2f643a687890e86135445c942b059a053c17781ab02561bec6be8343069d346e6148f5317ba39e475f4b4d96be0a1c17e83f71a3613643558b4d1c51) (q (ReplayFast.packedGroup 6 0x25b48a1490d892a1bfa1a1d325277903ce32783431e6a141443e864f0cde0d0c79a8505023e108c3fc872901e62d1c66148bfa0422432079c10901e6162c89b4505823e22fa24fcbeb17450d0e1a1811f0a0a193c24f92e110f9127e32785b329364e5c416833d037e130c24f4aad8c8210a49cb45058c9e19bc3f6904d155a276c8b089ee8687193c084834318221414952860d1059141660881090c9e0d0c5fc8ca30a0a16d4a074bf98c9e19bc3f7874d17f2548c5464c118c9e042426d914d023e19bc3f787b90cd60bc41438c1108562fe419e8df5174530467b88a9e97f3136c8a6811f0c9e19bc3f6904d08560cf46fa8beba2c22eda5f3c66b138e11e47a24b6fa07e20b24f1c64f0cde1fc432085b5279620b426689e296bf31c423c8c2e935f390472385a31c5d2696327866f0fea1c144e7894f134a26ba574c4cf15a526964e389cf06ce26d2128c20d193a09424b1cc6d16bd20ae4158ca3090230da415c47922c2312a306cab920f22ba2084c1090c1a258c41589a4934f2fc41f28bd4934b193c33787ef0f12269c4d29341134520ae24a84d7023e48946dd83ff26b220ac7638ed292971fd4382894a967f52c419e8107167e53b249bc11f244a18d449b49af8a5a550a4a5c94b10b226ba4d6c52b0f7207648dc82ad270d258e4b181091359258e327852b0b66417c0df866f0fde258c084864116de0b1415681d917ce269a5b7c109134e193c4b18107021219bc3f7878922c652c45b74be787de2dbe2d991631322450a4b1c60d0212125408f84d7085a193c74d4933838e373a306d0410212193c33687f70c1a24cc64f8b6f134e2f9c8a185b712c52f9e4d289ab257e3ad25b7c1090c9e4104336860d1266327c3fa870516de48b45f3949317fd2f9e0e7933d17f621645194b6f8c1a04243278933193e21f40e78c9f208219b43f7878916de35ec31d89911a6e53b25b7cc9f208219b43f78789020e52c44c84b3f8c7635ea499c11f25be16d459f88bf92c2108e2119125039e21ec6bd8dbb06aa3b52306c64f2082304433687ef0f7218345eb8bf9117e2f9a306c1091822327c32790410cda1fb43c887ef0f122dbc59f85b30c1a2f744998bea96df193c820866d16de1fba608c64f0212303608f8ebf208230346084ebfa5e22b3474dc33d1bea26b2608c5b5167d30365568c05981a0f8c5ee4aad8cda1fbc3dc8f711d61230e2da8961228510a6a8184138a561ee40ec88b707da10a2084c64f0212230c2098c110b6a133c8a145198d0a136400b85c9039e35ec34d80911e3a3b8c8d7863d0a320cac9e748c38c9e30142068fb30cda1fbc3dc8789081a4b5c45f8e9a907313640bb80912a721254461839a8827042426c864f0cd61a2c33787ef0f1220e417f8c111f66005c08b817702e2370c106814508263afc5ff8aad294228ca75fc7ef0f122fd69a08e2888271364a778d7b01223bf431e8637056a0cf4694917d082614649e78bf498230bfc3358fb3002e496c5f842ff89b2046424a81710736370c1aa932305fd20e6327866f0fde1e843dc810910722dbe7d9878916de4b5a602c1090c9e19bc3f787b90f4220e49638bea90731364a9c8119092a20e41f681710736053c19e88b720ae3012084cc111d7e04245f48bf70c9e19b43f7878926822f6a084c1091b3b19ac96c4ab1a31e2ac2084cc110212367296bcbeb17f24d045ee4b6f8f121ee49638b6f1d354b1e7b88bd49b3b193c75f8be9103e30325b8cb7105e62ab2084cc111d7e36745f5810917f13676327866d0fde1fb46ce92cb17cd3046820866b25ae2f6c963801707ca3042963d2c718194b5e33592d725b3005c9aa52d78c9e19b43f787a109b604641f18bd717ba1394a79946f17b14b1e3278343a72e0d0c6fa49d7a796275a8d2c2ad234917ae34284d10bd5285650a88eb1451321e2df8c86a58b14bc9724f359e6a45341a98edaa43f0f9c5ca50b1903e497242cc1e110b12e5e1a98ed4953316d45cb82f1105913860ff8fbe863f437c0e0921e808b138412540158c9e526c33887ef0c8214ac0ec831f103e19c43f7910b1a22193ca4d9397008a14ac2d98aab105a005490181c1153139e62668c8085572dec8a1420f953e450a079c2ab1cf1005633887ed0e861fbc3a6864f0c820abc54690b1041e547c16880f300290b2e1f7864f05954af62da882c9dc744942e4854f0c763b8a54dcdeb281e0bc454d5245899a20b22b0c2f512cd0b2e296924506ce158416584449dc74d6c77151ada79626024bbc2f112ed257e17a895e9e57170c551487b90f63bf4a76863b1f59155689285c925ea470c2aa83551e55232613188c8a2d71254a9d4e8988fa3a22866c6ab0c1d036e06d9476837306b40dc4d43853652fa67dc0d119f52a86550914d219906868a681a08a6f14dc6a14e7189b239f2196c32d23591a4e03e8e70888319048b543db85aa1102127c25107b6093a023c693008e01240bb52b18ca653aa794c6631e511ace32186b2a277016c89d44438b1a110a6c1c2631b05201e0bf8806837300740dc50bb832242ea3d2c4c90f492c6e1598b1a95832b04a0652ab899e4dc28a0c4cf2281108e89284229dfb449477e4edb9db604825a2c4cd16892b06a098ac109022b3a73dce7b08fa11dc4e3457b8cd614e45b7857aa53f25c4179899ca45b) (ReplayFast.packedGroup 6 0xbbc41684cd18fa230c17d41558596193c158815483070784664415585e22edc1f18b8880870fc489c920b26660e5c251804301d2060c0aa42ef8b6a133c41642cb8c9e0db42da82cb25be258485e42cb8b6a03cc32790c10cda1fbc16590bd05de13345f442cb86da0b2c3358017154a0f94714436d86da4b7c32781c306da26ac214c3e31d610db607982cb0c9e19ac86081cf022e0b1431d866d29da1fbc19e84130f120db49058c0307c62f62209c1cf022e0b1431b85c909aa1a6c00b86b086db2fa41f18bd485df190426786ba8597193c16592df03860b2c07989990c9e19b43f79397037e49cc24584128597193c60282b18cd61d1c17741c38b6a42f2084c11719fe20c40b840f38b6a042407981c308da0b2c1a182b106da10a45b7896d105910a617a856108e625a21b6c46d023e361421485b506d910a617a94b308f225a21b6c64f0cde1fc4320882d0a7e11e44eb42cb838603cc32781090cde1fbc3a682cb06da3a5c17a91e3105a133c5c942cb856203cc236811f1b0a068428289e28563070c079846d0c9e042433787ef059610a41a182b1083a259c8cc42b18f720ac21a1c4d9022e33fc1a181708853047c5a384d725d50b2e95282cb1a420db49ce8a4c859711b4327866f0fde190408f82cb1f2a14ac214905e859711b432782cb0b4a209a0e1c0f312e611fc0e1846d0d3a24dc18f866b1e8925ce07981c308da1a7449b831f17cd24de08b919719fe20c66e192888d3b0c7c2bdc66b18450c7e08f8422838703cc236864f021219bc3f787b9038633b418f857b0d3a0ac4327866f0fda41349a789d28d3b047c0cd8b470b4b06fc6fc457b863e070c079864f021219bc3f6904d0fde1d3408b890d232e053c546834108e64d3c5d44341a69e2e6a18fc0f308da193c18f84c3068216947ca434181e60c7c34581c308da193c084866f0ff21ca408b82cb1bea0cf41cd8a4d234e41220e1c22101e611b408485c70af617ac41589371afa070c17892bc8387193c33787ef0f72070c158c473291e276a0e1c64f0cde1fbc88587ed0c8216d441889c7139a253c4e4852b1bea417c0e183f3072e0d04158869c905717ac81c457b81e611b4327831f098615ec97085a5a54237d408f93988af703cc18f84cf0d0e11b432781090cde1fe439487ef0e9a045c165852b1bea417c19e81bf07364a745c9431f81e611b4327866f0fde0c7c7ca85b30a56417c0df8e7b0827190408f91a508250c7e079846d0c9e042433787ef0f72045c16585b30a5637d48a1833d05e20e6ca7b8b928597193c33787ed209a20aa079c1090af60b2c079864f0cde1fe4394831f24b635b44ad431fa4b625ca107d25b15a503ce2d2831f0af6083c079896d8d56130c6be868522a51696165857b01e60424327841d0b6a193c33787ef0f12450c6f594b3268225a220ed3350ac2450a18fc57b01e61074165864f2332526c18f9396859715ec07981090b4a0b2c81f864f0cde1fbc3a685c90ff21ca40e7929d0f1225b4306899292db274c1f289b4859704242d281cf0af603cc99e864f0cde1fbc3a685c90ff21ca40e7929d059626922d2c20f083a16942bd80f3207d169626186ab21b6474a20ec57b01e6107455c42b1856216922bdc109041e045c26c81711b8633fc87a80f30cd615ec00b820d028a14643d1896d24b62ba24b6c64f0cde1fbc3c48a9b22862fd45554519802e073ca778d7b012214647718f1d1a5a18c415a8efd1ba6166c19480c126724b422bdc1090c9e19bc3f7874d041e045c26c8171029e2a34079899b254a42e42bd8747156515ee327896d228615ec54f499b8212193c33787ef0e9a083c08b84d902e2053c54680f30cd6266c5be8ab293370424327866f0fde1d34107811709b205c40a78a8d0b6a03cc4b691430cde1fb482687ef0f12266c43c90b11789266e2f590b90af649d24b6c64f0cd62df454c460d839e1832165c64f0cde1fb43c887f50e0a264c4c782cb1335259e4a7939d12cd230e9cb81bf25391076327866f0fda1fbc32085b3105a264420e922c893f1a2c8d3420f81e6193c107849f2542230c950864f0cde1fbc3c4887d039e2644916860d967e3dfa24fc20f01e6193c084866f0ff21ca424f85b5105a480c5f585e18cd6005a24fc49f02121a243458a9b05ea0bc4327866f0fda41348b08a9c893f045c10780f30c9e042433787f90e521fbc3a6866b039e17246bd929d0c76154c19e8017093e4af408983e51f4d127e33787ef0f121a2c25f8b951efe2e82107c0f30212193c24f92a5002a4a844b68e6522850056952864f002a18341074015822e193c33787ef0c8214ac9cb81bf058a0ab400a81d907de4a444169203273a481c567449f81e6193c24f92a10bc22ae64cc92bc8bc316cc9399142893f03cc32781090cde1fbc3a68117093e178455c8a8d029e05c45fcc4c325792ae655c92bc8bc3045c327866f0ff21ca43f7874d0fda16cca4d9397228606fc90182c5055a103c2f08beba34e3e9a2f0c5c7253a0d1c5c045a59a221694685825d0bc1127e08482f10c9e19bc3f6904d093e19ac5bec747050d0bee40f8b9481e70424079864f023e135c24a842d067a37d49d383ff07fa2d1c21184d7085a066c763854b05f640725a3c11f274e18f431a862f09ae125421680bb121a2df4835896da54a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6486491c5059e095406b83cd0ef1066e04380832255058600a81610c9e0ff433787ef03361d342e487f90e52073c94e899c83370ff400a81610c9e19bc3f8819b23da27ec2df92550d65066e18f884113f6066c2df912724aa20b21fec161002a26c21fbc4731a821832177c7b90f1214ec31184168337125426b811f08564e9c0cd83fd039a0d6a0b0c2ef0cd6058420e811719fe43d48cb866b0a3224da0b0c2ef0c9e19bc3f6904d02c2123c1b6d3b5219105860b0864f0cde1fbc3a682ef002a045c8cb814f151a1e244868b99174e539c5e142ef86da00540b0864f0cde1fbc3fc87290e9a19ac17785bb0b92073c94e8017179d0bbe1b685c90c9e058433787f90e521fbc3a6801505de073c94e8bba85df0db42e482ef218200540b0864f0cde1fbc3fc87290f121d3433584cd08f211f40e78413253a03cc5d8436d85de430400a81610c9e19bc3f883f719b632042df84cf06d90fde17790c1085e193c0b0866f0fda1d0c3f7874d044200542148c870b7e11f45e182af151a4114a12911707ee084a214c4cd05de430400a864f085211f423c4429899a0bbc00a81610c9e10a435f940f05e22f0a214d0c10c9e49a485e42ef85de133c214864f0cde1fbc3c48015093e329c239860c893f133c0b0801508fa1724327866f0ff21ca43f787890e9a073c306929d174d10a6327866f0fde1e2417780150852329ca738cda8853193c33787ed209a1afc8b08cae85df193c33787ed209a0054177831f1902458463742ef802a0bbc6408c6f190e10a223cd269228510a6934920686db336c35982f117750bbe8a684db0232193c0b0866f0fda413400a82ef085610a41b6846d217e209c31786350c7a0ffc49944298d16526426687a717750db6a0782f11776193c33787ed209a45845d342ef8b7e32bc8b08cda82c30584177866b083a005417790c117de30544308be082c300540b08c1d07ce303a177c01517fa0bbc607836d05fe2fbc23984cf0ce61fbc3c4860c86db00545fe82ef181e193c60a890d17de0bee239881e85df00540b083e71839058600a864f0cd605848608bef002e30545f0847f103d058600a866b17fa058400b8887182a2fbc9e18c2482c30054607864f08ee2bac3364155841a3882079d1392416041c19e8d8e8087333c0b0401581e600540aa8043028a0db43d1864f228603cc00a804312c2051624784d9022e33fc0b89325028a4404247952e82ab005407990d70086123c327864102aa348c33787f112c20bba0aac6ab091e136408b851f09e23fb2021c0f3002a19ac0aa82fb083a010c327866f0fde1d342e487f90e52073c94e87ed209a4d3c4cf40438c9e055433787ef0e9a03cc17d85c90ff21ca40e7929d002a123c335841d1a46435c3f88641267a010c177c2ef0681010e327866f0fda41343fa87050fde1e843c4868b085249ec2ec89bf13ce11fc0214429939e21644a743418b6a26e217dc64f0cde1fb482687ef0f7203cc00a90d705f633b41a0836d105a2644a47934f13f90db686b903e86830bec00a80f321ae193c0aa866f0fda41343f7874d0f72045c8cb814f151a0d04a47887917890bee0798015091e20ac17d82ef0c9e19bc3f787b908510bee0798015091e20ac35585c721ae193c0aa866f0ff21ca43f6904d13221bba0aac0f3002a0bec335841d02aa458c1b692bc883b073c89285c9091e53bc08b882b1dc64da467f859b1fda18f431b8091235e486c278927885f70db40aa92bd05f6458a1b6c15501e60054247864f083a11e469189911d6211fc33687ef0f120f941b6447988f2073c20e864f0cde4cf44a54479883a0554327915b0f722644214d48f133110760798015091e43d408b8cff01220bec0e794ef1e3a3bf47f6832b17950bee0798015091e20ac0aa91490fde1ee417d8bf1291e305a1b6cbf117c64cdc60442fb8fda41349da934485630d1c6b741c3899226a20aac01521ae03ca00ac0f3002a0ac40aa896103863a5c950882c8387070c2408aed105a130caa441c3aa92130c861882c82ab0ac400a80f30c9e430417d81c30cde1fbc3a6815505de2b3c8f18b9485f72aac23e82cb95620bc468d42b181e60ac416582fb25424af217dcbf92a910b2e158801501e6193c16582fb139611fc4dd42fb88fa2642165c46d023e35ac19e831f1bea2662158c0f3002a193c86081c30cde1fbc3fc874d0e520ac416585c9039e4a748d142cb8c9e19bc3fc87290fda1d0c3f787b902aa16d4416920305de31f45ca91b925365092158c1c305e203cc86091a30029070e00a80f32182492a0aac5b524890056079864f0596055400a896105f64a84177841c802b0b2c0aa80f3218200540e185b505de20b42668acf20f22e520e1c66b05e20bd454e83e7002e2a920aac2cb0ce21fe439487ef0e9a193c0aa82b10b92073c18f929d2542070c214899685630554079864f05620bec95081c285f7047c6ed89e28563055407986710fde193c158927313310ac6245811f155a27bc1f189bc82ab03cc16586710ff21ca43f787890e9a19ac860811702aa17240e784131af64a7431d94ed067a005c15885b523ad0ac6158920b170a0f945d942b1a43e49720aac0f321820b2c33887f90e5205541588ced105a3e9c24f92028563055407990c10596171c33887f90e521fbc3a6864f0b6a) (ReplayFast.packedGroup 6 0xab4a8244658bd211b423284790b9e402c1f484e5136d11e64ef84e508f114562c4948121da18f415f4505987a222c61744cba30e47ba24fc0c5230511969fb819108ca29fa23cc9891386277c500899f13a60abc1f7852d0c8a431a23bc9fd13be274c8e892d4885b51b4a40442394ae29dc96a8a62883b196c28a4413967a29540f08c8c881f26c41e6c3cd07fa281a1b6cc6508e232ec9278ce719f225042368cef24520d2482e82ef19ea2044794836d16d10ff623680690d5242dc867954d220a0fdc1eec3dd187630b42378c4e87ef480468743dd87ba49642388ca687bb493464043cd940e0bae17584970aed0bae85b82eb20f6208c24c86310582041c17f83e5068330ec616888b189d0bae35482eb25ba55342f490070b2e152c882906124bd0bae17589c085f70fbc6cc8d3a85d70bac24c82d1216e0d0416381bf05f60fa46538c8119b616e41a4937324c50d0624c90b7020e0f9417fcce51972222c64842eb8cee1aa42c682eb05fe318c5968c5d2492291a175c84f21a60acc0e5813d06260bac17042ff893227cc1f48a0485f74c6467242ab87d227ca113c6450d6a1c041a4853b0c461dea107c3172a520c4a0e1c4cf276d06567d78fe11fce168c2b68fe882c31a2c1a0414592a6131c4a74109823220e2079cb89174615745e040219b963bec775401b869a2fa200ac0150036261c010801b002a03cc26484cf16a6371c59e40f380360054010866b01e604240a28b608213006c00a8b1d0b7e19248a182f1161503ce00d801500422d2c08480f3167a11cc33987ef0f124d045964109803600545a580210c922d8417d890d1679008600d8015165a0f8c5ae401b832a005400d810902c2008433581452225065600a85b5032a19240e1419580360424010866b028b10740a241098212058400a9113032904260ca84cf032a130c010801b021211b408b817702e219ac87a8519044e05841074227832a058401080150cd6005c8894195802a00840b08195044e0aac2da897d106a25fa113c97d12fe19341fb41c38386450a0cac0210036005433584d9022e04240b8817721ea11b400b851915262a14a0741618042006c00a80f307ba02ec2da925109922602079d0c105fd008600a801b004203cc8898015003600840798161099e2ce20b0c1170036005401080f322ee130c0b8814f0a561a1c324866f20be1fbc3f681bf0e9a0b14156840f28c62c0a079c4c30d0e1a2c32084950176047c216833d121a261445b873d23590086079801b002a05840ca85b5091e008458c82f5130a2a3c4158b63143a173c142930c82c303cc00a85b502c2503c8a18949236a19341a68b3282c300540b08b1905e22c220b0c0f3002a00863248df5069a0082079c01b002a125426b811f085a0cf486b85b5129224340e1402196220bc4581401b802a058401084c322e644b411388bf0232006a010c195079a005433580210ce600540798b1705e22c1a079c01503861fbc3c483cd02c200543358a850b92073c1fe82f1160603cc2098b0487fb36740b043cd832a058400a83cd07bb0c7c15543cd802a04642118a8482c300540b09173225a430408c8b450c9a089c6c28acd08da0cf4a4d9218844f133498341c392ee25e20b0c5b524a2058400a81c3044d0aae4af8978844f260c4c28e8912f9070e0b08015023e070c2458d6b12ee0cf458c86491be9070e00a8977264230320b0c161032b16d49284161802a2a1400a816105e206545818b071d122c220cac117229a136c215833d002a19246fa8b5907c62ca20b0cb19162e3a2458890c116264c8423b949b068e2c3a00ac161032a070c00a864f055619bc3f7874d044e47b405d89e8844f130c08b822706172a440b84227844e133c5cc42ab8992133c60389b11b8e2fba0b0c30b0b86058400a82ab07f90c2e00a816112e20aae32782ab0cde1fbc3c481950386058400a866b022e0514113834308da005c3d18deb15a22b749a08ac6844f43ec17f4195802a089c893819485a3274426589f2844f00540e18117032a130c50984292932006e5508dbb003506560b0801516f60aac327866f0ff21ca43f687430fde1d344168f2b15da0abc5469045284a0b4418583091f3609540d58195044e0f748c942ab82c200545bd864f156e170c8a141c385560f340e143fda4fe20b2155c2ab0c9e070c33787ef0e9a005426c811702e2053c5468bc30386193c33787ef0e9a045c15584d902e2053c5468cff01161cd40b0801508f10aae0e18161002a0aac4fd927f0c9e19bc3fc87290fda1d0c3f7874d22620ff4980849d133a0abc5469045284a0b3c7cd80ef12e2055c4758d6d0e124b0c45c43fda4fe193c1fe42ab8c9e070c33787f90e521fbc3a68161002a045c94082ab17862bcc54690450612053c1139143098605c2155c161002a0aac0e144799546215c51442aba502193c95282ab228610a62678e7885574a9494081170c9e19bc3fc87290fde1d3439a882d29322b346c293d7067a174c236808b25d2053c50a8a8d10ae2a8a0e1c015182a05844fc801502c2193c15581c317de133c40f847317fa051493f83fd8cde1fc435941c3802a058432784950176435c1a181c307f90aae3278c0f099a0aaa1fed27f22850f3632780150cde1fe439487ed0e8641343f7874d133a0abc5469045162a)) (q (ReplayFast.packedGroup 6 0x134428041f1812a07c402283dd200907c602281f103b216742cd8723012a0f7419282b31b920fb494f90d3020e0b4417f82991926489c28a4299882a34ec38a85bd15f21fdc8ed8adc83e30254183866b081d076602282ab0532213c1fb81d90b3a07c20ecc2bf056a18c431b81d922bd0a6614c8045055602540e7859d029a041c8f6835705d64f0c1b68c9285d717a481d822324bd0a6602282ab039e16740e681c705d60fdc14c917506ae2182175c557008a02542ce814d057a46c40c983070cca3cec377950f05d64f0c20742eb9cba3d448189035276640b2155d54d20f64b740e78596808b02542b7884f057e0b1c15a811b061a0114115942305561c0c0fa869c855715bc15f82c70236213c022822b061a508c318863705d6126c2cd86af07010116186856f012a1e8c4e082bf056a18c431b82c70556151c02247a38ade0afc15a8631109e025441182990b421a76a5d89588557167404a8499020e0aac17f456f812a2704186869d0ade0bac24d8b9f1a1e099415280b31a0611da1aed39b06b91a7618681cf06ad0bae236809505d515be1868095060e152ca2c840e861b0c3404a851f13810c362368095061a51648af91ed0f46145694f940e88cb434c159944b027a0b821e6d4c90e3d0c4687690ef06210e060868313062e0994182869d0a2a02d477d430d812a0f32111d02d071639720ecc5c9008b4d940298d01292a245c0588044817b15bc529409583b2025405e882b02a319ac1bd8b9f03e102f604a882b03b2516404a866b06f6029c89a91050b3602c4057830f0d1e02f41824095812a054415f82b5109e076433582990b4252ec0f883f708da0c346208222861b07640a88095058e046c15f82b5109e19ac18382990b4252ec0f88357292a1cdc6878f491d663954a4e806d1e310a665cf830f09364802107c9af1eba385c06c902f070a00e489d91f11f0d02560a8884f03b2516404a8b9f0d5e0a641074223a1be11944a34095909e19ac24d9201061e0c4c34a809482a307641118381061a073c41a8150861b0e0411181cf0e460c3441acb9f1a1e09948ff851d054a13445bc4723a4021afc187430d8446072c0ec866b0b360e048d881d3029a0af461183250e46052c2a28665061a51448e6430d8b3619940e981cb0a8a053415e8c23064a46c439185490a96073c8ba830d1ae6098c15280ab1aba10244838eb9075e40aa1c0c223039e0764335849b070220c6357820e8703088c0e781d90cd6126c687865b021a2e7c13282a501560e040e98ec70166428c0e588310bd20de441a832b245520d62f4857524d640321c0c22303b219ac24d8d0f039e2e7c13282a5015e0e046d844658c9e1e8c4a290bc8703088c0e781d90cd6126c5cf8d0f04ca0a943d1859b03a6196c08680ab1a5a04f415e86af08da072c0df866505c210240eb8b790a42130c1c08945281d0e065cf82752391088e0ec94590326215c0a5814d2362041c15e80551116343c1fb82d705b611943f1838103aa00bc842822323fd0e061fb8b9f28b2064c0e382450dde34242c184c309a20e044b1923318d22d7ca8983f126f50e061c088349117215c0ec945902a319ac0a8486198463aec1d7902c90af0764335849b173e45d4a2c835710833fc441cc3af1d4d20d693590e4906302ac7728d2d0cca20c46e2857f0d224b32418cc410cca232437782a51b8a4702416d0d30566199409d82e09057213c3d3c2c700921d1e839873d816202bc0708305061d02f686982b31b9204ec7274095858e046c15f82b5109e02f435f80af012a4d92391c56f017f25ac05f8a528ddf0acc749896b017d1afe0a5880f01790c360e782b30cca372416e8265061a0a9426e80ab1dfd1ace776832b03960d722b0c6a9220a158234ec273210119a647188ef1116239a32dc2c10c470f6c0a1460d87160e147ce45d5806e00d472f45d39c06033c2e9415d82ba28f22e9ce0f1c2a389c3348e2a8b4b03440cf45a385ca0c422bbc05700b20b1a2b0d54d0abb0504163451f9c8a0e2c7f84519996213a466644cb89964652282c38f070638fa23cd03b0bee3f5a23bce45070a3fe208ec11d05811196a36851c83b3076423285b108462e7c13a89e10b9e194c6d1447584162b52232c42314110a668af85c9039e0a64680933126c9108e5cf86af27da1264a92837b07ed07660ec8c2309360bdc2118c3f18a6173c272900720064ce41ec84fe88470f9417bcc6707c633a20ecc6a903b2553496e85e9220a0bdc67090071c8e26ec1c683871fe64eec7fd42f78d52076485a86310582041c96e85e905ee16c41f485d52442375c18b82750bf21f6c35d89b71b3e26d217bc6a92a9a441496e907b05ee30bc9359357200d0bde17b90610a96165a17bc47b08ea31c20ecc6a908da076442790d329ea0acc33094b5037e041c0a0813d06260c5c0f182e105ee09d40eb90af0ace15b46dc8fb50c7e1f8c0d283ed048a3434261842308ca26ec2e788a688cb3144641915719b9108e26183e70a0a108c10187230f721e248dc8e691911076623681d910a6163423284771306272c4ec89ef0caa19141f789ad242d11de1f4897b136e26d44c79271137a19541f7852b2a3e485a232c477138507662f48465137627c44e589d913ea338429686570c8a0fbc1b38dd9201a485c0ec8ffb0cee) (ReplayFast.packedGroup 6 0x37cc35780cc85ff2ad400242eb85d60d5ca5287c30246209c7dd842685f7139452042f998ce0f9c62942eb89b60d5a066c11701990016034800485c70df472541b38a0a06ca0b2c1651c410b46152900c855745d418b42a5a4d6497a08eced502390a6628f8286845348ac479420f8c5e0cea079c4f701e507c61c783891c4907667fb837d1fdd06ce7fb83851c8505961c28f8681e7241c80140d58aea0a1a04ac09522f238740ff8f66812b3e042058f5a808b2a245658ac522122a5a002c045000a20ac3569104800b001402280d5012a046c42782bf056a18eca9586ad060e358418b8313053e1684a4e809329760d5c036c7371e923c64759806d1ca90256022809501ab1ab4066c65b0625025615e810d00aa001402286ad1ac20c5c18980950d06052c39180cd200a308c06a8b7307b2147206ac68318461ab4a4891fe819b0b6c16b8297053e03342f280f3100a1d8441740cd8b0218cc2c18537017d025602286ad062e0c4c6b08005027a025406680d50366410c2fe816507a62dca0b2c005239e05920d9c0450d5a02540028d6106260354211846d214601545a686090a4216bc2e28dc106ba07542ba802f251a4d0c915929f281e319206ac045000a3584356831706260254066813d057a015406a85e50bfa03cc6c381659a12057628b836481e70e9c1eb8579239e25aa06ac583169a182429085c507aa07540178372819b0a7c15e805521da42bc0d282d905f24b9c48b93bf238e00a487f4095827a01143568313062e0a7c6b090a300aa041c002849b10a602543348341019a410c3eb8364819b4ab40ea802f06ee48ac9a18364812b0114356800510a646041898d6100aa06cc24f8b730aea4ab41ae4005808a1ab400291051055001602286ad062e0014022884f057e0adc31b86051a5e07c40a58005058e0afc15b884f0c6e01143028d2f03e2130c08d829f0536024c2f382b50b420a5c300948d1dca041c04a86ad060e126c189850309a20574182849f02f245fc06a8287054a162c1bc80cd01e607f470283ab1c8103ce7ae8f6f1eea156c62e40d59cd6130c70483291c2203340b280d51c2e391c70280f303b105961078a5514c21b2c54040d583fa0e147b740cd9c2239ac7908f911d063ddc1e0825d0199001602286ad062e0114356800521a60b0415b83cd0625001602286ad000a46441894005808a0a6c02a81631a8602543568005027a0c4c39182db01aa0e9c8e78e9307aa14746118fef074a3ff206ac0450536001409e87230d5a0c4c16d880f02ca01540b1810d22ea02542fa80d50a0647fc28e84d1073e14041dc82e31a61035614d82bd020e350c3008605184619a41928d2f00be18e42c485991dfe137202fc055210a18fc798853103a90016022829b02ca01540b191750c0202542fa83070296001424d83a70a0634c402f8f3701aa0eec168405f81a20a6405282d0800b011414d816500aa058c08382971a26350c8ba86010c0a09d40df8095060e052c24d928d1c1208a4155800500be1a142688d2e80bf140c735917f07420ee4017805f03aa07842c589be800b140c2fa80051a5e13448bf83b905c70b4406580d11ced0b461f5877f231251549f08e9e8557291c5068a3d1476288c5258f53296108a6281830705c634bc28b84d122fe0ee41148e1f1c5a09742e942299dae39ac1148f231e063b647928f271ce63c7c077843d01964572152ca3d14761b2c525429981a21694389871723121ba4a2a873307d508a606885a50e264624a2a806f00763a1a0aec6ad0626052c0ae849a83e3532488e4165808a0a6c02a816302ca0e9c8ba8e0883b30f04066405f80be382c07981d9019a383470980cf22a907667058e011bfe37f406c915482cb011414d80550996058e2a5835c82bb05940c481631a5d0336066912081e7096c12f8e30812b011435684230b1e164404a884f057e0b1caa6863d0c6e18c415b82b5291a041c08d8313027a50cc0188d61062e09aca4e829f0c02024c0d980f306820d5c26540f38366041c079952702ba0d5c0ec8e1903fa3db41d78e7e83b33d5474182291eed06ce24f837881e73844265832b112e3d7470b80d9135e1cc41c286d11ff63c4c7fa91f11dba341204ac0450d5a0c5c0228591053653f404a90d3079a4fda04ac0450536108c04a82d107fa16442c7810700aa07541ae802f06ee03cc61d8c2d189e423417d40f38b220a6c02a81d5005e009ca7e858f215e18143568d7303b219dc1898465082603cc0d9849f14f506ce6978f31095e41f2079c645053601540ea802f004e041ca7e82d1239e3cc495283ed082a1c5494f86c0812b01143568095062e11b435690d105361afa04ac0450d5a02548688d610e45025602286ad062e01142c8809501e619dc23294fd079a202a087c3af1d0503ce02286ad0cee16442c7809508ca0c440df8423020e015415e831303aa0d7418b802f03660ddc13a849f25420e748e7863f07da132c0798c291702043c55e40f3882a4d343c68701051a1c148dc80f322062b0a04acd61008b011404a8b9f06f603840a8c2d3058d02560228561012a0f7424d81f1105615841bd913502a202c40598cf90bde11e20f8c045105601142b0859b014e44d4416873c83b318348f54045808a07640f886af173e343c1fb826505f20a94059851d0a4a))) (q (q (ReplayFast.packedGroup 6 0x154a002c045000a012c028c84f014e3d7a025c04500a2012c3a340518f4e011602882690089014602280511ac2501c00290b7008a00140348117156a050c2ce8451015901de09081c7039a2bfa028c22b008a014476d801f005a01dc18783170d2e045c17f8f4b01a901de115804500a23b6c00f811727d6050c1218f9880a301dc0228005022e4fac0a1830f062e5394099805101ab0c140588096819b195432c4077808a467c03b80cd1b0208ac02286ad057a3b5402880d5093e0c4a06ac6ad1d9a538c18940cd808a467c03b8005019a42dc14340cd857a15f415a81d500a218c415b80d5000a42dc2ce80cc83270bcc3e486c681ab011406a859d23b24fda06ac82301a901de9f58045800a011441b81ff0c6e0afc111807703fe064c002407783fe18dc15f8005008a20dc03b8223839e3584111407783fe18dc15f86850c5618d402286af000a0aac03b909f0b460c4c8b7911e83ff07fc0228005091e51120ffc045173e07fc14d822b053e0a5c02286af000a0c4c247814b2a1a20120ffc045173e0014022883704ce0a440e7859d048a24640ff4267808a1abc18b80450d5e0a4415f8005106e0a4c13382290532457c892848f07ae2a1c18642998b3a0d5c18a9328852320c402242679a1e0112114c4871b4901160f18044832718dc15f868f055608a4133854b0325099e14883af063908a631b82bf27160b02111c59d032501de6e6832305ca43b403b40cd8772088a036c54b0b31011600290b7000a01b442784b9000a0114036884f21a653d406682290566199c4b58f5f021a06b49778031089220bc2b8836484530acc333896b07f223e408a90851e624c3c7708087011252942ce92ef0ae64aec228822304510336036884f000a033425c423b8bd20b42066c06d0566001495394f5109e434c7af81ad021a00c43338069122e132c417406d800a42dc03640ad86ae0352036c0ad008a01a4036859b246e033416382c10b2a08ec15b82671a9a0f5c14c81cf263e41b4192859b0a3d0a662ca82c107ae166c00282870532088a133c23b246e166c13381d3039e4c7c18886b320da0d74192c94d245631744328b2c86234c7c2cd857520da0b42066c0ad00da01142cd8069000a033402a82bd064a04341a090c5263e0c44696835f20da0d941684341800a071c770896b089e117c0a543258b36099c0e7931f20da0d74168426786ae0c92066c59b057e0c542ca863b019a31042a883410aee508c23b406d815a011403682c104ce1c0c0a683b9800a0a66228814284cf0b1c160800521da16742a581d3039e4314929856b099626ec1f389c280db02b40228005053214bc0368055057a072c0e790c5067501b614c8069000a0afc036933f00be4efa036c005057e0a64034811b00da0dbc9df8ed522be08aa036c0ad000a01143318299057e18f41e6811b292a0ad4297858900da151c9b28267263e17ba036c2bf0c7a14bc8a3869500da0c4a14cc069008a0a6218ac2bf29760ad42d04311a63e36041ba40ad80d2011405682c7062a166c91a93f1019a073c1888341a54228ec5258a4108fa0d021aec59b08ed0c5605682c10c6218f418a9485061d0c5600280ad058218ec163804500d20a640e981cf04563b541b7805f02c64a8c959925307a60c3c071814304e6201214cc59d03ff0d5c14c40ad808a02b42cd81ff246a4fc40668c410456011403480ad023607fc2cd923527e2033415e810d000a34b418a836506be11da18aca4904930f9c52041ff8b360afc31e863128664fc40669347124903361888286815b01a40228005021a046c05682bd019a021c055822b268e3962066c6631df63be419d8ec5035a16749f88585019a11241b240ad82360afc15a80ad1dca021c0418249045502b615f863b0c7a0014331836f061e5204036c66328da0c5409e846080bf0dbc3814045800a42dc356800503fe0a6c022884f21a653d4159866700be245c0368667109e5114a8d8e9908c901b601381d525ce2c6a02fc66705660fe447c8115210a017c0ea80b90b8a151496291dc808b1ab41898045018636c40ff404583fe0a6c115829f052e031c40780450e3e0b1a022c80b008a07fc14b829f053608ac06380690e3a1ab400283070322062494a83df09ba454c6978603050e0d5c3028223089e112408d810d079a419c1ba8d81297601b2022c1ff052e0a7c14d822b018e01a43568005101606440c4804507be13748a98d2f050e0d5c3028574808b0014356829b052e08ac14f80c7015a45bc31882bf00aa198c3238393101e4a840c8886d021a1acc1f684cb21860d7402283b917222cc4629887318610ee688683b887db251426590c3217a292a1ebc577284507fe356831683e30f5c0f881ff071238f21ebc3d7071e0e2471a43d79fa638e21eacd7b039e18eca3c43cd84c624d21dcc96f281d0e061c5901086db15941af43658ec21f1c111435d98ba2cb4632910917190b8e1ae838b05c50d767248385201d0d065258a45149225149e3433b880a100c01843258b3215d485c82f8862b198c216846a8447088c1c4838f1ca90c461f183e514e5033685c8a4a800b03342b080cd000a0c445cf837b27d50c460028df3022e033486982c705820dec15b830f2992051a186c84f06090bfea7291d90629033600282ff0d52033217fc2ff000a) (ReplayFast.packedGroup 6 0x30e455f82f504fa0c4c591880317050c4e0028bd7147a099461c91df1ada30f43ae89030fe24ad461f42658dfe09941898b2284cb2e0c17883ad187a09942e5927b10321ca48d38a3c862728f418983ad187a30dc2dc82650b960a142fc87db0fb21ee482686a10c3a547429e43ad84ca172c1c086d9187d0e0632e832d8b1e23c2189c2650b96239c1898665000a28f45eb8703157e09f41968c3f08c606fca0e91c9187a075c2c5901b25cd0cb615986650a5e4ae42c682a3109e36d432d81cb03a6372434a84090a9a0cb486943138b0230f43818381062630fc37f8abf147a09fc32e8b2304ca172c17a867d0d4e30d41d6850d22e10c4e2c08c3d0e062afc13285cb28a60c4c51e43818b0230f43818abf0b7a09942e5858d147a30fca2983808e07073ca3d858d08c630fa2c0c58b28f62c8c13286551876172c55f8b83247e53a21cdc655241a0b32132c265000a2f5c51e8c3b0736160495c858d187a30dc2e7951d1105160651e8c3f0e062afc32494a1259230f42c58c36873730ec1cd8c3f23561fbc3dc8581186e1cc6a8e91b88b0319940028bd7147a14bca3d84630b022afc0df81d725f50e6e95c8c3d0b9e4032132c005164630ec00a8c3f0cba1cc4478800517ae28f461e82850b9e0e6c7ed890104c91cc661d800517ae28f42c6858f186e30f475e82850e47173c38fc7df269d1c0e002801523561fbc3dc884f037e073c61b91b918751bfe0028bd68bab0e142ea46ef95ca09f453746cb8b6a4aa22eac5d500dd1b1e272953e80e7034403945ff8b8a17fc2a98c9d0c1d17fe1bd860e84bb01fc12e901688d303d41978f3087ff119c2348401212d0e6e2e7902285a3136c6c293ab07360ffc16845fb8bfe17ea35fc4530eed0ece322922e8473190c2e187b90e6a1aec87983b304711af617886b48233046467f46b38cbe1a0234ec56b20851a3e89e9129087a0f24a5e91fa8d07030434144359dee10d2341c0af055108ce13e82328cf7031435e444fa46e07dc30743f989b610aa111cd7b039e18eca7641378542021c42e88e110fe113c1118940824b434c33382b307f223e409290dd026d19a68698055039604dc764465b8b1a19f2306ca7d150214b4306465994b229f450b8f2d150119060e7884e8c73434c2e9884e84b706ac12d9192849f172412741378c7218cc2988667057604dc01845338b9214cc0e48552884b135c24a8f471d820d4c212462fa2361774280460d94ca29c41f98a80837317146c1920f037207ca04dd1450135181e29687a48c07553c9dd854c8bfb4afc40b45858cca15da0a6c1ad0b09026e04d814c8bcf190c33d45e59dea071c20445d38cc21a9495c867f027a160e15985832aad0e8649883a08b47133467143cd8c86133c1e645a18b72089a29bc4cd099e2b3a17bc34d0a6d07fe0ff82f68b2b1a143f24585a80a42bc3074583a1d60b822bfd0ad23660b722bec4db0232394a2bcc0c1018617ca2bbc0c504e649822bac4cf17d115ce6fd8fb8856f1abc15b404b8b82012a2b7c53908c616fc0df91ab0fde1ee42a08347217115866d08cab0f6d155608582ce8aa341343a192b0868316bc34487ed0ff2413439486a106820c22027c04f049d0fce27483f28a8f34f43394537868e30aa177c10705dd149e0e78ee28a43073c43d45159416517a282c2f12a29137606c8d4e895f068437f4181830245521f9c3f30f490d7e1af9142880f046429342459a52101a09bc1372379013e0278244893f170c2da8ab6890f03143a4440b9eb2102c70d447d8b624d72235c33b006218f41b7846a88f32eb49058b9488eb3dac7c181fb1f7d091612287f30162087a132c2650551119631d85310a663542231c84f08bd0ee635594ae813302646d383b888bf001400a41fd9ef23d840fe8e30889f09f47d243f787ee5382216c27d2411109e1708423827a434a209cd2d0811103e057932688173d6471381fb1c6d0fde94c8c2125320fda18bcccd072e33ba119c2f504664e546b6411b821a046c01843138b7a0e0215bd19f022e0b1c15b831706261fac8ec4405862206fc8a0440385e21d2a1aec35d281d0ff62da943686bb0d748a143f784fe2aea1f7c1cf0b3615521f6c1fb05990f7e26489ec8097070402543d787de11bc95541f583ea48d4a3f43cd869a181a08ecfad057e071c08e43b98e3a183a1c0c27f1bc50b460bb82d102e10c3618689b28487090c6f243658c861e62172c2e519dd0c3617889a082c3058432591f482c3190485e866d23da133c3f8816080e300e40384115822a0494018832f06190d7e30e804a86bb192c3278b3a85a3014c1684355899e2e521a0c27525fd0c962df868c8647369c866431d98ca176463040d581aa25d218ac4d51ba50c4617886bb0d1a1d6c390929c8557307c1788bd0853f0aac14f430fa0861822186c1251fa90bfe1aa8b9685f30bf47ee42e5978e082c57a42d182ee025c057905085570bcc17a8b7e853f2a9c1788aba8537324c2ec8c8e8533324c23a8b9c852f18c48cf420f8a6a083c2bf42938d0a4592148c5bb0b7e33c2133c01f005e0224204917e84970e0c1c78e5a825b04b41c48383204d0916a4b824a84870d1c1a28c8a845713c42314223918e21fa0ffc3e505f104ce24b84270d2e19fa06ac2f5136502b61c08e4c8097190c94740458b8a)) (q (ReplayFast.packedGroup 6 0xdb67c894db1f1d0c16182842f06d911961d58f8886db0eac1d38f88860b3e340bf807b077e03241b681d111ca23a4228851c83a302cc6ca81d11f160e3c1c483831c423e147c38f8f01c2037419494db1ef63a0c79083731f22144c21782590a6e3e34182817f0eee119422b805d1dbd14de0e88f8b071e38840708f7b07063e1c7c783891f0a536c7c8825907823c8428980dd1d0601ec06487d51dbe01740be87ba860b07447c583891f0a0e3c710804d07063e1c19483051f0507460e88f8e88cb0efc03d80c906db1b9c1d5849d213e3e220e8c46501660db4a6d856b03a2353406e8e0886db119406480b30156365429b8f8d0aea3e1427d8d0306da10bc2288edf030a3c8428681531d86015c929415382a64f8a182c0af016202ac15d83048aeb0e2c710857381ba043a29bc465097b48f4a438f8509630e947c4446582ca3e1c1be8f85076703741d98e82885304fc76f441384d612c42b18da6876702cc1d5931b1f110d6e02683ab1f120cac1ad835908423b0a1adc35b23c2152c7aa43558d3a3e3a19cc4b52201091676184210e9107467108165071613ec7c241b388ca54b20bac6430b721ada0afc2a31f7d007696792388037006c002801d240609f43458175037e213c8b983090eb61d340af41758036001400e920304fa10a41aa9103051a1d7c8e2415f800a007400d842923c60d5200dc00502be006c00a8d7e8037006c29b415f84d24a8200dcc750f46006a089c66105b9007626685748037480c7d3801b16b6172400e91730226479c9248fb8822700748b9801b16b6072434284c3254245f425e92031f4e044c0ba815f003e0cbc122867521763f9a0bac65525421a2c1d988688227006c5ad81c90d0a130c950917d022605d40afc15f06b105d631d8329039e05d200ec01b16b6130c95084bd056600720bac5c90a9e19e412881b282bf02440e8824e803b19840e4801d02be05d42b9841283934cc4299417583920744209401d8cc200740e481750672102200ec6610b921a1400e891710b5007600e85738122093a00dcfa70036130c25e92a1109e17940df857286ab13341aa45e58cc2213c86982b300aa17921d9c4df279a1334343868b07662fa200dd1731f4e480c32a86870f86204440a87b90d92133421485cf116e17e4142801a8f873e9c43c84288f4f195493747a38a6e4a84261949f0bcf18dc8cf45a3a3fa232a215c47121a90fe60e7947887df136c091842a86cb2f340028c1b14fa0d940df8a0307de2bdc0e08ceb1542323c00b864519ee133c6f343ef86ca06fc53e800518360bc41f78ceb0c8616fc1fc875b102247148d3827519ee511c2e387a7036a338c2d19161062232dc7af8b6687f30fbc67585bf0c8629f40028c1b05e21aec2d187a719ee0a148d3875f0d9254d42fc43ef9406149c00b859a86cb280c53e800518360bc43e183650f4e33dc14283f90f460fbc9e28c8e87f3001460d82f114fa1f0c1b287a719ee469c3ad87b919d646e467a43658f8629f40028c1b05e2338c1b28cf7234e1d6c1fc85e719d50fe62cd852686cb005c67585bf19d61f0c0028c1b05e224e467a852b0fca323c09183f9067a168c1b247e599d6001460d82f122811f0e53e800518362bdc465827d0eb61cd48818cf48f4f171c3d3800521c21f0c50147df839e3d0a3e1c0170b3237a490947a7a19a1e9635585c7000a1e940618d8b0c121e9c9098a028f4f1aac319812f0bfe16623d2c6ab0b8e280c26c8889127234940c886ab115a280a3d1c64507de323a3ccc6550e311e366bb935e8e9703443dd47498a960d5a3a3c5531ae614c47b2456d8ada09c48414435a31251521b1c43506c50f2e21983ca8e6f1cdc80043cb86fe3e5c3b686d509090e8e074807d00c20f2c12c80a90e160e8c0ab473d80fe1fea39bc3ab1d4d1cce00f86b3025e1bfe00282fc8d6741cc8788dcc80bf00a402f833a8aa3001458744e989221aca099c11f10ee04ca23ac5bd26c10be62a882f918ce270c27482f51592158423a44e985f2319c8d584e90ff21ca452482f918ce15849968ac889d30be463389c308eb09a485c43ad89d2099217cc73318a20eb462c82f904ca458440885e70dfe2e3a17cc475216e270c86083ad18b2544c1ab82f88e67126435383ad213a19fc381c65d0b2d1bfe1788550895f124c2574551800a2f8a1d6c3ad08eb09a44e143ad965e2e3c157800505fa0eb413284750eb241342a891611fc612646284475949200145f182fd171e4714465827508e90eb6524800505fa2cbc32f8491262a0eb462f465b8cba196a23acac9039e1724a2681f508e91876297858d0cba4c2c82d80c504e20dcc9364561839e118a29ec53d0b96158436c8c608ac314f42e585610db2316a2b0c53d0bd2172c13286530a5254742b08fff2612417c2748e750b66311c2f58c4e8ac31584632453d8b3240341328653063a19bc3f787b90a7a31543988c5c8a7b0994329831d0cde1fbc3dc82a50bb2291c62b9239158e4fcc4068c4f09d217ac623426584ca30e429e85d9187514f651e8265187200145eb853d05fa477c61e86d90c7230fa2b0c5d90b66158229ec53d04ca0c4c7f385990b0318e42cb453d947a099461c8b23075b07840fa8f828627001451e826518720c4c32081f51646078417e8f82862700145eb8a3d04ca) (q (ReplayFast.packedGroup 6 0x3dec28a86111eee3e241dd90e280bb067401fc007001e3c8403880c900ba388407080dd1ef63a0c03d803f1f1648f47c38061077a028c0a08ec302de00f4054808d0dba0f147c18259131a3e42051cf2100ba388406e8e83007e3e2c0708f7b001e001c06480af01623e0c1ed949d1dbe3c1c370835b1f1d00fe02e8e2101ba3a0c051803f01f30cac23240a39e42001c00780710a26017471080dd1d0603847bd819719e501c60be8f8307b63b7a01fc0dd1d06001c318863d0156365401f803d1eaa3b0c07c93d480bb01ac07f814b000e01ac790923d1f0e017406f8f7b00b603fc76f817d077a0324038918921c63ddc1358f8280e301ac00381d1019201bc0388037014503fe003800f015e03fc1598138832f001c0588221045a08947aa8f7703620862054c0070c6218f40588221044a065a007c42f01523e1410a8e2127c21b44894913d28e63e1c225845b1f163b7c0078f82842b02a40cec5731f09065e28a8f7681ef38840e8945500e63a0c06f93f0815302a47c583b31c4200d479040a99f0602a423680070c6218f4055804d01ee119c19482bb21e103de07b800681533e0c0038e2101523b7c07bc2d521e102a6790817d29a2003e790817d085e074406494d30eca0b2400182fd060e003a052d2f71f11028e15e8ec2806b112c20d8f86801f144c84c94d4800f003c07b8035000e3e0a01acd9507820ef41dd8f911f0e3e2422984591255001e07b80351d0602947c2805301463e2c0548e211e42144c06f8f7b001e36540038d5b0bea17dc7c88f8f0f6241fc2b1400781ee10bc0528f851e4202a4710800f01563654001803700723b0c7aa80071f22065c7c38cfb1dbe117422a8468832f03dc21780a51f0a00d47418f2101be02a4710800f03a2032422d94db1dbe4fc40be9114800f000c003800101ee10bc0518f8b006a3a0c790851301be3dec00781d104b2036c902877f1dbe45a422d83691f0d03de0528f8501463e2c0548e21006a3a0c790851301be3dec02d800f03a2032405780ab1b2a065c7c383bd033a3e4412c85f701b600346ad877d1dbe000401b8039078a1f9c7618f551f0605ec07a82db1e0e0cbc79884b301ed0676051800f1f0602cc0578b7914fe134429286af0f35065e0528f850166340a052c0a31f1602a471080351d063c8428980df1ef6003c18293e10dae1b6c36286e9074a3e2410a80a50b4a0c1c7c18901127a0e9a01acf210152388401a80a31f16003c0e8851329aa1b5c36292311e0e0ebc7c283ab032d02a606e8e83017a02a47c3800f0166365419483730d7e3e3a054c0dd1d0601ec79080e11ef6028c7c5800f019215cc7c283ab1f120caca2d92f7093a3c1c0bd80a9285a055c76180ef01c502a61de80610a261c3438581e90dd202a438794c104f606720acc43901c704ec76f40a3848a3a0c05180bd875e3e12051c0e31e4203847bd82451d0602f47c3800f019202cc02683ab1f120cac97b83591e0e10840bd8ec30746028c7c840e3801e02f47c382451e4201767418e2100ba106c07187090e2609d41d78f8502b20db691883ab1e0e065ea2e8f8882b303246c985030a22103c24e83ab07623e2425a8f0702f6065ca448158848b02f47c3800f03a2032406e80df1c420c147c2836d00e201bc01b82451f1d0db600780bd1f0e03747108f2108360ef40e880c901661b4436d86e906da0fac2818a7f1f05106e217844d082733ec76f436da252003c05e80dd060a3e1406f8f7b1c423e1c6ca85f50bee3e447c78f830f62155c2b1873b083623647c4430581be3dec06e8e211f0e0ef40e880c900763e3c67e806f0aae1b4436d91890dd20c142fa85f71f221ec47c14305a25251cc2178f2101be3dec1de806103a203246ca83a507d63e24281937f1e0e01f40bd86f121c63e0c7c884131eed02f600780b31b2a3e3c22580bd1b79003e0078f8d0a1a3c82007c00f1d06099e05983ab075e3e2498d8f8481470ebc7c2832b23ed01760e88434801f01747c380611f1a074406f8f7b1e42028c7c48081001e3e4412c85f709b9003e7c48f8d074a3e147c480811e4205fc06f8f7b01ba388403081d1060a3ddc12a800f04ce1372182c0531f12037c06e8e21060a01c411f921d0a963e3a038ce211c6601c47aa4305877e074406486d10db644a4374873b07d6099e2ab85f50be1028e06f8f7b03a2028c36886db22521ba418280db063214da051cf2102fe037c7bd8061077e074406480b301460fac06d85f51f1e3e441338f7721c60db48b4830484cf24a48fb85ed0ad2099a1b6cf2101ba38840e8800729a90c160e880df1ef6036c7c883bf01920fac2fa80dd1c421d8c2ab85f081473c8406e8e2103a2032418280df1ef602cc12c82551f223ddc1ce802f28d1017602e836d1f120cc40518e8301be1792051cf8d00ba0db47c483310146388407085e59ef6096429bd1f71f21028e1b68f8901460efc05985e50da21eac1d7909f0a6e3e122f2c1d128a915d61d58e8286db0eac1d28e831f0a037c7bd825906d901767c683bf00ba3a0c06e80df1ef608547108f2103a20324182c05b0efe1df48c48807000201ba10ac1d101920fac06d85f51f223e3c2b585f080bb3e341df80c9016601ec1828edf00ba061410a86ed075e0eac7c28f89213e14de24e84ef085e340a182c3051e41) (ReplayFast.packedGroup 6 0x3b7c2268f8d1e42143401f40db8516424481291fb01a73c1c97b8f8c81530cac05440cb86563e1c1c181651f1601348cd40a9809a0d62052c32b2525023e22d83a6811b427c7c340859dbe039c8fd4073886610f42148f8a80770d841bd952a80730eac1ac80531d0500d60c780a91dbd003e00780391dbe02147c280351f1604ec710838d0075003e0038073001e1fcc74186d70d8a00e476f85031e4248c42918f068073049c01c808f1c4100e601a8038807701cc01d4085806a003c04280a51f1212b428e40858196023404240a5814a15d201dd455007502360398007011a0cac7c48d010ae902362068f8701a6036c71080351f160e0c052808d1d05036e7c380351f160e0c0ac826481a710347c380351f160e0c0078503085e120c3cb9129285e3e2428e84f12881032e0528e83065200d4039800f07563e241e7909f04560dca052c00700e61fca01ac0351f0a108401a8f85010b01cc0038d01277e03e47414035806a01ce0078503010a3a0c0b48f211e0e05ec0398f8501b20664389918927c2388405281411f15029600780851d0601cc7c28f2102d23c1c0bd850301b20664389918927c238848b480a501963e1c0ac94728197427c25840a580e63e140428e831e4205a4783817b001e140c06c81990e2646249f08e210e2244bc24e946101c501ce0428e831e4205a4783817b00fa003c28180d903321c4c38b91890dd202947c38061077a1eec0658e2102ca01cca3383eb04f23d543f58f7a819702947c383bd1e42003c28180d902823e2c1c180d2814b001c0528c431c4102960428e831e4205a4783817b001e140c06c81990e26462426c80071b2a01ac052807328ce3d543c78d45125e1fac3b893f0814b0ca41c78f8b08424efa042c00f0a060ebc7c280a51c423c8406d8f07010a00fc0b2838f06523e2c76d94a2807f032ca2a803f0dae3e34362841e81b7022c00784d924f9034e071817d23d210e402d870e814b0ebc0528f84815347a479040a38e1e09dc0cf405d84a6031a02dd129227a0da4008812a807f515436b86c506d900ee74180070fe500e6035814a8027001c3788f910fae3e0a007cf210026003c7c28035800e1fcc0874013802600d40078f85021e00fc0038d9502d205b4783803900fa05ec17c814101b2001c710805b00764f848c586d10dae0c1c362819907c20f14129827b05523dea01cc8011a2d00d6009800f1f0a047c24d81411e42388401c85f500ba00ec068806f0db61ba401a87731f1900e60078f850026047c0a08e2100763c84068813d1dbe126c217846d0036041c02e806f0da21b4c89e86c329a61d9400880f1007214e41a884150e2a1fdc33881fe80bb004c007803f1f0900e62ce8f8e80273e2c009800f1f0a023c710838d00720a1c08f80131f163d7c61140398072047c0078013011e3e147c58e21071a308c00d80071b26045c002915f1ebe4c0c9f28ac11d063e0c6f38de105f23dec973827d045e0d745254039801e3e147c5808f1c420e3408b800522be3ad2009c00f1f0a001c009803905a60e947c483d1281613fa01cc66b1f16003c7c2842f0712023c71093e10dae1b5402e8484802719ac0038f8d002600e41698e2080733e2c7c6842f001e3e1401d838d1e42142c37594d4802719ac7c58f21001e3e1428583cb1f0e0e9c258400f800e015c0518f87001e00e47c580a91f1a10cc00940a98072047c0078f8b01463e1c19e801b020e137c1c18265086e10c47908513184e105c69a878680730504710811f001e3c84068813d1dbe126c23680a31f0e018402b833d0036041c6ca93bf06ae0c641958f8901020f0c0b28cfb087a10fc21d8f8d0152398c20c87870f3e3e3c3a486771eaa245c01c9467055a1b44369862922521cb40d487630bbe14b407784a5073102a62e28591255a1a941ec865b23b9003e0518f87085e003c0a08e21027a104c790400f885e3e2c0528e2101463e1c1c3811f000e4efc1958f89001e50bc741876d1a0205a43628f211e0e05ec0e240a580ae001c839401384ca0e1c00940a380ae047c3e3408f800e0b4a046d4550dae1b1404684331f1a3c8428992311e0e0eac052408d85161b54241805d8a263c8201fc38b02823882009d0731c41003e1c3801328a9001e1338e8301ba388402d80df1ef6003c7c68f2102fe143401f83bf000e074406480af011a3ddc02e823f1c6601cc36886d70db61b143748dd3033e1dcc783827b0f09023602d817f0a1a0efc03f825501a6438c26e86c52312067c142807280bb001c05881bb043100fe24e8f21007e3a0c0078f8d077e001c064850d02fe3e0c0468edf075e3e1402e800f1f1a02cc217843d1a063e1a01fc00f1f1a0efc00380c91e42143401f8f83011b05fc1ed842f00bb13bc3768717033100fe0078f8d1e42143406f8f7b01ba38840e880c901663b7c8f487130e1e1c5c8c4868f0dd24f8407b8f8701b63e1427d856b1f21003e00380c9001e3c84038803f1f0a017471093e10da21b5c0f486c5011a023c783408d807e3e1404680070206358c258408d807e3e142b9808d1e0e00fc7c28007001e3c8403880c91c424f8436886d703d21b14047c1990a06103c7c1849d07b6055c0778ede811b00fc7c28007001e3c8403886310c7a0324058805d1c42016c9f083af23123a0c06f8305011e))))) (q (q (q (ReplayFast.packedGroup 6 0x34942e580dd255a005c38e86ab0b8a18242c58365073e03ac27d8e0881d7001c2ad8ff50e3a0eac75040e98b961aac2e286090b1636f406580dd01be4ab41b284df063a02841b3915309ae145c14d84711fed038e13181b881bf17143558dcd032200146c540dd88c603741bd81e281bb118c0e78463000a177400a911b019e151406dcec90a01033e35585c50c11032e35585cb0b8a183a050c0a1197502f61058232816f127c92840a98c5a19f2052c24b20650286296865123aa16d42ec87cc812f14c42a9408d816e02e42f9408588c6271203bc4e11c7501ce2c8848c80e31aac1838649002a19bc3f783410ac2118c3c4858b22a2430c0e581d30b6a170c21284b915a24d0456e406f8c8642243608fd9037e1c548ac405d8bfa458201dc58b0a5e00ec0f14053a95604da01ec6610d0100d6a6b855b221e1dba009c6a51b2100460098011000a2fa431c8c83006a2b3c008864118fa294400d803c809716e49e9875b234d00e60fa8006802300140084037a3ce513422180590f8d004601c8c8300260e0463f804b18fa00d456780370021012e01a8acf039e00e46418013007f54b431688fc80732cdc0098035159e00fc63e85c9039e513401c403f80362fa4528803d850a16e43219489172900e663f9053242100de59b923520a6001a009cc85000a2fa401a8acf006e004c00d84e6806f158463e4035806a00145f44035a72200d459b8b950d9e082c6404035972a00d46418281060e088400d82a31b661efa01ac03514a20bd400d8903257231f463f8529009500d664285a314a1008e2e7865322d900465f4801b172a0bc40088c83282205d2009c2f1172900464278be9166e171c321801b0b7e0c445ca400f85ea09f48b6400b8b6e082c15785a68013046c16040079e42003c761801302fe036428681990e26453c0038f8700460212003c0130a1a03640088e8300163e140038d0109be00247c4800f1d860ca401c840d09b634ac0b891011dbe042c01b815480473e1c01a81650706008a01ac0091f120c848c4916901b2003c7618957006a3f44710403580e6004a011c13f1f15004e7c6801300123e2401183c31f0e0f1c7c8803508b60d5201ac00f028d008e7c180131f163e340048f89001e3b0c00380110a263a0c04187d71f2200f47108037074a0e3ca6a8d5b1f0a1b442fb80530e563dec04b823d0fd608847bb8f55034e413a009cf8d097a004c0088165041a3a0a009c00f1d863e3401e8e21006e034403786d12312008c25e8f8700223a0c02980351dbe05f402e8012806b3e3401180111d06014c041803504ca12f47c380091f120f0c190800f1d8600f4710803701a201bc368912906d6195c8c4806108da02040038d931b2a063c009817b00e23c1c7c180fd1b861f5c16d8f91065e156401881a30bb603ac076879507e9004e04180091f120f0c0308081000e0f141298013018e3dec1ec8f910e7a08f47bb403d8196008a01ac4bd1f0e00247c4800f1d8610bc226942f007e3b7a011cf85001712c4004c0231e42036400483d100790026790800b1f0a00240078ec300ee00d4217844b089a3e1c76f83bd06fa1fa401fd09327c500d601f80770012003c01a8e210ffa023428b80a902e1023601a8e210ffa01dc007937f02e2135427c805d83223e0a01ac05d00ee3c840078ec3006a140c9bf87671e0d00d60058f8527c21b5c36283bd00c201dc79080d90112001c01a80c704a60234a6c8f06811b01f40bd874a80ef3c8406c803d9f1a05fc28681990e1e00f401f800b1f0a1c4c8c493e11c4245a47c6807328e501760058f8506fa00fe1d38f86807b10bc0058f85001244a489e94731f0e112c03b8f8c80470044741400980163e14790800f1d863e2c0048f0701d205ec888400b802200fc74140099f1600247c683d1096a365c7c2800f1d86002c76f80e70f6a1bcc89494310119002e00483391f1900267c58393001e3b0c2848f2102fe028406c81990e261c3c38b914f0dd2008c76f818700123e140528773007a0e72004c0d90a1205fc0cc87170dd21c4c37b870f01120e4c0078ec3000e0e243da87730012002c01e805d100d0286285800f1d860c6419583311f0a3e1c208837f08660282054c4b503164bdc0169050807b44a47c483cf07a63e1c7c884330ba24cba008c00f1d8600440738edf01d23c1c0458f990a45004605e800f1d8600f40088f8b08ca02940548e210dea5152054c0cb017902961c180a51f0d004623280a91c4202f4067800f1d8600f40458011074e3e1c37a85d4815302f4067800f1d860134790813f1dbe0eac7c4832b015200f48f9810a815302a41f180d387ce0be2054c0bd08ca034c19480a91f1617d40078ec3007a036c7c68509077e356c710909f009a47e206dc0d30152003c047814681a702a47c585f51f0e0eac7c4832b1e420eac7c480cf0a2653043c086c5033248c40bf80d2815302f405480cb800e310a054c5f5019e003c7618e21075e3e1405494550da21b6c1d581e90dd23e2400883a71f0e0ef41f5850301963e349bf945b1e0e1274a168f2081971dcc79040a9875e3e140b280a508c901de0078ec3085e11446fb8ede807f001c6808089065601dc8504011814a0044710848b0151004606780cb1f0e0ef40078ec3007a0cac217806f0da244a41b4801101b6) (ReplayFast.packedGroup 6 0x5c035935d05f102b62318a4a806f163432e8037289a1a5433e4037815a030c2e29379006d030e50c865505f2030c00281cf145e01ac8838a0c8187173c52340ad8626286432e858d000a073c4788a2f00d6283432d82f522e21a9c17d40a19712028474a8286814302841c080ad1652290c62a90a90d9a206483785d918ad02b631c80a1815a2e2470380a0816b1a9c33e4023850a008a056c00517b9029617e8fbe81430be41788c570b9e1f0474040998b6a439a038cd6d05ea48ec3ad406b85f236fc517404d81322efc0358bbd0142006c026800508c6073c54e82cb2a6d01ae5138099177e02848d18b87014a2ee4325866d0fda1e443fa87270fde1e2405a801b002222bc45880711742126ca5883670856429c222833f0696039c0c2806b040a081c12b81db077e3982035c127020e01ac0a44071813202940388099177e029425c8462814b028404c8bbf2346006c008804d11664b9c19e8673283e1fbc5d0878908f200143428e990159026602680a50b22030c5dc89030131030e2ab804d014a164435285c5170e0a245d0830f06ce3fe205bc58d28f502d64cb81bf27d5028606580a1000a02b2050c0a5009a1a942c885c509124bd448180a1018502965de83e5170d01360658005015a289c0028bb7170e032c06380a5002202d41c08ba1009a2ee2052c0b70149031e5138005018e0e0405b40cb84d2265a05aca27000a02d45db80cb177e12442748013016e165a065cb070022193c8d1881e816b00145ba8a27016a2efc2b091a3153a0b2c21640b596ea289c05a8491177221148ef8bbc818f030c0528a268187030c5db8bb9160e289c5c388950f6e1bf4a8595451741030e3528bb9160e16442e28489170e180c5d08367144e182c7cf40b797762ef42e780b5176e2ef45ba8285177614ac2d988830bf206fc3ed87b90a760cf44cb8ad9291e004205ac58d013251ec54e82a316ea09f417e8fce815b00545df40a5977a2c1c3d38bb881331a942e292e708860ca405084890131028630e91b68133171401b40738cbe1a94248867e80e32efc8d587f50e0a2ee45838859177501961429488809b133c93185ab112901262af8d9b0b0d00ee2e283b900ca01342318099007627a40398005039e01249e180b700e2503a024c0490b160134231800503962c6c00a4073800a073c93f403b80760264024804d08c601942c58005039e2584039868702c101ce026800508c6073c04c89610c92028201dc03b00e5028643e804c81330124046c591002d013603280490b16164401d8365002e281c4e289d513da01341a286cb0f9e1e2c04640958bb22164a1d927a811b482c039c46d0a39019601d8aee80bf10f40a9404d940e0e5c4f640499882017c0268049092a171431586311abe372435580cf1b4e00143ff86128093017c24a8499091e1714026862d0a9a001400a93af17920cf423680170fbe035498b8048809b1714039805f092a153c6af848f009a01946e6863f057a050c2e2854d214a1aac3ef82b30c26203c09c40658b8a01cc2a6805f092a01941ac854f1abe123c02681e30c7e41dc311407380be18cc00284950b8a14bc35587df0c261a6c9328b4c80cb3e4c2a7405f80761472026c03b0b8a1aac02f80650a9e4cec319863b0c5a0134590891680cb017c2e286ab06f6184a02fc5c50b16017c89a837b0645017e01d855d0a3901263bd89d480771aac02f80650322373401d851722f900ee02480650b1615e42e286ab0c1e0124039806500be162c2bc818f0316030401d8dbd011a032c1cf84df0d5603743d285250c1a028426b81b9179202541b38f4f1f423c6c780902f01b2077c0f0818080cb00ec024858b1b7a01cc02f808d0196137c2e286ab16f2531403280dd0f4a028404c84d70a2e2f2404a8367206602941c48c432051026601d94c500be485428080c50d560c046e6917c812b0d9463286071891012601d808d0b8a1aac024805f0b8a1aac061947b23b901ce2c8803b011a1714355804900e615e495640738d56196a02fc00500761714355862f00be162c03285790c1d0196a62860e80bf00ec002862f0b8a1aac309404996f23b2a01dc00500be023405a86ab019601cc27a84f30b8a00ec8ee80170132499406e8049064e01941ef86ab04524b4c98e926500e64c5c00b80d506ca038c26f865903fa0a643288d8880cb0e7c2a5854501b60c0c838901280931aac07091350bfe0124839405f8b8a023401d832300be44d462190730aa60126024863b0585017e35585c50c1e023405a803b09e617cc1389403045201cc8ee801700be118c06a83df0cb2021403285170bf501962e280950e8e1eb41c1840a80bf13cc04680b500761aac2e2860f00e6477400b84f50a961bec2a2854b0be609c4a018b7301b600544b083df138a1964171844b03e202b201dc66325ce14bc99e858b0b8a1aac01d805f21f64bd4032405f80b214bc1ac8d5f266223d402f40b589e613d42e286ab1a4a02d49238322816b01cc27984f51a4a005c2e286ab018e3964136860e811b449405a8073000a005c2e286ab0542037c046860e81bf00a400c92e70076212c1ac9015002902d605c80b50a01032e06585cb0b8a1aac3078005294d032e2e585c50d56032c06f860901d203ac2c585c5089e098c09281b881d7032c07484f309ea)) (q (ReplayFast.packedGroup 6 0xa9a04ec08100fe1a948a988b5254a22f429584cd1acd0006069807901be0bf486d807d010201ec03f8d8d0e423c5c7db8ead1bbe20640b581691da23cfc00090190d4604143238fea800301f403f8d8d0e4220643a9871b0102137c0008891094e458444794091119000626f807d00fe363439088190ea61c6c3a8828d0e9e1cfc0408655000221d4253916110e250244374001855e0bc404e800100f601fc06381110036141c206855482231a3484785af1a2e24ea06fc07d0102219c44f88d5110a0bcc42687530e421c6c40c84a72192458446984df2812234203cc0d300fa037c26f80790222219c44f888505e621348df90c8822301e417e815b01be359426f80d300fa020403d807f0222058c6c693fd0ea21d4c30f86551cde0a3438d84ab0482031c44794431131044603e807f02ca218a03cc15b01be359433086b900f201f403d90d302220acc4278e6d12623b1c865415b81be359403e807f1e1103960b490d281bf037c0ad816901ca434c17e807f1f5d056e0c280e581be034c03d8a0b042e056c9428177096e3fac32f865d01ca0edc0b38eaf1d0a156c755416781a605a40ba40df81a6037c10d821d018a490206fc07d00fe3c3406f807f00fa3c3c0b3891d0b9e1764785891f076e4ae417e416780fa01fc0b340df80fa01fc78680d30b9601f403f80df02cf143478240df80fa020403f88d5009a21d448e8d8d0b6e44cc2d440d381be059c069869300f6020403f8e8f1d5a1f446ee40df82ce034c03d8081018a1a4c9418eac81a7061c0b38e6b00f601fc69380d303020bf406f8661074106060b38180830f034c0c38d3302ee059c03e807b1cdd061e0699276830b01ec03f8e8a830301ec03f8e8c81a71a1426a949f03020614069801b00fa01fc0268011123e16ec1788d8d0c8a1f22069c68509aa527c069418591ba0f9c46a418187f64e120b3c1810b8e510c0b386b90d4a551c00d8187030a1e1c0c488d3115623ec17886450d6e16d448841898d4a01f404084a709c61c6c40b8189119e43241f88e691109062603e8081094e1ea4390807f1b1a0f8c451418780fa020403f88d51216013400890b31b19061603e807f230a06144698d8d115506163cf807d0102129a0b3c1670d4a06060c080d387c6034a0c0c07d010201fc46a891d123e351c3e987211b1a0132069c0d311d9059e0b4816b02ce1f2c1634177a4ee4a1c82841678d723f140b390ad1b99059e35c8167010201fc69f8dab0ed641546d64175835e087415a82c482cb217c32a93fc82c7227c440934910a1058601d892c82b3108c2c1414d9b16053416e415785e201320aac11f21f63eac8608015138a0f8c4fb41539fba0e2c71d414b96ca337c3cc8ccc8293078c8749072826f164c11d41258a9637b2023c0470d65046609280eb81d611cc095846d023254f45f3411981d611cc090801504d2273400a811901d611cc00a826913a103ae0028015056604dc0a48c6f235603ac3f74149826e001408c8014826f001400a826913b6048609b812108fe0992090c1370242271a09bc137248611cc9e04137825600ec090813708e6274a09bc03b13bd0486090812b8af6049608f806921a60052090c46d01d104668d587ef0f721cc2087c3ad1891042e6d99068820700cc17c827f26c500d612f803481ff00142c6947c81fb0bc43c940f9a29a0fba07bcda90e06412a076c6430f3903ae2df87b9099e0d34177954a803b00746b640bd8b6e02f2056c28508f90236046852680bb256c0758a8300ba048c160863d2709017600280ed01d62a0c17c80ad14e6295c23d82fd00ba3f8c2488a6281e30afc077c6690a5e3b22076c26912b503ae0758005146d03ae0568a7301d6120401940eb8cd602b418386b114e634e42718a6f12b60a4c2d78505145503a6134893681cf132489f400f8caa003a063c2f5018d038e263891281bf06246e940dd86620f3c53d877481b7198c23540d984d20d0a065c6351b5d031e2de8d18818701640b140ad92b6136473e8a83018602b4531848f156902b626c8e7d150600cc0568a5704d2287c95b87ef0f124d02061c20d006609a450f80ad14ae4adc3f7878908fe136426783450832041c0bb40ada2d6083408c4033815a00cc0df803701860be40508005145e032c6fd8a450cba28642dc80c7129a045c099904b2352288c520801b05e210748558265019f12447f140cb84d22532061c005129a02b451180c3271e436c03540c3800a28bc1788037014200cc0df8a3b2282291a035c6a52a8e111a019c0cb05f225340568005145e031c0358a470066510c2e38a0d05ea42540614033806e02842df8a47015a032c17c8033221a030a065c84f00d600dc05085b9143219540028a2f018e291c2e7912305e2288a035c94d015a133c2668a3b1482124c4134037929a02b4035884f143221540d982f91e6a001451780c702421ccc5118037141a1be42e4801b0b760c4201bc06b015a2534511884f10aa06cc01b8a4505f2001451785cd148d01ae056894d000a073c06585490b220be403582a31b6a4f6c12440cb929a001451781cf141a0bd40568f351476031c26785c30d1a1ca4065806b296d032e35282970cf9031e4a686430c8a028479a8a3a81870e0452240ad929a291c2da8a4b000a02b40df91ab0fde1ee48dc80a10ac2) (q (ReplayFast.packedGroup 6 0x7c00284b9005e073c29e402f8546040c7e44003803e000c25c8063007a3eac802806d1845000e7d582b305821994031803d1baa000c802802f039e543c7f894450232090a017c063200a000c6ea82b30582043402a8fab007a19940df801f00660acc0028057034a019c2e2852f024215349c9802e80cf2f946328acb017a2e42031c0e52952001403180ef014e078c0d680bf05660b047d58055021a04f416f94ab00123cbc77880671e7a0ccc973849b034a1aac2e3815d0d35039603180e501df0acc21340e5814e078c05f81ad00c60acc00282c11e760154086813d05be52ac08d8ef100ce0ccc1078005090e5192063c04b134502fe0ac806380c60acc16086650cc2199c00f8033000a050408f93f1093602fc15181cf026d02fe33286610cce007c036c03b0a79018e16c8fe680af4fc494b82dc80a317644e04021803e00cc0028b8b17be232c562401f8042007c265884f0042007c159800500f2029c02b805121a604ec0a092bb025a01662cc803b0b35015e15987d10225014603c884f014e3d7c6ae82b30042007c160813b0282047c43681d88043213c0288021003e0acc02c955503c6434c08f813d0fc6198433285990ec1014601082b30422008400f82b3000a078c02b8051065e1984160884f027a01b43b04051800a014202bc2b30cca0cbc028402f8a9600bc7634051909e2ddc2a5802fa9563f9a016c2ed03e5008600f82b3000a00843308665005a1f4403c82bf00da11da016c0210cca198415982bf00da3f9a010d557056600143e880790286078c08f8057122d007e002801f0652488c0168021005e555ca55811b028500be010801f005a0ca491182b3026a04c40f180bf00b24d9a010c01f00420ca491182b3000a04d468193bb090e411a016c32924460acc002807900c61f4416e4021865200841949223000a121caab402186ea0dcc0f68f5e803f014419a801f056600a401780c71b9a3cf4016833300420de4059807902a5031e02883350666007c0168029005e0acc00281491e7a0084243837881730cec29781d480a302e403c80b300a20dca05cc2b3000a078c28f80c70172422c2b2857127d2393c0c684570b0a0c0205cc0e5056616641bb8375017203c2072d22305661a9495c90d106ee114422491bc818f147c0f180c70b2e0ddc1ba80b901c303bc42740c78a3e078c91182b3000a422c2b2857127d24aec0c684570aee0c02004c63b0a6a0022051d05b036d027604e82a2813f02bc8cf831519a5027604781cf0b924fac16381c9009d01262d985d90091023e099811f107902069fd8e51043d01863778c0880bf40f4a1a405b869a293a020ca3526a22aba006c1e10071000e1068ea7013a02c405980c901c23f24006805b028204ec0638f391de640142898ea702fa33cc8f4800300821c4c7f8914f2986340a02dc09d001a3ce407080b1041a3a9c76780e51fce016c779814702fa0794a63808080b73a9c7678def0dc61b1409f9005038a05fc804808f0e6d00367fc809d077a3ce40708fc9019202c4106805f200a144c1c1803300c204ec7798439001a05f402d80a280c33ce42898fc91d4e3b3c0728def0dc61b9436286e9013e0a14a60405f800202741de80611e7203847e480c901620834753813f02823bcc767817d00be4024072808103ca37bc18382c90dba3f9c1e2878304b24032072cfc91d4e031e110822d1176344c7b9405f82fa143402f409d98863fc41068838810308340a08ea71d6e1b7a03fc3fd00764e9203ec6450fc101ee002815480f344d40fc400180021fbc082400180f2000403d8561013a039408f81bf0e9a01fc3d087b9018e0c1c000866b00fa02040aa85bf115215046a4833d159a22aa072c463000101fe063807d00fe056a03dc735018e000403d807f08c606fc04e88630462214204ec74d013a031a03cc00101ca058c231807d0e6a06fc0b0874d018e01fc03c416380fa1d34063800100fe15840ad4161818e01ec03f82f5046d039639c80e50e9a031c03e807f1b1a22920adcd8d116904462d886ba820b46ac00040e5810201ec2df8d78818f001406340d38cca4f6419b8030818f031c46e8001010201fc8d587ef2216351c46d40c78002031c46b856f04d220a2063c8290bc2000203ccd8d10c5000600280011052034c40e807b00fe206c13e80790d0e01c203cc001000a20a4069881d00f220cc322881b04fa0bd483485b7107d01e6063849700f1031e03c8001018e210c35280051052206c069881d04fa0bd41d490d1076e2084401882481bf190c19240d3818e01e4000808100fe20fc42180d30ea21c1c68885ad10760edc2c8947a818f020403f80c71a8e1f4c39080d38002001403e807f104a363441440c7800220fa03cc8490003000446280050002237c03c80c7230a0bc4069890902aa23fc32284cf0d6e3ef42df81611285034e00080c70e9e1e2c06988ff268223da069c00100f2031c3a9871b01a6371c48a40d38002001403e80811a0e23fc0aa8d491211031e00288df013b01f403f8d8c80f3000403c8269113901e600089230002001446f865500fa01fc46284030a1a4ff2000c0051ce2000403c807d010201ec75180e51e29000603c80d300fa020403d807f21b60bf406f8001009a218c17a8f171f6e3ab46ef816b013a23041408fcd04c2) (ReplayFast.packedGroup 6 0x38a42d780550d6a01443808057007a016413e948f158d01665548be10382467202bc08f0069015601a8fa900d6006a028c04b0142190c0028e290b5e41a43468aa917c204a45b64045800a0112025c0050d321a4401a9311008b0a8c0818003000a029201fc00517c214ac34a8035067a0ac4260849304ca0ea4493854307e62f6201ecabd04fa009201ac00308be00145f2803505e22e4201ac03505f200145f28003166200cc14292c118c900d601a8acb000a000c0198be5166235b43ad874d172253a46324035806a2712018c019006100d6001808d050d00c68e181cf07aa153c298811a805b001431c8031005a164488d83031fcd00c62c886a506c100b6352801901520fe400cc1cf0006164400b831f25a600b400c829d1a02093a00cc5c9005a00142c882510b16118c00b80311ed23404480895d006a3d5c00c8f7c806b0d940f0898a806306d40fb92372892183a016c0450a6214cc892811b0445008e016802f195a172448281cf0062148401182ff023900c60178cad005a15841b28a5f039e172400281c914ba457c01f809d04a238ca017c5bf000600b40178cb50b8e190c0028bfb1692195400a8365006232944ee944319361c641788ba48063001486d802d24262772017ca5f000a2fec142802f238a2e92017ca5f000a2fec2dc875f0d924e242e78cb2805b2b6c0028bfb14be35b43ad8adb000a2fec13e802d195a070417a8238805b00b401d8cb5005e126407489dc805f00bc1b2402d95b600b41b286491a96297c0028bfb11962e92017ca5f000a2fec0568cb2805b2b6c4ee800517f60bd452f827d04d22d2401685c522e2510c660402d996a0f9c6524025804a269a014c3e9002100960128c9700521b645f94029804a2fb45188639001a2c42013c00308bd00961c08003002a2fca011c353012d00863e88dcc80330804711400180021eea004c2f10045000e15982bf23ca009c0d680030ada007c00480190b36166485781f3036a005c0e780b1138a024c8d587f90e52259401080511d51006600f8003004e06b400c80a703c600bc15986650ace18fc2048ec101f60014012802703de06f433282b3014e078c498801f000615b40d680190ace18fc7608409037e00bc00490ad00520b043208107014200b40878fb118c900b6132864d01d64e5c6168547188d00a60df81d700660694033858b02064722012c6650566009c05381e3003e000c0d680190ace18fc76084090cca0acc16f8003004e029c0f1812503de15c42ab856d005e007c0f19101010238ec7998faf1e223fa47ef8fdd02f6034412e4019800a021c00c802500520224a55802d032a23ca017c0270012000c1598005005e19044278599038e0734053856703c63cf4a558d52805f434c013801f056600bc6a9884f00aa06b48758149017100be01980052956233443582a104fa3efa013cf5f04d20acc00180090062016495d866505ba0634013801f0066001494b84870fa20c0403c827303c638cc0658dc9005d00c6869801f001209a4042801f000a009c75a810704ca0024001811f0936030c611801b1fde194c04d8ea5076a42f463989d4804f0024001801f00660acc00282c10c82213c02a85990b3a071c33292bb05ba03d4a558149031a00c42ca8efb12d64e4c2c4813b027a09a430094c51a2a147409589c480130acc3308027109e0b0402a803505ba052400294ab038e0b8407a803112d6063432080030ba6165c004879b251500d6013884f014e078c001856d038e0acc16080550c82198400f8005006a1a5434b909b0d4a19e40cd81150b2e159c79e840901a615fc07984f7120e3ec41ee4035804e213c05381e3003e190405082b30cc2000c0198005006a030484183810ace0be431f9059007a1a6412390f71d62268c0258e7d1f5100f600f8027109e029c0f1803505660b040609083000a0e0434182f90c82028401995410d36130c0b68eb1018d00d633082b3000a00d48dd82de806b1984211867e804f19841598005004e0a8c35292b9057e000c00282a30c0a446c159814c804f007c0028063003e00f4050803300da070400280570cc2000c15982c91ec6009c1708ee721d609bc2b685570ae20c040de8fcb1f8605e47e3843d299d009e01e801f014200cc03681c11ec63604a7e800500ae1f4403c81e3090e009c330800305660b5c0c68805000e34cc1398fa30356020c01a87af14a500d67e582c91f860ae401a8dcf06363f02041c581000501b600280570fa2121c00f803d004e0284330803305660b245548a97010606fc6c0806d238a1d6c3ae87b90e4a46e410181d705c206344028d3304a609cc7d18fcb042606ac397918d03d61da42ab83751f85020e00f952680db007c00280638c72040a02bc03d0cc20acc61982dc804f00140138019010652ac43582a103aa4aba01ec01f000a240c1518103007a52ac7df403d803e00144818103054636d4070800512060a8c00f810305660afc0018661003e0acc0e981cb0a8a10249f684f7120e3f1a017c01f014242340028eb5037e00bc1af89c4805f360400f8fa9251a14fc3de890f0cca14f2001c2b3057e0acc160810d00aa3eac02b8665003e000c17c8063007a09a401980051baa401401781c7039e543c0368fc9050a23345f28efb1e7a3eca036d1751081015e0018063007a)))) (q (q (ReplayFast.packedGroup 6 0xbc400a800b003e00dc5a7808f166a006c23d8060806f005400f8a1b05e20c1c006803d0b7e2d4c5aa85cf1ae1005618382c905fa005401b804102bd00de00a8037099a00fc005800d038612bc66240378016023c01f8037002a195463c834d00520bc45d94037806e003419e80f900b500de2df8539144a0bc4a7d8fd8802b00540058a2505e2003401b86a5008a16fca4f84c30c86171c5078a4f080a29b2022c3070592436a01ed0db242500561648045001a002c18382c9006e00f42618014807b00f401b800b0caa0b24183800d002a136c17b802905e22eba01ec381001500de005803714222b8c04a838115c100de01b800b008e00f402b808f0a06006a023c00b001a4d241b884df007a35541c08cc0806f00f4005800d006e015c028804715bd015e005800d14ce011e24c80d8807b01cc00540378a06190c27b803d15ae00dc52d403d85920c1c27282fd1fc90056a4f82fd008e04ba005c00b000a00bc00a4035868e003a019c123092a0b42005c00b27d60032005c00b199a00cc63d834d275e06fc5da85bf0c8600f438086bd006900f60058ccd0b7e1502019c00d21823284001800516ae2ed40068c0b05e2101c0058ccd0b7e190c66392f90839002e006800b039e29c40468aa119b231ec9d785bb0c8a2ed403280348017002c5738bb519ae082c0198cd90b9e0bcca7f8a7104fe00f49d78d75075608d201eca7115ce2ed466b820b29fe00345508005037e08cc605400b8066336466b85cf15ce2ed417986170016000c5ab4035800a302a019c017001900be134800d801e009c006803d199a0014605800316ae00cc1ef865514e20d1c014c6430b7e037c8348fd921121b3431283ec801b003c01e8033011e00d4236800d08e211ec0178029193220dc65f402f94b620dc5334029800600a41c08013005e00e40f08b428053003c1a480f7003633142dc806e801b023c001800f001a19741c0904b005231e201ac08f006a2722006ca4f166a003463b4035811e003c0198057006a05142d0805d07020f34535403580ae001400180331352260403191a713d60e0401a803880c74b2c3ad40618b7e089a02bc03d13c901060208060807b00f489285c9004e00fc02b803119b1015e001803f007a00b405b805d19a200345aa403d807a015c01f908680af0014001803d007e0a8c572805d18121bbc66a92db00ab0bf46db403f87ca003a01ec027005a27b201ac1e113cd00ce4ca8005135100765e985cf17a1003e0078035003a1a9c24c867f0cba26fc00e803d006a179c9ed401d8006001401989a30066015c0128033161e19545ed801d006a2db4157803f016e02845f0803d006a14ac02a8bd92886399c17c40558c8a138c02a403f96da2aa44398be08067019c4dd801d006a00fc033806b00c601b40198065009901b602b801a80d7190c32280a11e6a0042033c067003a00d41c082f1097d019e031801d006a023c019801b07020be4142810b20d203fc9384063a186007403180350cba02842dc832d05f1018e05b8034803b015c00d800f165600145ef801d0142190c6268655006616fc03182f11715018e007803d006a41a438c8285188a26fca2182f880a3190c01bc5c125b50076002800f189a007413284e516562f7c8b08811137e1e2401b8f352692006c6158ac508de3a447bf401d806a0074047800f006a1aa45ef802d05f2006c6158645006e0a142dd9489171500766ab8034801f001400e8003001e1f14019805110b225ea028c0330006155c033400f801e014417c806301da0284035811117c2477c01b406b80a2155c15285e91bad018e00e8eb080a300747588035005a02843218003001e155c35d85b300d50076001806300a2007417c40638aae014415282f9007a00d403193db07ce2c9a031c8931b99014601e80352886018c592805109be138c6aa8b2680a300d401e944300c62c9403685d9005a028429480510d1219441cb87cc80db155c035c03300cf00345964051800a00cc0318b0f00a22cb42ec800f007a00d4016944301422c941cb891a80c7155c006803280ab0fc43ab4051a3be0be2007c4c3006a003c0288033000a000c5878a8905fa477c17c86a523a618dc0978d1f0d650146019804b859201162ab800c803b4924019400f803a0be40078005000600cc8ef8b0e803b003c0198035005a028400e80030aa1003e01980350096028401682f90ba211d400787dd0eaa4e04022404ba4720dc43db8743215200145b64045800a2f8201fc38105f100f6019803d0b92028401a86910d32527c17c8005000600fc022828517c203345874045807a00d43488699293e0be40028003007e0a140fd8b6d17c22c3c157839a807f000c01e80350d221a64a4f82f90b92028401f86430b5e01142e78b8d165a0bc403293cd099e0d3c26f851b185901169c48e810fb20bc4826927b160100fe01a86910d32527c17c80050b5e2f843918b0e807b0114019803d009602840028e29006a01445548be116da18e40e0803f04162c3c6ac914b28e1014602580a1000a38a42d78051158e015455e80599ad20d3438088b680ab00d4348806b12c901463488035006609f402a80511382133c0358c2c80ab00cc02580a103821a4401a80051c5201548a0898f00d62e0202ac1c1017900f602286910066012c00280a10c86) (ReplayFast.packedGroup 6 0xa0c00040eda0ca00ba05dcd6d00b901be134806e803f02ec00f400f8722003a074c385001d03961c5800e81b70e3c00740d7893a13f2005c4d5001502ee269800a816f134400540b58802002a056c685001501160d0804480a7449402940a989fe43e427e40a79df6036a052c6210949028626680948137040407880bb01c90216002806a80ff014420e8060805f01fc017831f010900be01780a9016e01fc053808187c6003a017c02f000a01fc0428155013602d414280b7021202943638080810b021401f80a8810b02dc042807f002e002407786430142002c04080d7098a029e44380a48143005c0778085010201fc00b80090c86035c2668dc7014901fe03f80e900fe16bc05080a70062040a053c0ed00ff02dc03f8085015a1914053808101af001405a82f50d761d6c465802e814f133c056407f815a133c056802f000a02d404080fb00fe002c32286bb0f26019440880a90bd60294134850d2192029a03fc0ad00fe035c0838269016d041e0528645000a029c32a80fb0e31035e08180ed01d216bc050803080ff01fc06b80ef007603aa06bc005016a01fc04282f5015a131c32286bb0eb600bc465808080ff01fc040409d90221a8a03fc0ad098e191403f8003014d01fe1108005016a027403f8027855e195417886bb0d6e45eca4480fd0e8a461427684eb01ae0b3412d90448013009c004401d804e007203fc02700fd014e0138052820b009c1b24103804e0ff2080c02707bd03fe013830c81ab009c06a40fb804e0aaa07bc027052103d6013829e81e7009c1fb40f1804e499a077c027206d03b601393a481d7009c57c40e9804e4c5a072c0270a1d038e013884681c3009c49040d9804e2382069c027197903460138baa819b009c5bf40cb804e304a063c0271841030e013895c8183009c4fb40bf804e282205cc02712e902de0138a06816b009c60f40ad804e324a054c02719f1029e0138b68814b009c67340a1804e250204ec027127d026e0138cba8133009c58f4097804e2d0204ac02714e9024e0138ad48117009c57e4089804e2bc2043c027157502160138afa8107009c6744081804e2f4203cc02717a501ce0138b0c80e3009c5ce406f804e2a52036c02716d501ae01389b280cf009c4d04063804e28b2030c02714c9016e0138a1680af009c51c4051804e2882025c02713c1011e013898a8083009c52c4039804e275201bc027192900be0138a80805b21a4005402387f6002a00fc4a10015002600480051831002600f89ff14f2008c0058307178e0bc40048cf1234e1ca40168df1008e322c26382910d1900b653c8bc7060e007c4ff800919e20a140118cb10a3254fa00fc9ff060e337c0178cb104d2194c8b08b6510221d345e382f1003e51c2011c9ff0046306426a8bc7006e00bc016403780462f1c60c800900720102016ccb1006e337a011c2b70046337c0168bc680470adc66f802307ce33c2011c6ad004500b657a802d099a2bd481b8269009601a4220404b96ca195428182f30326052c20e917b029e13546358cb0805f09a45b28bc700964304220801b00a2002c26a8401005e137c25d814f109a1c841fe868c805f00bc864405199be43046458a79055e012c21784e326be43f48b88ee9102209dc14187a120ea0e54071404b85e22f1a023cdf10881011617588a08083471453c8285119633c42f58af4807333c46778759209a1d6c8858879260a194c1c98bcb1961002660c8a7905e21aac67780090016008c57a903704fa35b405e8f4d0e5206fc5b2807d05663474645400989b21aac60c82f1093a00e40a780410b8e484c03f831700121d6c18482750d3e3742004c4c919de3064178910b0d76185430b80090131010653c8af505ca40dc13e8071011605ca01cc49d19de30641788039001201fc18b84c9095100e632a800316c9007e60c80090016337c4ff82f109aa0ff401b8cb12182322c03e8721003d00de8b0802f90221d3400f4009899200dc24e8c1905e2002466f81010e321a8c30c88110f420c5c25140099832002401b849d05ca082460c82f10b8e00bc658851913fe1ecca9f921304ea0934106828e806f16d4677402f8d560b942e394af0016055464584c7088208246778c1905e2000c17e802f04ea0934106812f242627fa017d16d0b3e41a2004ca7919de0bc467880090b9e0a148d38cb122da1d6c30a8111098e27fc6f88c8a805b306453c8d6d0eb241343ad874d0e52306417a85030b86133403e86bb1916185430d86a328c6137c2eb81008047171c149401f84d2045c1858b64802b0054916802d001a18e45fe801f0b8e1a9400a86890526002c1cb82fd007a44345fb84f700464c4c2c7901e805b00fc5ff401f96e20056006801517fe007c00a8bff001a00b41c08022805b012c519401f8c722c4a00ac5f5002a00341f380f717ed0056006808f001a00b45ff8bfd004a191426780150046163401b83e717ed005608888110b9e41ba006c0271801002e0058005002a00340078e7107c6300a00ac00f002a007c017800b07ca0e0466540378cba02d2017c02f002a00e401b801f03062d4200fc00b001a0c1c01782fd003e4faa01bc307005e002c00682fd27d60054534801f805a02740e780411f7d00560068269002a2c140068269002a007c50d8a8b038202f45a9401f801e)) (q (ReplayFast.packedGroup 6 0x3f8c24880e501d23f746818fde8017002406d8e3a8013083400493eb022e44d404f816e8013002489a815080130004004820d0006001417e80ab016202cc01080750016197c41b84911aae1a5c0068011001e04eca1f83ff12d60e7474e400f8002124441b865f000621dc160893508c23b541b7800e801b00040578043002620dc32f8005004202cc05880ab000602a406b80b5126a00341ff813b058218ec2f7928b001e000c00282fd2801003e001944f000d00361988ed501b9002e00080b3015e002c6ae8a3f016e39f2005c00b041a000c00282fd0a3a003409d8011001e0e9c74e40118006001417e8f40801f000c00282fd06c62762006c00b00ea02bc0558003028e04e401590d8801700040028021019202bc05880090cee050424c8d5d00160b040008499000604fc047800505fa18f46678935001a3f947ef83c9001e25444a78955087a4682007c0071e223ccc77781dd0ef10036001800505fa25fc44d89828017083405983a71a063822004c003000a0bf47f340018002002418f8009001600ec00d80c1000201ec006801b09ca012a006c00d0036000403d800310121a8c40c8729010a35b4061400d803602e2005c00d01d6002c00d80d501361aec01f875b018e02ec045400d80160a8c079800300a900260088001002a003c264801f0012006407c800d005e0cf417886268023006c00b400f8016003c00840198016004607f809b0049003e0008023002a007c00c800900f6079c19e8003008a2024236800d004e1a1c050800f0d46137c0088e5727ad003e408881310321ee43a087290a82003c10091c4804f007c17880e0804b002401a80a4802b0054355800109ae002c00182fd1b9a474c00d809b01ea03bc03d88090012190c24a8294802b009400081090029009607b800b003e0024321801b01ea03cc04d9068803f0214000801f0212002c012401f8016007c012c0810195007e04280330001006600c801b00320004005800305fa03e42be8c43003b03a471d401b888e000200cc067002e005400580090c86026c07f80830d6e413435a870101be1c842fa8221000201ec01a80031012161c8bd86a11fb2189c2a083c90c4a06a42f182e6802b021400580ff01ee026c00a80090c86000403d87b301a603440328060802b0004011801500f20f9c9e4804c802b0004011800b01fe03dc004864301363eac9e4801500ca02fa00bc0b9001601ac077809b0012190c96d80c2802b000403d807f01290046011801e801701a4000c0050002002c05f80110016026c041864500d6030c0328066802300e4005c26901060004005801100e601e40318285005e007438f4011819a002e000800b007e031a005c0010106002c036809700a2191426780648017002c00d8001022e465c0a78a8d0e9a1d6c267803727fe0102005c0010112045c041800b0c8a00fc01b400b85e2472c88c40018002019c00b800100160036040804c801709a401e40018006005c00a800d000203fc22080830012088401c83f1008e026c157865500d6038c831852b004d000600b800d002a1104004803d00020094065809907e2138c15786550eae14ac01740018036020c00582f10d761d6c00c80950002004200cc11702e2053c04e400d802e005422080830052006c006802505e200e435b800b230a09a408b830b012d00562e38030801b00bc00b8029015a0064004834d009e036402b80cb001a06fc0e381cd233a450400a87b701fe41343a1826901321954157804921920b3c08284df024e00b4053400d802e00a402780cb01060064004852b069a133ca478fd907ae1edc07f800d209a1d0c427805701b202649b48655055e012416686a1056a04140eb85cb24ae0244929404f802e0064004808305e2016200cc5c7003100a605686ab016e474a00bc0170072005c02780830052026c06a86450d1a1c8402d8003013100a606a86450172026c35d875b1196019a00bc017009e002402f84410012020c029865501ea013c267868d0e42016c1a6802880b7033404394e9005d014e02980170881014e07a804f00b6002402f84cf00a5017e0498071004a070405e802e80b703d401d801b00a7014c134807280a7020c35d875b00de013c46580f0809f020c02b804100b60bd403e87210186018c027826900a1013e8f1802e803300648e181cf011a013c1ea403180a600c200ac02500be0052070c0a5001101ee047807a814b189c017409d898a138c17880a505d2187c04e40898016020e2da802e8017002c26c84db01ce020c07680fb01c2022432286150082024c3519167119503ee01280cb0c8a1e64078c269013103b604180e70016136c03886450111038604180e70016136c07080890c8a185401b80410d46459c8d340e181ce002c26d808d0882020c044c4c322f6187c0764011802219141f880ec8107039c26c800b09b6130c27180cb009a004432280f10d1a1ca404a92db234e0224041808d01c20022078c5bf0b8616ec0048089011a020a073c4d9001603c427184d901e2136c00580fb00e209a4039935f10221e84073802e81f7136407880f505e203ec004808d07ce031a07dc2f109b6009426c80f100160d34012826901324f943c640f182ae032a070c00b07e216fc26c86430986037c39480ed0003138c27684eb01c2032c07e91c504ee) (q (ReplayFast.packedGroup 2 0x1c00a8fdd002601dc33d8d030019005637f800901ca38ea009c001070201740048e3b000a03a47f38fdf0d3a340c33d8ca88023000437f8009002638ea007c0010dfe002471d80111fbe003c009c0db019d004637f80090039003e9dd80e51fb9002e37f800a801b03a47ef400b800203140048e3b0016) (ReplayFast.packedGroup 0 0x1800b01460004008800f07021bfc0048e3b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33808 : (runProg 6 (evenMask 217) (s33808,get4 s33808 0) p33808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h40 h52 h63 h64 h76 h80 h84 h90 h92 h93 h94 h100 h102 h104 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R (R (R Z7757 u28 28) u52 52) u92 92),(R u1 Z4 1)⟩,⟨Z982,(R Z5048 u14 14),Z982,Z982⟩,⟨(R u121 Z2121 121),Z5623,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,(R Z6716 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R (R Z5188 u84 84) u117 117),Z1197,Z1197⟩,⟨Z2259,(R Z5770 u117 117),Z2259,Z2259⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6957 u52 52),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5419 u93 93) u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),Z5964,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3428,Z7277,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4958 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R (R Z5522 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2661,Z6360,Z2661,Z2661⟩,⟨Z3692,Z7584,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4063 u14 14),(R Z7795 u31 31),(R u65 Z26 65)⟩,⟨Z1076,(R Z5100 u84 84),Z1076,Z1076⟩,⟨Z2177,Z5650,Z2177,Z2177⟩,⟨(R u57 Z2941 57),(R (R Z6808 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4374 u93 93) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R Z5230 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,Z5794,Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6994 u28 28) u92 92),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4665,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1672 1),(R Z5444 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6044 u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3505,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R (R Z4977 u14 14) u93 93),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5552 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2732,Z6452,Z2732,Z2732⟩,⟨Z3735,Z7617,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4108 u14 14) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z5131 u84 84) u100 100),Z1112,Z1112⟩,⟨Z2210,(R Z5680 u100 100),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6842 u28 28) u92 92),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4411 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z5251 u100 100),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨Z2347,Z5818,Z2347,Z2347⟩,⟨Z3326,(R Z7075 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z587 76),(R Z4716 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u38 Z1718 38),Z5471,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2586 u52 52),Z6192,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3550,(R (R Z7457 u31 31) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z877,(R (R (R Z4998 u14 14) u100 100) u117 117),Z877,Z877⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5572 u93 93),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 Z2790 62),Z6512,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,(R (R Z7689 u28 28) u92 92),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5161 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2236,(R Z5700 u100 100),Z2236,Z2236⟩,⟨(R u121 Z3048 121),(R Z6902 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4464,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u92 92),Z5287,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2402,Z5844,Z2402,Z2402⟩,⟨Z3375,(R Z7218 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4923 u14 14) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5495 u117 117),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2637 u52 52),Z6268,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3619,Z7511,Z3619,Z3619⟩⟩,⟨⟨Z926,(R Z5027 u14 14),Z926,Z926⟩,⟨(R u40 Z2038 40),(R (R Z5594 u100 100) u117 117),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z2842 63),(R Z6580 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3830,(R (R (R Z7735 u28 28) u31 31) u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R (R (R Z7766 u28 28) u52 52) u92 92),(R u1 Z9 1)⟩,⟨Z1023,(R Z5054 u14 14),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z5629,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2925 u104 104),Z6725,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4323 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5210 u100 100),Z1203,Z1203⟩,⟨Z2271,Z5776,Z2271,Z2271⟩,⟨(R u62 Z3192 62),Z6971,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4615,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5425 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u40 Z2459 40),Z5980,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3445,(R (R Z7333 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R Z4963 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1829 40),(R (R Z5526 u93 93) u100 100),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2665,Z6392,Z2665,Z2665⟩,⟨Z3708,(R (R Z7591 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4071 u14 14),Z7802,(R u65 Z30 65)⟩,⟨Z1082,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1082,Z1082⟩,⟨(R Z2186 u122 122),(R Z5666 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6814,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4387 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1233 u84 84),(R Z5235 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2320 u61 61),Z5799,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3303 126),(R (R Z7000 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4680 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5448 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6057,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,(R Z7423 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z821 1),(R Z4983 u14 14),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5556 u93 93),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R Z2743 u61 61),Z6468,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3741,Z7636,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4115 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1123 u94 94),(R (R Z5135 u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2217,(R Z5685 u100 100),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6848 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z334,(R Z4421 u100 100),Z334,Z334⟩,⟨Z1341,(R Z5255 u100 100),Z1341,Z1341⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5823,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3335,(R Z7119 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z4907 u14 14) u84 84) u93 93),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1726,Z5476,Z1726,Z1726⟩,⟨Z2599,Z6208,Z2599,Z2599⟩,⟨Z3579,(R (R Z7466 u52 52) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z897,(R Z5013 u14 14),Z897,Z897⟩,⟨(R u7 Z1995 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),(R Z6528 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3789,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4206 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5166 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2240,Z5753,Z2240,Z2240⟩,⟨(R Z3069 u127 127),Z6916,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4485 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5292,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2413 63),Z5850,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3384,(R Z7239 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z4928 u14 14),Z683,Z683⟩,⟨Z1787,(R Z5504 u117 117),Z1787,Z1787⟩,⟨Z2644,(R Z6304 u80 80),Z2644,Z2644⟩,⟨Z3644,(R Z7520 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z942,(R (R Z5032 u14 14) u117 117),Z942,Z942⟩,⟨(R u40 Z2047 40),Z5610,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6596 u31 31) u52 52),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3840,(R (R (R Z7740 u28 28) u31 31) u92 92),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R Z7772 u31 31),(R u1 Z16 1)⟩,⟨Z1044,(R Z5065 u84 84),Z1044,Z1044⟩,⟨Z2151,Z5635,Z2151,Z2151⟩,⟨(R Z2929 u104 104),Z6757,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z290,Z4343,Z290,Z290⟩,⟨Z1208,(R Z5218 u117 117),Z1208,Z1208⟩,⟨(R u76 Z2278 76),(R Z5783 u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3197 126),(R Z6980 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4635 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1654 u92 92) u94 94),Z5433,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u40 Z2469 40),(R Z5996 u31 31),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3470,(R (R (R Z7353 u28 28) u31 31) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4969 u14 14) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1842 u52 52),(R (R Z5530 u93 93) u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2703,Z6408,Z2703,Z2703⟩,⟨Z3716,(R (R Z7596 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4081 u14 14),(R Z7828 u52 52),(R u65 Z34 65)⟩,⟨Z1097,(R Z5117 u84 84),Z1097,Z1097⟩,⟨Z2191,(R Z5670 u100 100),Z2191,Z2191⟩,⟨(R u121 Z2957 121),Z6828,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4395 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1251 57),Z5240,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,Z5805,Z2332,Z2332⟩,⟨(R Z3315 u127 127),Z7009,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4696 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1698 65),(R Z5452 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6076,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7443 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4987 u14 14) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z5562 u93 93) u117 117),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u62 Z2774 62),Z6492,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3757,(R (R Z7649 u28 28) u92 92),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4135 u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),(R Z5150 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2224,(R Z5690 u100 100),Z2224,Z2224⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6857,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4435,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R Z5273 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z5829,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R Z7139 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z615,(R (R Z4912 u14 14) u84 84),Z615,Z615⟩,⟨Z1736,Z5482,Z1736,Z1736⟩,⟨(R Z2610 u122 122),Z6232,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3594,(R (R Z7484 u52 52) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z909,(R (R Z5017 u14 14) u117 117),Z909,Z909⟩,⟨(R u71 Z2018 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2830 63),(R (R Z6548 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3806,(R Z7704 u31 31),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,Z4223,Z164,Z164⟩,⟨(R u71 Z1174 71),(R Z5170 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z5758,Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),Z6926,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4495 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1504 62),Z5296,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2428,Z5860,Z2428,Z2428⟩,⟨Z3390,(R (R Z7253 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4933 u14 14) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1808,(R Z5512 u93 93),Z1808,Z1808⟩,⟨Z2649,(R Z6324 u80 80),Z2649,Z2649⟩,⟨Z3651,(R (R Z7525 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R Z964 u84 84),(R Z5037 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),Z5614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2876 u127 127),(R Z6648 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3860,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7784 u31 31),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R (R Z5090 u84 84) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2162,Z5641,Z2162,Z2162⟩,⟨(R u57 Z2936 57),(R (R Z6796 u28 28) u92 92),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4359,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1222,(R Z5225 u93 93),Z1222,Z1222⟩,⟨(R u76 Z2287 76),Z5790,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3207 126),(R Z6990 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4655,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨Z2486,Z6020,Z2486,Z2486⟩,⟨Z3488,(R Z7375 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z4973 u14 14) u93 93),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1897,(R (R Z5547 u93 93) u117 117),Z1897,Z1897⟩,⟨(R (R Z2716 u84 84) u100 100),Z6424,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3727,(R (R Z7603 u31 31) u52 52),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4096 u14 14),(R Z7849 u52 52),(R u1 Z38 1)⟩,⟨Z1102,(R Z5125 u84 84),Z1102,Z1102⟩,⟨Z2198,(R Z5675 u100 100),Z2198,Z2198⟩,⟨(R u121 Z2961 121),Z6835,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4403 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,(R Z5811 u117 117),Z2342,Z2342⟩,⟨Z3320,Z7031,Z3320,Z3320⟩⟩,⟨⟨Z545,Z4704,Z545,Z545⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6176 u80 80),Z2560,Z2560⟩,⟨Z3534,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4994 u14 14) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R Z5567 u93 93),Z1977,Z1977⟩,⟨(R u62 Z2783 62),(R Z6500 u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3776,Z7672,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5155 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2232,(R Z5695 u100 100),Z2232,Z2232⟩,⟨(R u57 Z3033 57),(R Z6867 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4451,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1385,Z5278,Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z5835,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R Z7189 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5488,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2625,Z6248,Z2625,Z2625⟩,⟨Z3614,Z7494,Z3614,Z3614⟩⟩,⟨⟨Z919,(R Z5022 u14 14),Z919,Z919⟩,⟨(R u71 Z2023 71),(R Z5590 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2836 63),(R (R Z6568 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3826,Z7729,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z194,Z4235,Z194,Z194⟩,⟨Z1189,(R Z5181 u84 84),Z1189,Z1189⟩,⟨Z2250,Z5765,Z2250,Z2250⟩,⟨Z3114,(R Z6939 u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z421 65),(R Z4508 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,(R Z5307 u117 117),Z1585,Z1585⟩,⟨Z2449,(R Z5869 u117 117),Z2449,Z2449⟩,⟨Z3422,(R Z7261 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z705,(R Z4953 u14 14),Z705,Z705⟩,⟨(R Z1816 u100 100),(R Z5516 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2656,(R Z6348 u80 80),Z2656,Z2656⟩,⟨Z3672,Z7577,Z3672,Z3672⟩⟩,⟨⟨Z969,(R Z5042 u14 14),Z969,Z969⟩,⟨(R u121 Z2112 121),Z5619,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6704 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3864,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R (R Z7763 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5049 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2123 121),Z5625,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2913,Z6718,Z2913,Z2913⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1199,(R Z5190 u84 84),Z1199,Z1199⟩,⟨(R Z2264 u12 12),Z5771,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3123 u92 92) u122 122),(R (R Z6961 u28 28) u92 92),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4603,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u127 127),(R Z5421 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3430,(R Z7294 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z4959 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u40 Z1823 40),(R (R Z5523 u93 93) u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2662,(R (R Z6364 u28 28) u92 92),Z2662,Z2662⟩,⟨Z3696,(R (R (R Z7588 u28 28) u31 31) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4064 u14 14),(R (R Z7796 u31 31) u52 52),(R u65 Z27 65)⟩,⟨Z1077,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1077,Z1077⟩,⟨Z2180,(R Z5663 u100 100),Z2180,Z2180⟩,⟨(R u57 Z2945 57),(R Z6809 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4375 u93 93) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1230 u84 84),(R (R Z5231 u93 93) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2316 u61 61),Z5796,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z6995 u28 28) u92 92),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4667,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1674 1),(R Z5445 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6048,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3509,(R Z7416 u80 80),Z3509,Z3509⟩⟩,⟨⟨Z811,(R (R Z4979 u14 14) u100 100),Z811,Z811⟩,⟨(R Z1923 u117 117),(R Z5553 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2735,(R (R Z6456 u28 28) u92 92),Z2735,Z2735⟩,⟨Z3737,(R (R Z7633 u28 28) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4111 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5132 u84 84) u100 100),Z1114,Z1114⟩,⟨Z2212,(R Z5681 u100 100),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6844 u28 28) u92 92),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4412 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5252 u100 100),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2348,(R Z5819 u117 117),Z2348,Z2348⟩,⟨Z3327,(R (R Z7097 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4723,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1720,Z5473,Z1720,Z1720⟩,⟨Z2589,(R (R Z6196 u28 28) u92 92),Z2589,Z2589⟩,⟨Z3572,(R (R Z7458 u31 31) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z880,(R (R Z4999 u14 14) u100 100),Z880,Z880⟩,⟨(R u7 Z1990 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6520,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3784,(R (R Z7690 u28 28) u92 92),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4199 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5162 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2237,(R (R Z5702 u100 100) u117 117),Z2237,Z2237⟩,⟨(R u121 Z3058 121),Z6906,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4476 u100 100),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1455,(R Z5288 u117 117),Z1455,Z1455⟩,⟨(R u63 Z2404 63),Z5845,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3376,Z7227,Z3376,Z3376⟩⟩,⟨⟨Z647,(R Z4924 u14 14),Z647,Z647⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨Z2640,Z6272,Z2640,Z2640⟩,⟨Z3620,(R (R Z7512 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z938,(R Z5029 u14 14),Z938,Z938⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5595 u100 100),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2848,(R Z6588 u31 31),Z2848,Z2848⟩,⟨Z3833,(R (R (R Z7737 u28 28) u31 31) u92 92),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R (R Z7767 u28 28) u92 92),(R u1 Z12 1)⟩,⟨Z1032,(R (R Z5059 u84 84) u93 93),Z1032,Z1032⟩,⟨Z2131,Z5630,Z2131,Z2131⟩,⟨Z2926,Z6748,Z2926,Z2926⟩⟩,⟨⟨Z247,(R Z4324 u100 100),Z247,Z247⟩,⟨Z1205,Z5214,Z1205,Z1205⟩,⟨(R u76 Z2272 76),Z5777,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3193 62),(R (R Z6972 u28 28) u92 92),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4623,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5427 u93 93) u117 117),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2461,Z5984,Z2461,Z2461⟩,⟨Z3446,(R Z7334 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R Z4964 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1831 40),(R (R Z5527 u93 93) u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2693,(R Z6396 u52 52),Z2693,Z2693⟩,⟨Z3710,(R (R Z7593 u28 28) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4072 u14 14),Z7812,(R u65 Z31 65)⟩,⟨Z1084,(R (R Z5112 u84 84) u93 93),Z1084,Z1084⟩,⟨(R Z2187 u122 122),(R Z5667 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2954 121),Z6815,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4391 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1234 u84 84),Z5237,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2321 u61 61),Z5800,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3304 126),(R Z7002 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4684,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5449 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,(R Z7433 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R Z4984 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5557 u93 93),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R Z2744 u61 61),Z6472,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3750,Z7639,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4116 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u94 94),(R (R Z5136 u84 84) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2220,(R Z5687 u100 100),Z2220,Z2220⟩,⟨(R u57 Z3020 57),(R Z6849 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4423 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1355,(R Z5256 u100 100),Z1355,Z1355⟩,⟨(R u62 Z2360 62),Z5825,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3337,Z7127,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z4908 u14 14) u84 84),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1727,(R Z5477 u117 117),Z1727,Z1727⟩,⟨Z2602,Z6212,Z2602,Z2602⟩,⟨Z3589,(R Z7467 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z899 90),(R Z5014 u14 14),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1996 7),(R Z5578 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z6532,Z2825,Z2825⟩,⟨Z3801,(R (R Z7696 u28 28) u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,(R Z4208 u100 100),Z141,Z141⟩,⟨(R u71 Z1169 71),(R Z5167 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2241,Z5754,Z2241,Z2241⟩,⟨Z3071,Z6920,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z395 1),(R Z4486 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5293,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2415 63),Z5855,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3385,Z7240,Z3385,Z3385⟩⟩,⟨⟨Z687,(R Z4929 u14 14),Z687,Z687⟩,⟨Z1788,Z5506,Z1788,Z1788⟩,⟨Z2645,(R (R (R Z6312 u28 28) u80 80) u92 92),Z2645,Z2645⟩,⟨Z3645,(R (R (R Z7522 u28 28) u31 31) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z943,(R Z5033 u14 14),Z943,Z943⟩,⟨(R u40 Z2055 40),Z5611,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6600 u31 31),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3854,(R (R Z7741 u28 28) u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R Z7775 u31 31),(R u1 Z17 1)⟩,⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨Z2157,Z5636,Z2157,Z2157⟩,⟨(R Z2930 u104 104),(R Z6764 u80 80),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z294,Z4348,Z294,Z294⟩,⟨Z1210,Z5219,Z1210,Z1210⟩,⟨Z2280,(R Z5784 u117 117),Z2280,Z2280⟩,⟨(R u126 Z3198 126),Z6981,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z473,(R Z4636 u117 117),Z473,Z473⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z5434,(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u40 Z2472 40),Z6000,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3471,(R (R Z7355 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4970 u14 14) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,(R Z5542 u93 93),Z1871,Z1871⟩,⟨(R Z2713 u100 100),(R (R Z6409 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3719,(R Z7597 u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R Z4083 u14 14),Z7829,Z35⟩,⟨Z1098,(R Z5118 u84 84),Z1098,Z1098⟩,⟨Z2194,(R Z5672 u100 100),Z2194,Z2194⟩,⟨(R u121 Z2958 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4396 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5241,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2334,(R Z5807 u117 117),Z2334,Z2334⟩,⟨Z3317,(R Z7014 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z526 76),Z4699,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1700 65),Z5464,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3525,(R (R (R (R Z7444 u28 28) u31 31) u80 80) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z847 65),(R Z4989 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1942 38),(R Z5563 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u62 Z2777 62),(R (R Z6493 u28 28) u92 92),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3760,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4136 u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5151 u84 84),Z1129,Z1129⟩,⟨Z2226,(R Z5691 u100 100),Z2226,Z2226⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6859,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4439,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z5274,Z1378,Z1378⟩,⟨(R u126 Z2380 126),Z5830,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,Z7145,Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R Z4913 u14 14) u84 84),Z618,Z618⟩,⟨Z1746,(R Z5484 u117 117),Z1746,Z1746⟩,⟨(R Z2611 u122 122),(R Z6236 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3595,(R (R Z7488 u52 52) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u90 Z910 90),(R Z5018 u14 14),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2019 71),(R Z5584 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,(R (R Z6560 u28 28) u92 92),Z2831,Z2831⟩,⟨Z3809,Z7708,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4224,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1175 71),(R Z5175 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z5759,Z2245,Z2245⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6933 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4500 u100 100) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1509 62),(R Z5299 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,(R Z5863 u117 117),Z2432,Z2432⟩,⟨Z3412,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4934 u14 14),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1813 u100 100),(R Z5513 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2651,(R Z6328 u80 80),Z2651,Z2651⟩,⟨Z3654,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3654,Z3654⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5038 u14 14) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2095 57),Z5615,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6652,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3861,(R (R Z7747 u28 28) u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4051 u14 14) u84 84),(R Z7791 u31 31),(R u65 Z21 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5094 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2164,Z5645,Z2164,Z2164⟩,⟨(R u57 Z2937 57),Z6799,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4360,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1223,(R Z5226 u93 93),Z1223,Z1223⟩,⟨(R Z2289 u100 100),Z5791,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6991,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4656,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u104 104),(R Z6024 u52 52),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3498,Z7382,Z3498,Z3498⟩⟩,⟨⟨(R (R Z781 u12 12) u14 14),(R (R Z4974 u14 14) u93 93),(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5548 u93 93),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6428,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3729,(R Z7604 u31 31),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4099 u14 14),(R Z7851 u52 52),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5128 u84 84) u100 100),Z1103,Z1103⟩,⟨Z2204,(R (R Z5676 u100 100) u117 117),Z2204,Z2204⟩,⟨(R u121 Z2962 121),(R (R (R Z6839 u28 28) u31 31) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4404 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,(R Z5812 u117 117),Z2344,Z2344⟩,⟨Z3321,(R Z7032 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z574 76),(R Z4711 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1706,Z5468,Z1706,Z1706⟩,⟨(R Z2581 u52 52),Z6180,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3545,(R (R Z7453 u31 31) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4995 u14 14) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5568 u93 93) u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6501,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,⟨Z3778,Z7684,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4180 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5157 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,(R Z5696 u100 100),Z2233,Z2233⟩,⟨(R u57 Z3034 57),Z6868,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4455 u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1386,Z5280,Z1386,Z1386⟩,⟨(R u126 Z2393 126),(R Z5839 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,(R Z7194 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z625,(R (R Z4918 u14 14) u84 84),Z625,Z625⟩,⟨(R (R Z1761 u100 100) u102 102),Z5489,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2632,Z6252,Z2632,Z2632⟩,⟨Z3615,Z7497,Z3615,Z3615⟩⟩,⟨⟨Z921,(R Z5023 u14 14),Z921,Z921⟩,⟨(R Z2024 u104 104),(R Z5591 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2837,(R Z6572 u31 31),Z2837,Z2837⟩,⟨Z3827,(R Z7732 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4236,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1191,(R Z5184 u84 84),Z1191,Z1191⟩,⟨Z2253,Z5766,Z2253,Z2253⟩,⟨(R Z3118 u122 122),(R Z6943 u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4559,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u93 93),(R Z5308 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2450 u127 127),Z5874,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3424,(R Z7262 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4954 u14 14) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,(R (R Z5517 u93 93) u117 117),Z1817,Z1817⟩,⟨Z2658,Z6352,Z2658,Z2658⟩,⟨Z3674,(R (R Z7578 u28 28) u92 92),Z3674,Z3674⟩⟩,⟨⟨Z971,(R (R Z5043 u14 14) u117 117),Z971,Z971⟩,⟨(R u121 Z2115 121),Z5620,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2905,Z6708,Z2905,Z2905⟩,⟨Z3866,(R (R Z7753 u28 28) u92 92),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R (R (R Z7764 u28 28) u52 52) u92 92),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5051 u14 14) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2125 121),Z5626,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2917,(R (R Z6721 u28 28) u92 92),Z2917,Z2917⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1200,(R Z5208 u93 93),Z1200,Z1200⟩,⟨(R Z2267 u12 12),Z5772,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6962 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5423 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2455,(R Z5972 u80 80),Z2455,Z2455⟩,⟨Z3441,(R Z7295 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4960 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1825 40),(R (R Z5524 u93 93) u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2663,(R Z6368 u31 31),Z2663,Z2663⟩,⟨Z3706,(R (R Z7589 u28 28) u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4067 u14 14) u93 93),Z7799,(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5107 u84 84) u93 93),Z1079,Z1079⟩,⟨(R Z2183 u122 122),(R Z5664 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4383 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1231 u84 84),(R Z5232 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2318 u61 61),Z5797,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3301 126),(R (R Z6997 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4668,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1677 1),(R Z5446 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2506 u80 80) u104 104),Z6052,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3510,(R Z7420 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),(R Z4981 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5554 u93 93),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R Z2740 u61 61),(R Z6460 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3738,(R Z7634 u31 31),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4112 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R (R Z5133 u84 84) u100 100),Z1115,Z1115⟩,⟨Z2213,(R Z5682 u100 100),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4415 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5253 u100 100),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),Z5820,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,Z7107,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4904 u14 14) u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u38 Z1723 38),Z5474,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2590,(R Z6200 u31 31),Z2590,Z2590⟩,⟨Z3574,(R Z7464 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5000 u14 14) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1992 7),(R Z5574 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z6524,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3786,(R (R Z7693 u28 28) u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5163 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2238,(R (R Z5703 u100 100) u117 117),Z2238,Z2238⟩,⟨(R u121 Z3059 121),Z6909,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4477 u100 100),Z387,Z387⟩,⟨Z1464,Z5289,Z1464,Z1464⟩,⟨(R u63 Z2407 63),(R Z5847 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3380,Z7237,Z3380,Z3380⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4925 u14 14) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,⟨Z2642,Z6292,Z2642,Z2642⟩,⟨Z3633,Z7515,Z3633,Z3633⟩⟩,⟨⟨Z940,(R Z5030 u14 14),Z940,Z940⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5596 u100 100),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2857,(R Z6589 u31 31),Z2857,Z2857⟩,⟨Z3835,(R (R (R Z7738 u28 28) u31 31) u92 92),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R (R (R Z7768 u28 28) u52 52) u92 92),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5061 u84 84) u100 100),Z1038,Z1038⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨(R Z2927 u104 104),(R Z6749 u80 80),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R Z268 u14 14),Z4335,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1206,Z5215,Z1206,Z1206⟩,⟨Z2274,(R Z5779 u117 117),Z2274,Z2274⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6973 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4624,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1641,(R Z5429 u93 93),Z1641,Z1641⟩,⟨(R u40 Z2463 40),Z5988,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3449,Z7340,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4966 u14 14) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1833,Z1833⟩,⟨Z2694,Z6400,Z2694,Z2694⟩,⟨Z3712,(R (R Z7594 u28 28) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4074 u14 14) u100 100),(R Z7813 u52 52),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5113 u84 84) u93 93),Z1088,Z1088⟩,⟨(R Z2188 u122 122),(R (R Z5668 u100 100) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2955 121),Z6817,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z5238,Z1235,Z1235⟩,⟨Z2323,Z5802,Z2323,Z2323⟩,⟨(R u126 Z3305 126),(R Z7003 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4687,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),(R (R Z5450 u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R (R Z6064 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R (R Z7435 u31 31) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R Z4985 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1931 38),(R Z5559 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2745 u61 61),Z6484,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3754,(R Z7641 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4121 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),(R Z5148 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2222,(R Z5688 u100 100),Z2222,Z2222⟩,⟨(R u57 Z3021 57),(R Z6852 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4424 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5268,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5826,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3339,(R (R Z7129 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R Z4909 u14 14) u84 84) u100 100),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u38 Z1729 38),Z5479,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2607 u122 122),Z6224,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3591,(R Z7471 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u90 Z907 90),(R Z5015 u14 14),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1997 7),(R Z5579 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,(R (R (R Z6536 u28 28) u31 31) u92 92),Z2826,Z2826⟩,⟨Z3803,(R Z7699 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4216,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z5755,Z2242,Z2242⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6922 u28 28) u92 92),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4487 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1472 u61 61),(R Z5294 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2417 63),(R Z5857 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3386,Z7247,Z3386,Z3386⟩⟩,⟨⟨Z696,(R Z4931 u14 14),Z696,Z696⟩,⟨Z1790,(R (R Z5509 u93 93) u100 100),Z1790,Z1790⟩,⟨Z2646,(R (R Z6316 u31 31) u80 80),Z2646,Z2646⟩,⟨Z3647,(R (R Z7523 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z958,(R Z5034 u14 14),Z958,Z958⟩,⟨Z2083,Z5612,Z2083,Z2083⟩,⟨(R Z2874 u117 117),Z6632,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3858,(R (R Z7742 u28 28) u92 92),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R Z7778 u31 31),(R u1 Z18 1)⟩,⟨Z1049,(R (R Z5069 u84 84) u117 117),Z1049,Z1049⟩,⟨Z2159,(R Z5639 u117 117),Z2159,Z2159⟩,⟨(R u57 Z2933 57),Z6766,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4352,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1212,Z5220,Z1212,Z1212⟩,⟨(R u76 Z2281 76),Z5786,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3201 126),(R (R Z6982 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4643,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5435,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2477 u64 64),Z6008,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3472,(R (R Z7356 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨Z778,(R (R Z4971 u14 14) u93 93),Z778,Z778⟩,⟨(R u38 Z1873 38),(R Z5544 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2714 u84 84),(R (R Z6412 u28 28) u92 92),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3722,(R Z7598 u31 31),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4084 u14 14),(R Z7838 u52 52),(R u1 Z36 1)⟩,⟨Z1100,(R Z5119 u84 84),Z1100,Z1100⟩,⟨Z2196,(R Z5673 u100 100),Z2196,Z2196⟩,⟨(R u121 Z2959 121),Z6831,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4399 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5242,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2336,Z5808,Z2336,Z2336⟩,⟨Z3318,Z7021,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z529 76),Z4700,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1701 65),Z5465,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6128,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,(R (R (R Z7446 u28 28) u80 80) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4992 u14 14) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1943 38),(R Z5564 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z6496 u28 28) u92 92),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3763,(R (R Z7651 u28 28) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4144 u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,(R Z5693 u100 100),Z2228,Z2228⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6861 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4443,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1379,Z5275,Z1379,Z1379⟩,⟨(R u126 Z2384 126),(R Z5832 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,(R Z7172 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4914 u14 14) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨(R Z2612 u122 122),Z6240,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3596,(R (R Z7491 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R Z913 u84 84),(R Z5019 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5588 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2833 63),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3823,Z7717,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4227,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1182,(R Z5176 u84 84),Z1182,Z1182⟩,⟨Z2247,Z5761,Z2247,Z2247⟩,⟨Z3102,(R Z6935 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z415 65),(R Z4504 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1515 62),Z5301,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2434,(R Z5864 u117 117),Z2434,Z2434⟩,⟨Z3413,(R Z7257 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R Z703 u94 94),(R Z4935 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1814 u100 100),(R Z5514 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,(R Z6340 u80 80),Z2652,Z2652⟩,⟨Z3661,(R (R Z7530 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨(R Z967 u84 84),(R Z5039 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2099 57),Z5617,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,Z6664,Z2878,Z2878⟩,⟨Z3862,(R (R Z7748 u28 28) u92 92),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4055 u14 14),(R (R Z7792 u31 31) u52 52),(R u65 Z22 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5096 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2171,(R Z5647 u117 117),Z2171,Z2171⟩,⟨(R u57 Z2939 57),Z6802,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4363,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1224,(R Z5228 u93 93),Z1224,Z1224⟩,⟨Z2295,(R Z5792 u117 117),Z2295,Z2295⟩,⟨(R u63 Z3228 63),(R (R (R Z6992 u28 28) u31 31) u92 92),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4659 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1666 1),(R Z5439 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6028,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3501,(R Z7397 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4975 u14 14) u93 93) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5549 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6440,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3732,Z7605,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4103 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z5129 u84 84) u100 100),Z1105,Z1105⟩,⟨Z2207,(R Z5677 u100 100),Z2207,Z2207⟩,⟨(R u121 Z2963 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4407 u93 93) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1322 90),(R Z5248 u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,Z5814,Z2345,Z2345⟩,⟨Z3322,(R Z7036 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z576 76),(R Z4712 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1712,(R Z5469 u117 117),Z1712,Z1712⟩,⟨(R Z2582 u52 52),Z6184,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3547,(R (R Z7454 u31 31) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4996 u14 14) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5569 u93 93),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 Z2787 62),Z6508,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3780,(R Z7685 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5158 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,(R (R Z5698 u100 100) u117 117),Z2234,Z2234⟩,⟨(R u121 Z3046 121),(R Z6879 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4459,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1389 u92 92),(R Z5281 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2396 u102 102),Z5840,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3372,(R Z7195 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z629,(R (R Z4919 u14 14) u84 84),Z629,Z629⟩,⟨(R Z1762 u100 100),(R Z5490 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2634 u52 52),(R (R Z6256 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3616,(R (R Z7502 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z922,(R Z5024 u14 14),Z922,Z922⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5592 u100 100),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u63 Z2839 63),(R Z6576 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3828,(R (R (R Z7733 u28 28) u31 31) u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5185 u84 84),Z1193,Z1193⟩,⟨Z2254,Z5768,Z2254,Z2254⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z6945 u80 80),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5310,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z5918 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3425,Z7269,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4956 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 Z1819 40),(R Z5518 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2659,Z6356,Z2659,Z2659⟩,⟨Z3689,(R Z7579 u31 31),Z3689,Z3689⟩⟩,⟨⟨Z973,(R Z5044 u14 14),Z973,Z973⟩,⟨(R u121 Z2117 121),(R Z5621 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2908,Z6714,Z2908,Z2908⟩,⟨Z3868,(R (R Z7755 u28 28) u92 92),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R (R Z7765 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5052 u14 14) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z5628 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2922,Z6723,Z2922,Z2922⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4321 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,Z5209,Z1202,Z1202⟩,⟨Z2269,(R Z5775 u117 117),Z2269,Z2269⟩,⟨(R u62 Z3191 62),Z6963,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,(R Z4608 u117 117),Z440,Z440⟩,⟨Z1606,(R Z5424 u93 93),Z1606,Z1606⟩,⟨Z2458,Z5976,Z2458,Z2458⟩,⟨Z3443,(R (R Z7322 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4962 u14 14) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R (R Z5525 u93 93) u100 100),Z1827,Z1827⟩,⟨Z2664,Z6376,Z2664,Z2664⟩,⟨Z3707,(R (R Z7590 u28 28) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4068 u14 14) u93 93),(R Z7801 u52 52),(R u65 Z29 65)⟩,⟨Z1080,(R (R Z5108 u84 84) u93 93),Z1080,Z1080⟩,⟨(R Z2185 u122 122),(R Z5665 u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4384 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1232,(R Z5233 u93 93),Z1232,Z1232⟩,⟨(R Z2319 u61 61),(R Z5798 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3302 126),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,Z4675,Z493,Z493⟩,⟨(R u1 Z1678 1),(R Z5447 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3512,(R Z7422 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R Z4982 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R (R Z5555 u93 93) u117 117),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z2741 u61 61),Z6464,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3739,Z7635,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4113 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1121,Z1121⟩,⟨Z2216,(R (R Z5683 u100 100) u117 117),Z2216,Z2216⟩,⟨Z3018,(R (R Z6847 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),(R Z4416 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R Z5254 u100 100) u117 117),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z5821,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,Z7117,Z3333,Z3333⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z4906 u14 14) u84 84),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u38 Z1724 38),Z5475,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2598,Z6204,Z2598,Z2598⟩,⟨Z3575,(R Z7465 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u90 Z895 90),(R Z5012 u14 14),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1993 7),(R Z5575 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),(R Z6525 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3787,(R (R Z7694 u28 28) u92 92),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4203,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5165 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2239,(R Z5705 u100 100),Z2239,Z2239⟩,⟨(R u121 Z3060 121),Z6910,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4480 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5290,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2411 63),(R Z5848 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3382,(R (R Z7238 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),(R Z4927 u14 14),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨Z2643,(R Z6300 u80 80),Z2643,Z2643⟩,⟨Z3642,Z7518,Z3642,Z3642⟩⟩,⟨⟨Z941,(R Z5031 u14 14),Z941,Z941⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5608,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2858,(R Z6592 u31 31),Z2858,Z2858⟩,⟨Z3837,(R (R (R (R Z7739 u28 28) u31 31) u52 52) u92 92),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7769 u31 31),(R u1 Z15 1)⟩,⟨Z1041,(R Z5064 u84 84),Z1041,Z1041⟩,⟨Z2141,(R Z5634 u117 117),Z2141,Z2141⟩,⟨(R Z2928 u104 104),Z6751,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z287,Z4339,Z287,Z287⟩,⟨Z1207,Z5216,Z1207,Z1207⟩,⟨(R u76 Z2275 76),Z5781,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3195 126),Z6976,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4631,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5431 u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2467,(R (R Z5992 u28 28) u92 92),Z2467,Z2467⟩,⟨Z3469,Z7342,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4967 u14 14) u93 93) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1836 40),(R (R Z5529 u93 93) u100 100),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2697,Z6404,Z2697,Z2697⟩,⟨Z3713,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4076 u14 14) u100 100),Z7822,(R u65 Z33 65)⟩,⟨Z1092,(R (R Z5115 u84 84) u100 100),Z1092,Z1092⟩,⟨Z2189,(R Z5669 u100 100),Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R (R Z6819 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4393 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2326,(R Z5803 u117 117),Z2326,Z2326⟩,⟨(R u126 Z3306 126),(R Z7008 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z519,(R Z4695 u117 117),Z519,Z519⟩,⟨(R u65 Z1695 65),(R Z5451 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6068 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,(R Z7436 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R Z4986 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5561 u93 93),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2772,(R Z6488 u52 52),Z2772,Z2772⟩,⟨Z3756,(R (R (R Z7643 u28 28) u31 31) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),(R Z5149 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2223,(R (R Z5689 u100 100) u117 117),Z2223,Z2223⟩,⟨(R u57 Z3022 57),Z6856,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4431,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5270,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z5828 u117 117),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3341,(R (R (R Z7135 u28 28) u52 52) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4911 u14 14) u84 84),Z599,Z599⟩,⟨Z1732,Z5481,Z1732,Z1732⟩,⟨(R Z2608 u122 122),(R Z6228 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3593,(R Z7473 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z908 90),(R Z5016 u14 14),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2016 71),(R (R Z5581 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2827 63),(R (R Z6544 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3805,(R (R Z7703 u31 31) u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4219,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5169 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,(R Z5757 u117 117),Z2243,Z2243⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6923 u31 31),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4488 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5295,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2423,(R Z5858 u117 117),Z2423,Z2423⟩,⟨Z3388,(R (R (R Z7248 u28 28) u31 31) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4932 u14 14),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1805,(R Z5511 u93 93),Z1805,Z1805⟩,⟨Z2647,(R Z6320 u80 80),Z2647,Z2647⟩,⟨Z3649,(R (R Z7524 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨Z961,(R Z5036 u14 14),Z961,Z961⟩,⟨(R u57 Z2086 57),(R Z5613 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6644,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3859,(R (R Z7744 u28 28) u92 92),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z7779 u31 31),(R u65 Z19 65)⟩,⟨(R Z1070 u93 93),(R Z5071 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2161,Z5640,Z2161,Z2161⟩,⟨(R u57 Z2935 57),(R (R (R Z6783 u28 28) u80 80) u92 92),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4356 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1217,(R (R Z5223 u93 93) u100 100),Z1217,Z1217⟩,⟨(R u76 Z2284 76),Z5789,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3202 126),Z6985,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4644,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),Z5436,(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨Z2481,Z6016,Z2481,Z2481⟩,⟨Z3475,(R Z7364 u31 31),Z3475,Z3475⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z4972 u14 14) u93 93),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u38 Z1879 38),(R Z5545 u93 93),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6416 u31 31),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3725,(R Z7601 u31 31),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4092 u14 14),(R Z7840 u52 52),(R u1 Z37 1)⟩,⟨Z1101,(R Z5124 u84 84),Z1101,Z1101⟩,⟨Z2197,(R Z5674 u100 100),Z2197,Z2197⟩,⟨(R u121 Z2960 121),Z6832,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4400 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5243 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2339,Z5809,Z2339,Z2339⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨Z535,Z4703,Z535,Z535⟩,⟨(R u65 Z1703 65),Z5466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6172,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4993 u14 14) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1949 38),(R Z5566 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u62 Z2781 62),(R Z6497 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3775,(R Z7654 u31 31),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4172 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5154 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,(R (R Z5694 u100 100) u117 117),Z2230,Z2230⟩,⟨(R u57 Z3032 57),Z6865,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4447,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z5277,Z1384,Z1384⟩,⟨(R u126 Z2386 126),(R Z5833 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,Z7175,Z3355,Z3355⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4915 u14 14) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5486,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2613,Z6244,Z2613,Z2613⟩,⟨Z3613,(R Z7492 u31 31),Z3613,Z3613⟩⟩,⟨⟨Z917,(R Z5021 u14 14),Z917,Z917⟩,⟨(R u71 Z2022 71),(R Z5589 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2834 63),(R (R Z6565 u28 28) u92 92),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3825,(R Z7728 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4228,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1187,(R Z5180 u84 84),Z1187,Z1187⟩,⟨Z2248,Z5763,Z2248,Z2248⟩,⟨Z3105,(R (R (R Z6936 u28 28) u80 80) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z418 65),(R Z4507 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1584,Z5305,Z1584,Z1584⟩,⟨(R Z2448 u127 127),Z5866,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3415,(R Z7258 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4952 u14 14) u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1815 u100 100),(R Z5515 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,(R (R Z6344 u52 52) u80 80),Z2655,Z2655⟩,⟨Z3663,(R (R Z7568 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨(R Z968 u84 84),(R Z5040 u14 14),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2105,Z5618,Z2105,Z2105⟩,⟨(R u40 Z2888 40),Z6672,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨Z3863,(R (R Z7750 u28 28) u92 92),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u14 14),(R (R Z7794 u31 31) u52 52),(R u65 Z23 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5099 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2173,(R Z5648 u117 117),Z2173,Z2173⟩,⟨(R u57 Z2940 57),Z6806,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4371 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1228,(R Z5229 u93 93),Z1228,Z1228⟩,⟨Z2302,Z5793,Z2302,Z2302⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6993 u28 28) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4663,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u1 Z1668 1),Z5441,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2503 u80 80),Z6036,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3503,(R Z7411 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4976 u14 14) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5551 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2723,Z6448,Z2723,Z2723⟩,⟨Z3733,(R Z7616 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4107 u14 14) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5130 u84 84) u100 100),Z1108,Z1108⟩,⟨Z2209,(R Z5678 u100 100),Z2209,Z2209⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6841 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4408 u93 93) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5249 u100 100),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2346,Z5817,Z2346,Z2346⟩,⟨Z3324,(R Z7074 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z581 76),(R Z4713 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1714,Z5470,Z1714,Z1714⟩,⟨Z2585,Z6188,Z2585,Z2585⟩,⟨Z3548,(R (R Z7455 u31 31) u80 80),Z3548,Z3548⟩⟩,⟨⟨Z864,(R (R Z4997 u14 14) u100 100),Z864,Z864⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5570 u93 93),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6509,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3782,(R (R (R Z7688 u28 28) u31 31) u92 92),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4195,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5160 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2235,(R Z5699 u100 100),Z2235,Z2235⟩,⟨(R u121 Z3047 121),(R (R Z6891 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4463,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1390 u92 92),Z5285,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3373,(R (R Z7217 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z632,(R Z4922 u14 14),Z632,Z632⟩,⟨(R Z1763 u102 102),Z5492,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2635 u52 52),(R Z6260 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3617,(R Z7510 u52 52),Z3617,Z3617⟩⟩,⟨⟨Z924,(R Z5026 u14 14),Z924,Z924⟩,⟨(R u40 Z2036 40),(R Z5593 u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z2840 63),(R Z6577 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3829,(R (R (R Z7734 u28 28) u31 31) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4248,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,(R (R Z5187 u84 84) u117 117),Z1195,Z1195⟩,⟨Z2256,Z5769,Z2256,Z2256⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z6949 u28 28) u92 92),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4583,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5418 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z5956,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3427,Z7271,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4957 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z5519 u93 93),Z1820,Z1820⟩,⟨Z2660,Z6357,Z2660,Z2660⟩,⟨Z3691,Z7581,Z3691,Z3691⟩⟩,⟨⟨Z976,(R Z5045 u14 14),Z976,Z976⟩,⟨(R u121 Z2119 121),Z5622,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2909,Z6715,Z2909,Z2909⟩,⟨Z3873,(R (R Z7756 u28 28) u92 92),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33808 ok33808)
