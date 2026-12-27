import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33610 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848891969896476) (lf 828752501456273430) (lf 57349)) (node (lf 88521290514576) (lf 8412616103305648078876) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172896167501956) (lf 1080983764853276726) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140203907735787) (lf 5682263782215928414216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221195) (lf 1116991672963498036) (lf 7231979448788838760480) (lf 221195)) (node (lf 32438747504683) (lf 1144008871808253996) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 1080973869248479296) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640414) (lf 7231871349203642138632) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1450129) (lf 139647305891904) (lf 909831590682116158) (lf 1450129)) (node (lf 11216124835161333678096) (lf 1008905279020384308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288981) (lf 8412724213885960978504) (lf 6510288981) (lf 6510288981)) (node (lf 3195179) (lf 7453151215494289850380) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 1117018061242564708) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 136354475212896) (lf 7181475939) (lf 7181475939)) (node (lf 3473761) (lf 7305586274501646270484) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1204359) (lf 94567328563244) (lf 882787997316579350) (lf 1204359)) (node (lf 12013887651) (lf 9371900838335818137628) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 954865381221597242) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 6493929528659879837704) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136196747268) (lf 125351036895239) (lf 7010528450110397169700) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 7822320301741961707564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101190345) (lf 1144030862041055296) (lf 15101190345) (lf 15101190345)) (node (lf 3293443) (lf 7010555456314998652936) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1008918476045942860) (lf 8191237178713918963774) (lf 1220629)) (node (lf 12550824083) (lf 12080119860) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 9371900864724097204300) (lf 136354476007624) (lf 136354476007624)) (node (lf 3359031) (lf 7010456379322219577356) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 8264916049926136627228) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 1080966172666970166) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604253569890156580) (lf 9150612001129799385178) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391851) (lf 7010483405318030360596) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 1080958476085460999) (lf 6494019610548032061466) (lf 2483134469)) (node (lf 12148121765) (lf 9150593952646429409308) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 9371846811632964010042) (lf 50032947060803) (lf 50032947060803)) (node (lf 13651122103079349665842) (lf 7010456377123196321800) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723245044590002182) (lf 12482723851) (lf 7231979452087373643814) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 8412670155297269645356) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069697327248) (lf 1144037459110920256) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3260685) (lf 7231979435594699227144) (lf 3260685) (lf 3260685))) (node (node (lf 954862087049461892) (lf 15033491552) (lf 999906876395864132) (lf 954862087049461892)) (node (lf 828761849185206420) (lf 9371846808334429126708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 123159530176596) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 720652913172807692) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 8855247889082935050268) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 981894675969933366) (lf 14161633475) (lf 14161633475)) (node (lf 135255098441894) (lf 9150666049822886068324) (lf 135255098441894) (lf 135255098441894)) (node (lf 3424633) (lf 972878684514615316) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 918833289358835764) (lf 828753601639006240) (lf 1105927)) (node (lf 11879637157) (lf 8043591158634331406380) (lf 11879637157) (lf 11879637157)) (node (lf 8634058123378647646346) (lf 8412697184591615311930) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17114800375) (lf 8191075019440519381000) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 112159514787904) (lf 7305793452179133595690) (lf 1187857)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623764) (lf 8412670170690432434248) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244315) (lf 7969903241739952013320) (lf 3244315) (lf 3244315))) (node (node (lf 2214764553) (lf 1008926169741606919) (lf 2214764553) (lf 2214764553)) (node (lf 1414162721943142426) (lf 119858847760436) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9371954918371161129118) (lf 8855464092651374805076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490125) (lf 101164465848332) (lf 3490125) (lf 3490125))) (node (node (lf 14966579355) (lf 837755296893321244) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1008922871206674486) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 5534653800828964536328) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 999880488116797460) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548869) (lf 10470121500) (lf 7453250300183650320406) (lf 548869)) (node (lf 123156108132496) (lf 9371846795140289593372) (lf 123156108132496) (lf 123156108132496)) (node (lf 1468216364241534982) (lf 1053965465221333046) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16175194319) (lf 7010429355525432049672) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269899) (lf 102263909990454) (lf 8781505950983259668512) (lf 1269899)) (node (lf 58827831861283) (lf 8855274919476792344620) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695943) (lf 13690830912) (lf 1695943) (lf 1695943)) (node (lf 140204310388959) (lf 8191102041038283653128) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5570207763) (lf 13422911560) (lf 972885284000301124) (lf 5570207763)) (node (lf 16174686353) (lf 1144013269854765108) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 8634103157169387765832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440941) (lf 8781316788803793485836) (lf 3440941) (lf 3440941))) (node (node (lf 120407194820755) (lf 1117021359777448042) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956091) (lf 9371972909123995729972) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 136354743648356) (lf 15369789635) (lf 15369789635)) (node (lf 3375461) (lf 675621314945531924) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 94567328645164) (lf 8191327228716233981974) (lf 1335435)) (node (lf 29140078338083) (lf 128653330300956) (lf 29140078338083) (lf 29140078338083)) (node (lf 119310502125765) (lf 1026922976333267002) (lf 119310502125765) (lf 119310502125765)) (node (lf 202317723713584) (lf 7305586267904576503816) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112710479093893) (lf 131948911968267) (lf 7010555471708161441828) (lf 112710479093893)) (node (lf 26941055131661) (lf 8412616112101741101100) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915785) (lf 15704342592) (lf 16174915785) (lf 16174915785)) (node (lf 3449251) (lf 7969786148149640167432) (lf 3449251) (lf 3449251))) (node (node (lf 5704491029) (lf 1117004865827602439) (lf 891817186803892286) (lf 5704491029)) (node (lf 1387172460461703188) (lf 1053941275965259828) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 8412724216084984234060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 693631315408535564) (lf 3359035) (lf 3359035))) (node (node (lf 1279038238836817932) (lf 9150359765465805717532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 112155286831158) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369781412) (lf 8634103170363527299168) (lf 15369781412) (lf 15369781412)) (node (lf 3285391) (lf 8191075026037589147668) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 1144008871808172043) (lf 7453277323980437848090) (lf 4630814725)) (node (lf 15369412773) (lf 9150611967044938924060) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 116560715481146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 7969687068957837836296) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 1026922978950807610) (lf 8191327237512327004198) (lf 1433745)) (node (lf 3288719403) (lf 9371900847131911159852) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1117021358502264896) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 8191210127429340741640) (lf 3244303) (lf 3244303))) (node (node (lf 3691241495) (lf 15704580202) (lf 8191327255104513048646) (lf 3691241495)) (node (lf 11437260579116744491030) (lf 8633995059783214399540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12913288357932669026334) (lf 136353669906516) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3162439) (lf 738667311682322444) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 85766202376220) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 1080973869248479286) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 9372063010803357253738) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539321) (lf 7453340371076686266388) (lf 3539321) (lf 3539321)))) (node (node (node (lf 581639) (lf 12080021515) (lf 765699904562872352) (lf 581639)) (node (lf 12416508041) (lf 9371756731943835041836) (lf 12416508041) (lf 12416508041)) (node (lf 182524098199620) (lf 9150611983537613340730) (lf 182524098199620) (lf 182524098199620)) (node (lf 66528440295513) (lf 828752500516749320) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214731785) (lf 524299) (lf 972878686393663536) (lf 2214731785)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 119860189937736) (lf 119311307530437) (lf 119311307530437)) (node (lf 3440925) (lf 999873891047030792) (lf 3440925) (lf 3440925))) (node (node (lf 1261056276323024916) (lf 1080983764853276679) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12550824091) (lf 131953475846196) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 9371999948313946046548) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 7969849200743446724620) (lf 3490133) (lf 3490133))) (node (node (lf 8191210140627843104918) (lf 954848888547180572) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 1117009263874179126) (lf 125908377215173) (lf 125908377215173)) (node (lf 129207851638955) (lf 6272523563778688778248) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539327) (lf 7010456384819777716246) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 1053928084040663068) (lf 972878684648833046) (lf 286739)) (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1053967664244621366) (lf 1646665) (lf 1646665)) (node (lf 17114718443) (lf 7969660047360073564168) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740957921293) (lf 116557292929078) (lf 7453376406470775062560) (lf 24740957921293)) (node (lf 129204361732267) (lf 954857684640202796) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 1144026463994478656) (lf 14966972619) (lf 14966972619)) (node (lf 140204243271870) (lf 7010528434717234380808) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013707411) (lf 1026930675532202056) (lf 108864000032838) (lf 12013707411)) (node (lf 3959857203) (lf 8264979113515059462196) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493385) (lf 8855491107652069310536) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211569) (lf 6493929530858903093260) (lf 3211569) (lf 3211569))) (node (node (lf 8043492070650799079562) (lf 1144050654123114616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 9372026952319524274228) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 139653681234026) (lf 1859747) (lf 1859747)) (node (lf 3506533) (lf 7010456383720266088468) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 11543830572) (lf 828750302701420570) (lf 1597603)) (node (lf 10773132750418740527108) (lf 8265123215508996046876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119310502125705) (lf 7527172404258653405242) (lf 119310502125705) (lf 119310502125705)) (node (lf 974965) (lf 675614717875765256) (lf 974965) (lf 974965))) (node (node (lf 7527046286980976582794) (lf 139646432886795) (lf 855785095276511268) (lf 7527046286980976582794)) (node (lf 1351106279510458380) (lf 112161729380396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16174915729) (lf 1008926169741606976) (lf 16174915729) (lf 16174915729)) (node (lf 3383707) (lf 855785093397463048) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 14228217940) (lf 8781623061066245931070) (lf 117108525670547)) (node (lf 101716973740181) (lf 7527172400960118521908) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066955) (lf 8634103159368411021388) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506491) (lf 6272613637970259607564) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 7379508363183486566428) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570650179) (lf 123151745286198) (lf 5570650179) (lf 5570650179)) (node (lf 16040878279) (lf 9150639026026098540640) (lf 16040878279) (lf 16040878279)) (node (lf 3457393) (lf 738671709728833556) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 837768490630152203) (lf 7453340374375221149722) (lf 13221568645)) (node (lf 1368103) (lf 9150666010240467468316) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8855392020763685584954) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 6272613635771236352008) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 1080966174479351866) (lf 792726999885283370) (lf 1695883)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1144050653250650176) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 7969876220142187741192) (lf 3211543) (lf 3211543))) (node (node (lf 10134634630) (lf 16107266160) (lf 972888577166475338) (lf 10134634630)) (node (lf 11437512784544503480342) (lf 116560312827956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195679) (lf 8855419056655101018196) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 7453250294686092181516) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 10469425180) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 13690830902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621357445551784008) (lf 101165808132128) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3391869) (lf 7453376399873705295892) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 1008905279020367879) (lf 792721502327144480) (lf 1630343)) (node (lf 12416589961) (lf 918828887084285996) (lf 12416589961) (lf 12416589961)) (node (lf 13758980293) (lf 9372026955618059157562) (lf 13758980293) (lf 13758980293)) (node (lf 1693419988130267224) (lf 7969732104954111623176) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805715085) (lf 123151745286155) (lf 7969849220534656024624) (lf 10805715085)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 131954818023496) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227941) (lf 6051198665889813790732) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 1026943869671735392) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 8412697181293080428596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457315872) (lf 123159932829786) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473755) (lf 909804097522712588) (lf 3473755) (lf 3473755))) (node (node (lf 4362346525) (lf 1053928081825726492) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289221) (lf 15301640246) (lf 117111747289221) (lf 117111747289221)) (node (lf 129207784521898) (lf 7231754255613330292744) (lf 129207784521898) (lf 129207784521898)) (node (lf 810733703893778460) (lf 7010483406417541988374) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 1138821) (lf 1144000076588236828) (lf 8191210135125922136086) (lf 1138821)) (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1117024657037197366) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485231) (lf 5903633718300100444168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 80999653353768227677749252) (lf 442379) (lf 7969903254934091546656) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 1053936877918748716) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 1026937269984591936) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 8191120055436793167880) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 1144024265575612488) (lf 118759604682840) (lf 14161207443)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554312) (lf 9372062992111659581512) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424565) (lf 6125012663782550487052) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 7379472334386467536924) (lf 1286173) (lf 1286173)) (node (lf 139650796044462) (lf 12482723894) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139264549) (lf 8412724223781565628506) (lf 57731139264549) (lf 57731139264549)) (node (lf 3228009) (lf 6125039689778361270292) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 7969714100451206758426) (lf 1409359877)) (node (lf 12148056227) (lf 9150566931048665137180) (lf 12148056227) (lf 12148056227)) (node (lf 14564270217) (lf 8265042167208377647162) (lf 14564270217) (lf 14564270217)) (node (lf 974899) (lf 6125012661583527231496) (lf 974899) (lf 974899))) (node (node (lf 647179) (lf 900822189384204346) (lf 8191210142822503530532) (lf 647179)) (node (lf 11879686315) (lf 9150503889449974857772) (lf 11879686315) (lf 11879686315)) (node (lf 16175079569) (lf 1026943867054456896) (lf 16175079569) (lf 16175079569)) (node (lf 3326217) (lf 972878683709308936) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 1053958870366240852) (lf 7969885260326791331908) (lf 117110136283269)) (node (lf 12416622757) (lf 8265042163909842763828) (lf 12416622757) (lf 12416622757)) (node (lf 122060489244874) (lf 9150639015030982262860) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408193) (lf 7305631306099873546252) (lf 3408193) (lf 3408193))) (node (node (lf 10805813389) (lf 8043591149838238384156) (lf 10805813389) (lf 10805813389)) (node (lf 15235326147) (lf 139646432968758) (lf 15235326147) (lf 15235326147)) (node (lf 16040648871) (lf 9372063005305799114848) (lf 16040648871) (lf 16040648871)) (node (lf 3391859) (lf 7453250299084138692628) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 900818886352863239) (lf 6125057710773940551712) (lf 11074183301)) (node (lf 1324087980348203014) (lf 810742495222071340) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 129207314768067) (lf 125356808634426) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023543) (lf 7231844327605877866504) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 1144016569262653498) (lf 7305766430581369323562) (lf 1433759)) (node (lf 7449468967) (lf 8855419034664868462636) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 9371864833728054919240) (lf 48933972369429) (lf 48933972369429)) (node (lf 3408153) (lf 7969885227341442498568) (lf 3408153) (lf 3408153))) (node (node (lf 5972877333) (lf 16644137080) (lf 5972877333) (lf 5972877333)) (node (lf 34638576050203) (lf 8634031088580233429044) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 8855446078252865290324) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260747) (lf 7305703363693911605260) (lf 3260747) (lf 3260747))) (node (node (lf 12819112095) (lf 1053928081825644572) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 1117004865827602486) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 855780694075883568) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 7969903248337021779988) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490069641) (lf 1053941278180196404) (lf 909828290536620064) (lf 13490069641)) (node (lf 101166211170440) (lf 1008900880973873196) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 13422362688) (lf 1695823) (lf 1695823)) (node (lf 16711876792) (lf 6272640657369000624136) (lf 16711876792) (lf 16711876792))) (node (node (lf 11879456905) (lf 128652189450304) (lf 7969885249331675054128) (lf 11879456905)) (node (lf 62126769446957) (lf 918833285130797108) (lf 62126769446957) (lf 62126769446957)) (node (lf 118761551593620) (lf 8412697192288196706376) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260711) (lf 828743704692031500) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 1117015860944044039) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482925) (lf 9371927873127721943092) (lf 1482925) (lf 1482925)) (node (lf 15101321377) (lf 139652607492186) (lf 15101321377) (lf 15101321377)) (node (lf 3277151) (lf 6272568606372032331796) (lf 3277151) (lf 3277151))) (node (node (lf 4362346513) (lf 7822320292945868685340) (lf 4362346513) (lf 4362346513)) (node (lf 7822338331541218279556) (lf 17046683702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324303) (lf 8190984947447971807240) (lf 69826438324303) (lf 69826438324303)) (node (lf 85771235622940) (lf 8191075027137100775446) (lf 85771235622940) (lf 85771235622940)))))) (node (node (node (node (node (lf 90117) (lf 954848892238331932) (lf 828753600967917590) (lf 90117)) (node (lf 1008894837821505680) (lf 8633977032190565351452) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027628456416746422278) (lf 1117012562409111606) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132507192090831) (lf 5903624711100845686792) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352267) (lf 1144013269854748683) (lf 7305766425083811184672) (lf 352267)) (node (lf 32438613270563) (lf 837764092986343468) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 1117002666804314176) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640382) (lf 7305658325498614562824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1204243) (lf 954873081225707592) (lf 972881985465417790) (lf 1204243)) (node (lf 16174686383) (lf 1026919677798301748) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865737) (lf 8855446071655795523656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 7969660049559096819724) (lf 3309867) (lf 3309867))) (node (node (lf 120407060603027) (lf 1144039658134208523) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 8634103146174271488052) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 139653010145376) (lf 6778806339) (lf 6778806339)) (node (lf 3490145) (lf 7453160227091591118868) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 837764092583575563) (lf 7969885235038023893014) (lf 1335431)) (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 12482773050) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913457) (lf 828744803935240200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321394720901) (lf 125351036895243) (lf 7305676355290286866468) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 109962706092076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932169) (lf 14630469696) (lf 16174932169) (lf 16174932169)) (node (lf 3318163) (lf 7231916385199915925512) (lf 3318163) (lf 3318163))) (node (node (lf 3556941843) (lf 1026932874555457612) (lf 882809987549134910) (lf 3556941843)) (node (lf 837768498751226002) (lf 981883680853590068) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117015867454554312) (lf 123158993305676) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3408183) (lf 7305604284502109274124) (lf 3408183) (lf 3408183))) (node (node (lf 10477894764999764770828) (lf 8412490002516081475612) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356162593) (lf 1116994970222805046) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604255219358924836) (lf 9150639022727563657306) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3441003) (lf 7305631310497920057364) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 1080958476085461003) (lf 7010528444612839030810) (lf 4630618117)) (node (lf 11611185285) (lf 9371954881531346681884) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 7822338323837052616762) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 7231817306008113594376) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 12483387450) (lf 7305766428382346068006) (lf 1187979)) (node (lf 11611185293) (lf 8634031084182186917932) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069697294480) (lf 1080989262411497536) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3293453) (lf 7305766411889671651336) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957683957892) (lf 15033524320) (lf 7969903275824812474438) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 7822338320538517733428) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701915) (lf 125358553464916) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 7010501415318493364236) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 9150395794262824747036) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1008916274136809526) (lf 15235375299) (lf 15235375299)) (node (lf 135255903748262) (lf 9372026978707803340900) (lf 135255903748262) (lf 135255903748262)) (node (lf 3449251) (lf 101165002719252) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 954862086109429812) (lf 7969741125347505913888) (lf 73735)) (node (lf 12416508069) (lf 8412526040109193527340) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478159274122) (lf 9150593969139103825978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040055) (lf 720650714149552136) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 116557292929088) (lf 8781541985277836836906) (lf 1140957193)) (node (lf 16040468655) (lf 9371954890327439704108) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 8855392028460266979400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3277083) (lf 8191264170624869285896) (lf 3277083) (lf 3277083))) (node (node (lf 5972959253) (lf 1008926172627337306) (lf 5972959253) (lf 5972959253)) (node (lf 12819325099) (lf 123157382692916) (lf 12819325099) (lf 12819325099)) (node (lf 1144037465621381278) (lf 9150611997831264501844) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391829) (lf 7231979437793722482700) (lf 3391829) (lf 3391829))) (node (node (lf 12819095703) (lf 9150422815860589019164) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 1026937269984591926) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407411962059) (lf 5682227753418909384712) (lf 131407411962059) (lf 131407411962059)) (node (lf 3441023) (lf 1071938082557460500) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 981870490002604060) (lf 7010555464011580047382) (lf 155659)) (node (lf 123156108116112) (lf 7822338307344378200092) (lf 123156108116112) (lf 123156108116112)) (node (lf 13490512067) (lf 1080987063388209206) (lf 13490512067) (lf 13490512067)) (node (lf 16175194287) (lf 7231790284410349322248) (lf 16175194287) (lf 16175194287))) (node (node (lf 1400971) (lf 4295409675) (lf 7305793446681575456800) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150422824656682041388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 1026932871938015296) (lf 1827023) (lf 1827023)) (node (lf 140204310257855) (lf 747672311913824264) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1812127763) (lf 981894679258415176) (lf 107764488405060) (lf 1812127763)) (node (lf 1080961229026328720) (lf 837768491032854580) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510288969) (lf 8855464086054305038408) (lf 6510288969) (lf 6510288969)) (node (lf 3457325) (lf 5903633720499123699724) (lf 3457325) (lf 3457325))) (node (node (lf 120409073901723) (lf 1144042956669141003) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956087) (lf 9150639001836842729524) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 139653278580836) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 5903651739295679725588) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 900814488306286603) (lf 972859989864153110) (lf 1597579)) (node (lf 29140078338053) (lf 131951865233436) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514274869385) (lf 1080966172667019322) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723664432) (lf 7453160220494521352200) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 6346382602072256233604) (lf 131950724382774) (lf 7305703376888051138596) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8855337969871575646252) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758963857) (lf 16107044928) (lf 13758963857) (lf 13758963857)) (node (lf 3482023) (lf 8191147077034557440008) (lf 3482023) (lf 3482023))) (node (node (lf 3556941829) (lf 1117004867103031372) (lf 909831585313407038) (lf 3556941829)) (node (lf 11363716796102272647188) (lf 1080962874132135988) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224275530) (lf 8634085144969901506636) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391803) (lf 8781343810401557757964) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305586188) (lf 9371720694350722990108) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 116553870213174) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 8855464099248444571744) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309935) (lf 720657311219318804) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 98965106638900) (lf 891813891624452122) (lf 9463472261)) (node (lf 15369281669) (lf 9371972895929856196636) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 8043735281518988918842) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 8191047997842755108872) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 1053944576715079738) (lf 972868785957175334) (lf 1695889)) (node (lf 3288719399) (lf 119858310889516) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1144042956669141056) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 855758702970912776) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 15704342539) (lf 972886378143219782) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 8855355988668131672116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357382577569822) (lf 139652204838996) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211591) (lf 7010510422517748121612) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 900805692213346332) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1117002666804314166) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 9372063014101892137072) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 7969849205141493235732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 12080734260) (lf 7010555469509138186272) (lf 1122439)) (node (lf 12416589989) (lf 837764092583657516) (lf 12416589989) (lf 12416589989)) (node (lf 182524098199564) (lf 9371972912422530613306) (lf 182524098199564) (lf 182524098199564)) (node (lf 13872496543863466164312) (lf 7010501413119470108680) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473609) (lf 1138752) (lf 101166881767472) (lf 3288473609)) (node (lf 12819226791) (lf 9371999926323713490988) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 123158724870216) (lf 119311307530389) (lf 119311307530389)) (node (lf 3490077) (lf 5534689831825006821388) (lf 3490077) (lf 3490077))) (node (node (lf 1261056276323008520) (lf 1080983766665396314) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12550758555) (lf 136351522422836) (lf 12550758555) (lf 12550758555)) (node (lf 193520556818520) (lf 9150666041026793046100) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539285) (lf 8191210129628363997196) (lf 3539285) (lf 3539285))) (node (node (lf 1318945) (lf 10469507100) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 1144030862041055286) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857656139978) (lf 6493884492663606050824) (lf 130857656139978) (lf 130857656139978)) (node (lf 131950724382727) (lf 8191048005539336503318) (lf 131950724382727) (lf 131950724382727))))) (node (node (node (node (lf 548899) (lf 1080949681804935196) (lf 999900282413105174) (lf 548899)) (node (lf 11208532131) (lf 9371864809538799108124) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1117018059967332406) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943823) (lf 8191020976244990836744) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 116557561364534) (lf 7969885240535582031904) (lf 42333143965709)) (node (lf 129205167038635) (lf 11543248940) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 14227767360) (lf 16040714443) (lf 16040714443)) (node (lf 140204243140798) (lf 7305676339897124077576) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161191059) (lf 1080973870792310856) (lf 972888582535184458) (lf 14161191059)) (node (lf 3557187619) (lf 8412553066105004310580) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930389) (lf 9150639012831959007304) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244337) (lf 7305586270103599759372) (lf 3244337) (lf 3244337))) (node (node (lf 8043618172539944263818) (lf 6641602571436743295004) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866543) (lf 9372062981116543303732) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772442819) (lf 136355548954736) (lf 15772442819) (lf 15772442819)) (node (lf 3539301) (lf 7305604288900155785236) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 7010483408616565243930) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8412697168098940895260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270277) (lf 7822320309438543102010) (lf 14564270277) (lf 14564270277)) (node (lf 958563) (lf 8781325793804024987656) (lf 958563) (lf 958563))) (node (node (lf 7527046286980775231620) (lf 139647305891894) (lf 972878685588357156) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 8265060173910305767468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16175079625) (lf 1026940568519524416) (lf 16175079625) (lf 16175079625)) (node (lf 3178761) (lf 882806691161735176) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 981901276059746388) (lf 999903577860980798) (lf 117110136283283)) (node (lf 12148170917) (lf 7822320306140008218676) (lf 12148170917) (lf 12148170917)) (node (lf 122610245066907) (lf 8855464088253328293964) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 828750301761896460) (lf 3522875) (lf 3522875))) (node (node (lf 10537361557) (lf 7527082315773431414812) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 125351036977206) (lf 13356277955) (lf 13356277955)) (node (lf 16040878247) (lf 9371999954911015813216) (lf 16040878247) (lf 16040878247)) (node (lf 3482023) (lf 747678908983590932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 837768496066019380) (lf 8191210137324945391642) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 9372026939125384740892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206375243971) (lf 9150539925943575281722) (lf 129206375243971) (lf 129206375243971)) (node (lf 958565) (lf 6493974564656153624584) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 1116994970222804999) (lf 972878685991010346) (lf 1302663)) (node (lf 4228243499) (lf 131952938975276) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 112163608428616) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 8191237149027105013768) (lf 3227927) (lf 3227927))) (node (node (lf 10604437638) (lf 16643981319) (lf 10604437638) (lf 10604437638)) (node (lf 16711622837) (lf 8043735278220454035508) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862863) (lf 9150566961834990714964) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342663) (lf 8191120057635816423436) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 981870486713974812) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 1026932871938015286) (lf 55530505150469) (lf 55530505150469)) (node (lf 1621361843598295112) (lf 855771897982861344) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3416479) (lf 7969885233938512265236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 1008905279020367883) (lf 855785095008075808) (lf 1122313)) (node (lf 828759099600830600) (lf 954857684640120876) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980237) (lf 9372062984415078187066) (lf 13758980237) (lf 13758980237)) (node (lf 136905775325369) (lf 8191093033839028895752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456909) (lf 125351036977163) (lf 8191210149419573297200) (lf 11879456909)) (node (lf 35737416622125) (lf 837768490630168628) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761551708308) (lf 136352864600136) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 1053965465221333003) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532085) (lf 8634058110177997701172) (lf 1532085) (lf 1532085)) (node (lf 193520556769312) (lf 125358956118106) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490139) (lf 972854492306014220) (lf 3490139) (lf 3490139))) (node (node (lf 6509830173) (lf 1080949679992602652) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311429) (lf 15704342582) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071985919098699946) (lf 7305541231908302716936) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 810733704162213916) (lf 7305631311597431685142) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 855766399552307222) (lf 1204357)) (node (lf 11476983971) (lf 8634031075386093895708) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1144046255204073526) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718415) (lf 6051207670890045292552) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000833945388945089052676) (lf 1138742) (lf 8191327234213792120864) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1080958476085624876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214409) (lf 1053958868151468096) (lf 13893214409) (lf 13893214409)) (node (lf 3195139) (lf 765686710423339016) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 1144024265844047944) (lf 1071975470918910040) (lf 12013756563)) (node (lf 12148170915) (lf 900818886352961588) (lf 12148170915) (lf 12148170915)) (node (lf 123159866671304) (lf 8412670172889455689804) (lf 123159866671304) (lf 123159866671304)) (node (lf 3473717) (lf 6272586616372495335436) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236565) (lf 7527046286976412385308) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044446) (lf 981886979388424246) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731139018789) (lf 8855446081551400173658) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309929) (lf 6272613642368306118676) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 8191075029336124031002) (lf 2483101701)) (node (lf 15369281699) (lf 8412724189696705167388) (lf 15369281699) (lf 15369281699)) (node (lf 972888033719779464) (lf 8412616119798322495546) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 385031) (lf 918836587893719098) (lf 7305793448880598712356) (lf 385031)) (node (lf 11611234469) (lf 9371864818334892130348) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069697327304) (lf 1053965465221333056) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3178765) (lf 999900281473581064) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 1117009265149542484) (lf 891820485338775620) (lf 810733704834072708)) (node (lf 12416622741) (lf 8412616116499787612212) (lf 12416622741) (lf 12416622741)) (node (lf 122060489244826) (lf 9150666036628746534988) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440961) (lf 7453205258689818394636) (lf 3440961) (lf 3440961))) (node (node (lf 10537312397) (lf 8264952078723155656732) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 918844280247222326) (lf 13624729795) (lf 13624729795)) (node (lf 135255903977670) (lf 8855491123045232099428) (lf 135255903977670) (lf 135255903977670)) (node (lf 3252619) (lf 765693307493105684) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 900818890580885556) (lf 828752502127362080) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 7379508371979579588652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 131953878499386) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523817079) (lf 7305631303900850290696) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 109960223064128) (lf 7453340383171314171946) (lf 1695903)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 116561655005256) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490073) (lf 8191246156226359771144) (lf 3490073) (lf 3490073))) (node (node (lf 2214780937) (lf 17046757502) (lf 2214780937) (lf 2214780937)) (node (lf 1414164371814629418) (lf 8855392017465150701620) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621479630) (lf 9150593983432754987092) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293515) (lf 792710507210866700) (lf 3293515) (lf 3293515))) (node (node (lf 14966595743) (lf 1080949679992520732) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1144026463994478646) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 909831586185822270) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539325) (lf 909808495569223700) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900799099506311300) (lf 1080962874132037639) (lf 972878685319921696) (lf 900799099506311300)) (node (lf 101166882275464) (lf 1026915279751790636) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 981894675969933376) (lf 5302214727) (lf 5302214727)) (node (lf 3113076) (lf 6494001586253917896712) (lf 3113076) (lf 3113076))) (node (node (lf 1187977) (lf 131950724382784) (lf 8781541988576371720240) (lf 1187977)) (node (lf 62126769446929) (lf 954862082686631988) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 8634058121173113978952) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1482909) (lf 8412724202890844700724) (lf 1482909) (lf 1482909)) (node (lf 15101272225) (lf 125359358771296) (lf 15101272225) (lf 15101272225)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 109961632350236) (lf 6510092321) (lf 6510092321)) (node (lf 8412634141899923931268) (lf 1008926169741606966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503521126143666798638) (lf 630578721601978376) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 900805696441352220) (lf 720658410730946582) (lf 900805696441352220) (lf 900805696441352220)))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 7969741119849947774998) (lf 155653)) (node (lf 123156108132508) (lf 8855337961075482624028) (lf 123156108132508) (lf 123156108132508)) (node (lf 1468213065706651654) (lf 1144034160575987766) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 132507192090799) (lf 6493920521460625080328) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 614411) (lf 1144013270727770164) (lf 7969849211738563002400) (lf 614411)) (node (lf 58827831877675) (lf 7379535393577343860780) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1144024264971190336) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 7453232278088559411208) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1543675923) (lf 954873081494143048) (lf 999903583229689918) (lf 1543675923)) (node (lf 11879686289) (lf 1080962874132054068) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 9150593976835685220424) (lf 5973385289) (lf 5973385289)) (node (lf 3326251) (lf 8191020978444014092300) (lf 3326251) (lf 3326251))) (node (node (lf 120409073885339) (lf 1080992560946429963) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 8855464075059188760628) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876195) (lf 128658162139236) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 7969669061156398088212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 837764098019508268) (lf 8191246163922941165590) (lf 1597575)) (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 981886979388473402) (lf 57730333745161) (lf 57730333745161)) (node (lf 202317723713640) (lf 7010438362724686807048) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 112710479126669) (lf 125353654517814) (lf 7453250307880231714852) (lf 112710479126669)) (node (lf 1417261) (lf 8043681230626878980140) (lf 1417261) (lf 1417261)) (node (lf 16175079631) (lf 15033172032) (lf 16175079631) (lf 16175079631)) (node (lf 3326211) (lf 7305703361494888349704) (lf 3326211) (lf 3326211))) (node (node (lf 29139004465171) (lf 1053954472319729740) (lf 7969885257028256448574) (lf 29139004465171)) (node (lf 1482805) (lf 1008905279020466228) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 131955086458956) (lf 1794139) (lf 1794139)) (node (lf 3424567) (lf 7453178237092054122508) (lf 3424567) (lf 3424567))) (node (node (lf 1279039888305635348) (lf 8633850931400998748188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 1144016568389681206) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 9150666044325327929434) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 7453205263087864905748) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 1080958477897957420) (lf 7453250302382673575962) (lf 2483200005)) (node (lf 15369347237) (lf 8634103132980131954716) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 9150503897146556252218) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 7305604282303086018568) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 981886982677020730) (lf 7969849215037097885734) (lf 1187975)) (node (lf 792728653582860428) (lf 8855392013067104190508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069563076752) (lf 1117018059967332416) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3162383) (lf 7453340364479616499720) (lf 3162383) (lf 3162383))) (node (node (lf 954862087519248516) (lf 15301927012) (lf 8191264204709729747014) (lf 954862087519248516)) (node (lf 34638307581975) (lf 112162266251316) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 128657088397396) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195205) (lf 7305649320498383061004) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 9371756723147742019612) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1026930672914726966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365385072806) (lf 9372063007504822370404) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3473785) (lf 7231979442191768993812) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 954862086377865268) (lf 747685506053357600) (lf 188423)) (node (lf 11208532105) (lf 8633886968994110799916) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 2089207) (lf 6272631650169745866760) (lf 2089207) (lf 2089207))) (node (node (lf 2214731789) (lf 116557561364544) (lf 855785096081817648) (lf 2214731789)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 9150539933640156676168) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293467) (lf 8191327221019652587528) (lf 3293467) (lf 3293467))) (node (node (lf 5972860937) (lf 1026940571136852058) (lf 5972860937) (lf 5972860937)) (node (lf 12819325083) (lf 125356405981236) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530023070) (lf 9371972926716181774420) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424597) (lf 7305766414088694906892) (lf 3424597) (lf 3424597))) (node (node (lf 14966579351) (lf 9371783744745506291740) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 1053958868151468086) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407411962027) (lf 5903588682303826657288) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473791) (lf 5903651740395191353366) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 1008892087766876188) (lf 855785094336987158) (lf 286731)) (node (lf 2617548835) (lf 8412634117704157593628) (lf 2617548835) (lf 2617548835)) (node (lf 13893181639) (lf 1117015860944044086) (lf 13893181639) (lf 13893181639)) (node (lf 140203907735759) (lf 7305577260705321746440) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1663115) (lf 9328656438) (lf 8191237162221244547104) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 9371783753541599313964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 1053954470104891456) (lf 1958095) (lf 1958095)) (node (lf 140203773386943) (lf 6494019600652427411464) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 1008916276754251848) (lf 909835988728627270) (lf 10134659219)) (node (lf 1466419) (lf 7379535397975390371892) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 9150611991234194735176) (lf 8120967257) (lf 8120967257)) (node (lf 3522861) (lf 6051207673089068548108) (lf 3522861) (lf 3522861))) (node (node (lf 120409073868947) (lf 1117024658312331376) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956079) (lf 9371999930721760002100) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925347) (lf 131957099724906) (lf 1925347) (lf 1925347)) (node (lf 3424613) (lf 6272586620770541846548) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 900814492802809900) (lf 999881587628425238) (lf 1335443)) (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 1116994970222854202) (lf 14564270279) (lf 14564270279)) (node (lf 16175194289) (lf 7969669054559328321544) (lf 16175194289) (lf 16175194289))) (node (node (lf 7526974222789667537028) (lf 136348770959414) (lf 7453277329477995986980) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 9150485875051465343020) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079629) (lf 16643981376) (lf 16175079629) (lf 16175079629)) (node (lf 3514795) (lf 792708308187611144) (lf 3514795) (lf 3514795))) (node (node (lf 5704687637) (lf 14228185172) (lf 8191327250706466537534) (lf 5704687637)) (node (lf 1387172460461588500) (lf 1116991671687970868) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275482) (lf 8855446073854818779212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440955) (lf 6051252709085342334988) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 810733698457960476) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 524342) (lf 5033730115) (lf 5033730115)) (node (lf 125909249589412) (lf 9150612004428334268512) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342703) (lf 6272631656766815633428) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 98959670804491) (lf 972878684917268506) (lf 10000343173)) (node (lf 125906229436549) (lf 9150638988642703196188) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 8265096210403906191418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 693629116385280008) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 1080966172666970119) (lf 7010555475006696325162) (lf 1302667)) (node (lf 4228259887) (lf 123156845821996) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1117024657037197376) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 7305793433487435923464) (lf 3293455) (lf 3293455))) (node (node (lf 86871553228934) (lf 16107233392) (lf 999907975907491910) (lf 86871553228934)) (node (lf 11437512784544503578646) (lf 9150503893848021368884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 8412697198885266473044) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227975) (lf 7010528436916257636364) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 918820090991263772) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1144024264971190326) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 720650715021967368) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 8191210134026410508308) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 981883683873701940) (lf 7231916398394055458848) (lf 1237127)) (node (lf 11879620745) (lf 94562295398444) (lf 11879620745) (lf 11879620745)) (node (lf 1495237412451287052) (lf 9150639005135377612858) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1693419988264583272) (lf 7305649318299359805448) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288604689) (lf 119852807749643) (lf 7305766433879904206896) (lf 3288604689)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 125357748158536) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522845) (lf 5682263784414951669772) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 1117012563684425818) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 139650057355316) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 9372026969911710318676) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359067) (lf 855760901994168332) (lf 3359067) (lf 3359067))) (node (node (lf 35736342749213) (lf 981870486714056732) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571875973) (lf 14630469686) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857656139946) (lf 828739306377019400) (lf 130857656139946) (lf 130857656139946)) (node (lf 136348770959367) (lf 6493974572352735019030) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 101165136936982) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1144039658134208566) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 666607518621007880) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932933) (lf 442375) (lf 8191246169420499304480) (lf 42333143932933)) (node (lf 102816082649251) (lf 1008900880973955116) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 981901273039798336) (lf 14966972615) (lf 14966972615)) (node (lf 140203706269886) (lf 7453250292487068925960) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10403111059) (lf 1117002667811340360) (lf 111063023288394) (lf 10403111059)) (node (lf 3557187603) (lf 8855274923874838855732) (lf 3557187603) (lf 3557187603)) (node (lf 136903762026697) (lf 9150666034429723279432) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375413) (lf 675616916899020812) (lf 3375413) (lf 3375413))) (node (node (lf 8043618171440365453450) (lf 774704901438930972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866527) (lf 900822184887795766) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772442787) (lf 139654083887216) (lf 15772442787) (lf 15772442787)) (node (lf 3178857) (lf 7453178241490100633620) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 11543863340) (lf 7305631313796454940698) (lf 1089541)) (node (lf 10773348927598900822020) (lf 8634058096983858167836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 109963645616186) (lf 13490495625) (lf 13490495625)) (node (lf 974947) (lf 5903651732698609958920) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 102258876825611) (lf 7231979450987862016036) (lf 253969)) (node (lf 1351106279510409228) (lf 8412634126500250615852) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101141137) (lf 1080983764853276736) (lf 15101141137) (lf 15101141137)) (node (lf 3211529) (lf 891813890416492552) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 1071961172301643838) (lf 117108525670533)) (node (lf 12148170901) (lf 109963242962996) (lf 12148170901) (lf 12148170901)) (node (lf 122610245001371) (lf 9150611993433217990732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 7010483400919983849484) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 7822230220953321111580) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 131948912050230) (lf 13624713411) (lf 13624713411)) (node (lf 16577847495) (lf 9150666047623862812768) (lf 16577847495) (lf 16577847495)) (node (lf 3539313) (lf 6494019607249497178132) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074117765) (lf 98960341893131) (lf 855768598575562778) (lf 11074117765)) (node (lf 1324083581831888902) (lf 9372062967922403770396) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 129207314784459) (lf 9371900854828492554298) (lf 129207314784459) (lf 129207314784459)) (node (lf 958549) (lf 828750301493461000) (lf 958549) (lf 958549))) (node (node (lf 1433735) (lf 1116994971498381370) (lf 101166479114282) (lf 1433735)) (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 8412634141893413404744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277079) (lf 882780300735184904) (lf 3277079) (lf 3277079))) (node (node (lf 2214780949) (lf 16644104312) (lf 2214780949) (lf 2214780949)) (node (lf 16644513972) (lf 8265096207105371308084) (lf 16644513972) (lf 16644513972)) (node (lf 140202833862815) (lf 9371927890719907987540) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162443) (lf 765688909446594572) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 1008892084880850972) (lf 10805829787) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 1053954470104891446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621361844068098120) (lf 972865488294707232) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3441021) (lf 8191246162823429537812) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205138888510980100) (lf 1008905281906409524) (lf 882806692772347936) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 11543167020) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758931085) (lf 918844280247222336) (lf 13758931085) (lf 13758931085)) (node (lf 16712122584) (lf 738665112659066888) (lf 16712122584) (lf 16712122584))) (node (node (lf 1187981) (lf 125353654517824) (lf 855780693203468336) (lf 1187981)) (node (lf 62126769446959) (lf 98960341909556) (lf 62126769446959) (lf 62126769446959)) (node (lf 972894631594852500) (lf 139651399532616) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211559) (lf 6272559594774731063308) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1053965467436007520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532077) (lf 8855419039062914973748) (lf 1532077) (lf 1532077)) (node (lf 15101321433) (lf 131956025983066) (lf 15101321433) (lf 15101321433)) (node (lf 3162463) (lf 5682272796012252938260) (lf 3162463) (lf 3162463))) (node (node (lf 35736342732817) (lf 1116978477548437532) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182341) (lf 16107044918) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999)) (node (lf 85771235541020) (lf 7453205264187376533526) (lf 85771235541020) (lf 85771235541020))))) (node (node (node (node (lf 1335429) (lf 810742500255236140) (lf 7305793441184017317910) (lf 1335429)) (node (lf 12013854883) (lf 8855392004271011168284) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 1144050653250650166) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718383) (lf 6124994647185017716744) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 123154362794038) (lf 972865487422292000) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 1116987273641459756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101190349) (lf 1080980466318344256) (lf 15101190349) (lf 15101190349)) (node (lf 3252619) (lf 8781415865796572561416) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 13691347020) (lf 7305793463174249873470) (lf 14161240211)) (node (lf 12148170899) (lf 918833285130879028) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 8634031101774372962380) (lf 136354476007636) (lf 136354476007636)) (node (lf 3506485) (lf 6493947545257412608012) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196232862) (lf 1008908577555300406) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604255219359170628) (lf 9150593986731289870426) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342697) (lf 6493974571253223391252) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630585349) (lf 1026915282369413164) (lf 7010501423015074758682) (lf 4630585349)) (node (lf 125905692565667) (lf 8634085118581622439964) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 8855337977568157040698) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 6493947543058389352456) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 954865384912748602) (lf 7969885242734605287460) (lf 647199)) (node (lf 11611234445) (lf 116559775957036) (lf 11611234445) (lf 11611234445)) (node (lf 1008919579920498832) (lf 1080987063388209216) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3195149) (lf 101164197412872) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 14630838362) (lf 909834883848290372) (lf 954848892909928580)) (node (lf 101716973625493) (lf 8855337974269622157364) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489179290) (lf 9372062994310682837068) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473729) (lf 7969714092754625363980) (lf 3473729) (lf 3473729))) (node (node (lf 720662262378037388) (lf 8412526031313100505116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 954873077803057206) (lf 14161600707) (lf 14161600707)) (node (lf 135255903977638) (lf 9150639028225121796196) (lf 135255903977638) (lf 135255903977638)) (node (lf 3375481) (lf 855785094202769428) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 900818886352863243) (lf 738678306798600224) (lf 13221798021)) (node (lf 1368227) (lf 7822230229749414133804) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 136351925076026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147447) (lf 7453205256490795139080) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 109960491499584) (lf 855777394668585002) (lf 1695919)) (node (lf 11879702699) (lf 8634085127377715462188) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 8043735289215570313288) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 891787499989942280) (lf 3162395) (lf 3162395))) (node (node (lf 5972959255) (lf 17046683659) (lf 5972959255) (lf 5972959255)) (node (lf 1414164371814629402) (lf 9150539922645040398388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 9371954912317672259668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 855785093665898508) (lf 3342667) (lf 3342667))) (node (node (lf 10671579287) (lf 1116978477548355612) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 14227767350) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 999903578733396030) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 8191327227616722354196) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 1080962874132037643) (lf 999900283084193824) (lf 1138699)) (node (lf 101166882259080) (lf 1080958476085542956) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 1008916274136809536) (lf 6375989323) (lf 6375989323)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 11879587985) (lf 136348770959424) (lf 972874283515314224) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 12080037940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 8855419050058031251528) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 7231790286609372577804) (lf 3326247) (lf 3326247))) (node (node (lf 87421711769747) (lf 1144037459110920203) (lf 87421711769747) (lf 87421711769747)) (node (lf 1417373) (lf 8634085131775761973300) (lf 1417373) (lf 1417373)) (node (lf 123709958062240) (lf 128657893703776) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408225) (lf 828744804740546580) (lf 3408225) (lf 3408225))) (node (node (lf 123705863954589) (lf 8043681221830785957916) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 1026940568519524406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503584177088541343790) (lf 8781280757807751200776) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 900805696709787676) (lf 6272631657866327261206) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 6494019608349008805910) (lf 286725)) (node (lf 1008894837821505680) (lf 9150485866255372320796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1468216364308684806) (lf 1026943867054456886) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 17114734831) (lf 828743704423596040) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155211) (lf 102258474139659) (lf 855771897110446112) (lf 1155211)) (node (lf 58827831894059) (lf 102266124582956) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 954875276826345536) (lf 1695947) (lf 1695947)) (node (lf 1720444884026638398) (lf 7969741112153366380552) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1812111379) (lf 13422878792) (lf 104465953521726) (lf 1812111379)) (node (lf 16174686381) (lf 1116991671687888948) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 9371954905720602493000) (lf 8120901717) (lf 8120901717)) (node (lf 3391789) (lf 666609717644263436) (lf 3391789) (lf 3391789))) (node (node (lf 102815008776339) (lf 1080992562758418538) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244511) (lf 9150611980239078457396) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 131956697071716) (lf 15772459235) (lf 15772459235)) (node (lf 3539297) (lf 8191029990041315360788) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1204363) (lf 94562295316491) (lf 891795196571336726) (lf 1204363)) (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1008908577555349562) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662138928) (lf 7231799291609604079624) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552868493) (lf 128652189450294) (lf 765702103586127908) (lf 112711552868493)) (node (lf 26941055131685) (lf 8265042159511796252716) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101173961) (lf 15301640256) (lf 15101173961) (lf 15101173961)) (node (lf 3416479) (lf 7453277314084833198088) (lf 3416479) (lf 3416479))) (node (node (lf 3557007381) (lf 1080976070084001868) (lf 8191246185913173721150) (lf 3557007381)) (node (lf 1387172460461703204) (lf 1026919677798383668) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905995) (lf 136353133035596) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522871) (lf 7969687071156861091852) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305635340) (lf 8855211860285916020764) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 109955995140150) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369781444) (lf 9372063002007264231514) (lf 15369781444) (lf 15369781444)) (node (lf 3244399) (lf 7969714097152671875092) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 7010555466210603302938) (lf 4630683653)) (node (lf 12148056197) (lf 8855464061865049227292) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 9371864826031473524794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 7453178234893030866952) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1008908580441292858) (lf 7969885243834116915238) (lf 1302673)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1144039658134208576) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 7969849198544423469064) (lf 3211535) (lf 3211535))) (node (node (lf 3691175955) (lf 15301959780) (lf 8781560015069509140550) (lf 3691175955)) (node (lf 65425170161687) (lf 8412634130898297126964) (lf 65425170161687) (lf 65425170161687)) (node (lf 12913153249393756454942) (lf 131955623329876) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342661) (lf 7453223273088327909388) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 837755296490635292) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1053952271081603126) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 9150666053121420951658) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506553) (lf 7305766418486741418004) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 12080701492) (lf 7453250305681208459296) (lf 319495)) (node (lf 12416589991) (lf 9150395803058917769260) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 8855464078357723643962) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1105984) (lf 909828291610361904) (lf 3288473613)) (node (lf 12819226795) (lf 9371972904725949218860) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486509076) (lf 9371900862525073948744) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3391773) (lf 972852293282758664) (lf 3391773) (lf 3391773))) (node (node (lf 5972959241) (lf 1053962168901124186) (lf 5972959241) (lf 5972959241)) (node (lf 12550824107) (lf 128654940913716) (lf 12550824107) (lf 12550824107)) (node (lf 1843297) (lf 9150639019429028773972) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 7453340366678639755276) (lf 3473749) (lf 3473749))) (node (node (lf 14966841503) (lf 900805692213428252) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 1080980466318344246) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407411765419) (lf 6051162634893771505672) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506559) (lf 828747003898052630) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 1026906486276390940) (lf 909828289865531414) (lf 548875)) (node (lf 2885984291) (lf 8855355975473992138780) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 1144037459110920246) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 140203907735727) (lf 7453151213295266594824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 109960223064118) (lf 882793494874718240) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 900814488306450476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1117004865827602496) (lf 13893198023) (lf 13893198023)) (node (lf 140204243271902) (lf 828755799051681800) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10403094675) (lf 1008916277022687304) (lf 972886383511928902) (lf 10403094675)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (node (lf 8120901705) (lf 9371972920119112007752) (lf 8120901705) (lf 8120901705)) (node (lf 3178801) (lf 6272568601973985820684) (lf 3178801) (lf 3178801))) (node (node (lf 6862900449933387776138) (lf 1144046255204073483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956063) (lf 9150666023434607001652) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859779) (lf 136355146301546) (lf 1859779) (lf 1859779)) (node (lf 3457381) (lf 828747003763834900) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 6272613645666841002010) (lf 1597587)) (node (lf 55528894275589) (lf 139648446742556) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512009) (lf 1144016568389730362) (lf 13490512009) (lf 13490512009)) (node (lf 16175186096) (lf 8191029983444245594120) (lf 16175186096) (lf 16175186096))) (node (node (lf 7527046280383705464964) (lf 139646432886791) (lf 792723701350400036) (lf 7527046280383705464964)) (node (lf 1351106279510458404) (lf 9371846803936382615596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101173905) (lf 17046683712) (lf 15101173905) (lf 15101173905)) (node (lf 3547567) (lf 8781442887394336833544) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 14227767307) (lf 972881980096708670) (lf 46732801187861)) (node (lf 12416622771) (lf 1144013269854847028) (lf 12416622771) (lf 12416622771)) (node (lf 1558297154224209946) (lf 9371954907919625748556) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473723) (lf 6125039685380314759180) (lf 3473723) (lf 3473723))) (node (node (lf 10805813403) (lf 810733699129049116) (lf 10805813403) (lf 10805813403)) (node (lf 5033746499) (lf 119852807749686) (lf 5033746499) (lf 5033746499)) (node (lf 15369535652) (lf 9371972933313251541088) (lf 15369535652) (lf 15369535652)) (node (lf 3408241) (lf 6493992585651732906004) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 98965375074356) (lf 101165405372442) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 9371999917527620468764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 8412670162993851039802) (lf 120410416455883) (lf 120410416455883)) (node (lf 135255098540210) (lf 6125039683181291503624) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433739) (lf 1080966172666970123) (lf 7305703380186586021930) (lf 1433739)) (node (lf 7449485359) (lf 125355869110316) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1144046255204073536) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 7453367386077380771848) (lf 3326223) (lf 3326223))) (node (node (lf 86871553228934) (lf 16107044875) (lf 8781650087062056714310) (lf 86871553228934)) (node (lf 11437512780695877238806) (lf 9371864822732938641460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862875) (lf 8634058127770183745620) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260743) (lf 7305676342096147333132) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 954848888547098652) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 954875276826345526) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361844068098148) (lf 792710508083281932) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375485) (lf 7305793440084505690132) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 981883684142137396) (lf 7969786161343779700768) (lf 1368199)) (node (lf 12416491657) (lf 900814488306368556) (lf 12416491657) (lf 12416491657)) (node (lf 182524098150412) (lf 9150666026733141884986) (lf 182524098150412) (lf 182524098150412)) (node (lf 1693419988264583256) (lf 7453223270889304653832) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 119856096297024) (lf 7453340386469849055280) (lf 9731940489)) (node (lf 16040583343) (lf 9372026947921477763116) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 128656283091016) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195173) (lf 5903624713299868942348) (lf 3195173) (lf 3195173))) (node (node (lf 50029859676187) (lf 1026943867054456843) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 8265123228703135580212) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 9372062998708729348180) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391835) (lf 7969885229540465754124) (lf 3391835) (lf 3391835))) (node (node (lf 4362346527) (lf 1026906483658850332) (lf 4362346527) (lf 4362346527)) (node (lf 125908377247941) (lf 15033172022) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857655943338) (lf 7010393326728413020168) (lf 130857655943338) (lf 130857655943338)) (node (lf 774704907143184412) (lf 828750302432985110) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1106053) (lf 1144000075715018763) (lf 7969849206241004863510) (lf 1106053)) (node (lf 12013838499) (lf 8043735265026314502172) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1117021358502264886) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485263) (lf 5682272789415183171592) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42334217805837) (lf 1105974) (lf 891800694129475616) (lf 42334217805837)) (node (lf 129205167055019) (lf 1026915279751872556) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 1008922871206674496) (lf 16040714439) (lf 16040714439)) (node (lf 1148553160883421374) (lf 7969759126551875895304) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013723795) (lf 1117002668079775816) (lf 999917876880851032) (lf 12013723795)) (node (lf 3959873587) (lf 9150422829054728552500) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 9372026963314640552008) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391797) (lf 5903651734897633214476) (lf 3391797) (lf 3391797))) (node (node (lf 8043618172539877081226) (lf 774704902110019612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 954865381221548086) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 139654620758136) (lf 1876069) (lf 1876069)) (node (lf 3211625) (lf 7969687075554907602964) (lf 3211625) (lf 3211625)))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 7453205266386399789082) (lf 872488965)) (node (lf 11611185315) (lf 8855419025868775440412) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 8043681238323460374586) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 6051225685288554807304) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 102263910039610) (lf 7969849213937586257956) (lf 385035)) (node (lf 97318390292645) (lf 8633995055385167888428) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174882961) (lf 1117012562409111616) (lf 16174882961) (lf 16174882961)) (node (lf 3227913) (lf 909828288926007304) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 1026937272601968724) (lf 7453376426261984362564) (lf 117110136348821)) (node (lf 99517816152213) (lf 8043681235024925491252) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 9371972922318135263308) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375425) (lf 7231844329804901122060) (lf 3375425) (lf 3375425))) (node (node (lf 10805813397) (lf 98966515908636) (lf 10805813397) (lf 10805813397)) (node (lf 14161584323) (lf 136347495432246) (lf 14161584323) (lf 14161584323)) (node (lf 16577847463) (lf 9372026976508780085344) (lf 16577847463) (lf 16577847463)) (node (lf 3359091) (lf 7010528441314304147476) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 98965375156276) (lf 7305793443383040573466) (lf 13221601413)) (node (lf 1324087979878400006) (lf 810742494550982700) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 129206509461699) (lf 123157785346106) (lf 129206509461699) (lf 129206509461699)) (node (lf 958517) (lf 7010483398720960593928) (lf 958517) (lf 958517))) (node (node (lf 1695879) (lf 1144016568389681163) (lf 7231979454286396899370) (lf 1695879)) (node (lf 4228243495) (lf 8412697176895033917484) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 7453376393276635529224) (lf 3293463) (lf 3293463))) (node (node (lf 1543675913) (lf 16643981323) (lf 1543675913) (lf 1543675913)) (node (lf 1531963) (lf 8412670159695316156468) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 8412724220483030745172) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195211) (lf 7010555458514021908492) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 1026906483658768412) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 1080976068271767606) (lf 112713432342723) (lf 112713432342723)) (node (lf 1925227) (lf 855777395541000234) (lf 1925227) (lf 1925227)) (node (lf 3473789) (lf 891794097059708948) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13490004101) (lf 1026919680415924276) (lf 891813892027105312) (lf 13490004101)) (node (lf 96768164659336) (lf 981879282806997036) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713499443340) (lf 954873077803057216) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712122552) (lf 8781388844198808289288) (lf 16712122552) (lf 16712122552))) (node (node (lf 10805715081) (lf 128649974513675) (lf 7305793455477668479024) (lf 10805715081)) (node (lf 35737416605713) (lf 900818886352879668) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112082825364) (lf 8265123239698251857992) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227943) (lf 6493920523659648335884) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1080987063388209163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532061) (lf 9150566944242804670516) (lf 1532061) (lf 1532061)) (node (lf 123710025179297) (lf 136354072559706) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211615) (lf 5903633724897170210836) (lf 3211615) (lf 3211615))) (node (node (lf 53330676293661) (lf 1144000075715313692) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 16643981366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574827) (lf 7969624018563054534664) (lf 69826572574827) (lf 69826572574827)) (node (lf 837755301926486044) (lf 7969714098252183502870) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1597573) (lf 94561624227851) (lf 8191237156723686408214) (lf 1597573)) (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 900822184887844922) (lf 57730333745221) (lf 57730333745221)) (node (lf 9372026984762365821102) (lf 6272568599774962565128) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 81000834017453136398098442) (lf 123151745204235) (lf 999887085186564128) (lf 81000834017453136398098442)) (node (lf 8633913991695816810634) (lf 1144008871808335916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16174932173) (lf 1117009263874179136) (lf 16174932173) (lf 16174932173)) (node (lf 3260675) (lf 828759097586614280) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 7969876249829001691198) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 954862082686713908) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204616) (lf 9150539935839179931724) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522869) (lf 828747003226963980) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650795946142) (lf 1026922976333217846) (lf 139650795946142) (lf 139650795946142)) (node (lf 13134604255219359170596) (lf 8855464095949909688410) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359083) (lf 828750302298767380) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 1053936880133685292) (lf 7453223280784909303834) (lf 1409392645)) (node (lf 125906229436579) (lf 8855446047466539712540) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 9150485882748046737466) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 828747002958528520) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 12483354682) (lf 972878685722574886) (lf 647215)) (node (lf 11879686309) (lf 8265096202707324796972) (lf 11879686309) (lf 11879686309)) (node (lf 1080977173958426768) (lf 1117015860944044096) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3244301) (lf 1071957875511640072) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248530) (lf 14630871130) (lf 972885278631592004) (lf 954862087519248530)) (node (lf 12148056213) (lf 9150485879449511854132) (lf 12148056213) (lf 12148056213)) (node (lf 120410617757850) (lf 119860995244116) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506497) (lf 8191075021639542636556) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 8633886960198017777692) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 13422362678) (lf 15235342531) (lf 15235342531)) (node (lf 130857051930790) (lf 9371999957110039068772) (lf 130857051930790) (lf 130857051930790)) (node (lf 3408249) (lf 891813891221798932) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7231862348606289805445) (lf 900818890849321012) (lf 6272640670563140157472) (lf 7231862348606289805445)) (node (lf 1433767) (lf 98967589650476) (lf 1433767) (lf 1433767)) (node (lf 8634058124478226456714) (lf 139650460008506) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523800631) (lf 7969714090555602108424) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 112155286831115) (lf 8781505956480817807402) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 8855446056262632734764) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623812) (lf 8265096218100487585864) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195163) (lf 8781541966586139164680) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 17046790270) (lf 5972877321) (lf 5972877321)) (node (lf 1414164371814563866) (lf 9371900851529957670964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144037465621479582) (lf 8634103163766457532500) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457357) (lf 972878683977744396) (lf 3457357) (lf 3457357))) (node (node (lf 12819095707) (lf 1144000075715231772) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 981901273039798326) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 5460866824533992112136) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3383707) (lf 972858890352525332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 1080962875944468532) (lf 101165808025632) (lf 106507)) (node (lf 1400875) (lf 1116987273641377836) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1026930672914726976) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 7010510420318724866056) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319057) (lf 139646432968715) (lf 882809992917844030) (lf 1319057)) (node (lf 11216124826914795126800) (lf 981883680853508148) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 9150566955237920948296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 7305577262904345001996) (lf 3162411) (lf 3162411))) (node (node (lf 120407194837147) (lf 1053967666459263076) (lf 120407194837147) (lf 120407194837147)) (node (lf 102266662387868) (lf 9150593965840568942644) (lf 102266662387868) (lf 102266662387868)) (node (lf 1859683) (lf 131956428636256) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 7010438369321756573716) (lf 3440993) (lf 3440993))) (node (node (lf 123705863938193) (lf 8265042150715703230492) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 1053962166686400566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194347) (lf 5534689829625983565832) (lf 16175194347) (lf 16175194347)) (node (lf 918820095219302428) (lf 6493992586751244533782) (lf 918820095219302428) (lf 918820095219302428)))))))
set_option maxRecDepth 524288 in
private def p33610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e92912c2cd01da0e8c17e415380da075c0a94701a44a1c02954c57b09854a9e2bd8204a54b076c2bb8202a54715e410252a18aee4a7e0ed8562a53b180434a51b98c8a1a4a3aec7350eb91b763e586dc84a7094c14291b8a53701fc07382ad0082026294cc08903c24a4a94bc10f0065461e0eb80dea2ef022c8bb46cb80a2461a12ac06704a9030636580c0a52b040424480dea5270404948c48b01bd1bee37d809c93c3271c1c589e0a51f0c0c06f528d81064882945c7490d651ed63da87430e820ea2944c6df0e954a1e08080de8d3b0ebc34e521fa43e0302942c2d104a54a0e080927ea5031d2c3abc7cd0ead49fe04582dd01bd117e046845e8d8b018c06086c50f961acc03a80072411118e0468462a4fb01bc16f80dea4f3072c0409278a4f7122c2b25279821649de1a29220a4eb00dc04e527381d611ec1a3527181d612041a3526f8962037a367c6cf018149b606086c50f961acc03a469d8bb211321a3c41d00c61a721a1c347068645e2935c6c501812a0e5418a9f072229b2904d20904a91ee63e987b90c8149a602c91a0a4cf0e8c180521fa43e096290ac0150182485434d47038ef61c0a932c0dd09851d4e39a87528df71bec06046c78d8e030290bc3590182485c0ba5263a4b20ea2145c359051549860ef82e10739497e041828aa3df19448f7525d87120e9292dc7e10e571f4c39546c38e061dec36152598f821cea92bc66d0fa319ec3df87d30fa147be32d866c8edf1f4c3b74729a3de1ca23e0c7c30f811b3636680c08ec71f4c3b152558cae055419451b786220ca237fc6ff236e0bf28fac3a523ea1ca2929c311064f195c1935159a2b219ea928c31707220d72927c65106220d7439487df0f7a19b2926c48d01bd492e178827a8d4703bc35152498f961bfa37bc7bb0ded1ade3dd86b6a443019406092210295491e3ef8728a48b03fc921c57b04114906380922505fd48fe02691b08d7b1f3435e5205a40a0bfa8bcc6410cf645e43db523d8fba1a128ffc65123fd48ee8d4859ea463020c033821124620a3437a92398f9a1c0290fd21f0ded48de0339230a43b07040ce874d8182026c37dc6c50f961aea379c0e7055a0bfa351c087009602aa34cc6f30df61a6435186b30ea24872364c6c901811a7606086c50d921a6434e86b30e9a487690e8074a46b1eec3a652338df61dec3a8523184220952917c1e3245b01b40a9522b875e1022914c0df004e053a913c6bd244b1f343885223811a121c06f46d38f761b4a910c6d3243f1eec364521d8012100a371c7a90dc5486e21383faa37346e417e5211a4221bca90cc7cb0de51b7e3e686de8e931f2c3a452178dbe48563e686c6a4271b8c3d48758832702240c9414d821a053236ac6d50f521be2908c7cb0d65481e0459206a34702348d1520f8d461bea906c5810bb61ac6358879ea4171f843d0c7d30f41482637d80c10d461b32903c2e7053d094e1088252a40b030438787cb0d891ec631386ab8d561ec28b4c7dd0d05065e04481968737196c8b44399873603641cc51e18c0e1a42393c3e309e11abe3578726843f4784394421d843a087c3275203a3f215aa900c5150ce947fe3ee917ea3fb05c40d2517f8cb61a12353c6a70fa245fa8fdc7bf0e2f1f4c38b46a98f821aa439d83a4a3cf19ec2b791e70fa11f763ee86b18d621f3e3e7867aa3f3475c3be51f7843200ca8fac6b10e6d1ab63c186ad0e7e0e9a8f9c65f0d0947c60fd83a6a3df1ac439b83a6a3db0e9c1a691eb8e6e1c863ef87208ecb1d9435487d58faa19ea8f4c56b0ec6479e3e9877ca3cb07dc1d347198e320e9c354873aa3c71f748f0c7df0e29477e19491a78cf6469c38c51dd83ee476e1d391d98e72475e35387d10cf519be328866ea3ab1f0c3b251d38cc21a4236dc6ad0db51db63ef876ca3a31ba48e7c7c30e31473611182e90539472e173829aa3930b9414e51c78a2619d23bfc56b098b1f043e1877e897712ec06584c4a38b197c1c5834aa387006c01783f8a383085415d829aa37f0cdc088813aa3170eec8c551bd811a123c1dd84628003001c00082cb04aa46ee17f91b98de646de3e5870ea36b031c065855ca367032c06d8202881f01c420751b180d603dc03d51af8e9e46b63d486d4a357034406b80328b47194c2d191a98cf61e348d3c7c30fa9086610b82190c9d4696038848f081d468e2488462a3430cf409d519f8cc619d28cec06b01fe10e403d519b8932037a8ccc11309a9465e2a1856ea32b03dc035843700f51dd63e58774841703140698206840b082c0638204a327145c33c51918af2463e24584c2a31b03f4185518b811a123c22d5185849216ba2afc08d076a46122adc55f01b6156a8c4c1db0af2122c2b0518780d603ec21a807aa30b11c4243845aa3071224217840e849b19ec1d287d10fa61ce211fc24d047e00ca8acc7d50d521c643e886a70f7e45628c0c65d0a1a19ba8bfc6510cf545f6295917b8cf61db48bcc7df0f9d45de174829ea2eb086c14d51738886177a8b8c6510cda167c8b7c7bf0f171f4c3c5516d855e45ae33d870b0f661f5a250c4a1096a037a8b4c66d22cf1a0c8b2c7bd22c71f7c3ee5161823a06428afc6510cba19ba8aec4cd099e00ca8adc65122b319bc31c8326a2af0be43155155862e0e0c1ad515385f20aba335c6510cd5) (ReplayFast.packedGroup 6 0x51400d813ea75317dc34153a787ca169a9d2c6490b4d4e8e1c4867b0e660d7a9d0c4cb0e4d4e7e26584f0a73b144c9c2539b81ea13029ccc6ed03514e5e32a93958eca13829c9c76509cd4e46195863d0b41100632b86a487ef0fdc00f8400a71f03d4057538d876a0fe29c5c6750c8616a29c4c30f270f1c7c1935385899613ca904d20908d94e0e35387bf26c91e2e3b1878b0b3a18ec26f5381899613da9bfc38906bd4df603f808305614dee1f484f8a69f196c9a75379861e0e2c1a653778d4a1e942f053758c9216a42d3805d076e0fe29b9c3ef0b594dc639691cf236d4dbe2c385eaa6db115429c536b878e13c29b4c1850a754d9e2c58032a6cb196c33753638f82138431b866ea6c307ec2b9535f8c6a16729acd35906514d7609a84f6a6b7162c2c48032a6b318e43375357a41211aa9aac4cb0a714d4e30780dea6a349641d341ff83fe07f406f534f89f619ba158c2f905614d36385872ea69704bc0d453498a224d1e1f484f0a68b0e041d35343852617b29a0c6ed0cf54cfe2c385a8a67b195c3e78311248e0d8299dc7d10cd54ce61888360a66f021403f846aa65b0214041932ca66b1f443375333810201fc998c1f7034d4cbe24584b901bd4cb62c085e0a657019c3a89235241e1b240068254a0a70ecc214840ea033015c0564feb9fd6072480c4feb9fd63fa40e890529fd7073c0e581d31fd540660e681cb20314ca61d7841d264f100c945d28b00e94c960ed80ff252146be03287ad235e052a991c1a1013100f601e80eb084601d2990c58d0bd54c7e073846700861bea98ed31d1cba038c79d531d81d203946fa531b809602b298cc0cb01924c5e2c6861ea62b193c10c80330b12093a0d6c10f03aa06b40c75241854e083c920531381ba12fa988c01b02a14b760ec8208a5634b7430f45958b2a4ac2987c5250ab94c3624585628b6316c42da864ea5674acc80752e7839a4b9a1dfc3bf077a193a90bc08305a6485a908d21104a94c2e1dc83f8a613122c21c84c2a60f0ddc1cb53058c1a1a3a919d23304ad4c0e8d3832aa60347ac1d252ff8c2e1a3a97ec5870b4d4bee30085eea30f01b48c352f981b2080297bc62d06154bd606e84bca5e7079c1cb52f186b2072c0ba52ef85c2079c949519b83ce466a976c61f25d716342f852e98c06037a973c4810fb14b9639a86fca56b078c03692b4a5c70ee41fe52e18596188c2fd519b85de466a96fc5870be148ce9198406a5bb16342e052db86220d6a967c489259d4b6606480c7072d4b5e244840ea5ab0c9c38b92d38e720e92968d2470f9d4b3e1d9840ea59b00c41fd51bb8596188c8dd8254a5971bf43a98404a59300b412752c7833204ea962c1bb01554af695e8396a587469c19352c18d1a159295fc219049d4af6177868ea57703741cb52418592490414640f180aa03c416181b901554ae63468562a52b1a34177839ea4f346a42d0527586ae0e5a939c0f508ea02ba938c05324d703d405552678696493e8eb87228dff020c153820f0dfd48c63a083a687730ee41db864ea4571c8438a521f81fe12f290ec46924131d843db47df8df246b40a547db84b248cc201425380ce094a37fc2c90dfd1bee03f86fa8fb3019c90447d780ce487a3e9c65d249d1f36072921c8f97021493947c3859649c234cc0690d310a2e041828a8f770b34933469d810a1a723d9c2d724f11eb623e922a8f5701c494a47a980fe49d23ccc2d1246101d603180748b43194c2d04175810205d204ec07f0139028603f80a0851b020c1464177810205da0bdc08102f510160348404880701a4201409980fe0262224c085089110260348408880f01a42034179810205e212bc06704ad096e033825a84b3019c12c414b80ca052a223c085088d112e042844a813701fc04d409f80fe027a195c65706550ca632b8328865b195c19644e38caa138a273c65509cd139632a84e489c31954270428f81060a3a226c085089919b6328866c8ce3194433844df8caa137a2cec6530b39167e329859e8e4b1f0c392478d8f861e32383c7d30e0d1b9e3e986e68f0b1eec3cc46f18f761bc23aac7cb24d51d0e3e587548e831d0c3a047338e861cca38fc7430e3d1c363a1870c8ddb1d0c37647838f0a1e0a3b9c7850ee51da63c287688ec31e143b046eb8f0a1baa3d2c7b30f491d7e3d9875e8f1f1ecc3c746418fbe19023cfc7df0f3d1cd639a87ac8f3b1cd43ce47478e6a1d1a3bdc77b0f551e6e3bd879a8ef31ea43bc469b8f9a1a6a3a2c7cd0e891bbe3e686ee8cf71f6c33d47b78fb219ea352c7d70cf519063db8640802b1a9400a46a18d42005234fc69f00291a6e34d8014a50b019c94251b78cae46da95bc6632401473604591cca393022c8e451cb8116472a8dfc059237d470604591c0a30701c48c1519181fe464222dc08d08b502ce04380b2815f021c057445d811a1172230c08d08c10a8e04582a28537022c14d429d81160a7214fc08b053d45d604591748543022c150407b80d601ea056c087015902ae04380aa8163021c058414f80da053a8b0c08922c106460448190831f02240c74195811206528d2c3bb234946560289194a56b0bbc92646ff8dfe0a32959c1d7029b01b40a652b18b2600ca957c10d02a301b40a852ad85661c6c385c7b30e154aae955819d03363c02955cf3b033e)) (q (ReplayFast.packedGroup 6 0x239c84d80d3018a01b40fd82091ff1426e2b888e71282034c062820903f6057c84d54c38cc2158a471ceb902ba388a2b8c0d701a615c42b188e2a97740b4a5d8e0700da01aca60c1551c4552ee036902d00d6395284fc021002e24d2816d02d02b605847be502d9f3e055c7f747df8fbe096a471c8e3297601c403594bd205a3b6c7748e611f0e13bc7698415297140b6816807102b6427c84a841d120d52fe0ad907ca97b034c0628208a977238c28d502d80e201b481690251ff21074a5c4f8780da01ac7178e6102aa384a471d4570ae2034c06b85630a2a01ac062806d0042005c4718e2f04123fe40b08f87126b04f41bd814091c715c406980d70ac6145449a80d301ae158c062806b0042005c1048e6102aa238c709493581a60314010801702ae056c1048fa911c70d4c0a0489d871647cc448c3a510c71d043f44571a96e0314330945906a613ec06b94b30986145444e806f00d6218c49a889111c615c4187877d0f0e1c5c3a083270752089c7ccc2f104ed227601080170282034c062820900e201bc433812d0b861954037806d1f523ddc7cc868d1f420d14a2a889ca97324340fd88daa96f25040fd88e6a96b055c7d154b380e201bc30385c2a963505c8db54af80e201bca56c5850b8152ae2f385e90b7552a6165932aa94f0b2c3ec46998d3209528f6c1c9039647b2a52c6490c9a0892a51c20d29430b6412a549f809603bc03d44f5803e0094015803122ba13d2a4ec58d0be5526e06d80cb04115266309858d0b75525e1da845a8dcb041c0cf81768a6714cc0cb46c186b20aa43608175000a00449dc46c18dca1b8c38186c10516001c04c54958a5205ea9dcc2c92771524e0e4810b0295524603281d10d99523e1e1864ea91b031406183b500b600caa45c1cf029550c6a1885faa9134d44338548783660512a42c4930bc60f0c22e547f8cba2fd2398d47f0e61520e3cf8714a9035204093812d143152064de812916ad2006a4087f1025a2002a40c129024e218a914c06d245151fe3b9852ca8fb198433a547b8c0e50f6332868ea723145439344e3879e4e44271863b0c7e1684a1e8328a7231d9c3b5878f0e3e4e42a3cc3cf28ef16042ce541b8c6e18e4a0d520b83b24ed23b8c5430ee218ec31b85db24161a023b8c5430ee251aaa3ac65b0cd551ce1e7878a89b718ec26d85a0a8e3115423b546f8b0a169a9c6c5a90b4e01749c6546d812e1a943af846ea8d7150c29554698b021e243cf85da87b70f6c1f68032a8cf0e2c1d3546580ae02ca975c08d01164baaa31c657285151862c0859f270f4e1c3c95211a42201d22b7c5410add517e32885092669478633291e0a8bb19641c086909287195418b839127cd24fe49f89430a86257aa2dc08d011214f2a2cc6610ced515e3318676a8ab47e42b65445811a022c96f808700560064a2254538ed2137aa28c6512669513e2fa8682a89b17fc317544b8cde4fa43df5449849216a27c7cf9f1f1e067477c54478ca213fc99a544588ee129c1fe54438652510638f87c90cdd50fe28884f0a87b1e3c38d543b848a0b12a1cc30f024e0ca2a1bc30f065150d623f94338bfa50c63bd86cca85f194433d4441a39e494a21fc43f08824852a16c65107220e6a9ccd3990cf550ae15582a71ead50a68d39252a1531efc38b92529e873d0c15490a8a84f16042cf5425811a02242a7853ca817022ca059425033a067c7cd5425a816021c0458ef503363cc29b1c65109fe1edc3ea876926c5508e26484e0a82b0234044941490cb508c094812710c9508e3f9812d100550867ba8eeb033a3ddaa0fc28508864292a0ec581050a110c2f0541b89c2506619494178e3e1daaa0ac4cb0a7d504e1628846a8231a94355862486c30a141b085dd281f1e9439747b18f621a92a06c6a50f1e1672a05c0870116022478d902f03423e32a04c7a50bb9501ea0388b307122232a03c38312030e444805405806e4ca623d93288d631ac42ee54038d4a1aac31453ff811a022c97d53f1810e022479acf3527e14fbe32e93fe9e6b4fbc7d0819f1e694fc69f89032a80345ec29653f38e3e4fca9ffc34d0cde1abc3e453fd87de093a9fdc31123bd4fe61c191daa7ef009c066814ea7eb13249ca47658eca137a99dc65126754fce3e4866ca7e33e440d08f20a7df066c0ce8efa9e7b067c79e53ed8a8623129f5c057015d4fa632b91d6a7cf0a143e7924706b5088611082230c9d4f9604182c90d994a069c7837d0159113623d83af08124a0422653e3820213029f0c47f075e10229efc08508fa1d529eec2d703a61b229edc0e701da37929ecc0fd27af076406f53d58a76157a9e9c0fd03b6037a15bc2dd056e4f4610a829aa79f013c03d516fa2de19b29e6c5810b414f2e02e92e2a79319449e3c7d122bd4f1617c824ca7871aac3e253c1a6a2457a9dfcf0302be3baa945c75d00290d46945840686930d2431c8350a77b0a9c92f53b985524ee2382c7350e094eee02c8140a7730264361925ea76f07240858174a76b022c17380dea76704140858eec8e03083c155925e85fb0b2417e870124bd4ec6164820f054e0a329d7c48308054eb691382fea757077408a814e8fcf077c1b782e7072d1dc63b987e70ee21e942fb85db0c6a1a0286fd1cf0e7517e614285f721bd15162a285f90d010516087818e827f) (q (ReplayFast.packedGroup 6 0x3b44a6f807100d615ec0368e0d12663e0276ac37b06a93b466fb94df00e201b47c0806b1c1a52f4499c15b1f4521b620883c71bee13ec2e18071004a005c76883f907fa11c476a8fbf290e01ac038910d0a8201bc825853d0a5224cc13c82270492139c436876b8ed61c7c1964ed58822009400b8ed107f211c403585c30a823b547038eb7290e38fc754c53d1d513b566fb94df29ed3b460358df700e213bca7c8e069d5314a449e4e8783ee15ca6fbc5c31fae37dc7438ea91da2107420d85411daa3f7a768cdf700e201b47688f73a04610948134ed18b863f5c6fb8e871d521504038815f1da13dbe33691fb06513b4676a8fd29d533aa420880d7018a12f4232806f00da01ac0308021002e3b4420e8f991fbe43f4865902b08e211d407582cb03a245447b993df006e09dc35d809b067a4b1a768cea90822035c06284bd08ca130c310807100de01b40308021002e3f4c87c9023218e108407581d1059611c423a91431ede021423e93df006e481435d809b055a06648d090bc9d531044a624e87a9ea37de038806b211a3f5c2e184112272531420880d7018a12f4038806f00da01ac0308ea91db238b4743848103a23b9c20a8ed108e211d47708df70f5a039ca5451398b86150476a91389d9b106420f8ecc9dab3b542be513980e201ac89d4fd780e201ac89c8fd72277383470884191c293f5e89c8fd7083a106c7ef4fd780e23f4c2128fd6a273170c038913929de150420880d7018a44ea89cc5410822035c062913922773b542be84c30c5a540a89cc07100d6423675a8eb908323af2210c4212272109489d44218842452a7ccc417083a106c89f4e978042005c1bc95089ce308443ec45c38b8639c48468e971f32106ca7d841d00da4274a89c15b205554461688700a9f715e476a91169f3339c48468e971f3201c4036857929f6408c0ad9092a46f0b4491b54fb9d2e1094738908d1f3215e4a71c071212e4526036807102b6409a7ccc071229210948a64ed58042005c19d81b702753a5e738908d29c601b403585791d2e388c75c815d1ca93a5e73885c3211a538c2bc807100da01ac7cc8e971daa1064714815d1cb54ff61ba818e9dbb06cc09d4ed59d2e15e4036806b1c6205747314e9b9d360aa441844139dba104c76a4e9780d6031420880d7097e4ff46fb833b0042005ca84806f00e23a5ca7d950f8c5a16fa74bc06b01aa008c178862f10620aa474b85ff05394ff6062801725013e66846807100d63e649fe950d9db23b4420a8ee6a58b031400b92c4a7fb3e64038806b27fa3b3420f8edcaa170e5c76153fd80d6104c20c8ed49f33170c19d8f990042005c011909f27fa04ea7ccc5c31ce2423419d84ad01aa031401080171f3253ec185950986fa04eaa7dc07100d653ea7ccc06f00d63e62a7dcead1d4a106475454f38c221a42a71c07100d63b9476d84191dd1423673885c300e201ac84685751db63ba420a94df1da54236738908d0846105c038857522994236738908d0b855106a2091b6a9bf13bc84f508d8042005c84684ef1269423603685750af6407c0ad908c9d673af420a8eb2a297108c8a54fe18c720ca2738ce7112813f5638b94368b87170c03580711c1a3f5420880d701a603147eb84251fa615d4a7d45c38822035c06294df083a106c7ef8fe10aea170aa6fc06b1c261044a6f8571298a148470854df80d601b46ff85791c0605742ba8e109ce3104406b80c500d6159ca6f8e710b86384a738d4e30ace15c4a6f841100e201ac73885211db1538e2b394f29ce315c4a7194df2a12542c20885710a42104406b80c500d6008400b80231ce23b9c25e833d2776105409d8ed127fb0df49fe550b8ae2537c208806b0a423ae2a84c2270822035c062806f00d6130ca81862d04ed54162c285a8aa0701bc03885beaa0302043e654fd82b6423aa6fd4fd082201c4a809503084a108ca8294df297a424aa6fc57100e2537ca83d4bd2115541621184110ae201c4036950529be056c80e5505884a01c4036815b2045540e038806d204e52f40ad9096aa0310442b88417083a106ca808521227d540620d841d29fa10442b894df2a0252f484e5501883615c420894fd083a01b420b815b2056537c81054fd8822035c06294fd083a3f842e1c5c3098553fe38b832c8b87035c06985c2a9fb104406b80d3018a01c47ea94fb8986170ea5985628b7f170c32185bea9f33efca7bc41d1f8553d603894eea9e715c4a7154efa9de1094a78c41b222153be887841d223153b60078408a90f034c01080170366521c1b98142a9d753ac81a819f1e7153ae0d0819b1e4553a6038806d296b52d47f954e78cb61a02a72c4550bd5538e2848954a9c30834a5354df89de148aa59c665296553761c4917ea9b7196c99a54d98fa219c2a6bc3af088d5356069802103220ddc0cb54d381aa034c1cf54d186760d52a67c7bf299b1c5c19354cba992380c6ef819d1c015326a648de5033e38d2a64c1a10336378a00ac0150ea61022a63c0d3018a0824a5d53278e3246da003c013000e4c9aa5dc06d00d652ea96ac149028e485284dc12d09cd418e18792d48ae3426ca6185710ce94016037806d00d63a1c802815b20c553164a0850b120d530e06b80d32985426e4a0909b11ce034c062806b03f6082473053178b824c5c2e1509b9282) (ReplayFast.packedGroup 6 0x3e6421047718bee1dc289dc1cd292944e60e8814aa21b0b849ec428b85a60a2a3ddc0ed0f751a7623d869c8f5b01a43d6439b8ca20e6a0bac1e102e943f607593daa1f30e2c8f950cb83ce4a52863c0f5250142f632891808a6707842994ed985ce3b622f2c5e5239942361729174a07345ac159502b803e409e243845ca04702040419338a043126417480de9fbf12548294f8788021c2c9be4eb39d6611aa79ed341034d3ace3af84009d3708b41594e8b87a2482273ac1850e85393633b86750b7a16ec24a905304c616aa724c70d0cae19ea719c37106ea473270ec64b0b81386e0758006880b0eac2024e0f81ea02c234cc2a72449001e00386989c1b0f449e64e0b9d363cf481c4dfb8b0a16ea299c11d0a6537de077931a9063266c4d183d113391f3656d83d1157d1d0e265853a8de307840a244498c9e0ee415ec591006506ce10d91c882eb124429a8560820f164c22985ea8137020408581c9242901861879178804701b44188e0d0046018420d841d20550186036806b1c5a106471840239c1a20c4036806b0046105c70540238de252f4036806b1c1a20c40d9841101ae0354062806f00c2008c6fd8e1d1c320af471384bd1bee11942388de11c5600fc0d0847b075e026c35d86dd0e86111c22485250bae535470b810703821f340ba82d106ae0a8c70f4dfb883a01b473a8dfa8de3383441881b30de210742bd806d1bf705847fd46f18aea15ec036806b1c1a20c40d98e191c5e383c6fd8eb30de237826fdc48100da01ac06280171bee4a047268e2708ca11cc70b83ab1c56041c0cd8529088e484c0bb46f180da01ac70688310af615d47178e0f1c3206cc0698021007e039471884151c4e1bc4152837d06ea0de49918801031e1aec2748e170dba4f5437285291c551bc60358e0d00da01bc70e88310902035406286f11c360834a7087d91c420b64185862d1c651bc60358e0d00da01bc70e883109023a2c1358dfb1c411afe35f86f104650af606a806d00d6008c041807f0102387c6f08e17057a0dac14d4e0d8366055c7068e49036620c40aa806b1cea408c20a8e589d47132426f4e0d9c923a2c41881b31fbe055c20890272042009400b8e0d1f660fea706c41102ae409c810812100de01ac03085211cea393c6fb84710aea12b46f28e5d1f0e3a8c23d87ad03a2394c3a98e0ca09714ec2315027804a005c1fe94af0ce6147a810c41100de01ac2899021128a408c2e4894d297a52cc727889729a60d1472b502380d639d4731502181ae03141f784bc9fbf05540d94fd38d0245943374f738dea0952793d1f90ae53b862ff85be9db30d8c8e04ead81da3ab2759c08100fe020c06a80d300d600840118eb31bc637a41b5829b06fa063a759c081010a031403580171c9a4a042398e469d53497c38193e49d47035406980c500d60084185837d05820dd40c794c910093a6e0d0819b1e4d39260d98157036605647244e978f061cfa724c06b0366048406980c502aa397c724820109f224b4096837b10cd392620881b3024201ac0aa8e5f00d6034c0628e971dc252f42bc8ee5040206bc7548e489d1706cc0358e8b1d36055c0ac8eb89d373a2c418806d00d6388c20d90109d1706cc0908e75297537de062801708ea4a02418cdf7036620c40ab8e8a9d2f009400b84710abe4e141fc4e8b80e201b47b94df79cea37da740c2f9075139d62bd94bc9bef06cc6fb812129d220c2726c0d3018a008400b81b527fa02aa6fbc83102c206ca418c06b00e201b471481b31062055472d409b8342026a436c08304221a6a04dc0e5013520c6a5e806b00e220c42bd8ed8906301ac038806d02b238a23d4c64509e5170e32484f68367170c3d4886d106237dc0d9806b00e252f4a5b8e5a8367104406b80c5098601c4037806d00d612040d98e811c4e52f40e88e591bf6543c7514dfb859603b49958409001e004ca5341b38822120406b80c5097a1194261806f00d601840108017082a3854a5e8e631d16540c3168ead05960cec74b813b1bf606cc03f80430f9a39326fbc86d0f5201c40358df69c1b01fc16580e70d9d20c643687a900e201ac4188df79d663ad2418c86d1bee01c403588311cea383274bce97258920c66fb87a910da20c2705c4151c6120c6418806b082a382c73ac33b213e144c1aa483181aa01ac0118831067239d470a8dfb203a09ac74b83771d5a0a6c74d4e7580d60b0c9628e14906301ac70a8e750b5e0cec74b883110ce08b44a2486d9fa6108c4368df71fbe15eca71501d8042005c09d4fdf9fa6108c43680711fbe52f484b4fdf9fa6108c43691489faf0ab404e4fd380e21ea4436806d203a3f4c0ad95069fa701c43d4886d1bee01b480e857b02b6422a436cdf71fa615ec20e84170f5253f44364fd3883a105c3d4806d1fa6056c8104fd3a97a423a436c06d20411ea66fb886d0f521044012801707f20fec06b80c5097a144c7d9c5850b5209241aa47a99bee537c3d44e0f80da01ac0e381d11c3124ce6ff841d1f111ea62e189331c1e10747078465090201b47c4847108ea07447ed8f07075e1024071808500de3ecc06a806100461d2c91a87570d7a1b2422487a905a2175c152829d1f75383e0358465090201842388e0f075e1eb43a58757088e149429494d51c013efe106825a9da30a148aa49339bee)))) (q (q (ReplayFast.packedGroup 6 0x27a469b89ce90630dd43e688311586347404b8b59087a3aca418d5a50f9a0dd421e95791062346c32b8d210cae10f466a91d70fc21edc3b09357241a17d498195791566347a9abd5791ac63264243845d078653e48e68be299ab55e421e8ac119aa2b1a68dca5d16862d5c04b865326ad20c632888311a424e2432887b70ec219ec38f93031a3608b4193830f179d4e26328867b0d5e2b0490685f50b7e2a441288a731a6f0c3c8e24d218f6e1d846909303159120c63288a5d27122d0a3e6c3770f9a20c45144d318caa1edc3ea87690f1a168431d84df136713ec8cf4831ab4a20c24d1c4ff289520c61ba83770f9a26cc21e89a3106219548eb87e12af210f469b8d31149627bc524848708ba198c1e185bb13ae47362fa95329a6f55e421e8a1119aa28324cdc3c329f120c632a843d133620c490e49a386ee34dc4d151c9845a3a2e18783269a6f34dc6988a269a6f19543ea878d0cf61c7c506822d1a52562c26e93cc93470ddc4cd8d37134526ce4c995a5087a26fc4d989bd1a630f4432a87b70faa47343b0878d08da0aac70647cdab4a0dd43e691c9156f04bc32a843d15a22adc04b8d850caa3a2a55bcab71a61523e1e0948ea6fb08b49ee51c9887a569453247cdab4a1f3255ac2272a091f369be83750f9a2ad409795a3012e47240b69576ab4719543db87690cf61c7c69495871a692ad609786550f6e1da433d871f087a2ad469b958715c934de32a95a2956b55e421e8ab51572335690685f5156753e41e190268f9b10f43e686550cf61c7c3db8761087a34dc32d93030caa19ec38f812f1566512c1968503045a12cc66a4d37825e4c0c69b8d29845a0cb2559c12f26c60cb41168d288f9b569c32d865523ae1efc3db87690cf61c7c09787cd156619543db87690cf61c7ca2583290a0618fc27284b307a22aa2559cab523de0cb4194859b2b211f363e6936315651f3632a87b70ed219ec38f812f26c60ca43e69590ab4f195457395a315754df69be95a5aa32409aad1c3d1243956863b08468ab3f2c9c8ee8b7aab3b19dc133862ea6fb0dd49be843d2af21954046920d0bea16fc31784870202117493e83c1031614ea9bec655087a4df29c4c09726ad4df63db8b4714c61d84981c09708d52f569c4867a956f2adc5ea822d061e4c0a81cd37d05392d2604b903894cb19545328b8316920f44904c09724113cf65328b49012e3cf2056c055015956161879584ab3747745aa559985e218baacbc38b23b556563c887930e3e1da4ac8832aaa370e2ca8d55938f6e469c19487692b2318fc272558fa9b62e32ac6c0f50159562e32a867b0f6e475c99a871f0ed21efc31b865b0ce2456c26f859b149556263b484e6ab0f467c27d91faab0b089c1935583aa321172ac0c4d3031a14eaabfd341034947e68fc84e4aafb37141c58c12a837195ca0d9334aaf7172c9f255798776123c22e55778a760f048135575970e484c5c5557393de0f3c4f35231a4621fa26aacbdf07163552ab8c38b247955be2a1838b23fd55b62fa920c921b008c486556b8dce1ce2ab4c5812475533e18794ceaacf11c424384f1099a132c2315565890e130aab1d1b706520c3c5cf556189521482a77d4ef0cdd557e046915d09e213cc1da955d826200caaadc5c70b962cf2aacc48708c5555e0f98f26aa730234a9c8032aaab07cc4f75553893e118a94bc08d09e213cc1da9296aaa311c4278554f8322036c231554d8a4213caaa5c5c70b92344aaa4c01f2a730ed4a9c5547803e0ed4aa1535d87e24d72aa2c65b28954dae27d936aaa8713dc087813aaa8319443298b86835b06b42be553d87c654f408784f6aa7f0e0c9e049158046245246dc02311b554f61f19538aa7704849cc5539827613daa9bc02d005e0a8c06e8462aa4f036406d95269d2f3a5c1d455358956037aa97c0252a5d498e931866eaa67197c1c58682aa6300bc00f8140aa5f035c231552d825e4feaa95d21725b5087e10f92daa7f7195c9fd55298cca1712a8cc3c32a314df616e937ca9a7088ca695527854600c423155258a0633baa91d1e30d0554861f2946eaa3f18fc270551d81fe130aa8dc719286d54661da85a6aa2f171ca6c55158f7e19c2a84d1d70faa1efc8e78fe10cd9541e4d684ff22bd53fe2c294f8a9fb07dc0d554fb83ee13f4793517ba2f651aaa7cc6630b7553de8e7832ca9eb142466d54efa9fe1efaa35c4c928d553a6a1b90df0751538e06c8208898b15cc2628670a6734ce410f9252a9bf0e2462d5363825e4d8aa69c2150b5153263d287e50d05531631e8328a96f29440978d6aa953473c19454a78ca219545ae549583aa037aa43d1d70f7e47baa15c5f50c5d4ff632a812f27b94f968eb87bf28e9216e011885aa7bb469c19653db848a16ba9ecc2450b514f563df866a8ed71dac27349038046240a9dcc5c928f14e660fb81a4a6fb0ba4317532384360b94151531b885a16fa962c6610d254a560fb8ccca50313f427f8cf2a44b0e449289217a4b61a0a909c653239947ee27091f98c7e0ca28e6c58126ed472632a812f273146be174861ea343196c32e8b08a30307dc79e517589fa13fc59f515183ee3c9a360c2cd0d81452e3289340a293072c90b514381ce4ee27a1d42b1e8544fe03393dc9faf07448d74e338c9638ca7ccc0411fad21b6033886c8843) (ReplayFast.packedGroup 6 0x1bac3b0846c95c755148ad822d15c51fc632886af099639d45c089bd0b021f543e0878d28f6271432d87f1095226c42e5866b26d616723f8c6af1cea1fc432884cb0a76121c22e8031003e4a5c27d95a297031abc73a84cb2b0246f45908651087a1f543e0878d28362d9490685f51ad212b42658b81269e13c43938cd4a83719443db86eb099614ec0b68cdf83ee4e640908cdf09e546f6243954908b911b623681a91acb0f1c09084f68ff7005c011953d0ff534c6090938496b313ec375953b27092b0e0fb94669523132c4cdc05d00b213da357c6af2b26266c5488b591abe0dd4561822d25862f9264cc38b04992a4635795932836195c698837713361abc8de843d090e118c1e18d1b28f653e42fa920d1aca32646ab8a1903ee2a42a0dc99b1a621abc5ab8653237a10f42438463078655b4a7c537da39e3a2a6dfc6470b8134c635795931a6236fc4cd86af2b5e10f469485f50cae48346a14d29890e34a2354c6a90cd936fe3579593133634c43578dbf2b5e352425486570faa1f046a591ef0b96336a8bdc22d22df0e2c831509ba2de51da6dfc99b1a8534c65a8899ba8f6266a3c8d47728a61e42694d52f011a34c434a4bff8caa475a51ad1a928ed266e3578d1b0d5e2ffc4cd843d1a520ddc32a8a3d22f628d2694c377149d348609684e0956f1c7c55b4d1d87a21d925ffc99b0d5e0dd4ac98d1b087a56bc1bb8bff213656ac4d74bff8caa28ec525917b14652e3602e83fc96e713243b2478b87a21e2a575c22d22b12ade31c832694cb04b4a0d499b8d5e564c1ba899b0d5e195421e8a65025e2bac55b84ad1b0a2b4411687d50f9e473c3b6832b061e3024a358bfe94cb195421e8b73171a299425687cf16fa1db4a354d1b890e12b422f4aeb9b7e4df4575499b8d5e564c6908d1d06ea346c35794f5095a04bc32a843d298a48343ea85f5239e475469491bd2aee121c4cd8462a98b19548de843d29f6121c23183c30faa1f3c8e7879f29f217d4a6285daa9f719546d6917b1b4153d66908d1d06ea346c6c5812f0caa1f548e791d50952567c11694f506560f3c1878bcca51f08b4ab44d218d5e346c0978d1d1a42564c9474d218caa53ea68ec6af2b5d346e3578d1b2b5e19548de843d2b262d9490685f5090e12b42548463078653e468e8b209a37195435795952b5e1f543c68d211a3612a458d4d1b9a3612a42568b38ab63191c32585baab5f121c22f55958d5e2d94ac9d5192ab14b0e18786572585562632b87d5239e56245f144e38a0a138aa0cd41909cd5626187948106511e6e3cd8750a9eb04bcaca93cca8bf56243c853678caa564a90ec43d243946e60c58395237214ea357d47b0d5d4c5627d947c9ad31a54347864506ca14ea698c393072a49ba357c6af1a620ddc50a49b38c7a176a357c9b31a6202341ba86af2b0212a44818451193611c42d386490c96190c1259314993716bc2d483f326cd2b2632d945e93671abc25689b29523049ca8d8be2936734c43578375087a2b244d98b1f193632645488c970cae08b433d86a52ad24834386871f0f1e17d49e684a90c5e31dc178841f056a3c9c0d0832c936735a44d9865729ea19ec38f95af045a3a2c8a88be0ab5f45446ab54f5a2a22afa6b4cb5716aa194c0fb919f19bf13ec7934ac986ea1abc6988ac919be35a45488c9f1a8a195c33d871f1a8608b4ab485cb064e0c3c2548bbc9ad30dd43578d3115922c7c66fcb511a8a195c6b48abd0d4a1e3c66f8d63045a55a49e6841f0952339266fc6570faa1f0432d866d095253d46ab85cb19bd35a632b954522a2356a564cb5f1ad22b246b28d5d0cae08b4ab486a50f1e4f342548ce71942107c8a855ad83f63c9aad3cab51d1534c669886af08e251baac5c57f044e16a2ab9c22727b9541e2818ceaa88f196ca234d318d5e12b469847658caa1d9269bc30f13ad34c6a838d370d5e0dd4ac595a71a620ddcad38655135e265c11686a50f1e12a4ab993ccab4f0ddc4f7558baa0e34dc35783752b16569c698c377137e2694526822d1a620f3c2548a02ab4f0ddc522558b9a6e1abc1ba95a706ee10f4ad5909ba13608b432a867b0e3e04b4196509b8caa26843db87692b160f3c27e909aab5719544dd920d0cf617d43a0862f05e256a60fd83a8ab4f0ddc32a8a3b149619ec3a089d703f6519aa67d4cf22bd562e2548998aa0f541c69b86af095a0ddcac584ff1449541e69b86af095a541aad1c7d50f82457c1bb89acaa0f19543ea87c106ee541c4dd5587845a4ff29abc655234d34de1ba86af1a6e04bc32a93572b0e1f548e791d51a52567e0979577095250dc53783cf1366139aac3c12f0caa1f548e791d5286e561c609557789522ab41e784e709fa12b457053578d5e34dc097865526ae53ee3ea91cf0f8247549c4c32d065218fc31c84e50b3619b29abc6af1a6e4a3e25693631af534de5b3843d16424a3c32a920d095a34da981c64d06e134de32a867b0e8217d431782f1075209340fb8d36a51f19545c48b03071612b4acf4eb386124a3a69bcb0107162e02690c5cb28f1347632a8b3f29f62dfa68dc65509fe454266ac3c71672172ca3b46afa8f61aba559c6610d1d27a61168a74906319843e6c5170ce91abe1bb87cd106228844da86af2b4a2862357c43d1436195c33d86af2af248342fa85bf04a2)) (q (ReplayFast.packedGroup 6 0x55d612e85c0aadb141c53255618a821a4a26fc4c9088613f41e584df08d21d7c3b3477f8efe19baaacc01d00620fe2aa9c05104ed554612585aeaa0f13fca8352ada55a0c9a6aec5010a0a3412673cd5d0a12339aaa7c50d1ab95526187865d0695325eaa48c96a2eb45d459f8b7f09fa2d728bad54f22ea1424599554f9672140c5aa55498a1231daaa3c0c301a2130a940d547250214346a455479a82541c6c05545881e16faaa1c023120d54f609884f6aa7712442498ab2aa735144a97c65d15f9546e2e085bb04be187aa7dc50b166953de5b6854316c153d62868b62a9b31944a6c54db8a1e33aaa66c65723b553161878460863f0c7c1908032a95319745d65477aab211daa35c2f90749514e32e8beea8571264348541b81ba15729f2c65b28854dae2fb94e68ee3110c3b8534f84c619da8efc44308d1476628595aca37b1f74340517189f613e27f0c64509d219d279ec8910d0539d62e085bd1b77125c2074db3a9ee1c226d4c5f70bb618d43414d918cba512a66ac1f7191b484c0d54c098bea189a5c1c2270b552df62c285aa96b347641d4444980660c7c2244b29855a0cb256ecadd0b8e17346844add9b76172c6884a998cb63642527c2f9045a418a522d1ef145345c43df863d299926fe31c9386934b014c05547f187de169a1b4c36923bd1abe0fb856c86d31abc1b484cb2b0239d425691bc88db08b45ea43698d5e0dd426587f10a7605b473a8369087a56942368b29137e2df45c181f70ca63cf2236c657099614ec0b6846d15ba29144d2822d258627623f8c36916ce293c35784cb0a7639d41b487f11452132c29d8365258a0dd40b68a9915bb195c3db86eb024e07cc0d24a99997636cc6d48add045a30241c58e8b20c61c541789163285654ca527c6af099614ec0b68e7506d2293c5c58b29137e2df4a3d86510f6e2d64ac74a4fa8f60dd435783691cea132c29d816d1fc2195c21e846d149e34e45268cc919aa2ba2527c43d0d5e0da42658e750a7605b47f0865708da293c27d9385024228a490993990352323404b8a98a427195c9a04a4f887a1abc1b484cb1cea14ec0b68fe10cae11b45278d2b876a409a527c4f702425514527446d9a5628f42368adca29714842784a4f9996372452781f7229606921b4c36923bf477c357432b845a0caa8f2c5431ae5477ea978377090e118c018802f003e0f04a9c4b878cc22e1a1b4c6af1cea132c29d954706d2409a230c65723bd0da635784cb0a7611841b49391089e062cac08e75011a479433191a515c6484c1f8885b08914cc63298a34a4df0e2c4e85213aa86005c93751e58cae1abc265853b08c20da49c8844f0316023421e86a50f4a198c32791a50afe176c2fa85bf0c5e12c493e4d1b824e07c4a8d4ae38c1616fc16f862e8fe3132c1f785af1522550a230c7f11a361fc4ad7846116d651ec5714fe18d5e5584ab34d69845a4b0a571c6af08c21fc457186570faa473c8eb877d08e213c427b81211ad23f8427d856b0a86365a7f0d437181935a6a1b8c029a53150c6c044618fe256bc23086510fe210f46b495931a522d926b4c4610fe21abcac98b650ca21f543e086512ace12a427d8b6d27ca172c8af8af69acb19449094ac98ca24f1c60a4a4b861e510a4d5c4fb28a111863f8846114962b241bb83750ca21f543e091cf0d5e35a44d54a4b8d5e1fc456483772b26292a571c4cd2aa52b263f88ac908c311841da83c11aca1aba564c7f11a361abc56487f115c6194421e8d29a41a17d46944ae386ea2b8c6b4954495c72b8c657843d0ca219ec3a0858126ee09fc0cc91e507023f842388d649fc3193426684cf2a9e0dc26b2c6510faa473c27884f709f604847f0944a95c719443ea87c1239e35a45714ac98fe22b24230802f03320f0400f80312a5e54e43574ac9a8f6346cac98d8b0952196c6b28ac919d93596680850f28950cae3ea91cf0f1a0cac6b285a09703162c11d85a88fe31fc435791811701484ea2587d50c7252a28c0c3ef28dd2e1e1b28692970356943f847fb8b1608f42d447f18d5e39d41ba84cb2b0214ec3f88b870cae46045c087fb135208b43ea91cf1d16277266fd1a50b7d1fee65684cb0a7612b40b68cdf15c208b432b84cb0faa473c3c687fa99bf195c3db86eb19bd1b0e361809ca3031fc46c44b8782da10f453391bd095a270c5c38b2d2a822dfc3ea87b72aea07dc3c686eb034a069c09082ab09ee0f1c9e64cd5812e46023fdd3cd1aca0cb23f8c3750d5e1fc45c08cd50d5e39d4265853b0ca210f43fd87d5239e1f043c68a4b1356484c27d827f09e20f1c1f893cd252e089c18f915b84ba16441124a4b949635a627d956699ab12a466a915b0ca2132c21e87d5241a1e342fa8d69266213c41e39477279a172c1168a8ea663194427d9331251e172ca6d8c84a663194454f957b151d456e63f915b095a32e28adc6510a1251eca6d8cc699ab1944265843d0faa473c3e08cd5241a17d46b4915b09f655428add54522b619c411685cb155d33562568651099614ec0b69331024213cc27d947b19a94cc63db86eb0faa473c0d49399065a0ca456d863d05564dda66ac65123ae1ce43db86eb2a8a512c5738daf0c6a07dc998937705520ea24d5d54522b608b4a3d89aa94975514a3d8a4a97031abc2658e752b0246f2236c7b7012e) (q (ReplayFast.packedGroup 6 0x3954a608e06ad9b299ca318a8aa907520c2ee56cb854e0e92b64c3e1099a13dab63c5ff0bd95b1615392daad87161ca8285ff2d1617b4856d08d19bd4296b45933e9e8f3d1c85682a9214942867a190cd1e9a0ab48505693811a5a4ab60d3752b4a14e2535c38b071229aab5fc38316115af63228e74ad7719445ac566d830659b2b5cc2dd053d5ade2b1853cad6b0b7417185ecad5f5abc99f55c185ba0a6a859c0c72b8142c68598f5f055a43a27aed0e51eba0ab485856b3842a0a82b58ceb91f82055c80856af8b0e4e34b4556ad83be065ab27cd772c9e363ab49c3b500653e16243845a989b3e1461c850318993e1627f969289bf35bc26f8db89c2338b47d38e1102b63e12751c5870bda17c4301951908b538b66d38e2d02c23fda6d3c15502ae397a602cc051d462faa26fcdc91a3234f426f8da6ad53469cb544b8b9716299ab55c3c108b55aa61939253061e2e8ab53cd291aed1c6638c8326ac77031cb1d54a78cae529aa89c4ad271d3b9e84e95131dcd5a36b468af0ad4b197c9bc56a398e60e0c60e56a187120e9ab45c58726de17c410a968aa237440c88b867f22355a7e26981832d365a76abb853ead3714e429d845d030646aa915ce8b24564de2b41c17f0a7559d632394af063d485eb41862e843f0a1410f468198ba1a0490b87e1050a1cacb4d4d5bacea356ab4dd251182d5a661c48c34ad2f2d7c7518b78ad2b0c449f354db8a1a536ab49c50918655a4664f838918a55a3e08c864e873b0324063839c97172c5c1428b8aad1b37241428c72ad1717c4302829aad130c6c18e8032a4e7015c9395687aa4a3392b42c55b09963092b41c48d0979459e24584bc9fa7196c8b34c258ab614fc0bf930c963b1efc3de87170ec6458c3408683163a30849298ea31849357632d8fd29ab730b41c88bb699cb35746728d5aad030e24342925b06bd485e90b8c5cacd359a4656567b82fa037a340c6832d021a02683d15d006604c42794ce7acf6341c6735681aa660e245ce8543173559fe63993391725485e1c4921706bd59f61c4838b1731325e27f8b9689fb325c6418c9f09fa32fa64bcc970a0613fc63e567b9a3235bc27e8db89a0f140c27f8d0698930e246245679a20643a41d1907aacef0e241ad4c2198420e445d5567587160e245d156738e4a1f8a088c1110226193ab21c65b2c8559c60ec839c843f494c1c4821eacdf0c441878b9ca3d308240de4b258b0e4f6258ecb2516362c8c58e8b1f0a8647a2b36c4d30a7559ae57a8391161559a62838c92accf0154057566589a21172a43c653290d598e6a4850519e559862838abcaa4b2af42818aa29a8b54946a2565f9a7e140c6744a35879e28d2522c22d1489597632284f0acb70324063839eacb301ec139565781920b841759650acab2e3c2e48b3eaca716042ed565184f64f3c13a564f8886349ab05c7d526761e34b05564d87160e92b25c65b1b2959263299516ac8f194c8d356458cbe0e2c2fb82f91e79590e32f8bf6ac83218c3415231871648c4a99563f8cc61f32b1ed5cd166958ee0658564ac7317dc8b456378cc235dab1ac4c9157958ce257849d01bd58c61e3843aabcb0c3caf28d90ac5f0484279562d8ca65152af2c4fb2bca13ca195c653065526fe4df859eac571924b14c4cd1ce90af62c782bcaaeb1644aba56278a0e3502b12d15d2c470f7427b452d8c7e14b2b10c1212c352bae3298aeaa70f4e1c9e6561d8ca608b4b0e87d4ac3f1504a2a561d8f1a473c1968327024218f4af684f6ac370f1c27c537d8faa4df45fb52ad861e4ab2b0cc65d17d9585e11c8247006558566b48aeeac270e7c17782eb0b7d58463838738ac1f19745f853c78ca24f1c5f847938f26454ab06c60728f64bbc317560b8c6a167aab4c65323ae1f3cab487af0f3e189c15395dc9d530b247545609845a2b5299ac6532669581e0fd91daac0b197c6c15603a82e1392b00c0c10ef2151a271c12d09c51e462e483cf0a0a1e42448c2f9112157fe32993c4abfb1454a3e55fba58a574c2ae55f9861e04b419455f78caa48f2afacb670bee2da2af9c5412479547e280812d0faa11848ea951eabe30e049e255efa3ae1ce474055ed878e1682af5c5431ae957a687c91e31d15579e32f8afca55b08b495655e582421182af1c65323ad57862a18ca2abbf031c06d84c2a9935324aeec5810bb936ce1168db305651e4ea13870d0f25576e5e095cd19b951861169460a68b475ca2a873926891ed63da862a8e7b0be48ab873d0749302617c93c523ae0e043d78c0923a5576617491d2a8131a942c09408abaf47c4aead0df0651574e8e9849925895746248855ca35346a49e655358926523c231449b893654d226ac03109a94d162a093452589573e5d795cd825a5312ae4c22d2b914a3e329928eab970d4ca2c55c98caa46a470655c780a605023b5c12d0ed557160969418ab87093417c8d92a2cf459c3374ce58a16339239ec6ab0e79570606d84bcab7f141459c4e4d8b0a3932adec5f50a822acaaddc11902a156e63328690ab6f124422f55b5849216aaad9c651290d1ec617c87b0a8070be4a0155af83f651528f4c3cb09fa47a47515595aa0a565433b55ab8a820e0496255a38a3651f2acfc5f72a65565602e858507f20ecc13185c0ab1f0be4313557b825a1182abbc49108b9) (ReplayFast.packedGroup 6 0x196c10580d701a6158c062806d00d6219c525893d270a24b4708812d040651042708199098e2012525c06d00d640a477281571fb922feb7088019002250410589550ae224f49c2850112592006105806d00d652f4708420b92b6008400b814101ae034c2b18941041624f42b8886712aa225c400812122fe3f543f04801912e1434864420b81ae034c2b1820b0ae2132c090886712aa200440296e106224f92400c021002e4b1a105c0d701a6158c090820b0042005c4338801258e132c402831127ca19d44aa48019282035c06985630242239c2b484cb0a7605b44008311100a484c9cc4801a2ea0ca4402871d0dd64e62105d6e90cc215c449e86452986082c29d816d26d2250444b8a4b0ad2239c4ad88bf24a21cac39c96a084175ba433080d501a60e7c2b8893d149625042b484fb041640749c2895b1002531c7d056e994965b844aa4a4b9496198c4aa56e787065b3a402c80526d222fab72c22704ed531e473838b112d52fe80994bf1d75292e3338355298e196409088671496225ab71c43d0bd55b862868940a19301bc03690c9068a40a2b6fc5e708b95b560979436ad9f0c441ae56cd8a1a4bc249ec94112b6150c49e56c387d2169ab57c12f08c14f0e9e1866cad5305541d3569b82ae0554731464186221902b43c31707060d2ab42c60126dd59ee1f4946e9f33039c7cc55418cae5502030c65700c14b5603292d4887f021421f5435810a50d28f6c1c123d9094e14382529c9b198c7264b29a3ae1f5439c91cf16520ea29c9c655272557560949394ab27016c8e1813cab07198434782ef258955461229504aa27013403d550d8aea19d2a83c6650c3a1a42a73d60d23c1535609791b6a89303fc9265443a3fa4f4e8e891b6a6a34d44336535386224bc609394428c1b18349a9529985c64f4a8bad5d52d41446e2c29448a17f150c8f950a580ae016c0de4d458192032c30f48db8bda42342e244fd86f60df407784ad01de1b4c5c084fd07de246c2d785a7044e192427b813119ce236c0194ce7810e023423b44fd81de1b4c29184fd004201ac03680c501a605041048903122a541c70844fd89fa51ba672c089011a14fa58ec4212a1913f62c284fd01de2e0436983df2532134c0c184710a7d13f62d4822706ee535427e8377170253541508b1d0b5203bc36983df2532040c29181990ab60d541cc904d21a6445c88192f10dc21bdc91b90bf04c20994ac990e91d72444c03180eb21493136177862e963b16a4113837729aa2c7427ed17509fa339c67296871a8a087c6264b1d86ee2e04a6a80ef0da60f7c94c811d023604540be8027078e05b42d482270a46446c58e86590c9d446e2ad8b8105420d541cc90d32206404488b911b01060b4c0e7864f1b76182c2db8609221e42fc06f8481042203843ec54d581de0ddc2d484712d154a6601996d523d3022404380c3019a47a28a4c31107121c62852c47d229130163228647023d2c766028b1c8da70fccaa843f98dc21b4ca4940ef86fa0fe2057c0ef015d246e2c483e10b4d1a0607386c087f32e041bb83f9214a46aca3795052d860f8411386810c5e17d4304860b0972544cac194d52cf604840db857d0a82246c683806f2531246eb4d96852d520cb438a916329ce246ab54c50f10bd5a6e4c88881108e235447e821f13115a163288d5d22b22212b3dcb81235651bc1f0862f0c12182c25c951329aa01ec2c2950509e64b5c32284cf0b8252bc0198263011206f4b3d96972d5159ee75c91191ebe444c887940581c65012a6ac4e909de15d42bd969b037a5abc04494d52cf51a06a82822707f251bc1f091ab214a2e04340968511b6341ab42c0c3242d1a061fc946f07c20ddcb6191ab170213a4b6f86092b061a04b42969a8d030ddcb6196df0c1217d4a3783f909de13a427d90a52a0a089c1f0858523562e0490b96cf271e487c0618033037a046c0b6864f0cb2514458e96cd0d0232b2b6fd0a50c5d5b760b081551c4146ae1fa9550a14b0fe4a3795050b0a0f841fa823b04c2429473a864509e604c48d5862d2a895b6e286850f121d4296a82826b04da0c24a3793eb07f213bc290857b2149246e287891aad5f15ec2ba81bd26aa0224a6a8032ad5324544ac81fead2f143c484567f81a212f2985cddd24790fe61fc946ea5330d54b2850a5837a4eac8164c25819a158a58ed68d2cfd0fe61fc862f06ee470c9ba86cb06aa09ec13e82130b4a0c8c486c5b70c9d137e1c4824c87f30c249f5830309be470c1bb96af2a0a092c2d2826d04c209ac1fc938d005600941d9890d09f65b5458e84a503fd2c762be9299037924369f596b90a3e446488790d31ebe3ae488990bf08f6107407182d1000d137e8e1937506ee2c741cc930b044e092c2d2823b07f24e3419183b3214a193c32c92810a323094b6084df121a17d42df826322354c2e2d4864b0c864c2c028950f86aa09f258ed505049609841fc83b32a1d24368e183f900620c8c9858659078e529c58e93652d522daa26fd45109bd236e42d88db122a008c48c888f121a0e2caf4830f299e15a438c4c058cde1efc3b19697299e3012b6cc4cb099e065ab6bc5ff0c160a8aa71c0c929c55b5602d8140ad475a8c66856d383b206f297ac0c925e95b461c58af2ad9f031406b84bcaa470e24a919252a9830a14157502da05a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a741318e6504ce01040a78e8d1c3e0b3c04d4015811637f40a480891c76021c6f483af08f601a4066802728f620841318e650082053c00a8e1e829337f41d7847b029224f62df86071043033c06680c3003200a41a9839706ea0c2c49e414980d2033c0668087004e022c0448263072e099c0a782c5029238f46f58e671c42010400ac10b002a026a0a4c08702920aa41538de682930334013814f06ae030c41488211d520ddc0f78149040238626fed47d019e0334061808d010e022c6fa8e951bfa3a141318e6f04ce010410782ab072e0b1475383571052450c0f8837704023972742c08b011a3a540448e4700fa3a142df82d104221a349738ee29bfb023404380cd248a4c72314ce831cda0234043807d011602244c089890b0237f42fa868d0c0e26342e48e891c8e37d474a85db1dc61e840e684810f5e3a9474282d104221f6407386289d4b0234043808b04c6099c7a394129d133a0c4c48dfd0d1a516c4b6808708f60ebc201874b0ea21af49078ea5246e110c76f85291bf23a2413182671ce63e647554edf810e022471c8de304c6099c71b8f991c793a96046808b011238ec74c85292a1537f6043808b0b7e098c13382c5108e3a946fe85d91d5f37a473282ad1d1937f66fe8eaf055a39da752c08d010e022c6fa8f471d293a0e332858d2e5d39b673680891c8a022c74980cf0186544476f86651d061a343038ec3131a0d6446a837511fa0c2c42382f91d493b7ea888edf19ca03440668564adff0d647614edf819e0334322864d1d063b7c346839e9dbf0224722808b1d263b0c1b88edeaa230224722808d2dfd542e29e896c9dbf0d6446a4e8381163a4c0468ed71dbe16ec2ec858d131139b6331867706a65d640448e4501163a4c06780cd003200a47418211246e1bd491c95111cda093c15283750516542aa88c08b1d2608440448e45010e37cc06780cd0556544414583572a155d660458e93010e099c1318ea5058a39b41538834adff14f4b7f896caeaf00c401783228b870fbc2e19372aeab00bc26896dd8a7e5b7429c575389f613e41f194daaea3022c04692deae9f162c11e9372ac830e24b2096a0ae9b0c540928328ae9704a44db53f38cba4fcc74557498c7a0c9aba3c47301ea121c25f57458596095280cc0f508ea40629a8c65d26a15d0e50f812d1385183e307862eae83182c317573f8b1a17b2b9ec601015e18bab9dc58d0c2217b2b9cc65324ad1e4e142879287830f042988462ae6f14c42ae57358c22163433285bc8de314fc3788538ae6708b451457318bea5042b97c6110b754b3600e92ccae5b014c0594e4d9c9a2aca94cc3ef09e1126624c9298ae571044a6d57298c222acab93c35504e95c9624c849126415c8e1ff851107f538a60318e28ae430c4c1944e2980ca01a471441c18392070470c4a458cb62912b8bc4cb2ac102be55992ef23a5012e02580aead8f01549c7503180b613c278fc391062e0d6a2c1c58d2d8d0f26b8b90311e3d0026156801300121bd435e86ef1f3208cc2c183c928195c7e2398053271d5c7608781130a755c6e2ff9320ae33022c1749448ae2f068478f571585ae0962b89c45107891f6e16b87da98630a146188443186d36a607180748fcb0ba415147dd8fca1e942ed8da90c661f723f2c7e50d4a18c434151f5a2aa0e0c8fa5711879a1672431c86328cd5c3e07f857ca9bf32aca6f8d94a7874f0c77f4f979e063e5c0ce8fa6a7873e8c0ce8f929e3f3ccc0cd8f1ea063067c818462ba78618aab86c981108e08b444046bf80820ab435f8f9891c7238c0b3815b20215c2e01583faae131944a1452938b0e4a4ab83c11102755c160858176a5275ad4949570384420a6ab80c5291d755bfe76d85291dad3e260ad8f88832314940c856fd8442472ab7dc427259d5be6a2896f78cba2efab7ac0c701b612fab77c01b2ddd5bce18b835cadbb07840c74f7b83ca48b2702cf7b2dba38127bacf7502b63802b78c08301023c6a17ec20f054e0bf237fcef71de21bfc77a56ef805e0fea1dcc031005e0c8c1dc56ed82aa3be2b75c0f704115ba6a5186fd0f3a1742b70d32b0806003e007966180261f62b05c1fb03e627aa521ca43198207cc4fb4a4383f607c45214f7390da3dcaab0c4550a7d530e2a7853aa97b141ca2851d1a3a247f2514ca29137f18d44df4a29945219b2a20c6070b75502602e824ea7cb171c329960aa737124422d4abf8a1a141c55f5369acc22b522a3c54702ee1b7c3bb5345abc61efa963c58d0b7949b68ae84f0a4bf116429c422b8456494a8d7c05d2d2545fe239939aa19351f427d93449e8f09fc1558f46a053194ca044e1b8cbe48aa34fc2cb1c35027e1d7847b00d202140e486cf0d8e1d7491c86bd088e497c0b8809e81770eb4024869e802b02fc05d80b700294076031926c853f0a7c14d82230bd53fe62f391ae9ef705840ad8f7a9fbb1844a814fd58b0e17b2772c22717a93646300862e949718042f6420b841625544338897128214346c8420b90ce008c483820b0a2a24b409694c5112d082ea3e820a93570e04ab0493d849e09da45fc0eb00e920062c693428417082c400895b0cb626aa400c95510ce082c45f812d100224b245fc94112b6219c44b830f11ce531caeb480582ae05847fc48018a2a550a105c80112b622fc9b287bf0ec6) (ReplayFast.packedGroup 6 0xe7c4329229282a1c7428a8447011a055c0b088051fea3fcc29487788e3b01cc0b28e2c873f0064013813b019e033438e947d0eba20643fc814f0fea0e7c1c587588ebb0334043802701123e5c0af814f28411c7600c80270276023404380890e3a027c95588eb010e07c4a028eee8e3b0064013813b0fe61fe43ae87f709f60334013808b0112053c3fa875b061e0ca438a871d0e421da43d6838107160dc440c864d258a3394223880b2846200a3d6c073011a1eb4074815b06923e0c7c0893305a211ec00347ad811a021c7d18eef280a3e923aec357019e0334013814f072e1d723bcc41d12151d763ad83590eb11d6e0458f9b02b63de23accfa102b63dfa360c0cd0186022c044819903e2049c1008f8b1f360d647d0444781a20334a0a85130ab90a1e0fb8b5884db0f946734149918a0a144b34095850a231422188ba802b005404a814904da54120a4c58527b20524a8282610d81052606780c3061654148f0826b0e9605220e0c6570499027ea7593c2812b025400a80cf019a027c36081c1088e0e7c47e882928b2098c14346c1819e0334a568665073d111e2c282650b51027e00a8585012a0e0406780cd073e0e5c33283730b76170430381c1013e09a4a2c8881131a211c144c6572789027e00a8095019e03341cf85850cca16ec30385c103820e5c1b98381013e51641318835050f021c04580c19d5e03046f382a71bd5030615482ab1ccd027e043808b115a22044c6884705f23a346f582ab20c5025600a9751011a021c03e808b01121b043ad87ed115a262447e844727ee23543ac83831c823a446f78ec51d42389414382850512039c23d83af0392042c04f80c1242a110c371809502ed111eba8808701160dd422388472a0a098c7478ded05523a7a3adc74b00291d6604580891d265bfc722474b8b0a198c2e0934f2a091b064ac80c30032515c137807b271610dc2d741c1810e022ca1d4015802a07044ac4629819e03341cb454b8c8e3872223c5bf011602241b88e331b7d0a2e1538ef684833bc42cd8efc8383198c33a80c3003210e403d4179860e0b12048c08d011617c200ac091002a0334b094091802a39b4034808d010e01f40158019011602240e093f70c5209047f5854b1c2e378470f8e2f1c5614a424083af0122111c2328467233e389c21983fa81230b4c29483590eb61d643ae87030dc61b3c89d817901220044145454ba8ae4fdc3148087004e022c044854b1bf2392c74c835905a61b043a592390dbe1c049db8e730332067c9348e128d83023477183af08f610222a5c1cf0cc60234015801901160224240854b1c8e3a541ac82d30d82102420383ab08223b3c1fe9415238e24fa360c08d01163a540438df5090201a403e874b246a48e4364870101ce39bc1358ea68a97021c04487ad0e961b7c2a586c11bc60d64085913a8a971eb43a78779235a12040e7808b011238ec085852929263a141c8854a8d831eb491a8481039e01a406880cf00fa022416980930d92039c71e82670b7e18b49584629811a021c03e808b011237bc7628e411d22090471280931d910906331950d01a23092049c1c902160ebc23d85291fae1eb4226874b0dbe1d5c89d8177088e0a1c1448093012a4b520e0c1c1002a264473688ad11fa0e2c1aa808d1d8a0ebc23d808b1d22021c6f7832508121d2c3a886ef241e48dc73f826304ce39ac7a18041041e08c20e0c0150293264445688fd07163ac200ace6d1d0600548f081c1029226044c4898d0b92260419288fd04820dd446a8069011a021c03e808b011222b418793f7070637bc7628e411c4a3a4423d83af02160a24201874b0d36010c0209386848323f44c680cf01860064014830b108e093cb8682f91ccd0526962945928fa4784045808902920dc43268ce528fa4b1406685752bf505260668027029e0c94046807d01160224120826704d6230c3148e3b1d2a3a440a48e791cca072c23d820d05ae1f62314c08d010e02243148def1d8a39047128e7f1cd60ebc08582d1042201047b94629811a02241ac8e391c8e385c23d83af068a229445585c90fb50906034808d00fa022441082410c523a847538e3d05a6072c23d83af0d9248d42044629904209040668027029e030c043801901121b04b1f92b7041205040de88651bfe38047018ddf1c12072431446c18aea551a314c19d0d81090603480c3011a01f404580891c763a547488e8d08f60ebc0e582cd0d9248d420184110aea463a0e0d1e1038251641a9886a838326044c48881131a172447e808906e62354034808d010e01f404588ad27ee0e0c6f78ec51c823894748847b075e042c14282890806211c3a582410d36010473540159d060054a2c8989011a022c7478eb70382176475f41c1802a023475b80891c7e5164346945b2e0225b200ace6d0c5237f433e8069019e03340618027011602246f48015072e24f41ab826304ce053c744868d06ee080471b8e3b1d1a3a740e082cf1d4938de1078e371cee399c0e082d51d4b188ca1a4e8980220224742820f1c6e38847394e858116022471d8e991c431eb4944913a9bd351f449e82671043033404388211bd6491487e482181ce03949228e52829303340618087011637a407292431ca100566fe83af08f601a40668087004e022c04481491c7637a400a868d0b7e)) (q (ReplayFast.packedGroup 6 0x20f62599696906b02340438089255620d481b81a11e491fae2569752824709b400a80ef024620241bb8087011206f4090850d0a1e1fac9fd88c68fd712cc9fd88b8824700540918651156a4562091c26d01de021c04487eb037a048409147eb802a1944043808b101e2bac8ac87ef02f3089c0bc4387864a00640138141107a03bc0438089037a219400a8651070e1fac8eb87b708c21f543df8769061e473c9c48892907b005407783250032009c0a08087011206f443286510f6e11843ea87690c7e0c3c8e7832d044e16bc1e384e511250e1e00a80ef070d20d6046808701124aac7ca4387864a00640138141010e02240de88651ac909b600a838704da35940938808905f049c6b2480387d24e94a1f4387802a0e1c41a47eb8a0e24da1c3c01512a2171c1928027003209b409d894709f64decb4b42d387de339a136c0ef010e02240de812106ee0054328867b08c21c7c188832d156a21aa091cd65002903be07789510246200c00a85c70b9a251c136890b0b0a169c1e383ef11662412114c01510fe171c2e688772a42217a091c0ef115a07ac00a812310fe171c43b858527b2207442b82f91261048e16980ef100607ac00a80cd01860804453812106ee0df409185c70b9a08a449f88f511ba04b449d88e48453048441e882d025a24ec41741238ca20234043808b0fd623ec4b5892711a22114b5d812b024650a417982f723b60a9c1568229070e10fc7a848a781de200c0f588a71112259c491893d08c20c3c455493d802a194449e895e92cf00544b585c712c9248e491844312be4bac4c3495f802a171c975897e9247005449385c71245229e00a80ef100607ac453895f12ce2384493858527b224fc5584967aea2005422188f9130e5aec2c282f927b220fa4afc01511de25ac2c293d9106e24fe17c96ba914f5d4449f8461061e229a49fc0ef12a2005407788ad0186199c067808d127e16149ec830b06aa439a49fc0150ca2188c35284610f4a26ca49ec6a508c25aec3d2863d0c46176a49dc51126f524ce2218ab0923b196c8b440ef819a030c0778208920314349c140ef915a200c0f58015019a030c04584ad01de080448082f1100a0df41bb89312d7623842c1891c926319445ac8856923b023404596bb11de23d441488b711f208b4a0f4805803200a44024901819a030c10080ef115a0064014890106fa093a480c8ad002a199c1aa8019018609f4259807a9187144427940ef895a0334061820101de0df41bb9751115a200c0f580150ca2230c39c891d120223bc45b88f91052215c22182852852562c9bb4901874e23261c091e091871a9c00a40ef819a030c10084ad115a005433384b301dd22ce2838b72915b033406188a586f60802446c63728a1222600a88f50b8e23ea442d47f28a121ae00a88c90b8e2342431d34123f920f600a88450b8e20f241ac5071261200e169942528b615040f5895f113623ac3ecc86321f10b4e06680c3041100563ec801505a625b44018818904350540138019126920664bd94151276140406680c3004e006447e820903f624d40438089037a3e9c09488149007505428e42d3802a200c40a837b002a1f64401881911aa20544bd80870112220432b8311104206f41be8121108e23f40fd95d716520b4a410c0cd01861f64104481986ee2052401c525002a1f644bd80d1019a030c0438027003202240cc81f3040620844c48803132215842a18f3f2076067c0b888191f51208600a87d912f607cc06680c30332080c0458089104240bc41a837311aa0a141bc8846906b066401380190112220409d81271f1520864bd81f3019a030c0cc8203104214940688027003214a40b888d506e6220409d81270aba3ea2410c199011a021c0138019011240dc0b892ab103323541b9813a900b0c1c12748038c220a0a3f6c0d1019a023404496b6802b0054068802b081e1fb400a47f585560aa47d747ed885a467a3ecc01501a200ac4ac963f081d1de6183862e8ebb034401584b3081d1d6e329920c8e3b19549e242d3810e022c0448f1706b23cc200ac2d3002a0a061a994568137026c480888c81371eb41c188b2802b0b4c1b98015010e022c46a88ad01360de4423862911fa0e0c1418989050a0a047a64283811a022ca4e4281806e038c046808b21b64ca486c409b802a0b4c1b9837927ee22b446a8063019e030c046808701160224423862911fa0e0c38e898d06160be482390cd21da3d5c877900b05060a0423d83af01c600dc04d471d8bea022c2c18607131226441428f1f24b654ca237c09708dd1b06839815b20190e7e0ab8fbc85a700544ac839f05a60ddc0668027029e030c00c80890276080403987d902ae05847f242d391d60334013814f073e033c061801901120e5c38e813b04020b4c432875d0d821eb40ab8fe88d830064013813b110a2364360881885a70234043807d01121d6c7768f951f223e4c7c580e3006e0b4c0e2841d08f6407238ec0cf019a0e5c4758027010e0064044871d037a04840a0875d0ef11f667ba8f8a8f5b0e241c58888873f033c0668087004e0064044839f0e3a06f41bb812102820e5c3ae88eb0ef3257c461889b10d6197c8db87590e2a056c39093788ebb51f422392c48e3b1c748cf4759862245d238ec0cd24890e7e06680c30402034406780cd0186) (q (ReplayFast.packedGroup 6 0x44e436b920f1f7e2482364c06b2e31002e0e78065068a002c36492210dee004412d400b801600343ef4931858e0b7c1708ef31df60844493c34504b61b54a4946b58d6a03ec6ef46b5841e089c2dc8eff1e0e0384065803b083a01d499486b30d6a3c0492481010dde3bdc15393b10466175c12083b508e21172492c14f022e5a3a491cef904c63bc2490c8c51de1247e03580f901bd241616582d11dee4a0c77a48fb8776460a47cc1db0aee5baa449c1d1039a224c77548f59dee23be1388ef891cb0a8c1ba829c8f370a9c17f47059dfa090420a93af0f361742146c2d5051a1c142fd43c189220f02470d1a51dfd23760418e7091a311c469548cb802a3c1a362c0030d8923161378ef8917b48b477540038006003490848bb80e23c1c00a93250c3a076c24a85790ac522de0a78eea91674b9412a48ad84c63be2455c4831e12466c346948509624c62453c1bf2459224e9d58eec91130eac241840890ff122c9824309861203ec13e48798a0e14346ab4877862e4f9a1e4c3c91f1d21d660a8cc7070631aa435c86b17660e44614486b87160e245cf4861950629ac54083831519213e42787ff0a02141c6dc4857a0f639540af8fee90a7356cb51484f9ab6213c1c4880d0716325a427cc2109fe21165d8883f8722309a41ec15f02ca059c7bb4837906e0aac1538f10906f3c341548ffe906b327c4fa812f165920a6414899d025a264a414c12702522972412c05b02851b1616c86c49043077c08f481d88e655e2409c663102317fc963480f825a04a44e2480d87120e2c5ce480b8ac21fb406f41498cc619d42ba81490a35202608d818e900703eca8947ff97d631541c18ca08ae3317c5fc8383195d05260a48663091619d48e385710ab642cc0f097168ffb07c491847f7ad6a1fce302862e8fdf07ec74b856c8f5b03e43aec05100f515c6289856284db4e341fb422984764cfa0a4d47d27fe1804b9e8ab30a8215d42b84123825e564423040ef8b0a181c332875d0b75026e18b838327cd0256324864528810056043808901de048c04d9751012a00543f7886f10f220840de87f30b0a502c9ec82851039005604a801506e623141bd87f70f5a22da00ac095024603bc00a886f10a650541bb826c812b048c01380190a4a05243f78853012a0ddc09d41498a4a05243f7809581de021c04481bd01365d4404a8123045220f23fcc2f923e91fbe88d809a8293025409181490fde21fc1bd88128fdf052404d8123002a009c00c85cd126a1fbcb3d885e8fdf04dc3fe82490fd70fa45be414982420d5c04d8027003206640b8813b027a0b4c2929751002a1fac0a4837910511fae32881f12afd026e04a809b06e621ac00a89470b8e1fac40986511112475c0f88739074e0e0c45547eb86f6026e04a8123002a21fc2e38876812b02541bd809502460054328837d103a0ddc4298857101a21e414287cf248e4554427409581de048c00a8095282a026c136c7f310ca215c410866703e20d547cf409b81de0254410801506e609b404d88088f5b0054077837301372084a0a8667019e03340438089072e4fc43d6809b117a1fac46c409b9042033c066839727e25054333808701120e0c04d88930fd7509428387ea84db1fe4a058373116e022c1bc88290b060a1447c414991f223bc4708835116d02561368095100620340a4837906e6005432886a50f4a20a447c88ef11c223d4a0e88b6829303bc1368095100620341b980150ca2023404483790fde0524558883f106e211441241498292022c044891f117621d40b881f1205d05260438089012e05243ff88cb03e205c478b4149810e022c0a481f11e611ffe04b808d010e110c0f88f3a8fdf202c3fb880f0ffe20443f7858108860a149bb484582e207c42219036906b0a14422480d8116160a401c26d024603bc0138019011604ec2c1883c812b09b409180ef004e0064ba88095027620f204ac0952ea209b4077808d01160dcc1bc883510c21fdc3ff88110fde0a142219067100620340fd87f89007022c04683790fde5d4440883730fee0a1400a865101860064401807b0ffa3a543db84232b4121861b980ef011a02244308ab1107e20942218171206e07c4414486186e603bc046808710c221d404b88a71196110c79d81f1116d229e0778087011205c41428f1703e223e243ac8bb050a2492430c3730116022442288bb02e240bc0f888e0908b0234043808b0112025c7a88f1b088605c4465483586e6021c045880b123e20dc04b81491e6207c44774095aea209b409180ef004e006409e883d06e60de404a880b106e0524a05409581de048c1368019004e04f441e8373019a023404580950fee1ffc40887ef08860a147dc906702aa053c804409586e603bc0438089281620d404a8939124a232c41f8129012e05c4776409586e60254499483d90de1fcc4308879088620d2136c12301de00543338087004e006404484ad04da1fcc09d88750a1a0e1c41e887705a612a4291483d824600542e584a910bd1fae28e838684db005425684a904da5b6c32887eb2aae1ff23f5c015095a12a413696db0ca2172c88d9557101d0e1e7058f9684db005448785cb223625c2091c123024e005413683870032009c1928199027603bc41a8d65282a00543f5850d107a258c422844312412116045858312e9) (ReplayFast.packedGroup 6 0x18c18086b501be08cc77581c9010201940ee81030d8e1b7c1d0835702f61494b1d45cf8d9a173c77b46cd80263c24010802700c60b8c94386b58026123478445cf84b60c041a38ef304663bac3d982331dd6008401380630b9d096e18080131e120d1c77982331dd607243aa8eff03ba040c017806301ba0bbc1748efb1dea0d141ac825b0d6a05ec240847b0a4a3c1478084630c321592009c3471de608cc77581c90eaa3bfc0ee848300261b3477b830111f20d143ef8efa8d9b004c1198eeb05ba24c477a40138eaa3bfc1a38ef304663bac0818021004e018c00980e111de037c1a2848b090e3bec7828f0124ea3882009c7551dfe120c1a38ef304663bac0e4808100ca077436686cf241e1d4ca508013081123e63aa8eff09061ad2477c7551dfe08cc77581030042009c03180e101be122c2438f051fae3c0245ec48b0aea157212cc0fb04b10d1e1a38f068d6b08cc77580810392040c0ee9220868f05b43aa82331dd600840138063117a0bb41a385cf88f2173a1a3c2330eaa05b445e82ed0d6a08cc77581c901021d5477f81dd1df209a41a38dde917b3014ad885bb0c92047a3efc2e105ce3bdc77a830111b903de07b8ef28fb73bec9da8ef48ef708cc7758021004e018c97781011df649f41a28ef28eab12243aa474f84661d3a001c0030fad1d56119802f081e1d3e216842f277e377a36ac6d525091c1603187aa84b71b8437b8211068a096a364c5e320951ad6010802700c603849264241acc21022119c063245907760ee82411e1208cc7758117023208d2119c027058e0084031823304823c2430985cf81be125e07f80fb05173bbc12cc15b1bbd090612081dc846707741198f0904830b3c24b4233891a07741638021004e00b403180df04660a8c77a86b5124508ce013802103ba00bc00d831f046608d62d9890c846700bc013802100360c7c1ab81dd0206018c269811d08c63bb478085b91dfe08cc71092c11e0908ce1ba81b306e107760108ef305b23c24031848d1209075634786430bd503ae171924c80e70574781406380e63bdc03188ef1bbd01ce0318ddf00223bbc0ea8ef3037e0b2c0768073082210bc21a8eff1dfa0eacb7092cb04b101ce06d80c700e65bd40ea8ef305963c1c0318ddf01b21b2c03d93cf0482007400f80351de2083412a86f50dde08cc15282a71dea0a7423b85e72a8901ce0318ddf118a18840318ddf0d963c1c12081d51de63bc410682f104ea0b2c7838efd0092095437a86fd0dde1e7411a85cf064a199c1aa40639e0e075477981dd051603a477781d71dd6076477d82d71dfe03ac77b80db018e018c0398f09085a15ec201c62d09850b5e1a2841d0fb6004c919428b83ba075477981bf05163bfc20e96e105ae100c77d428b83aa3bcc0ee81bf05163c0404286c900c63c242018efb0e0a3bac6dd802f02a11c1616b83450fad1b2621680728d8b088415145fd8b1a179c2de41dd83ba3c142408eff08fa3c04145c74f00e5096605f81d51de6120412c8f0503ca079c77583451df507760f281db051507560df81dd1dde00440ea81db03b2377c7768f051df6018c0408f091df2099c1318f071dee3bc407582cd0bf9077636481bf02b6018c0748eeb1e123be40f181dd03ca098c1338efb1dda3c147838ef11dee0b3404085fd807616e477f841d09024072202c47121650c0607680eb1dde00446ef40739e064efc0b381d71ddd018e03980631e0d01ce24287511e0a07949df406380c63bcc16c80731dd6056c77781d503b607649d98f051df60d1412c86f9235a44e2039c2d9037e075c77780e90e0a1b12031c06300e606fc2fe840508063bac77d81dd03ae3bb4777808101d21d5477c870f06011d46241847f1dfe3c043a7c42d23491c16208841d08463bfc9678efc8bfb17f40ec86d79dde056c364c0f71bbd17f607b8ddf0bfa020477681d502b63bba2fecddf1df60b6c0ad8ef91dde099c0ed8ef71e0e3c140758623090a19fca48877b0bf9125e77b841f84ce3be2180c2671dee0e8c311830088070764201440581b6031c0698ddf05aa0b6c77a8efb2416100e0f1828b9dde056c77542579dfa0eac3824011802203de1348ef880233c1c07b8ef30dae1014781919500223bfc218849723624f3c77a80351de20904108828a8023101478188f91e0a465477e86d71de63c1c00a806b082a0eac24084030ea2483c91b8ef505d2004477581d7289100467798f07080a3c0c8ca8efd082a0eac47c8f050902100c3a8920f246e3bd43a791ad0dae00441a28efb03b21b22008c257002244e2202c6d71de63c1c00a80f700d61b2c77e841f091a1f7c77f83ab080a3bd490582e91df64c948c38f051dd612041a287da880b3bcc78387df1dfe1b5c3658efd083e005407b806b124e03641778efb117a0d1494286fd0ea610123efc42f0fbd249e779821105a21234a24918703b207547758efb124e3bb23efcef30dae125c77a82111e0e1b2c07b93cf00f63bc41208035051748dc37a86ef1df208cc138828a8daf1b2c7838ef31e123bf43ef89331e06107c46286d692673c243ef8f071de624cc77882410dae528c20886fd0f3a15ec2e786670a4124ce027919c8fbf3c1c31188f48daf3bc412096e8892f125c07b806b0116482c1748efb01be461c16b81db03aa3bac78283452766)))) (q (q (ReplayFast.packedGroup 6 0x28740938b5a84a7094c12cc5070a1a3502008c0111eb63d241538f5484af29440938b8e84a736042808d4884830784ae84165ad6209047be81651c4509060af81591c0d08ce03f82c9055248120eec2d111b90726080918e838b238c42b41c3861e4bc20b9c3e309f103de2fa8fd4817b02f41bd8b62817b2fbc32295e517de02f4652838b01ee35ec32881731afa5544566837710ee315a0b9c0f71af64cfc1138bef017a32941c5865904922d8c187922b0e32052e0ae94ce81ef1964af187bf2c4e19ba075c2851e3d0386279843309ed02f63328d82816b079c2b1407388aa17c2032d6250065018e9358476807b0bbc9eb40118022434415590ae80230ab415490a6801f077cb69400b85c64bda003c47320564e3a001c2331dd6125c001400589fe324a001c007000a3bfc0388003007a3bcc165830100c612240058f07002a037c1748ef511ba002c0028eff00e212240318f07002a037c17780731df5002e0078f011e12001477f848900c601c400880bd00ca4ed477a85d9007a3bcc108800700060b2c00592370dea1bf491c87570e6a0a3c2fd83570c4212fc232844b0a4a05cc05a40bd801e3c0404280051dfe12240038071000600f477982cb0602018c46e87db000e000c01e8ef305960c04005806303861f5a032cefb0912018c0e981c51e0a3bbc8c8857923c2158a008c0050e9e3bfa007c03d00c600446ef800b001e4c6c032400f800a2382003c0111bbe08cc9df82331dd611e40028eff00e200446ef80630ea23c240038f0508fa3c04216922302b6182c9548eee800f1d4478482331dd6001477f801111760a2a002c00b00c6001c05e814f0009001e0088ddf00060c0401e8ef30596001c7834005800600f477982cb0022377c18080631dd6003c7848f07091a107400384811e0a0a2c2bc800525723bea002c3452e2a1be490c91ad0d66522c00288be801f000c01e8ef305960c04241800e807b03ac1728ef505da3c2400183010022377c7838623115a3bc492080e10bae17643898f010d6e234401e8efc81d701bc03192231e0203dc0758efe81ef01bc031848901ed03ae037806301d63c1424580f79196037a075c06f1e0e000c0088ddf00c6005406f848d1e120b3c44987ca81c30b243cd40bf8bb20a32001c0031ded00ee23884be80073c1c0088ddf000601b4037807101c23bcc77f841d1df209ac778820d007601d435987492432095405f8406800703dc78480150022377c03181c91de616fc16c814b24fe037c77a80eb05c2020c91b8efb0dee07741198eeb277e073c1a28751000507760088ddf0846109477e8f031fbe1d4489f8f04839300540088ddf0016018c93e81dd1dfe098477881c9029e03820eec2df002a1c120e4c0111bbe107401d847906a1052e16c80150022377c03180dd08f2052c00387ab1dfd001e20e80068297004407540f7802a018c009401191ea231478381c91e12005403580fb00c6052c24480df1de203dc7838623058e0c040088eef041a09548dd86f7054e1c4c77a87bb05ce3bea0e4cf07002a01ac07d80630296122406f830105e20044777800b05da0ba41778ef31dea3bec1d188c51de21bfc17e825303870d1445b414b81f63c1c00a80111dde01ac031814b1e12123406f82ed05d20bbc7798ef51df648dc37b87130d3224820a5ceff1e0e188c46286cb04ad04761de84f681fb161c2d640eb9bbe08cc070c0e91dde018c92293be816b065c7764073839e229c7754065829e4efa009c10101d5002e01782331dd61d5477f80131dda046c08e800b08f2120c240847b1e123c14780853508c6178c3278689231205d4777857500e5002e3aa8eff01fa3bcc0328f05001603841198eeb03ba0084013800f03864c94777400b81fa3bcc3aa8eff04663bac0ee81c9016a0904784800b1df60b9c77a92370dfa1d4c9f088891e02157c77e40b581ba03f477980651e0a08cc7758103016a0c0477b877b05ba052c36a8ef4848303f477982331dd6077408182ef05d23bec77a81cf068a4a320e4c0fd1de6019478280131dda08cc77581dd020614d478080850392090478482ef1df6073c93b42418392004c77680651e0a14d4780852501fa3bcc3aa8eff04663bac0ee800b089a3bec2ec82e71de9072606e80651e0a08cc7758103016a0c0477b877b05c60b740a58f091dea1b443ab81c881fb08cc77580fd0dad07260098eed0eaa3bfc29285350d3a3c0207ec0111bbe03f411980dd0192019478280131dda018c9df92a50aee060c2ae40fd80ca3c141198eeb0042009c031932509163bbc12c80de81c30084013806301c24a42032c0651de608cc77581d10eaa3bfc0ee841f1dee3be4180826904c603f46ef8ef1007601d435c901d0ea653b207ec2691e0e10746ef406580ca0904777406583923bdc12d82331dd6018c07e806511de0d141cb8efa84b708cc775810305ba0b8477a8efb068a1b5489c40fd80263bb40c081c91dee03f403182008483072477b82331dd6056cb7682711bbd0726180806584663bac0e887551dfe0774007d32b001e1022009c7551dfe08cc775806503ba02040e483471de61b3477b830100263c1424086cf0ea60902009c5cf1df6009c0108347046605b460287551dfe004c23d8f0111561702009c0131e12173c77d868d004e1b3477b825b0042) (ReplayFast.packedGroup 6 0x525236ac6d516ae0f2c5a34ef593622704340c5c9137906760ce86809de753dc5b14ef18d1e0e8216acef121f60b548674ef185920b3c8714eef80fe021479245318a621244b5547dd8bee1f72776c6530caa358a775c51109f13b8e8ae84f69dbf102cad84ec58c9e3abe26984d10065377e60c8ccd070631ba6e1c6491bbd1596348856499871a4c01e857c98cf319c66194dd1b8536de6db8dcb17224d8c6b6439f873e3ac24fbc4932dbd27960c684d3023d2026045902086db077c1b6880893c327844fb89e49d57457c8b295329d530da49aa4ea7845a518a752c05107fd3a7e5ee850717ed1fd63fa800289331a4424c86929d3b040426140e381d2038c79c4e9985263f5274bd4db19e6142c6c04e958ca619ea749c6470c9616f2747d7250ab93a361be8a2c9d13124ca4b45c5877e1712742d2990c924dca73ec22728c539e61c187d78fae0e9a73bc7170ad939ce33a84fb1be91fee1838245267e1fec3174e71a82e508a737c1711ccd38de71b95bf16a939b60b88da89cd72c8c4d78171161538de285850116651fee1be824527b61fec71b4e6787061ca46d446f39f32489c3794e658ca254221f2c3e525f93106b4c8c408d5f15043574e4b891a130a723c0192e1526ae8eb856d8efa1ce40fd91f1135615b2262c5cd098939061c18317278205549f74e3d8926116a6dfc1711b7d38e612283070b5e18bc3fd933f1c6f40644624e2d82ba0e9a6ffc15d1bfd38ae04382c49c4f0e248ed4e23874e49648f74a21a7e22052407c80f1442049c5af4e1f83e2287270ec27f2e7d06960b8812f0349385e30a93208e6305c426487312de5384e18796ae9c172bcc4e3812f172d27864fb89e09acb08dc121803293ef359470589f6904b470c4124e0b87222722704d70f040215f2703ca490b922942700d1b703e247426fec3a70e721cec38b87c126b137e62e694d89beb52c4a114dedae8604a40938b5c9bd70e2c1c48af29bd35afc58c4de79616494457a4de3824e1d626efc11f057936fe96892509b530e0cb794da7aab659526b2c3890706277a6adc1f72d41355e09386ef0c7e1182695c3112af5331e7d5969b1ff51d660f88758834b4f4c0d24875825e21d265dccc318ce257c6e14a3d9f7a41cc0aa900c92c7258c65d81f11479328601194b8993736d494a8a50992f59bc1944c8593ce07ec4ff4c6ba90a14e262fc19b2d4121d60fb875890d721ac43a4c5587125b3a614c39123e5309e32e865b17f100f607f803c92bf07ec4af4c2588a25d524f8c02d13e126ce32489b29327264c8f0468183961a02602c47b29ad01060808040801704040054b9d806e36a25c7c48722fd2d6e2498ff896b310e44014a8d80fe5bc2541c65722b129ae33185bc93e3006cb4f49b389a25af24c9d4b32c1905660ac8da6930f22dcb3149818ab246e208ec3b3023925fe328865716ed090629a824092f701648fb403b890e00ea33fc5352345026607393ad0131074e0e9867f286525d609a8131057925c61d9921a92d751ec37e91e092cf0d94930496383e607ec4f8495fad4249643b749398b9624e24a8d3450cd5251e9c88645240124f61f7891b0b4e19242c584f726ba557249cd4732a2924de331950504c652b249ac1fb219124ce0fb87d892631434a2849278caa4fd2491c10d023213ca490c171280124360f896a0920b172439e48f98cc61614a82934f1ce91e669cf88d126a91bbe32a95d4807b123401e46c18cce147a34dc65305a11a5e39996870f324552201c65323b508c619f813e834b04bc0d241258d823ac2020c48d080500261068067055a010403f86f500121af4377869b253608c418a812508c1185e2ac853d0a72077c32286968aaf037c2ab86170a7a14e432286490d2e1f9c2f948f5812e45ac15a48ef8c224c82470c6530caa338246ec58d0b220a8a465c1170645231616283750fc922fe2c393a709f922ee2838d4a916f143c456c50719b520de2bd921e811f023c41b8f0e9157016c27791c30281229e830900302b639f2449c3832c0d2226289867890af098431747df82e25bca3edc12729891f5e8f5834a8f9719743ddc65124ad15be2fa856f0d2d1ece32b86a50cf61e3c38f97490b3d1e6e2bf8635289e17b23bdc0730c9255823b7c50d26c91d5e85493648eab195ca8f47538a124d923a8c1bd06ee5b623a7c5b7046a087419147498b92171c68c47358cca154c30d868e8a5b1f84395876f0a5a0d72382c18f032a078429c408f811e20dc7fe82ad200d0efe1df840e8dff0074016813c8dfb0bac97946f981924be236bc02d0062556464d83fc8dab2cec368cb3107a22cca366c05b25c51b1e7a28f591e463d9479c82fd1e9d1ade33286928d6b4af4349469da0b23cbc155905e8d3330e40fd8c1e86b30e0c1c88c8485fb03b41d1835905f9081e06180cd040d1a262ee940f06b5183e029958c8b9f0c740a845778b96536224bc4d309a208fa241d6890c9d11e6b3e8bac820f00c414d82a105d2041a226c45525f50e6e2e3839a8897156c20fc1e723c110263008690880f0e0c0f89350877b5c6c2c1918b29550d46181860e868f3a2c8f19532860317fc40042e58c0a4ba216fc3f109ed0b460f891da858f07c4a44428f8c6e4e52146d10721aa0d64827428b805e007c09d425b84b604a409689c084b7)) (q (ReplayFast.packedGroup 6 0x1a42377c58d11b5167e28386ee834b250447081a519ba30cc6718ce118ee572c599859f13f20df455082f9045a24545de459f82e21f3c92396e7177906964a0866111c20694a3e945909f6167cae587b119fa1cc459e47b191c2572c3d8899918f62cdc18896af13fa2f041be83832bf22a9438b82f925a52666a3e84fb0cc226641be89e70e622c6a4f3cb730b36518c52d93c507062bda4ccc4c928fa13ec5b9859b28c63bd45018af68f63198467c8b3b0e6304b4739459f986e13243db876906a6348458641a592822384542859f034a1cc467c8cfd18f62cdc3d88aa4922b0e0c83147b1845a1ec4352928f0bea357467d47318e62342c55587b316791cc6264899913ce1cc448a49e7951e2c6c3d9c22d0f6524566048a5b2b9a132457b8e93122a4a3c21e88ef178d266663f8aa9167624543d883110f9e10f42fa924723a60e046848f1125b50696470859f06fa069459b952d13f906961be88e10b3e26646408b3d034a28124ccc8e10b3e0df4264899913ce280e0b887cf1242491c5ca49e7ab9a26c24ccc8e11cbe1cc626489210a825cc455941a583e206922cfc3790b3e33f463d8aa517820e0c9e2459f9e1e167c6408aab17920e0c04d8d1106f6281439885412e51167e2cf84c90f9e491c61e859f09920dec3e79247062e26644f387b1122a3aac8aa85f5087a280c788c27f0bdd189e9e28aa28b3f132435287cf0f1e1aac9238f1102e224842a08ab3258a17d41c0862706ba0d7c31e859f054e29ba788c37b13953c3e6858c7f18122aa261ec17112422e56ad596f2950b30f460f8a85161a04b433d871f286e2e52542c37918122a12782cb3b2b9a2f1261dcc3b0b8e30f2755c5812ad24f9c8bc85f528b93a4e5378e5f86fa272a4a0c94119b53576385878f22a6167c13f857f0bd925064a08cf919fa33fc2e389558f962f024a0cc35128223846768e5f15ba299433d87331aba475c3df85c712aa2f2272fc8e1128230d46508c831a2619ec3998d5d97960c5c1c18da927ce05c47468aac99431f2c5df49558a0e457a4a0c8e112aa250467e8cff0b8e5864b2f933a94cb32042e38c82928323844a0495b84fe5cea4aaccf9128323bc21e84c9128245f24a6ce930b7e12541df4949802e4cba4a2c2e7053e2464b7e43aba5f60eac52541d5802e18046c893ff03aa17ac9778643081125062a080d6925b2eecae68b3089ab00b426a49198c8a5aac29892fe922b1ec4ade917c922723bc483d18b1d05202e2c686110be50fce33294f285cb005c2c384550be20a641728eaf07e64bf2172c0172ac2062c9b68455095a12c440582e5052e17ba481c0b328ca014c27b40f3ad6a03cc185436f92060dbcab049038b1a01ca473cd011786293c5534897802e3abc92f8032911f153c32486430a72178c34f45958b2a193a42dc6610a26212a2cac0170b29212e00b854f284a330c34f46ad8c22200234fc54f0d1d18661e88c7687270e4c30c869088f7184474183d5a34a4c821d5c593273503de13f80f685af3dec9d5874284171ab42b940d78c2250f206ac3dd09e1034e080927c80e3171cb99406f87560f52035d1c70a261ea2012c227267d008e292845a8043193427b40178042005c012806b122a0d4c42d8f0f1206008cae6888e80db0c3c32f838b2a661f843f192310e2e1c9492a834c80d7005c035820b06a600944aa406b804a008428b8954804b008427d8025296601b2012c4fb11ce01ac33294af004a2512035c06f00e216fc2fa88971d56256a012c4fb00de01c42df85f5129a171c33887c50d56171c312402181aa01c401280d30cca3f74011806b12920084489843b078e035a010c071004601ac0109631120d035e01280d30cca03544a680219e0a52bc4a280212135035601280d328fa2552069c0d512aa253403780710b7e17d4011806b00da256c48394c708763c5c1cd83e9128901b6036895a818b092499f406d80de01c42df85f511ce3aac44b4025a966008c038806b233e009448c843b0966540c425862d11a211ea012c023125a034c062807100de01b403589410412009448a8ca10a1a16fc802909d1fee397c84985f51aba3f4c24082d6804b035c038806f004a12a442585bf08ba18b423dc0d3018a08244a0802311ce07ec23d850d12a911ee038806b200a397c849909920de11ec34f492d8966241a471c3832d964552453d0c70379229674588678e3e50ba425c07100de3b82010c5c7295e251200bd457114a229c4aa806d00d6005c01084d70282059427d886714ca212a433c06d00d6005c01084d70282059427d915f0f7e1c5cafc8866914f24b4452954300da01ac453816511c6048444b886711ce01bc0358f10914f144410548a5914a229c84f94ba9e2f141c49648a581a6031445248a7aa86034c062806d00d6229c10482010a2204dc0b248a7aa86515c473806d00d60714288895500da25040fd8fef00d6071427d806f114e225c1a293c09e23492ca744f0f8a26082a06ac0d701aa01c40378663262d3c361f492fc9e13163430895289e0f132c8b04f058cba225a6dacd050b9236d2684cd0927ce2aa2781c5eb0be20ba4b81480b893e12c44054f019ef648bc9624effa34a4dba77ec6450a2a4d1a2ecd1352256176486e4efb86c64c8a77ccc6f0b9230fa56ecadd1b7a552c6e34ef78112) (q (ReplayFast.packedGroup 6 0x28e63c810528fa33c405181a5122233b4aa091d7166a1ce434c81f11d020dd455641a586e6028e63c810528fa028c08281a5035a194c3d881ad020a028c0d289fb19e2171c32987bb23ae19643be8ceb03ee47741c0856f282106b608280a3034a3434680850d0519069667881a5035a028c67689fb0ca61f3c923835d187e33fc0b88da91795245e61e868e86bb194c3e792470b8e1eec31b86392c3230d40b8892106ba15041c086b6851b2804686828d1a011a662e381271cc906b626593852986153c0d6410598f206940828ced0d32144c27d891712f6194c3ea91cf06e62f0ca1c8b38922f069434c8513014626ac676469989f6245c67684fb0ca61a62146c65122a104160829459051925ee0fb897a935713ec4ff8c8512f7194cb1695ab23b5245e4428d149223028c4fd485f823e0b7c019456b867613da082c0a309f60694146851319da194c3db878306a6245c2a081051222217c2b58c3890bf217c1c1897a922f31e496286610702245c42f897b86221f3c8ed8461248e32140cd96ce922f26ac61c48e783ce506c1cb47b19906341450388e723b9189e0649312851b13ec0518917051a189c67986530f61189e6868c7f178a19441c18626922f245c329897b1906281c47382d092f75bdc4a84917a9b2343248ac6cb04ed239e61f8c8307062f2a416d6ad032e155434947ef8cc2471a051c37701451a66a8b8cf2814731e46788ced105a0dec051869906fa51f427d865310be239c2a08aa305f208b448a87ef1785239e329885f258a0e04b0388e6922356b45e1489387720fea42fcb3911262bda34cc65318721a64864482d814619848e381a4820b480c63e40a38146005448b891106f6217c1be882c8147028c082837b2a8225ec6188e9714ca150461d95af1b6930ee2e38d0303f6587c6814c319a0231fcaa081fb1a023434286961e92f7028c74b94d919e5247e12e94a4921318448bb47518d6a003c349410586f6028c0d283550cca1d44324864d0996133c2668e970a4205448088c79020a04d43d6c55704ba39d2082c0a31d2e148488b86651f82041434786111b7654d4887911322323f5c1468e4119e51d460d28751026204d4051837b0f5a00cc10e897b06aa22e613c80f904e91eb61dc914a8ea3028caa681a489d709e43d6827481f303e403d428d987630fa051c1a519da0dec27585530a9e15540518121026204d44848ce3051a369c332950712ea1a441be80df0bea184456e87510b820efc18684af06521c6c3d295dd2ca630c4551475184ba155c3a7428d834a0dec051890919c613ac2aa8131029e154c1aa9107202a31e4a8381ff20fe0e8c875891f02b63af2051c4eb034a028c322857509e5028e1bd8ce306aa0a34a8380a2851b02240458015051a22e2051cce30d220dec0d284eb06aa0df42aa855303fe037c67d8649099e13343a88e75014609740194cfb81be13cc27b83b91fbe55d4a048cfb0e9e006c257972299f709d448f827899c73b5427585550dfa0e5c0648ce28b8b192432685c4905b5ccc41644eb8d6e19942754cf9a0fe3af40ad901489d7069467c81b7100615f4275813106fa0dec347800b06aa1d3c13d4cf986f60d549178cf903b2003ca4f902c8e7b171c39e4cf986aa595c1cb4ce385c25942670d6f50d6933762e38cf099b7155455241a5834a336a357c363075506960d295a30d5d005e00b8ee29013005c4044cc3802e3bda650c0171d89320600b8eae98ef005c6e14c3d802e330a4bdc01712f5126600b84989867005c6b24975802e25d201ec017007924f600b893c9813005c7594497802e125a36bc0170dad0af600b82bc8907005c2414b95802e488a5b9c017235d004e00b801280cb005c0324b3f802e4d6a057c017015d2cf600b92929677005c936460d802e1832586c0172d252aae00b8d069553005cb444aa5802e58ca24dc01709352a8600b9616863f005c18f4449802e1122542c017252d280e00b955e87b7005c1ed49f9802e49fa4a0c017276924b600b910c83ff005c0ff490f802e4c92470c0172335236e00b92ee847f005c11f40df802e037a250c017094100ce00b80328aaf005c8ae41a58aae12b447081a50d5e236c49683d10252198433a84fb272506960d2837713f52386ae586ae91b71abcae58f048f63475c3df915f177d1abe3d886af11b6281c59f89871aad236eab68b348f630ddc0d246af86e606922abccdb0aae572cb1e8bbe8c4f0b44500455799da33cc67889872c91069631381a50aae27e4ad146178a9e530cb32853c8aaf189c4a087b1095a238494091d70efa155c63c89fb0d5e51ea2abc90f1325113600b860127fe11542268a030c2e0a4425885568f6330d44a0862706fa0dec25687b111b64a045518aeb1669280e3008455089a539414f864305ce10224a0ccdb140633b494089410eca18dca288cf2940b180494e868f0c8a190c29d87e71495280e31381a513f3153ca3d488f8c02153c34f888f253a191452587e72985279e0f88127264d266617c82868c4f189cad1878a8c4f33c43c581a511c219842a786930702189c63c82d113f5189e330854f0d260e041be862718f125061e88cd2911b22343b2478b99e233b467985c7194118a63c593d4834b069400b94e70c52478246dcb3f1d4e2ab23d8c91113251cc615187e505ce) (ReplayFast.packedGroup 6 0x511c5d548a1985e2ee454f887719951b3e85e8a24812b06a404a952128de0f1c36788a109660054328865d132659eca288ac914b522863288af9135a51b452b46cf812a541411386510d9e2f544e846cf83520254a82822728de0f1ca90967b114a089c32893fd14e651b45e74095812a06a457e865d28a212cca7a4095812a289c04a86cf1ad2267a367c9d1012b1f6c04a4545861e19740d3c6510cf61c7c19385990f5a45e204ac9ab0352069c8f084b3070202543288bbd035219448eb87392c3a29b453c83a6812b4784a3d81e7012a132c206c40d0ab9069e3f886210352104432891d70f6e19ec4eb87390fc21bac38f85d1182a2f4c53d8c11114622845d987970f3a196cba680970dbe2c7c1d496a123b6069c17982f7071e05ec2a286ce963f07dc2598c0693af275c53a4a7983ee12cc53c49d79356194433d871f0d4a1e3c1168a83065a0c9c27d81210c7a586c2d049ab835219444eb89ab136a2f1c8f083810966566c58f4bc795f606a43288b5f270612cc52d49ab93ae26ac4e78a191ad226724d5c9d72b12275c4d586510cf61c7c093832c935708b44d58a72959313fc5b149d78a0e54e456487f10ca2275c5ea87f1159226ac4ebc9cd13ae2764ae489949593384c097865123ae1f543df91cf23aa4e245f84a5b96be2c7c6428b5493570c3c67e8460916f13ec9e447f1895206a23d6c4c72bc911ae3218c6a835306a4aa889aa835306a41bd87ac83531fc456481a90cce446c3a441a98fe222dc3338ac90e92460432887b70dd61d842358bc714de272c0d48bba88d71fc445b8ac90ca219ec38f8c410cce1d248c085850ca22df41e383f507c211ac52d47ad8ca219ec38f8d230f5a1fc4620c22718811eb63f888b70cce2b243a4858516fa0fd41f08b3508d71eb4af241a9812e11aca36843d08860f1c5e09381099614fc090816d03512b264d5950504921fc445b89ab23025414113946f078e199c00a899309fa39cc3288ac89ce7194433d871f18833a2c59a4ac994de272ca368bba93572b244d584fb0cd21fc40518651177e31e45008c409a471fc45df4c858f9e458c87c838b0ad2476a564d4db13571fc44d5436d8a9e0db23f8c50f0b9a1fc444247ad802a19143d6436d86da1a4a3f8c7f12aa21fc41ba8e5f0b9621ac183862f0bea143c7e98ac89667443c20e8eb88fe322dc59995050fe2092400a891b28de0fd44c9866709fa5414749860906fe59d43058b810aae08d41aa8c85018e002cb284c85802a32123f8cb33116e16143f88e730a1200544c9866728de0f1c27e8acd144a3acc6914e73802a264c4884a01871628025decbb313ae47746034b338a1e4f242e58bf0916f22dc88d8eaf1ce62ef43288b331dca541445b4ec58a1e5142739ce731d5e17346a34eb38ca251b2757ceaf116e092445b8b7d078e141c446417f905a05fc2a786b49d5f141c7578eb316693abe7628e730b9a140c7574ec58a063ace45b8ea79506089c7534eafa7922c12753cea716f93aae38a872123893a9e1e3888c9d2718bc1308e8fadf616fa45bc8b7014617342e58d871ce7397c45b43bf877e5d5c96b48b7916e244272fc015132534ce1e58d329c970af42de4c6b8c92153c635869e9b871614a5683b31ce92c561f485111ab927ee58a8b9113f62caa6aec0151aba370c2784e418a2250fc6ae8dc3899a133c6b24db5825a141ca774da9990214e26d3c23b006535965c0824b006535762d5864909e135166a28e4a94b7296c598946d1361355e00a83db167e169a301c603292d34865418b5e800b00146524d1787ea2cfa688ceb91f82058483d4d0f80662cfc1efc3df0b4d3436258849f01bd1d5e9b287c90e821efc39583890eae5b1492e4d0b8a0e350a684c3d9155534166828d7a9a0f1d0c2488d029a0b479491e429f853e17ba681c4cb0de134062ab864e99fb5204116882899f7132c3274ceb8c9225d40704ce9894612dc06f4a8598fe2a125e2c1391789338e2b181e10a7d3376324897509e5321625c80de98ff40c42794c7d80ba554a620c50f19e930fe2838b50987b14346c14c3b887a4d52556c4cb155930e624483be986b079c06f4c3182520a3a0cac10f0329307e2868d7e978b04cc0194b39a4a6437c92e4aaf8c3a186c06f4aad95224afa4fdc3891fa5251631183a489bf0be426f492183e615ca464c1f12b2d14b61c890bf0a8605c429648ad99e60d661ac8bbf119222b461a8651128a2484674435986b227ea456c8ad2df129966b48aae9403476c0f58a0093574f24051938317990d665df8c3501460d644648c7919da4f241bd837d166a0c5c551822d13552806af9857c9357386c0ae8718928b1f3c1c89163248e47cc2a089452de525ee3ec8e670a8225160b68742924319446df47498e9233746764749ab66028c5e687490f9523260518cf48e93028c68787491a2d184e309861501bd0d664648359174d2446613945086b323241ac8c1e91cf184ca4c848f2641232662083832d322f323d8d0171d8e056c842469984420a822b7c6532819112eb778016834b18040d28408888f51ec47391e08757467ca3d8447132506b6a3d844b1d1d028e67681ad014631e432981f11192476a1aec1fb2a7d06b65df81ad13f633b41be8b35051b35a455141ad86f627ea0d2c945075504161e3812122e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3406174829a99fb016c1fe4ceb805e007c09e4ccb819203641014cb9958e310c5724039a8d2509a01bc039006e000a209c421082531aea788ebc98b7316c6c94c5f87de12ea106c20d00125d1258fcb1f1afd316e2e48d88989f48bc7bd86929583313c1428ac098870f3ca2f947898830a145634b1fabd6365231dd1b32a39167632a86a50f1e0f3c2ce863b0ec9170e1f48e4085a7170c16983ef2d9251dc02a80172e9e49aa166c4cb059a0ed429f4a5b81462d024a6c28f267522dea3d86071299226e62a8c5f236d22561138a2890c7309c3364773800a56ca30cc3cd0c3118de2c288b68a57153ca1e43a987de4e02166c4cb2d3a1d0a0b7c16f163e2fca0b7cb1f0f5a199c74f8c410f5a2c7c002816f175a143428784fb0ca227445df8bef03e224ec1f48121273e2fb44318e6517320dcc57e416f98821eb458f8005175a143428789d1177e2fbc0f88bf1112a226c27d865114b61eec8eb87b723b60f1c31b8659184e1ce4375877307024e7c77589172b720ea48f08bed024215042fa82cd17ea50042958445035655a40b7931e98831eb458f86671d3e1eb427d8b1f0a1e0dec6208005177e2bf49bd81211cc931063d6837b163e13ec0028afd14b658847324c3f844e04842e14a9583e62a5261ec1f113e530c609a8131167d30be40184171d7930565698ed118b527ce4f981fb147d27be4f781f12aaa32e2364c6670e9100a601486c8878719241e1436d8c8e0db2077c0ef132527c601789f087bf16241ef4b2981023bba36bc6511dd918c626696228a8f195c594423381ce08ca147c631051d024e0428092839b07342a341c38cba070a364c01d0dad0f0e1e186c88177021405d493d85a624f259ed75116793046b7a922c93df27bc0fd8a3a8b8b19142e24bd3a282453420b8ee8978f44a4765841722452ef6681845d01b60514683436d8c9a0db4a6147e58fca16fa5dcc6452c512eae3328baa9543193426784cd15420d025d9ca9f287d2ec6a6c86670f963a7a4b5c3cf079a310a1f3c6070cca51ec4b584b312990f5e1eb83e709052eae15e8d00974b0be492e459f8ca2475c3df9475267618dc32e8beb0b3e277a5aac0050cce2c7c74f94d8963f00143e54b15a9b21eec2869452953f0fac1ec8bc50aae230a52dc6510faa1eec3c686350cba16745f8488d857a08923d6c00529b1089612e827504f2089416e8079061506a6b3993a8800b2a7c0d4800514b622343d68b15163d2a7e52d81a90f5a001458a8a9e911b06a43d6800514b62c544468a9f8cce3a7a52dc7ad14b62a7c0028669163f19448eb87bf0cde54bc7538bdc953f296c3d680050cd222362c295b5078e22345ee4a5b800a59ec0d44005800a171c3d68bf0910b194461894bc8f5b1974a2880050f5a296c0d488850f5a197400285c70ca2475c3f08d8505d6362c9d4838b194d163e2c7840b07ae1344b8948858f5a4f2458f80048f5b1eb444281a8916f199465047ad8f5a199c12993c8910b0fa445b8d5c8f5b06a488d865d162a514427d86510cf61c7c3338c3f1d16089cb348a01153e22ea002c005110a00145fa8b55000a2eac5d2837b28fe36346c38b690b021eb40304bab83522c545aa4ba5800a28ac0028bf5035200145aa8ba50ca232ac0f8959705d63652491c92302a12df6a3f8b7c974b0014442cc1f11092df64988c0a96ab00145648884963f171c6854ac98a0e351a425c665109519a633484ff17b92a7e2c28665002a2df421389170b76155430e84a095332a645648b54953313fc5a84a79844e2df252dc5c713c9290e245848d1de10bae28880150cca245c2aa84a10c3a541c17580bf0b7e1924b7d943e93cb14346bd4885800a22124ebc6450c92546a4eac0150c8a55d42ab49ab861e2e82480d00d02be3ac2462cbe70b8e2f8a121c8db0d1d07a61cc820503d102fe2df931b0b7a5becb2e409588fe02fa002c1a9095200141bc800506fa24040028e5f073206a425980950cce00544628243046e155c3bc80e10c1633a4102813b05164abc087902703d2340c2ad48c5860e5c9c3bc825d118a37dca87490186ea0012457d1e51af522869298e8b173d20feaa784ff1b051fc6758907302c23ef23b7c10b1c411b3e0c5853e8cd3141c5f046419cd6379a143c32113c900160d48005012a0a1c1bb86070cca00544b58ceb0b790a1e0d484b3000a0dec0d4809512220014b3d8c3d06ee13ec33486510cf61f3c38f94f5050e46dca318121270a13cc26386410b3221ac682428798b22e646b48a8683a70fac1ec8aa8812b074c00a89930129096660784ff17d5025612c809528de54141e3822704924e0c4468d20812b1fc49c19451279218dc60a8bdb1a3a2faa002c0952236397c0d484b3000a28bc002865123ae1efc367876f13a9074e25981a8800b06a4259809506e6194400281d323ae1ce43df883f1486476c1c190bd18c9074e00286210ca2475c39c81d311420a1c2868c0e914307c41d342878a1a20320e9c1d3050d20fe0f8946683a71944a2893830c722a644588c15115e2a045d28c0f05e60bdc14293e703ee5154814848503a50a1e3289383050e303a002c65123ae1efc3f080051202197441f9451114247cc27d85410f3226aa480cbb912022ec24d5d5e1194920fe85e883f198100164d5865d000a51424d5cbb91762) (ReplayFast.packedGroup 6 0x18e1b9837b06f20a0430a831d044e09242fc8571048e140c03145718dae05bc63385a31841140e1b983990ae21854140816f10a60c742fc824906f6140c8d287668bf30c741238239067e0dcc1bc82810c2a033c00b86cb06e615c4140861506f2033c18e833f154213cc0b78853073215ec3f840cf82de033c06885f8863b0a041b9861502de214c1bc837b2a0a2ea436b8991078e234451083410c9a0c3418e96dd182e31b49988d5f1b0928861fb83c70dae0dec1b98cfd184a305c6368c5b26612646a82828117521b5c1b9861502de214c1bc837b15ba26441a0864d061a0c74b6e8c1718da1a94510878f146a4ee44e68a5093232b742b8828117520dcc30a816f10a60de41cc837b13221a8c91f847716b203ec663857c93230a041bc837306f60484a8286ff0542321c029847718ce26446918d8d15d1321e09e810d1e752b7630a8add0682121c323864b234a546a56ec803011a185456e83410c8e192cba3848700be2aa41dd951a95bb15c414083730c2a2b725d4c61505022ea4365837302de214c1cc8c871a3f0d0418e8151073d321e1b9816f10a60e6495784ef12012ea630a8571050200844018ba8804300841a04ba986e62b760b7885307324abc79d496b954213da3b3c4af0a3e261c20393cf1d5d140e45682270a060b1e1fb82c71159140e43588530a06172c69a4615818a18541b9828106f61d9a49cd12f082a44923b3c8ad0b3e0e6428f8eec8b3f27843ff81290ecd0b1e1cc82c7080f147c4c3911e858f319c1638d330a1e17342cf42c7879a25ac1e785cb0a1e0b1c643840714151856975837306f224e455084f70c2a08e44a18b7308e25bba4e6c6530b963be42e48dcb183236fc6d249438b1a385c9e885f08c2b24e49758aa109ee0dcc2c683790682191c18d831d1e06054458691a500a21bbc13e8615231a40b249cc33f02720dcc1bc83351272097445c42c7939a2f641638ba89273163497585570aee17b4846829b2b820324b2c4577846a22e22b8c28106f215dc124893906e608e4150816f044e0e64456885315ba15c46b087650d4a17242d1878f284e250a56ec3790aee092449c83730472551c123833f044e005c1e3816f1b12168e32985a315ba2c7e8d48c20927312ec2bb824904720dcc1cc8379050216344568f3f08aa3d6c9408939163e347a7add547048e08e419f8471002d3a7e2918e9e9273214c435850312721ffa788d56508ed3c3eb5a8f428aef0a04a828373115a0e642908e970aee440a74fd281220533066608c449a73319c87f4991a1ae42d41558f62931b3c3c56a439b9592342c1cd88ba91ab3a7c429461f873211e488145f98c3e17e22ecc015011a022c1cc898910a617622fcc08b0732262442388d51322263442985f89983323c5ec8ab91da234e2620cd671882314a632c6231b25250e1e78d668ecb31a46e28c1315ca250c6b144db8d4a4e4c3b2878f09b5114e2c98107820e114a607c51d1e212b066328cc10706303a260c48d098115c63298ac088f311e42b84233890208ca260c4c100f210ea23cc479072259f46114f558b7e3d1e005827a9e8704041854dd79ad617dc6b74d1f8a324a042ad8da322591d9e43588530ffe140c2e583cf09ce1d9c3b4878f0f8e4d7c3354c6798ce347c6b14c2182de214c6104dbd89663b326afd3e71b19140e42985030ffd2b0632a8dd71582357a610cc69182636f418b8c209e7f17c468085ea9a6b4f94b25933a9a3f0f2c1e78d3498cf0f341e78d1e9287250c6de4c2198d24f9c5724a2198422b1a103c20714412c7e61386512676475c2e58b1f0b9a1f84633473d95921cf46854f3b920215ec0924f3182de39ae8eb87e11b2e364cb218e6a9e5f365c792d64322d13c8e43588531e363a7eb348e9f071622ea78dd3e529bd2406480910283d308140f44f1799a236e48ee8a549ba707cc0f88cbe83d3194c4f78dd2832b4abc0ca855b03d13c4612991029767155c5d94f0fa1ba43d41548f6c9e0b4abc1cc81950ab607a4720816f10a6368c8824ef7873208140b78ef590a604926eec55b073205bc4298da3220e377489090b90b3631b22b0c399282a1582778c5cb0b9a361a777c74919062f2c1c58d189ddb261c8814c49a5ae104a610cd6727ce314a46cd11f1d8e108c89747ff8ffe3124610457790d615dc42948c782de0e64429964f220115869fb80d1019a08142b08125297e501c46393ed11b13ba632993e69d4f198c290431986322aa40838ea69dc7194c91d4ecd8b065c6c2ff90ac9bef00bc6fb4eb381b2031c1854eaf9d8e105c892445988b2340a753c64b08a62aa2739d64323ae1f84735d3a91b1d38866e285f71b792c7e58f8e210b8e362a720c6130b7d388658f85c7115d37de22c96dc9bcf059c83f445388a617c2636cc6d1b89368eb538d969ac32bb46e38c6f183235ac4a18dca873f0e7c8064d339a6635826c6cae50b922bb26c2cef918d131b65248da118d236fc6094c1798da305a663c48b097d2c7627795929043331c0b08f88884318bc258849f05de4ad441080de88272c742108ecd08253576282850f143d348ea928d218a0a2b1a65cc02f07f92ba665c8ae888bf117cadb93049a0f5a6c7184c6b98d64462636cdc91b7a29346368d071b4534761ee84ba9a0f194c6df4d058c26097c990845701bd)) (q (ReplayFast.packedGroup 6 0xde484692ec802f16349c084f70c8a133473a825d04c6097c1bc92eb11ce423400b85ed25da017c23996aa851f167c28f898711b109d613a8249849209da13ac58d04ba42342db8b0d0be5092600585be848f46942d89320844b56cc6c542079f8a3b040b09080832b38846e0413da03e38bc20b90248233194cacb40c58dae3bbc50382d1190502ce1bd802106a602cc1348373018a0cec290810789e6033e322962a818b081445683992502148c2cf9085225e27bc06280ce81670dec05940d39042341c70a40c58b9a172c65d8daa816700841a980c5040a0cec29080b2819f172464d40c580420d4c1b9837b2502148c4568399040a167c46c8ec7210a0c740b08fca816713cc74b84cf02a2384203cca5105a23332017c02f178d01deb5c862e80c712e49e7402f805e3b0420e911c805f108c20a8ec2804300bc01084b300c60a04017837906e601dc1e380b300f205bc062822704921b5c3b28b1f1b62359c28084da818b0dec1b98399005e02cc03c816f0502214c10280c5068102ce03b8063004200bc1bd805b19d6446c25483fe80ef0dec102828100c60084017837307320de48c286d700ee01e40b788530eca28f43ea867b27561e3439980cf0682089c12384a902de02cc6608f35149a383450f40cf86f608141b98399050200bc03b807902de214c062c5cf147901e61bc83730bfe160c03c862f056e0c6c1a0407780c60a04017918500420de41bd8373067e1bfc03c80c500ee04f4254811319d6041c6ee40c582de214c1028399255e049203cc5ff0b065704317406380420a04017837307320de41bd967b018a05bc42984b303d2018c1ec83e323ae3c5c3f096430d0a368c5de84332709018e140837306f200bc01080c502de214c1cc837b00f20dcc1bc802f00420314b3d828106f60cfc95780631bba10e49cf40c58b1a17fc2c1908d017d018e13c908d0b063bda010c281005e0dcc1bc8ecd0042018c06280d30492033a069d505019f12b41fb40c586e60de401782811d9a0084031816f10a60e648c288ad230a0a042568d3880c705bc42983991d3d0086140837306f200bc766816f10a60e6401080c50d960de468f83331d26018c491890080c718242749053046a3d52010c06305020dcc1bc802f1d9a05bc4298399230a22b4067896b004200ac06180150bb236ec9e78bc6819f0cfc09c92af061201ec79d406380c603141bd837307320de40178ecd02de0a04429820715425532062c379005e0dcc766816f05020dec19a833f00b604cc27684eb0aee09742ec8033161a0f7468188c680c70a041b98379005e3b340b7885307320dec0318079840e25aa031c281005e0dec1b9833f02720c2445c807b04ba15842908194805f018c03c82750d96464c1bc8373005e05bc062833f023103168c980cf081500be13a822500c601e4365919306f20dcc06280d3067e00ba069c0c50b1a4bac13a822500c601e41b98379051e0d04326864711ce3c0c1eb83b51d4a09e413e8eb301a50a3e062837b00b633ac25383fe844b018c8c9807906f20dcc1ec828f019e074c54f859104490a3e1ec92eb0b1a074c54f82258472089213ac28100f209d41e3828f06e60e64607428f86f60dcc4f087ff10a6213c09484e70ed21f1c147866e84eb01e4031837307320de41bd83e904ea05bc42981e90cf63c5c3998e731b8e333460a8c1884eb0de403c806307c60f641bd820506e64bac2c681d3044a0cfc4a18aa109e610dc81682d7245a036ca4b4225868208945e24079850201e2083d71d2aee1bc203cd18506e60de403c816f019e214c083896b0ae104664298399023248b40eb87f0820f0dcc03c816f10a60de40678063230a041c19a833f0ae2144422c4079820e018c8c2837307320de4975858d04ea25ac1cf807908760c641138f230862440c9b496691f7a43fc87284dd05f22b246b5443186e6018c13284fb086216fc2fa83c486330de40319185020e0dec1cf86a30b1a01e421d92eb04ea25ac1b983190bea11e41cc83c51eba4da21e2c4790dae2444797439fa5d6018c083827512d646141bc837308ae00be4a182271e4600bc08cc399073d00be9d581511ef648b401781190a76036c253845a84eb1634975837906f60dcc19a833f044a0f1422b807700f204f421d8319022608d413a4457a5d6102e13c827d04be3acc25043c582722eca18cc43b0bda423413a4107a30a0de41b98107063205bc067885312d6358436b867b0e6639cc0b78af102de37246398cd11da2307218cc37906e6018c08384570632089c27c91850732094c881886b1e36214a18cc58d25d60d041e2864d0c8e01dc24183190816130476f4457a5d6041c22b8239048e005c28e4457820e008428e410780c646141bc8373066a0cfc083816f019e214c22b84590ae31b5c7354459827204cc446819488af0de4031833f087209f413c825f1e85041e19f833500c60de41b992eb0b1a0894083819504a6187a21dd6b506150f1613e843b1d665ad43d5419582722cea083c51d06f20cfc03183350b1a0894975837b06e604e42ab8bc50816116408383c5032a115c2b880791a0a3c122b8d3e304f9140e07d93ce863b33ac67e406386e60a04031911b1159018e30a816f05020de41bd8373063a089c12482470bf21b5c2b88063078e0ff46128b1f182d) (q (ReplayFast.packedGroup 6 0x11721cdc3af251630121adc665287a1a442dd81e708190cde110873086370a440b743198c9631da169c3a905a50a062868acc8493040425e4239a5fa001200bc373002d074e8e58690804317242ce40178502005c1bd837900420d6c1eb83190a3a20644c9831907ae00846a48655073504e631194c080430dec1bc835b07ae0084217413388661482010c35b099619940e986990632505488d83d71b1204cc09c824904720c6c19b8aa9161a3094693972d0041074e1ad83d703a50d6e00b83d7088e0dec18c911b06f20d6a1ebc37b002e446c1bc831907ce362432983fe84730af43328bab0c9e08e448f42918c225cfc06b95b905220f5a22cc39515490e7e8888c2f22150d6e656839f0ca60d6a1cdc39b19590ffe656835b87fe0d6a22bc4ad0a4110de061807a8863194c93c442f89964e14070852086b7476c1ad8dde88173e140ea4021840a32b4516802115aa025c7a08f370b363cb20abc0031bca055c7854407813e1074a65440387062a2a1cdc39b1b250ffe0f88a2c87af15541cb43c5a2ee481c348439f949207c46d08a4918d239bc609439b80420d6e33d91db0e823a04545838314fd0d4e1f59380868317b42f7859308b50cfe2ac9682867b38147ce8e5302ae3fb219dd27128ed0ce699f816e866b1fd47d643338056339c25483fc865f0cbc04840b383f602ca198c6351dc50cbe3248ce486330dcc00b831782de09d633286110b1a16f4308866501ae1bf43484249899604dc37841d3899637dca0a80170cca163467d831b178a4e040e9954c83d34ffc4c941a58c02069434741479a164f1a075c6650c220922059c1f11341005e88d8016804307ec0f88a40802f0de4010837301660d4c429801702ee03aa059c37903d200841a98d9706f609d4010835303d202cc609869b13b902ce13a802106a60dcc0f4801701d636f40598317149a26a40a38a48862f07c41d38e670e7205c43958bff1e3e31044bd8d76816731a432980b284eb00841a98cad03d303ac1b9801706f205de6de816e81d700841a9837304ea05bc429833101d636e419783792d1903ae010835306e609d40b7885301d636c46318c0d1b5a051c1bc8ae0828f194c43b40eb86f20c64198802106a60dcc13a816f10a60e6407581fb028e100c609414783f60e9c39b91630e761c9439c872b0332197c18b8e671e3e5a1c85f834d23da051c0bb86e10dee48da075c16f03d2477452689dd135207ec39480ea86330cc4010835306e609d40b7885306310cc6010835306e609d40b78cc906620de454e433190a62edc61683171dd23312197cc73183a07ec394915486330b1c634427586f209d2184c65119090736560880d1089042e08581cc858f07ec201427586f600841a983730732005c13a82c710a607a4059867b0e660c2418b835b04fe160a184cbb72c0e3032163d71b1d9a17fc2c1908d0b7e462c2fe865928a213ec129939f07d625c213ac01706e612a4766420b83f6082a00bd11b002d091e6898cd7088633fa03cc07928a1065699187e4802f0de400b802106a60dcc0ca802106a605bc42986531e6106560b7819504ea37045728c131b8a33144489532819f374cb058a40818b03140b3815d1c49031672b815f1fe1005e1bd80168167278c1688c2c802f0de40598017019e13ec0108373065e0d4c12385f50189091e2c683090b7a16fc322842909ed033e0108353065e02cc1b98479058e17d40678246858f16341638309a11a17b2163c7a90b7909262c685ed211a16f2062c4791222091a059c0b306e600841a985f5078a1b5c46a80c4816716342f6801706e602cc846931a816716341b98249073200841a9822704d6098c79185bd0cb202cc89790f12262514463240b38dae02ca124c0170b1a0dcc2f6908d0b7e10bc7878276848f091c6e28af11b9657fc66842479e4a194c6c440cf984e19448b487bb1b16171c65782d114a503161cd8f2e81674da4b34873d2b8501e660f89e50b8e2c52014c15b2035005e1bd8379002e1b2c010801704de02cc1b9835304e209a4014816f10a60e6403c80c5058e033c27b40c582de527c23b88fb090e275c27b83350a3e24e420340b39006005a014c37910060dcca4f86cb0b1a00a45dc84f6805322b41cc851f0b3e261c89790f11ed242dc77882ad1b19005e1bd83790612406400b88d100420d4c18c8079005202ccb7d8247065e13cc2ba935506e60e6442983390492099c0d980c4865f0cec01043098042005c01482470ad509d6abe8cc4848f191432484cd25ae275c24685ba80f334545038c831a322f2c68985f70ff9005e1bc8021065e005c014802106e6091cb7d830909d20ce403c40c5818a263203cc0790491091e2c6833d066204e409984ed048e09d4327428f811e055c06040c59c0e36344298399139a37046368cc505f2376203cc58d211a08d42f64017805200841b9833b002d00a618c802106a60dcc0148379018a0ccc2cf83990a3e1b5c03c912e80530dcc14783f708e20de42c68f3f128600a2147c373073200841a98319051e031219acd210a0a358c6b58905193d01e603c8d8c866735742828d6f17d2327c6298d670cbe07c46eb964080f301e46e093c519890c7628f8c4880f3172403c431980420d4c61387491de21eea184d6fb0b1a13cc9c281070c8a157c12f85bb2932) (ReplayFast.packedGroup 6 0x1efc39585a10e6e05dc5bc8b19138a39b458441778c82356cb6881768e6f2dbc0e68b0113761f7c588425989d60962320c9e1135a42fc4dc461583c24c322d8c12302de1154b8d45a18c822cba226c16f0246166427581ad06df180422694e50c92190c1b7840885d70baca974599ae720b3e32d865d059e46821adc6110b1a0d6a27ac4a906b113ae256812285d719741758a7484b3148cad987cb13be09642758bea86630e041f942eb845a26fa167d733150107d68f787bf0e5650b478f85f504fe17b2091c597024505de0fb8e228247005c09181770662171c692806102ee07d40918061059e171c692859900090b3e1988177968a048e0bb812300c2089c51485c70ca218540fac22702de5c6c54184fb0ca24b0c352867b0f1e1c7c193832d0c7a04842d083c70cd24e1427a8f84824701840bb8737044e28a42e586c90ca2048c352867b0f1e1c7c167417782ee07d4175873083eb16c40b781770b8e175c39b955b13822c1443e887b03da07d4091473782de166403045b180c216c411386510faa473c7458bac8daf194430ac7d5239e3a2c5fa45b182ee172c2e38b2b163612cc1754599a89a12ccb8d85ff04c2337a2a2d2c90275139e18889aa86632254030417780c2089c1984061802e0ce403084e702de05dc3288d7b144e2fc40fb95971b164774b5d838305e231641ba8d91159e24fc6c3417789ce16640bb85b106720184b07816f0ca2362c5f885451b0e0a441f995f1159d1516187888f0c021514a2594c52d5e13ec09084f31a8516c619c806116c905de19c806109ce05dc5f8459980c20ce451345458c9216c2273c33900c2329a272c43d04fe17c2149c3d109c90416a6c85f9020a3992148c6ad0521069e13f967682ef1974a2884fb0ca22802030c177002e0a4c03081a70b8e34b45eb8b4b141e197426cc30f2d99069e273806182ee0a4c00b84d90e62166430a854502de0ce42e38731034e0c3c32e866700c235a436b8e1303ee36dc56297350d5a094473c8c508daf268c50e41a78cba171c51f8e13034e356230ac5c716f916662e38caa89b31f2c149833902ee17e41e686c907a20f1cad9816f175a0934732812117f2274426c81f70b1a18442cc938106b51666334873689b32f849c08912852705dc26c8293002a166430a89930cba24c4697461593262f6a2ccc0170cce19445e88c89168a0c3c6b48ab1060e1854128924f23891366149817705d6166426c4635932632ba2ccc6510faa473c745859b0f6e1d840b7971b087a11a226cc17705260bac00a84d913262fe226cc16f0ca2475c3ea87cf0cf61ce48e792470e1a2eb42c1827f13a2226c5cc837514ea025c74d42eb802a05bc00b8afd05d6264c184c01716d90bae31085d727062c8418489bb10e221cc0f642938de256ccb9987cb02de2fe46c8830714e9093600b8afc82ef05dc12682930b8e3492149c24d002e0a4cb9987cb14e20dd418d95b30e9d0a4e12680170f962be2126c01705260ce42e3947f0246093426c81a70672172c36485c705d6306a26cc3390b961b242e3947f0ca2475c3ea87cf034e1ce48e7878d248e2ed44ed889b17420dd453e822d059f0cb419381210c7a57b4775424d8672172c36485c702de175c4e08b05165621f443d81ed03eb0bac5c841ed8ca2565c1c5824d03da07d42cf91ff059e1214a1841238b8e51fc0b7865116d20184ab688c51ada0c3c1f997350702094493340618b8e19449c187d5239e47540308c9d118a346c50e406187a247e409184d913b601842cc8e8a86370dd418d4293802e0ce42fc83c7079a1b241498eeb024239943704293852617e632897390c6a5032149c3d10f7619745ee41a7861e069a0bbc33902ee00542e585f9052612cc4c98cd88527172c0b780170966160ca26835918ea2eec598829305e245ec55845f98b9605bc00b83390ca217e425985832e3651341ac8a5b04fe0a4c21e82f10dad17e62e5801702de0ce432884b30b065c6ca26835904fe0a4c21e82f10bf21b5e3ea87b7239e1d84234859b1d1645b453745f995ee326458d417782de005c0bb83750dae56cc97589930bf22d3a36bc16f06ea005cad992eb1c1e264c36b87cb16111d3e5a78bdb1922284c623865d061e0e0c9a887d303363dba0bbc16f02ee0c1ca26473d8e7a2dea3a4c09708863dc2140c2812e6653d203cd47f00f11cf651d9439180d1b5e3e58a810dae277a39bc6511e4d1cc62e38b688e53005c5b446ffa68a19c2378c0170dc354bc3dd46d7845a025c7a442e5aea20b921e1c4930785035626680d48d3f3bf490046858c62217a30fc0170e9d185600b97268c07005c95f45fda8b6225a198c3310f7517e6b998aba8217121408545f38cda5ccc8d045ebaeae523a2eccb0d1b51173e31284690bea5b8a166c18d059916de2c385f10c063f522d8c9190bd5168e3248c3109ed167e328891c8b3b143c6694593960a29f45d08c1b17922ed428787568aef04bc7324571825e580cb6a456b8e6a184433288ef0d3e525a2b0c6011fa914b62bd907e8a4746843dd44eb825e2532273c7cb17a1136e0f080de89835ad48c644bd85320dac08f803288b7141c4424447a67e0012217cfd526de0a6c06e9496881b365c5168c5d0a5a2fda1ffcb3f19410f9e0b995470aad0f5e303835a875f18447ea43a981b6)))) (q (q (ReplayFast.packedGroup 6 0x4cfc02e83b5011a08ec5b98c810436086411989f70c5e0a1c15b42339fd64bf42198435084e10443108fd5151a18b413082331ed63db47a58f651bde1f0c7ab42339fd638a415d8ec91d423a441198ec285772e74359815f0dba3fa43728f7e84c343147639125225a44bc3e190f08463084cad2858725fa4cfc09a823b0c8a121ca4b808d16e614ec0c487f719d1086e130944c8427569497e933f090e525c09a858704da132c3a182190436084c7538a848437569497e83b5090e103c77042198c9e086408d8b72826b02342c3813501aa4c343fb8948826b121c97e9497076a161c298808d01b207942a890b32d86513497e933f00ba161c31685ed05764704395831f046212f206ac0d5253a180424892fd0c5e525c2ac8b3c81ab546422e957709261a5205fc9f303e630f465e40918b2e199c0488015000a172c2c685832e3617fc05f88110b76086c1dd80d500f20ef206ac0d506ee22b206ac4cb05d601ec01984292a7902fe32c8091017e4cd2048c09102dd02f64ba84f6812316340488993017a309c4a840bd89f6163404885ff2e36160c06a81351406086c66f88110966143405e40bf89f600540028cdd0b065c6c2ff8079026a280c10d80bf19bd04d609a8c7f270a19141de40d581aa0074016821b1c96337c32287268f533aec2948e3e8f3722bc6c54793802e0d520aec15d02be398a395c377042a0a6c15b87f32d650d0639584150846396a121c215002e093a0eac60127fe07546c88101090e0d043c98a4b0c86090c204479393f21564502434183aa121c6c880170c023e141a08031003e546416e829b049e0ddc03041a78c7a069c3cd478d8cae17dc3ee91d70f9e1f8492386870a5231523b3d2df1c2e4f423b0c22d0ec11d9632b93dc8ec3005c583475789aa08620edc1d903b64b120acce11107a1d5c0ac81631c311d5e41e8dff1c05031606287b08e9f30e420947379016469478446fda3a61bf45594731a0d6402c0ad8ea08e57422c20e8e588dff18b405746efa936487a370d1b522cd1b5e00d8cb88d93577c45e86b48d83526ca8e466b85c2474a320c48d1565184e54b81fb15b500e621e80388bfb195cb4a45c587d2168c2d345b198660b122d0c46b06da32822ccc0c92ca116565c086d31a1d164e290813b270915de15590ce8ae7345c2d144f58a8259b477944eb83e22892260c6550cae2d5a24ed60b0ae5114e78884ba8877000c3fa82ad1f690476145811c86b305c4b674353851618c2175c13507d613da167c13506a50a060968c4284e708b43c94259879e2d0a06ac0d515560fc409a84f883ff015493541f5a34a4b3c23b41ed96fe14045ae41ad80b2093a015c01900560ff467340a9811638aa03dcd09167501e6039837d00f212a4039859700f6172c1bb835880f701ec00b859880f701e425685970952028cb9586fe80f301ec03c8597094e143c364407b80e60df403c816f00e60964975807b0152127425781ad03fa07fc30981b704be171427941ad80e60ddc0b7866700f209642cb86c90b961634257843b00f6005c1aa80eb07320b3c88196790cde21843e497330e8206b458581f5165d02a6039816f0cce005c1aa807b04b2165c36483770b1a165c22982750732440c3ff8861079e44241fe8cfd171a02a402890b10982344203dc07306ee01cc0b7866700f209642cb828101d6114c2c6801706aa12bc96b843b04e617d437781ed0c8a4d7403d42738b2e1b242e582eb0cd61f1435587bf0e2e18942c989fb23922b4a0f6c58d002e17b4377908d0c8a09cc9ae81ec85031b0412cc4a700f107b610a824e80f3005c0f685c70b2e01e20f6c07306fa0a0437f4177acda17f2082c5570b2901ce00b807306ea0964275816f020a05dc0f685c72e6a094456991c90e2a1c84226c3312a91096608281770e6107b6082817700e605bc2eb825909d611341ba85c72c2a171c27a8d691082210c0f644f59ad2269a226c4eb04b204142e38177089a05ba275c10502ee171c0398afd09ce0dd453e44e78b8e137611686d6889b175c43e89c110f607b45c84259820a05dc03985c716562ed46b48375153505de08285cb0246165c0bb84a9014505de039816f024617fcb8d8301095a12a40b781230b1a539408285cb0b8e175c66f825102ee096432e844d09ba2994187838b238a1f5c39181f70e2e472455344dd941227f4ab789fe889b26c45a0885910ba07b212cc653179a272c5e08bc303ee150c8f3417796362e9c6b48a8e80e705bc13a817704b2113432e81050b8e05bc2eb812309ba163403984e70b8e31c446688cf03d9139e1c189e680e7194c6158ccf1b7e0e4465a94e500e617d413f952a82ef05dc082444d820a113457e44dd820a172c2cb83590b8e048c2548a2a889b05bc13a85c713a205dc5da8c1b1bc62e820bbc1770245096609181050b8e2da40bbc5cb0b2e13d2082c7cb0dc25ccc12c8177089a0dd42bb9733020a29ca226c16f0d5a26520bbc4e704b205dc370844d09ba05bc0828e65025e382c5ef817112b64cf2273c259024605bc22a88ee89bb39942fc9649024213741e384fb09f2273a226c4e713b65abc0828be684b3578c3df8862835b2bd45848b0515e62e9452b417782ee05bc091836f095a06b20bbc44d09d616c40bb810504b105de1ba91a10cda1f243a087bd22c6) (ReplayFast.packedGroup 6 0x516cac0859484430dd4017823b207212a412582210996320425687ed2b460a560b7895884430f7c017824b19ca0c7c2ca818d0a7e0dc422781e718123134686402f805e02ac2d485af0da6192432586430b1633941ff818d11a214fa055c36f05c900be055818b005d079686588db0c5d062e22a832f0ef617bc0c586051a1900be0178351130234340d9c019282a0cca017c02f015612b43f681b30606343424f818b03ca02d429e41b386ea02ac1bb802f095a1fb431781b303ca343417682770d46245423b41e583164c0c36741b389622384177853d031634320c4c761182500be055837306d214d4017807586d2191c1b881e70d1612b4986402f81560dcc1b4853506ee1144227808d06ea4a8c0d9855103ce0dc409a830d0c9600bc25492d7008256c2017c08d1326114421e8465095218bc239847125ae39d42fa803502de079401785211d2e0d540c4402f84a205bc31086750cee146c13484d7005e01d43d18ad12ca62b3a03ad1cf0e4a0ca419a402f8182004401785d518f21e5c3ce87450d722e7403a86c703f20bdc037906c805f00bc20e84230682438485d905705fa43da0f2c1212702017c28d8ded04d219e20d9cd0d18125d020a1c55906a23432055c36b06ea02ac22a9039052a022c3d881b3095a050a0d9c5591a19050e1ba83770156115422887b10782150481c8295005a00740d9844f011612a4239890f06e6088432c86632a8a55040b785f50b2600b400e8143250214648de838714a9052690189fe81570dd41bb836706c60dac29e853f0c8a132c26880ab08ee12b4254849f09624a8c36683fd003a01442b182e910120a740f281490a320562055c37506ee0dac29e853f09a21ee426583630d4612c4055801d00ae12b4254849f0ac60ba414e81490a32104c08445638a7e1924322853d29ca1a4447280d90ac51ee624a84a9081d1ec600b83688f5f4abcadd84f68f57195432b8afa8ad7527ca8981bc81cb03940739070836315ac97e405380a6043c0d8813a8f4316142d39053126d093e32485a509ed00c6018801f049d1e56331959528dd00a67658029210d1e3673e83388f170e2c79e46b1a7563dec3584747a00239a40ad905a8e4f214c83946f599c6156a372c5e722ed1ace29284628d6356ec29d442f9d1210ba2e9c5250abd1596abc881d094e07d20f6ca9903d914c61878eab286d044e09f813b022613c2260c7470981140600b813e89831ae45ce4077a2ee01da220d4c108821c2225bc01716ad125e11b915a8927089c223448385f245ba1cdc3890f1901a60348085073511764a088090ac910ee07d84c2886f07c42a38c8c87ab22fc751419d833a19ea1dec6570d6218f423043bb88e2157c01d84bb259a0fdcb77948d27390ec64ee812f17d10d3e2458c34823f1924325811e8697194c260433594ae29a48e28a5885d713a41fe428f851e0aee21d8334855f14942ad428d8e5616a2135d36f231637ea132c6510cf62adc3dd4261861e0e2caeb423f825a14042b6823d8e2e1d8c8fd4231824e07cca21422f850a520c8db41a9848a0ce2084c1a919da04240518cf50ca617d463c91d70fc254cc5df41a9845e554455181a919e22efc2cb81090bea005c59a8c790462174cac787af0e2e569a118d551154606a4678822f19e631e45df95050f3a1ae43ca921905f2005c59a82271d1645bc38d8cf50e1651648a982b504de098c1359237173a39ea117cbbf0ca2005c19c8ee5166906a6a828227177e04243038cf50bea005c59a834718f10426084822f19e25c6c2c181a928de11c4056955106c63b320d4c1a90212163400b8b3519da2efc4569343051908be0d48cf3002e2cd41178aa3046201c46764231802e2cd40d48cf3177e0c3c11887bf0e2e0c9c119c227067108c60848fd5035233cc1178017166a2a8c9b78bbf234a37ec3328cf5061e5bdc13f91ef26ca111c66f822704c6099412883270e361c543858721055e0d3c311815f1d7d08beaa8862103521e2a10cc58d2e364694a7c41a9821216341ea94f88213005c59a810919e600140d493f3177d06a60848cf3000a089c19c80a319ea47bc3df801727d22cd2084ccef002e2cd432b8c79043233d41198ced0b0208c467885f7047a08bc5df830f0cbe0e2cacf81a929921f8491b87170f421ee437a94372ca60ec4084886c847b086467a8c79002e2cd41a38bbe846308cc676821919ea005c59a8779154608b41184233843233d463c8663002e2cd42c295510b7a2a8c5df8251061e471439187171d16089c116950519d908c65df8c792b3245ba0d4c65f03520d2a10cce4d0145085e77f94fe8427006421b419d8e821c7c399889a831343a488190d31ebe41ec0ce904c826b0c7c1b840ad811a121cad2858725fa4cfc09a9497076a02b425984b904da1fdc3a18b9503123592056c08d090e56942c3933f25fa525c1da805d0462085c05692fd267e01742c38212842f125c2414213842e0c7c109421784763282109c217119502b610995a525fa08c499f8487292e161cb6180d5015a08641148b73050e11e210dc2b70c5d08661da8587011a044411f93ba815b569497e8231267e161c02e83b5011a02b40888da6815b569497e933f026a121ca4b8213096e086402e93eb015a08f40bb4219ab4a4bf41098135090e525c11885870a4a)) (q (ReplayFast.packedGroup 6 0x17430143718ca619ec218871f2e910dbe096936686db3c340b7419bad9e066c8db43698592083c9de42d387de0b4c742805902250d9e4f8837e86ab1d9c19c43518faa0d068e787c11d16124c336433b8ca20cd63ea83338672473cac2432f805e0d4c16983ef0675044e08984f885f7246c555419f8b0a067a10dd1d70fc21ce43ea8725071632641d382fb04350c769f4856c84430d04110430d9ce250da0d0c5ff03410bae1db82ea85a3036c1684303806a20b208bc11702a10bbe013842085d30c7c25e42e587ce13ca16dd45b0bb10b4606e8a42857f0ab466a42b58caa432214ac7071faa09fc8a941a78712069a136c65d22de0e2c11384470d51090e32b87d526ce473c1e38b830659086e187953321f24b0c8e28485038e5382018c031267d072e355875f0f1e5c441e6857f0b9d0686331959d1025067e3318dc30b550616917837081ef19b43df87c50e0e1aac8a980f72b1d05fe2e284fc82b72d242729208827b1f3c8de879f0a8230ec2ed40e79c9208b417c82b50cae469c19681a12bdd011e116858106220a149299339270e1c6c38a80470e161e949238e9b298217742f092db01ce067c23382db08fe072c3a640d78af61b02050c3cd0b9617e202fc6630cee467ca37893708520ecc47c40358a9e199435b803500be1d0a01ac0351096147c253854f0d6e035c39a86650c2e017e0ef826c807752042e4825a806b1cd42a780d70a56187401a9425154a185c332803b2cda06140bf403b9096516401a94250cca14ac30e8aa508d6249439a854f01ae185c06f80f501f6040428b885b0d6e0e041b6864f18721f9c00b8501098e26ccaba82630b420b1402f83c700760a3c0508abd0ae2297a050c7ab05a229b201dc2c5051e267a01ac84b0a2e216c295854f0d6e1994a3d9425018e077ca61853d0c921934ba3803b006a002c15f837d06f20ae424b813f19425164138805e806b153ca3d884b0a2e076c35b81df0a7a5d1ca618981018e035c01a856b048500d64258517018e076c2a7947b0d6e077c29e803b2dea51bc05197472986134c23280d70aca078c4c081bf10b619f42b38525052a0b940cc837d06f6481c0a093bb006a0ba41a0815b027a023c10d80a11e2610746f0421b84361aea0adc15b01820bbc05086bb0dba5c1417ece43082a3912177cdf1082a37ca174c01105d21ddc36f86bd01423ca4b828f1485d315245e942e59096153c35b80d710b6145c4c081df298614f4a3d97470a020a560078243a8b226cc00b82631df6090a136c3650d69091e53f84031539090e162837e8443425c84784171cc5086e3ba854883ff07fc27d8f27043507fe28a801716d6145410d81f31d1a14549be8515044e1fac0ff421b8a2a14446c04219a426151ca7e41ab8a8e06aa0ffd6091b1106260c48a7e83fb195c3db41e588ca01820ecc3e9047106ce33191c6831717fc10c4165a8e2132c9c080532ac105262e695b2809f0fa449d851100b2044a01ec4b3007a12b40a4804f0a7215342a88ce5181218bc3058948809f5464027414989964dd2027c4ad009e409a078ce0b065903be0979366815702ac23e8485228d02ae8a2847f229d00f625980ab007902c61bb83b8815712b48cf85130f29018e1e58108807b02c400b8063096602ac256803d009e5694077801501e20df42be835502ca3adc83c814902b622ac80785af0b4e043402c8b3e82cb0df412381491156169c2c485a30639052681693ab114e06f485296c70b5d03c602784ad0162593c0784135883a3f3a078c063095a013cad280f10f263ada078c0ef095a013cad280b1002e12cc01e80f1026a246c96b9091028710740844135827e37b47d240f1809e12b405584b3002e03bcad2803d02c2059c0848423083a03c448d857d25ae44dc58e8fd081e304fc28f8fd881df1e4c03184ad009e56940588017096602ac01e8ebd20fe445467c8de702c244647e188ab01de04342d785a7277625642d140ef8516183c7b0857d11564b5c885839f08ce335a058c04f02dd018e25980630d9616ba055c4b30aea02ac2aa835128fa013c14a8948815715d4055919f09f902aeb1d84ad009e38e40588b81207215d400b95b7007a5414a37919f049605bc0b2927b03c2079c3c980ab123604d41bf40ab904a4f3c4c38d1080eb0ec4583403d8af615e402784ad0966569403a814303b2052401e82ef260e541407880ab009e062c1ba80ef2ce1062e0b78165802a211c40a898912561d244b641498286076431782e1072e0ddc7044143aa0a09140a184b32e1e052400b837e829302ac02781fd09fa1a540b789590c19050ea8284b32e1e4f3c0a184a5009e0ddc1ba86f904020ba466181d706e246fc0b241439f6602ae2bd919e80eb1e64b6040558b1216b2027c4ad289a12cc0278587267e169c056826d1db2292c7ea85b712ce432c3a1404f8c5a4dba018c21b1fa900be1bb802f06e60dd40278455031602ac1218031152207fa027c2e502860f04017837506e60884018867f03660ba403a8aad0c060d2c02c805500ba013c25481e502920dc433b8263234a152a0a4c4ad09524a8c2a091a50a324a04209838702910ba610a903882870b941ba8221036600bc1b98031095a127c0ff84cb02861bd2172c02f06ea0dcc110803106d23aa40ffc4a9171a07fc23b42218442) (q (ReplayFast.packedGroup 6 0x7cc00b95db166d07ceafe8108836b04b411e417585520ab4851413996c659bc1e540f38916136a074c65f244903965288a4d0bee295205cc1f31ba2515205bc139045d011e00380468107180401840818ac25a141b180d480ff2d344e1809714cd01f6665890e801b03a40728f40800f03cc3df81b5000e119c006807d0cba457c33685cd00fe020c04086ad10563c34a9081b1157d0206040808300fe06d459288488103001c474807d01e61efc32e866d0106111c113807f001a119c3f081b5071654cc2fa86231d32418c040408380fe003400388e900fa03cc3df865d0cda171c23387e1036a20ec3568801239a260a03fc00d000e23a403e80f30f7e197433685c70e7206d417c964d074a0e0403f83f3130501fe00388e901e61ce403e800d05f20e941c0964d00fe020c1588709036a0ccc1f9817480fb003423388e9002e21341ba8f87103d003644c80f30fc223a403e838b2a6603cc3df88e9000e457c39c8723036a175c00680b9016e17ec3d386f704aa38b41a442239b220c1c0ea407d800e03cc39181b500fa263c00b973516d20944226407d836a163400388e908ce01f41808583132621240ba8223130600f4146833312fa205c3749332836b05bc00340f38d4e001e47481b501e6001c040c0171035001e0798007036a020403f81f1024e068c37491cf2872207a079c01710d2001c0f880f3010201fc09381a30dd21bac8e7873f28720cb444f82bf2b51088e03f8083255903ce0798007010201fc04181f1024e09046d981a30dd2473ca1c88a9007a228a0dac08101060de40da933d10d106d61ba88c082eb005c44140f3802e21a2003c80712ae11ac00340a5825a0982042c12d1a81001e1bb80a5000e0204042807f073223a407988d7110e0e2c0ba40f3800e029447483990102021403f80f311620e0c0bad051036a3d9a079c007014a23a41cc80850712376c04080832745029604080a50a8203cc0ba88b51116494492d8c2882eb005c07980a50a820204041817510a211f4426417586fa02942a080f302ea088c62b888703f61f62111c08101065a0499c865f044e08b4a8288a282eb0204041847f104503ce00380a502ea25f446b88ff010201fc1cc88b107063c840dc81fb2065029603f8083014a088c07981b51ea503ce1be883311820a7c111800706fa020403f808306be1cbc38587a5054203cc2c18973265a0acc55a896e85430df40038223053e0b742a1808101060d7c39787a50ebe1c2c39983a305420f1420488ed08aa4cdc46f44098102020c1af872f0e1601fc158894e878b01fc0418985056223da1d1c58312960a86042808305410b76040808500fe020c47f884911ae0d7c39787330e161e94158898f0b06262c150c5e10c6619ea14fc0070931088e052837d0446124c29b86630d31088e1be85e90dca423453540a586fa0294372837d014a423414f82a1044629aa14fc0a506fa423414f82dd02020684185429f8bae0a7c3178b8e853f003405c80b7010201fc78c8f2b1e523c7445992e0848301fc041846c81e7020403f808311e225f462b883912ee4dfc9a682b0814b2a341be8081010606e481784732e3e012c7c681611c75001e1be8661053e09040528ab301e62a340038a8d0c022e3a079c5e707890296120829f06fa198425e84c723a60294041808120862a3400b84090bc606e4079902f20820e8c45a933d10a9029600b85eb151a01f426885592aee029455744d1aa6a5d5c8d144c784820df414f84bd151a001c14f837d097a1a34b9f44bdaa7619841e285e723a6079cb9b96fc84830a7c12092c52b06077c1cb429f86fa12f40da84c706fa19840408085010641141e282e7053e02140408083208a0df448444c786fa12f433080170102021404191d3098e411482883c51a0217942048215037203cc81f903720920e8c4138855045a534c47944c786fa06d425ec661010a01fc0418f5116520f1425e92c523a614cc2f28f02897b01fc04280831ea21f9c594449991d225741c488c08927549ca9b819688d7005c235886888ff207c23ec65f2d0111ae1bb847d125e11ac1bb88c088d711ac090806a88fb21a4096846b118111b615896111d0111ae9b8902288cf005c46088690102020c99e444f889e52a44988ca488a3005c590444f80e60ddc0398123089e0df4543444f889e2fbcaf187bf0a1a257c338866f2c922fe472f947e889f05bc2eb81230ca21974af1867b0e461a5a214c37d157910861bb807283db171c394412380f2048c21481ed0842005c9a285f30122171c6ca442980e6005ca4385c7089e07b40488428889f521c2e381ed01222da20f6c017084207b441f8aeb08422db40f6c667089e07b49c1444f9ad219a49c1442188425ccc00282a500f2075427344299ad22fd2210c017054a108400285c700f207545b44421a9b2143400b8b630ca21084b9985c708da302a210c2a502de01e40ea4417992e2d8a209c793040a41fc067807313dd100e1cc872681d303a475643ff8bda38f42f843cb864e2d8a0aecee702ba0f2a1fec58507ad0f9eb218d96809b13e40268112822f56ec08b864e87bf032493243cb9c62059c7fd43c18a16248208ec11d081d0ede496849887671e4c13c43b1858a4c8c13b42e385c619aa1cfc1db24890e1e0ed96ea816702cc54a899686e7) (ReplayFast.packedGroup 6 0x5ee1fc817a836b05ac51c9619002e143ca2589b882d7288c1f9822f02d62fb468d81f282d705ac1118ca282d708bc1ed851307aa005c09f84fb1a7e06d436c816b17da0c3ca0c8423254e3eaa1edc01707b6017c1f9840913722d8c5b881f70ca600846bc959715fd10261f983db00be102433e80210cc2028c5198d9917fa142c73b94388813288c5f68d791a360fce5d789ed002e1f6c59143db87b632c465b816f0796005c59189ed26c6324c78683390212089c28494cf175d0f6e1ed8d7087db25fc3e843db9aee0f2c1ed816f006235e41f68f0d02121d4c3e387830a123a1c51143ed87b605bc0188d790cb60fb41f989a3142d0fce018801712fe4d8c6aa91dc87db05bc00b89b903ee25fc1ed83cb15fe00c4acb8d7887b735d4651801716c20f6c1f98a230cae07dc2048d7901460fb46bb93151e4d102632b81f7000e389c5cd43f387b6005c5b18a310cae049c8d3841687b70f6c1f987db045d0fce1ed801715fe2ebc5fd8c010cae0fca1fec16f1aed0fce4cc837514ed0fb628484c487b7274c00b89b913da28dc0038017137227b432b8a3123b2028a1ebc1f723cd0f56093812d142d07662e681d8879701cc6b941d983b2042211fc3cf047d0f1602f8d72875f11e48b4436386c60e8e0398ca682930524084436386c601cc1d18d8a8757005c5c443a382de23bc7418073234a0e8c51380170cba2d9426c8d7a874700d4253918a86c71974328925702de005c1b183a305e251321d1c6210716175c039865d113a1e2cb26873b0f821c948af83a305b255245b243a3890a17ec3d387850a1e17421b1c65119320e2c1b18073002e291c68d8b6887271c5438b91630e72251434143799672188ca91436781f615d498443638c46167a1a7cae70b8e2bba18dcac32ad64e6217ac653059b19ec38f91d70e4650dc1c596a502aa476a141c1270ec9001e32b80068013002417a8fbe84d727240978af4836319940d8816f0c224dbc13591a51bf509ae1d7861105065414a90946f042a09ac1f682cd07b506c60d8844f0635092e125833884fb1e4c13e41d386ee06c422781d30637583c1a741d38cca06a419c823b063634040e9431b875e05ba0d8c31706ee06c40b7831b002e0dfc3328393288a0d8c66d869286c705bc0d8831b002e0dfc3328393288a11620d8c31b06c605bc0d8807302de018411380170ca2298c59389bd168e23d417882f91b222da21b1c061044e19441bc83a306c619741b343a380c2089c452807317e10de60398061044e19441bc8bd517c50de60d8816e8057129c01543678672089c1a88363a7fa2742041d2fd02dd00c630080311d32020a1afc1ff0a390d3e43c9450869350ac3494331802e17ac231428d851a0f52197c30f17590b9e1bb813e85c30e64056968a85b7560416d408186fa0202166c275064218da10dd1330ad2421a0f3c12d0203118431f939681ab2d8c6d88ae10882315a02ac3e100a90206b3d83ab01aa00c401e891b204e0404265853f0a42132c00b939f18fe13cc0408edc8203541401e810101aa1b8490b80fb018e030c332891b075646ac5c0855703ce193c2d281090a421d3a0f3c31f0d690406332803d10fe18b408086910d1e079c170834f282a15720f1c41d082a3b4a06ac031002e24f4197837e81030b341b3403180625a14a8c92fd07de102c2b0968501aa1f9c173874301024bca018c0170ac200c499f872b027d00c6b4295190c025a142c39751267e169c10d80311b2235942388487050e30240f180ac8437157c2d34007800e086a180c0072c010b7600386a0857f033c059812313dd0ad610281c48567154c22e42598da20f3412c42ad8c5a2aca150d45704ce0a82010c6610cea0ab433e8021117a51ea156c67d0042107ca3d41e183be078496242a18cc222da130c6c509aa0a8a12ac3750d6902be33086750aea51ea009c013015d088e0f88a228043008400b8b750146088c6a883cf18020c3c11fc5052b8900861118d3f014614140104223844635d405185c91af2198433a80a3082235c465181fb0f6a0be436483751595088e3f78d7883e751f46bc40a39af207cc11180a31b4a33c44188d9b0cc2005c5ba8cb52bfa08fc6a840a39af207cc1118255014635dc33092010f9a328c6b88017069624d212ac017007a095467f8b3718f633dc32b893484ab58dc12a8cb7007a367400b8b7712fe08fc6a987eb2d8607fc11386492c5e1d9212ac03d002e480412a8b2316c62d4c0fd82b484ab195c01e920104aa350449a8c9484ab00f433a84fb036a573c2b68d70844709541308d75002e088c59b80a30f1a30da111c017044621bc4c94223853e088c630803d07f9088e259829f2e12089c19c8061044636644b2800529b213ec27f8d4d19ba0f5a14fc4b3089d098613082a084ab095414f82a1814612a403c8d9e853f0954130c2612a4233c2130c4a91216264a12ac3751aea07540b7423d96ea2b64b998d9e83e708f40f981a9047a07cc12a831b1af109562278d7283e735e40f98d76847b35e40f9823d1aed09067ea827f267e089c8b6423d9af208bc565823d048218440b7424180e205bc1208cb317fa0be4b9a825106624c04aa4424182de161c9b793a7120d08f64aa847b000908be00b8b6083e707cc1178ca3002e2d8433087cd1a7e198411f8d70845f))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c0278ca50a1a0132027c9eb009a143c19c8109002e013a026c017105e2c82002c9470009010e4f48bf0800b548425380b5002e00140108043009a129c0e38d8081731e4c15a404d894e24f41f1804d09f213ec02180b9089e35ec6538c5906ba2fc205cc0172a820f8c026835f09f1013649e804d016b113c02c404d826e0484021804c80b327949e3404d98ba4fec5b5404386ee129c00280430ab601346d180538f26033c102907c809b05bc021844f07c6001497e8c270f36279407687bf0e2e005c4f2877f0e79010e253804302de00141ad4043808601341f192fd1b11013602180171b120b4c3c980cf040a37440ff4043894e005c329859707c612a4021973b0d5a0a6414b835f02e601340d684ab061609f2021c3e30f5e194c2cb801706be05cc089804d00b205bc3c980cf040a41d40748746800b0014332858f07c64e04265941500860b3c098833f12ea00cc10e85bd0c3a126a021c16502de4e8400b851109f60f8c9c08793019e08140218d8100a61d0c2a080b9145900161f193812a42001405a81c31522005c2a241c387c600140b280b527421444a90816f0f260afc1028d8920ea416c074c59b082502d69d0851102ca00140b78793019e08141ba8402800b0df49d0952102ca144405a8005089e089205ac0b502da12a41bb83e3270204dca9081650242363c0e18c5d1b262fdc2fb80e88387372c0e88c72816b12a49d0851106ee0f8c9c081372a42059409084fb0d62132c3a1853f0a82124405a929f03a653440dd81c31de9074e002844f0ce2361c3df87bd0e2e458cab18b6726d62e220e8cb931b8a2bc405b8dc882cb0f8c00b8164838f2dac516823118b901be5b581271459010e1f1907509ae11942088f33087210b40218e5520ee130403740b78b0246dc38d870b062208b405b9460838711dc21c9566833f075c0de40a38212143c0f44083833e140c05080170386071c05183f50105071e14596c88147071c0e1801706fe02840cf81d302de5d442c380a302f607441ff82d7050e35920e8d751042a155cb7a922d05d1028e0e186670f26028400b816f0b0e5c1c041810909de074405141e982f6067c113801702122a0c6fc8b6883b3122408e41d3a30202820e8c40f0b6a123c9b741c3814205bc33381c325fa2e041fa83e12ea2148455541c38cce1e4c0e380a102de5d440e1819f01060f841fa81d115560ddc0e98fd5056e4f44846859883a7161c68083ff0aea05da0e8c2290141020e04180a0838f06a405041c3927a02820cfc339014105ee084850f0f5a05ae050933f02d35c6c2ff885719bd042e92e82a72ced028608581090142042c03c81090b961674a6c410b82162fc20a5c6010d1d04e64cd860282171974762810881db4d946c540a398d62ccc20c84251d690086651801716c2028c010810b0ace04e40a580ed02f5052e09c80a302f604e408581fb0042028c187865f0716052c3eb822704a235cc34f819e8273042c0fd81d9004208b48a4814b03e5042e05183c5021605a409c80a303b208b4010963f0212138c6a8848317bd05a609c81d9045a008405181692c7e068408484e306ee312c10f8d4e827306cc051410b83b20084116832502d206641bb8c5702720c4438a91630e42491c0858bfa82970c3c1c587188247142c08440218246028c6bc80211ae5048e02f80a281db03b41c586572c0d03b61c589611a8257e409687150e2e14c48b187392a6643e41d283a705b2071c24280ed0601028e0518d77024635e40f4816e824735dc091816f02960a940b480a30cfa070c6b9414b82d20df40918d7702de19f4051816903862b5a091c169014635dc0b7844f06fa0ddc6de40a387fa35dc00b814b02d632d46cf896916ea08cc56c823d024608b42e585671802028c8b783471c3657a417982f703a21214180416b82d635dc00b81d3164608cc53082f92c3218aa119c37d02d1074e6bb81d302d65ccc0ecc16906fa2b2a0e9c14b1ae505ae6bb814b0b8e2ff400b8b711966173400380a28297005c6bb8651029605ac591414b829630040a58d7702d208cc1368227052a074c0ec82651aed0a561368227029608cc6bc829505f22ce40f9c1f317350a566bb81a914ed09b619c8d768467005c57f414b9aee092cba881690352005c32e814b1af2028c0e98339044e08ec11985cd01ee4fcc530423382d235dc19c822716ea533c27d82fa829735dc00b838b04da2dd4199873b074e08cc0a58e1a84db0e2c6bb865d0352005c18a826d14c251ac3c583390e7217d41138294862b35dc0d4801705f2298419983390fc6089ca99862327e50a362c38339274e0d5497e823b085d08be116837084470f3425981088217197c1c88c2924a21a0c085834c83e70ddc0b441e58b0e4b7c1ff83b525f9070e2c3828c836b17d4b9f41a3879e04220b5c335175d05a61ed801702d204240b581a3094e018402783ca834705ac32881a307aa06d4ab98060836b05a41ed84a70211068e0b580171372116c5a9417b80be2ff20b5c16b07b605a4b1f810882d705a40518017147232dc5bb8d1b180505a60b58d77036a07cc09396190a1e01cc11181f129de37f4931866f03864d4c97882270f7e1f1c189831503ca1b9c36d81690d7e073c0bd81a284475864659823329dd07ce00b816b16ee586428783ed0cdd) (ReplayFast.packedGroup 6 0x141c05740df826e02a400b80df07ca05245b441378ee602a203cc1a90b9a04241bb828c8063044c00b803116d2199c57e8079009904d6125817704760ce2089c01700e22d92018c031022612cc0b54113836201c4018803d0ee60eaa018c1b100e200c425b83ab002e511c5b14031835200c2078ce8b24a603c2040c08102fd037e254817a816b196c745839327e500c60b78587006205ec9d380b481a3089c07b40bda7020082039c0bd0c9d01c6039837d00e1028629c802080e3034405080df00e21372076c7430041037e05081ed0de1034607680a10b2e037c08985c7069e034453e411381da1eec32d865d150103b621083168143165c14f80a081d3458c0d340df80e607b41bd852281a30bd46b48a9a816b4cfc1bb82e0815f2d0c4da815b14b902a60d8830880f306c40b7865116da0e2c9e28b2514bd00ee0f88127035500ae016844a8027475c33d94630e721ccc471400f98fa09dc17586028017003c005947d0a26005c173400f815e00d4005947d0a26005ca9891990a2e4b5c2ba8ab30cc2003c32580130e961b32009c017027e12342ba86930026043c1e181bb25b211dc25f4013802e0c0cae383c308ee3382007c1110c9e050400e83228017002c256802a8017002ca3e857515661234ac186610d2615ec28b8109002600d40108017005612bc007808724e6527cba38aa5256a0ddc0f083bf01a6088401d842302c204d2015c66128fa15d40058079005500ee01d80a90a520bf2054c1e31db500ee76784151dad003e0de800f01122a92015c3770ea1002e009866128fa15d43498ab3001612342bd85170212144c27d8035002e516491780a90076034c19e8015005602d406f80d11a8e00841868bf481bf2da4068c2f9005d02d612d85c90f42520201dc017002651f428988290076089c01a84fb004258d405a402ba8fa15d4559848d2b0619843498013002e12e401540b58eca4e5c52e403b802651f428980b52a0a00ea05ad47d002602a433085750d2648bc2bd8517021202bc06985c915a500ee00b803a815351f400986610aea1a4c559848d2b06145c00b821301f600ae01580de8077350c53195cd14f500ae1ca837e802751f400982450a26004c01a85170cc21d5c01580170dae4f2c1ba8322805715d4a3d85750026145c559848d058600ac1ba80e880575bd43308254802700ec182947d0076004c160802a8027034406d80128057145c28980a9005615d415684be8057554401540a98a2e0b8c33080df076e15540f086930dfe12fc1ca837d03ea02a4aa880170a2604fc78082b90a2e0424a2c80b504ce101c39b8113145603b42e494808227350c2e48a1c81db145c08484fb002e28ac076868081d300d433084772e520cc2054c27128b100ee330803b058a044c09b8ab3091a02a401d8661058a044c09b89170a26560c349803501d20e54b948260826f00d42aa82b2822751f433085750d26031c0648375072d03a606f89412bb100eea3e803b00f302bc03c40a78cc2005c1df403ba8fa12b41ba837d014e554401d81db040100ee00b85130a2e0424a4f84fb0cc209dc37e8c4f0b72406411080b501d200ec01a8927004103b601a802109920c346fa8bf317421e445cf40e99a86324c2e48e1e816b005c289813f01a501e628b857501ea190425f402f80f232ac475863500f232ac05a802f095a3292017c07919562eb432f867d002e2c8405a8091194e194c33d871f23922a4c3bc85f5075e46f401795e0816b013403c8cab016a068465440b58122329c64480ed1526005c590804d0cc602d474a93310e3e03a495b8c932bf22eb2076c451009a024465380791956322433180b5034232a4116832f270d02d61e883cd1926480408440a380f232ac0488ca701462a4c02681a10cc6467cb1f8ca9238e13ec08480e90502324a051c091194e01341168663233e58fc8e384fb192618643b54079802e2c840488ca700f204242e480a30f662a4a051c0790212028c6528091194e194c3db878306fa0f044f540a3809a01e40848017164202446538bad061e06cc11f8c9280f301e464484a7194a01e464480051926005c3aa8b2080f3013403c8ca52c7e04240488ca7079a172432980a280f30244653865300f204242e483cd01474cc465480b50d4901e603c8caf0122329c00b8b21009a51f428a80ec80f311440488ca70ca61a9403c8ca9016a042405180ed99260f441b740b58b92072a051c091194e578c3be804d0a2a044c5d694c502424e140108163232d01e632985810bee1dc40108bad0cbe573403c409180be013203cc13d19250136656804d194e005c0488b20809b028ca54866700f203b4644804d192659a4314404d8cce04dc0264091814652a40b78339044e3c346da8c92809b32b402680b5012232aa05accad0b8e19c405a87be826f013400b8b2106fa2a4c287810911d605bc2868ca50b86329c0768a4500e232bc0ea8caa8227145432b920328fa2eb465794c51a625782076c5c7089e12cc65540e988ca04242e585c9079a32b465580170342467c3bc83071cbe2c846548bad0bea182441b8581061e0dd4611839908f21a249c3827f044e0b141be949f2032183c10340b5802e4fa4590404f806a0082026c9eb0cce0134b3481b1195e4d943df8717192604a43b184e10c7e0ca4228404d93d6)) (q (ReplayFast.packedGroup 6 0x3cb728659279a11e43c491630f3e1774341825a820f041c09881b70d96054415340b9802a10d421983eb084e02e403d825d0b7e18b476a827a81730fa400282a907d6109c4ea80172a8200c425183d9086612cc21a8019002a0f1c01180e105422344770825d017200ca011c0232e3601c4155c58108621a940f9875f23bd0aa621a830704fa12cc1f5842713aa0f642198435002a30cc11b807b01c202e608680b8854f1e4c0e2423b8ca61a941b8875f03da02d423780ae821308ec08441738032037c00b81350cae0f1c1f787fb02e651b40bf42a18dea028214fc3e918bd092e03084f2847713bc2bd86cb205a4c4444480150af613bc365902d049600c4110823b095a00ac0a8423b8d9640b49d5823b00565bd40a7424b807a0fbc608423b88ea0f240de81d482131b2c084823b1d72050cb7d910e84771b2c084823b04965bec75a41098d963af414f911902125bec888429f8d963af429684ef02c23f0a14ccfe70a52404a0b3d1131d6e059c0af92b320f10a5e2438022852b122c987429184aa05aa084c41b0211092e20c8108848f1414084423b884a0422110c5c90211064e2928192832f14940cb40218a760082107c53d004107f629f802083971544010418d831a008203ec57900f90706005838681e70224079408180be02020bac1fd0dd600ea013c02702ea3d3c1538f5882eb05d42bb41a5a1de411c29490f282830f34084409b8442042204ac1fb005d022e188830f027d021e0a483110226091c9334035838e072c05a809b03a1006600c81a4804f428c7a282a921550066125860704760704332920100be00d400b8621011600640138087011a0054402814123d221947d88fdb1fc63eec00182ab041e02520e0c2f123c20e0400b81c10497478446d947a847751ec8f088db047600d4061967e8477264c0d2801705e212a48f083810542070612581c104750696303862e8297049c9fd4035806a002c25681e8806b002c01a814b00e100d633284650bae00d422f80210886002c01e8031096604241e68993002a391c89e414b8522180423280350cca052c34886af034907ce0f6822d03e509c66a08c9323ba020a10cc5411d5209c2026c7fb06fa550410c8ea90a82013411283d7015108668eb87e104e205ac02690f90461060e0c1802083ef07dc10c403180623622029c03100a50a36018840c80df00c403740d58062035203fc03100fd01d6018807481cb00c4072428780620f9a0c4c0310311091e0188246819f00c4067428180622e2a13cc031296d09c60188da284db00c46f6426b80623a3212bc03104ad0996018883484c300c4b48425b80625a3212ac0311a51092e0188880848b00c44bc423f8062256211ec03112a508ee01888fc847300c46a442338062364a118c03117ed08a60188c5c844b00c46c0421580622daa103c031185908060188cbe83ff00c466641f580622f620f9c031157107b60188b4c83d300c469341e58062323a0f1c0311a750786018892883b700c450841d7806229020eac03114a1074e01889a883a300c459641cb80622c5a0e3c031160d070e0188b5c837700c45db41b180622fa20d6c031158d06ae0188aec835300c457041a780622a720bfc03115e105ee0188cd082ef00c46e54173806234f20b7c03118e505ae0188d9682cb00c460e4163806235ba0adc031188905260188a8a828f00c4637413f80622e8a09ec03118a504de01888d2826b00c45c94113806229fa082c031183103de01889f481e300c44f140df80622952068c03115a902d60188a66815f00c44e140a9806228b2051c03113b9020e0188a1e80e300c46c74059806257d45c9403180b201c4051803106da020a051c36317e1024682a91330a5244aa03cd66d00410186265802080b300c4041837d00c201c402c84b306ee00c40b78071002e0184002807901222c4c5b480a304ea0eaa051c071002e298c32884de812300c4030851106ee028c0488020814700c403884cb270a0484af293fb173d0246018800500c201c41bb816f0cce194429287d5239e1e4cab188a10242089c4618eeb2c1e1914324864d099e13341f587bb07fe005484681052aea10ac13c4079802e01c459380a3191501861b68031806206a4030403180c202440308bb1088e089c0188a8300f219a2048c0b50cb600c4328835080f302d4ad98061015200f4018807917ea111c11393571d1501e60308447044e2d542c380b50cb602a401880170ca2173408483e500f202440f2827f015e1f54121916d06820be413540af888e089c19d93fd13290246057807900c2092c5c085cd0212355c05a80a9006256042a08447044e196c9fe95f724de0242057c07900c2111c1138031002e02ba03cc06116aa02d4054807906ee04d42a0865b2bee59f404840b580c202d419c8227150600c205ac1b1117502a603081b1015200c419d8bea815302a464940af90ce03c2054c77300c2161c32d803d0062194405480af02120ce41f292fd044e0f1c5f38a73179e03dc0ad8379139e0ddc5cb40af8cb601845f3833914e6173406840a9849600c432d803d06820e2c39687e32a6643e42fa85411faa4dbc13f91550672089c11d93f3016a08e462882db0abd018603881468063044c0d4803101be018411381370b0e02a432d80170ca21eeca288239078e) (q (ReplayFast.packedGroup 6 0x198c36591c7002a16ec2e082ed043a005c01a8677016206843108019240219d4316826306ee00cc46882a30dea0fec277837d0142119423a8023022e05f400140278182050c013400387320a3c43081a5000600dc01f8ec90286449a01fc19909ea04ac29490db1ece0b2404c4037a07a410c79082c90de5000e0018f7f1f9a3f1c7e48f9101263eda01ac037006a193a01bc3d91a3900d60198aab0236044428a80d7005611d40de401d801e198c00a85572df655d2000c001001e10cc8cf4001801e198c8e38001091600d4274801d0032062c46886f4803b003c01a84e90002122c33191c72bbe0eec987801d03f900d68cf800e80035bec0078663238e081401a800f0cc6471c000801e806b007436580ed0ba600d401b8143212214a481a40379c6a14a472e401dadf6003c33191c7000212ec232863b0776577c80c8f07003a0a540c881930206045408d810f0c9e15fc2c686cb003e2e1c6a285bf006a38a41ba836b06ca19dc09c803f0286038c1338036807f373472e8e5b1c32395c29383431fad00de0a18037004e3fcc05590831e720b540e786fa806b39840a19094803b003c33191c70002577c78396fb09760f74232863b0776406400d80150142463c0e4930d019203eca3e945908f613bc9d5801f006a063c081801c806b0634224401d802e1b141bf82c504c6007200fc9ef044202fa00ec157006a380c72e8e5b1ca2393c01f821100d100060078663238e00640d08fe111a200040fe861501410006b7d801b002a0074000801e806b050ca5a401f8322008cb774001801e198cb7d80172aea4eac8e380190d9606841028fe10c42406400a80d92166077c23283dd0066061c08d86c506fe0a943bc8307046a11e401a873121fa000416582ff0e261c4437b86bd246e02747a6401d801e198c8e38019055e19d436581a111a25beca2b8205002e13bc7f090190036005400e801f01b242cc1ee95750066013419083750d0a0a740c2404d837e0064310837f054a0e644f083070762069413190fd006a019c00082cb05fe02643878f6727be3daa01ace7f0286430a00fc00f0cc65bec00b801b002a007c449802395c6343200fc00f0cc6471c00c86750d965bec102801709de3f8480c801b002a48b418c864f0642007a00dc00f07d6198c8e383f109763f8400c90b300b64c340c588d101425bec00b805700a2006c377801f214a0ddc0cb401f832200744db802f145e274417a8a26803b532c0a1809e801f003c00e83eb07ea007a00ec02307d200743c98108804700740078035076a11c446882972e460fec4b88023096a01847418015009a152c2df8e41039603b45428b5b092d0136030825f04ba128454281cb01d900d601a80238062008c1108427078e0134018822113aa03840908017000a08ec018865303e60624a6280b528da02ba026c42707b210cc21a8015155609742df87931e8d00d6018802304420f642198435002a013401a8aaa809b007401880230442109c02689d51185013601880230442109c00b8433086a13b409d810f021a07f40908215002a1e4c0b381c500fa0a643d4815f209a445c88793fb0edd00d612e82370765008e0078232803b003c00e829f003f007c018401d884e0fac4ea800f053e00c42198427003a00149f183d907d610d43298015078e08940f48017042a00d4011804d00f613cc098825d046209dc6b48c3301a10136054946d080203443af91df00e23a0c1ba828c8047008c2794035878e4872011c015014207f437a810f0cca55d4019401d801e0a7c018801d003f0884119401d87b2036c00e814d09de016c3658489091a16fc00a825d155600d200ec6cb091212342df80db002a04cc00e83eb245a05648d9825d00f5007600784bb04ba0fc4172400f8172003c026801b00a2016c00e80cb01b612940a785210406056200ec04d2df6021c00e805100ba02e413e82670211007600b804d07ea550401883f1003e003c80c80b9003200548598249261a008c00f801b003a16c43bc83752dad008e00b83c700460184050843d0d4a08ec3af846903e50136045800f203202e400b83c72df6275402684b9007a00c4aa096ef259a2c34b8d807100a60dd415581fd01422b8c0794053ae3601c43828195015a07f2026d6fb13aa022c00790190172005c00c83c721664bd4986804d00a600c4aa096ef259a2c34b8d80a111ca01c4056c581002e0aac0bc843080a7006405c92f521660e84986800f015a028400c828702e611e412a930a809b006404580b921664c34b7d89d5002e0134018950502d208640078052809b005c1e385972dde4b34586971b014201c432982ab00320132045c00f002e00641e383ef08e2127c25680312a825c6c03885812df60a1c4ea86f5014210c40458375043206240b59571005d022e1468224806b08143c981c509de40b2007c0b906fa003c46883771d99003e00796fb010e0ddc01a40878b7e18b463e4035801e0144b7d8019050e5c6c038801506fa017400b8251006a191432485bb0c5a09f2007c0150172005c007825104ba155c0a88659020e0ed4b8d807106fa0ddc01ac0812a8200c42c0803501160cac0434151801e097405c8017002a02c4083c08107f6115c555400fadf6005404080b91dc216fc2fa862d06ee0df408386cb006201c42c08019078e) (ReplayFast.packedGroup 6 0xbd4089405d80ba00ba03ac04d02d500160178035015200140268075052200c432983d7044901d600b801b00ea0dd410a8061006258740684075809a05ac1148075071200ba03ac035000a00c4329802f015247741124005803a00d403a8004805711e40154075809a0dd40188075005d001600b804d00f600140bf407b800a069c10a803503a6346c0894005842a00d400d8005006208b425687b30eca088412b40758152052c0b782f5027d01be33d87330faa473c0cd91da80bb005c026805d03aa021c057405d8062194c02dc1f10cf61d043768e8100762da202cc02f01521a6c018404d809a006c00780050032005c018802f042a08a4119822100b203ac068827300e101661148017042a0df403793fa809f1484125404d802e0ddc118821500de5312024c6570429011e007816a806f06ac0f1809703a90096019818d0041008e03080228037016c00d8729004a00dc02d801b04f24fec1ba8146804b016c01b801b03aa1ca40d5817503fd006e00e8325006e006c1328098803700dc00e8657004a006c1ba867b0e3e013a00dc037004a00740238657003619ec9fe870d03a6454c13f81b52805009600e822700920284012801a809309ac00e83750036011c024812f0cae1edc3b4867b0e3e5abca6a91f90c7e056c1e3829300f9012600e8657013e19ec38f8047025e1edc3b4801b23f201241e380fd0062129c0d1404986ea00dc02e40478092089c023801d006e020c00d8375035a039c0264049803a4b0c0d84047803a0c9401b80830cae04f49fd87d50cf6473c39980750706066c9fc401b802e0854023802f00b600dc049801b003a1954038867b0e661c7c8eb87e100b201ec2fb804880f753540b740498caa19ec38f812f065a1a943d286ed00f60e241c681372d5e03bcba69721077a18f402485db075a02ec16e86e30e061c0431c934b227646f203dc65522d218e4b57405980e2037c07880e5071231541cd87dd0d0e05b421e807a803700dc054801706ea006c018821501ce034200dc0370126016c00d865523ae1f840b595330461006e00b80710bee016400d85850485024e0388163013a0dd404981ac813b04f400b8c93006e020ca53819d038500de1bb80368127058c6499645036100de04f847900b6027400e837d012600dc0518104806f016c00e809d013e0df411884790126195c003803702fd024e32b81ff0376024c0bd40a38356004e32b8012813f011c00e409d803a016c0a38047040e04fc003816e8127197c3e79169248e17d42fb8f1f1c3a01c202dc017042a028c00b805b0126518ca5387cf248e4fa439c8311003205ac08580d080b7027402d823901de02a2049c05b06de00641ba8093002e529c0b1826106fa09c2049c0a3002e529c00c809302c6070c05581ad06ea04f41be809e8157024c00b81c3007a00c402d822e8127005c04982148147005c0e88c9301270dbc02dc02f003a016c1be809300b50286018822d01a1024e0688377078e024c113822d0b5e00c2049d4630451016e04980a101560f1c06880170146085402d80a88157028401e803107a2068c049801704da02ac01e80310eca12b40f940ab895207b2051c01716c6075c0d4958727fa29e401840a18126005ca5381ad0106070c33d86ed0075024e00b94a700320dd410a809302c604f404fc19d0105024e1ba8229002e08549fd8017042a04bc135405d844a08a4054823902d621d4017405b825e07da027d25300b60cb2023c017012609b40238375015200bc21b80d0808f005c049826d008e013c02e813d19263804041409384720ddc02ecd2b0451011e11c812d04a60402011c05d0041003e0238093004600749f4873927f6003c01781fb1d0200fa023c0190466011c04f80710046005c112955100625504050804f08861f3c3ad876d0bea50f42a0852f02e209aa050c37d002e07b4011814b03b5011e04f807100460d5c00b80a1040206a402382f900622ad406a40a181a2028c027807100460a1432b840127d24cf42fe867b0e161e9439c83810e3e02848b985df03c20794222838505623a0411595008147005c0e8802306ae0a0405a87f9038d02862fa95b8808f2d8c12281a9008e02da04fc02306ae09d2011c023015202761bb8228812700641194023803a008c3ed811302ea06ea011c093002e008a04cd4c50375024e1be800e811b4c3c1a482ae804307f4abb802081170c940fa81f32585021e06f80a3000e03da03ec0fd006101ee2a0820e80d341cc758812502c205347de40678246082a02ec10f0e0a0ea40a2405b81e204bc09e4057842a00bc119828901a100d61188031007e007411680351d15014e04681fc809b4cfc018403f86fa034201bc17702f611e49e24035ac8e00c2015c0a306b204fa011c231298a085200ec0170429006e09a812f01bd003e00b806e8007003c02f800f0002006c00e86630d96471c00a96fb0006037406580db09161234a4c94f9245a0af44ba831901c200ac0c08475093e082446e837d061600da001c00f0002006c00e86630d96471c00a80030c9616342c882bd12ea03840158475006a008c916951d09863a7434280c906fa060c987803703020a6a01bd22d01c2471c1bb8397258a351409c802710c21cc456982210c46184c8444035857a05f40cf83188007003c000801b003a)))) (q (q (ReplayFast.packedGroup 6 0x130c13b80f5044e01cc23b801f13de00e44b1408b800a02640454093800a020400c800b004210ea008c2c5002202cc7a0906520e2083482e40918c965d5c73a4081808e0012014c09701350016009800500b20e644918479018a016421a8090800b001401484fb005e11e4105405780be005c054809a8087005c054403789ee01cc09883228053019432284f1000a159c1cc80a7000611e410d912e800b00140e68013005200dc40192af00ae019432284f100060572014c005039a004c02b8065006e1914957943f000610d40ae40058052028c0024029802e00bc02a80571b06010c5b14005805e360c5f796050052005c5b18d7f000a024c34193a90bea35f4040837d1af6293c566402987320164032864501c213c49578013000610d401440a989120efa053c48b261a101437a4091812213c2051c05700a9010e02e8055008601f427d87790bea01b432b95ad17dd010e02e807d000e028c5f7804303f645245cc837705062742051c657059902860158a1a80c7018c12395c481270c3c3f087e30fd21c5c392874106525aa4b5240918c8a019200ac2690029017e02f801480f3099c00a407184de0052034c02b1339004e02a92a700aa15ec03486ef00d2015428d80a12936538c02e83770146006494f801301fe330c07681b9002e11dc2f586b280270154a4d80a300324a7c049837700d2146c0a980a1002e001c02e84ef0772414c27483f1037247a41be81390d32004c0d78079023e412c038862d0006024400888608147015403480d6804f009c00840a180d2015404480d6813f57345f7406986ee005c003805500b20d2c27d81eb1e4e005c0348b631a56315a04ed3c514bd026630d8495287901a603480591a81025e017960b09d5024eb2d92dc8097012c6f48b2e806b00d44d7408d80ba55d2000c9350001002e00580008117029c000408983420002043c39f000102160e080008107062c0004081842e000203fc6fd000101f68e3800080f758fc00040759fc20002038d4f9000101bea3e800080d74adc00040698a2e0002032c6750001017e339800080bb198c000405b8cc2000202cc5150001015e289800080ab467c000405380562862027c02b139d01361c58afc809737acb35404999260e2c57d403f805626d201ac03516da00bc0f8803f0092000495b800b097600040058b6323022e1432990c8809300040058b63007e00bc10292b729f619840f8936104161df43c083810d564b1434895d30bea475c3128dd500060d9c08e809a808f57f4000403f806a00645b6403d96ca046457e4035800200d40d98b6329f612743c38741005e2b0c57e4035805e09340008035002e58fc5b1403780d6000201ac0010a2a24cc2a0854301da092c0b68121063500c65f5801716be0c3c407846080572f740008c93002e2d4468d94391a961c5c330800b28fa350427d856c804b000402f84b68047351c00c8d4a8043000433082d12ba5007612c86d4803702145b14015a8ae0002009c63100ca0af410e8e74801f1ad404692bb261d001e02f8000800b315c5b18a251bc6360a000c0012aa2005c01780310026000400a803d000a07b40f1800703e9001600d80310026000400a803d001e001401b809700f601fa00dc0310002005401e800f03a6075405782f90cae0074a0140058062000400a803d000a02d403d81aa800b000400a803d000a0be40108728800b004c0008015007a006c00280612692003c481805b1b9e189c7a140218cae016a00ac215000a004c00780150036013c32b867b0e3e00040908ab50659005600d806100560004b618f0d0fd6162c2c4824f13360094011400f8002003c99f8005001e006c0008061005600540c185730b5100560028013001e006c000806100aa0082007c01b0002246c00d800500c2004c007801504960ddc01a818300f207f424892a1037a012cb3380c7073a1e4c23c8068806b006c000800500c200ac6b24015803600140308015005702240294015803604c46b28000800b0344002802b0092085433d86ed002a006c0008081007602a2015c03100560852018c013008d00ae11980070461007600085f50bee0904038400581a2001410a86570d4a1aac8ab8232800b0014009800f000200f41488377042a0894054865707ad004e00d918100010016002801302fe052405a802b001d004e0028229003a04d40098164803b003c00e822900570c44000801b08c230fca3140058452000400d8389047e085402b865700de02040544001806a00bc03a8059071a0e3c01580310ca619ec38f8001000a013411e81e901a202a402e8017042a08b4ba6822f11ea0c9c1e9822305ee18fc1898291087e45f2015c01d005e00c41be807505ea01341ba86530cf61ccc0158001807e000425980310ca601d4017807d06ea020c11480cf1c4d020e1be807d81a200c400d80612c3a0072000c02f00ea000401a805d0356005c05a807b800e044a000c08300fa08941be801b007e0184a1f83d9078e230c03a802f06ea00140188023000201ea041c02f00ea00c41ba813f002e0bd410a407d86ea08a40178075071200bc163803080f7194c33d87cf0ade1ccc074403f80f6013423c8017042a0164002803103d20504018822f007d01ee00b8215006201ec1ba800501160504117407b809a0dd4017803102fe) (q (ReplayFast.packedGroup 5 0x6e5b6804d005d002e00580010036005c002837d164a000c1a591d7161e2db401789b70e72243200dc375001500460018d42801f000c00e400d858e2d8a005c017005e001457e8003001a002c002838b16a21c7452f400d800a00045b6400b8e5200160178005298a4fec00583771731002e90989d1007629d2002c37d000a53141ba8b990eb22742004c00317b90016a628bf9000301bc27d800500020024001810119250026001800b0012027c6a04001805e000c00b800b16a219540008b62800b000c006800b002e006c0178003002e00145a8400d800604b4649800b002e006c03784fb0013016c18e40058caa0002001c00300d6004402e807d001213dc03c80411d1d000e00680cd0022003c02e806b002e002400280030106007c1a982df09ee112418f862f030e193c1778e32803f01ac006805d00fa42ca006c05d00d6004400380650026002427b86cb001a5bbc0a7807e801b003c004801109ee0174365806500d6005c0ec80030026127c2588ae3245201fa001c01100ba01f4003800f00d6005c0098009000a0d5c25d83df08ca0dd41a982df09ee07641b98f4324d61b2c001800d2a8e112418f802d0c9e163414e802701663eac838905d1e8241a402286c306d10046035880300ba01f4007806509de004c035801700220474014401180ba0194277800506ea01ac00b800f051601f406589a525ae123424384530b7e11dc03c921680130014322807d00120ddc10240098c8a019402c801700fa01d4004800f03b200a2007c37700090026322806500b20054b154005800e00140238005002e002c0088b63012a005c0088b0f005e001400b80190022003c00a8071293e021400f8b03160a194c11087b51e824194004905c803f001400b800b00222d8c1c18066801f0014007801900160084261400f800a005c008800b16c6016c06180c70196003c1df8061003e13c40438057011a07ec01b8034803f001402d801f09de019200fc00500b6313c0098072802300e40408005002e016c1dc809300a20fec00986570032002c627806f293e01c410980f90eba022c00a84fb09d213bc06392d908f655d40488e750b7e0cdc00780330d0a15fc2fa82c5030605b4008801f012e026415d869d011e42840938345138d026656782211511025e00c82c50016016c04b8acf04422b7c18e8a9a812f0c4415d869d011e42841b08127068a2762049c00500b600e40098c4f00de01fe27780738006034a01cc081000a0064005805b2bbe003c01c8061017a01fc30f85b3022100e6002800b003202040498017011612ecaa380130136016cb9a80912c5616fc2fa861b0082) (ReplayFast.packedGroup 4 0x6e0018be4802b000c5f14013800629ca006c003172d001600180150016001401581a301dd00160008015002600bc0058089000a068c0064005800600640028a0b0142013c0a0830f00da4e1c2fa822d0ef201a200ac0030026002c0298015141a34dc03140158006014c005812f048e0402009c001095a000c28d8054801f001c5f8400d86de002e001801b005e002c5b18e37001a4d845ff877c801b000c017800b000200640128b5f00920032005c003000e006c0058013007e0054007974b00064e4c01f4015895a0002009c001095a0ddc001802f0002001c00d800f00320e641fb804b002642040f781f90112002c88f9123003a01dc86b805f008615d488e91210286120476081dd002a430200ec37d000200645b68003000e0d2c0178afd119226da00dc0070002006403d8b6d005e2d8c0fd803c800b000c0184001802e000c002801b025a00046a58003003600140968d470006007400d8005025a324c093801f02aa0024b5287250e760e9417c80030852285200fc003000a006c0968c93299a0076001801b000a04b4649838b000604b45ee401b95fa00045b6801b071600ba00dc003000a2da40178b510caa04a44db837d0139002e001824716a100160018017000a2d4432a8017000a00040058b6700362db4af3963916d1))) (q (ReplayFast.packedGroup 2 0x2c0068daf0eaa0042006c02f0016003400980a5001d004e002800700f635ea006c0070021001600b80070016001402a84fb03cd001600280010c42000c0008089001600bc32b801506fa0ddc00982cd045a006c10f800c8027002c32b82cd00250056017800b0cae0b3400a40038006008a00ec0031a81) (q (ReplayFast.packedGroup 1 0x5c005807b00aa13ec0f3801c80030014000801900f6000c6c1400d802e1d540054003802e002c00086210eaa000a003c017000e0014000801900f6) (ReplayFast.packedGroup 0 0xc00b802f0002002c0038653059a0022001c00d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33610 : (runProg 6 (evenMask 217) (s33610,get4 s33610 0) p33610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h115 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s33610 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4082,(R Z7205 u28 28),(R u1 Z3 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z4996,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1764,(R Z5485 u91 91),Z1764,Z1764⟩,⟨Z2853,Z6732,Z2853,Z2853⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4308,Z7453,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R Z5221 u91 91),Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R Z5595 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6810,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4468 u96 96),(R Z7735 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1207 u20 20),(R Z5320 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u12 Z2255 12),Z5687,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3519,Z6895,Z3519,Z3519⟩⟩,⟨⟨Z631,Z4688,Z631,Z631⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R (R Z5800 u43 43) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3761,Z7046,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4196 u91 91),(R Z7270 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5020,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z5511 u96 96),Z1833,Z1833⟩,⟨Z2878,Z6753,Z2878,Z2878⟩⟩,⟨⟨Z272,(R Z4345 u91 91),Z7503,Z272⟩,⟨Z1074,Z5248,Z1074,Z1074⟩,⟨(R u104 Z2061 104),(R Z5616 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩,⟨⟨Z440,Z4528,Z7773,Z440⟩,⟨(R u121 Z1280 121),(R (R (R Z5343 u43 43) u96 96) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5716,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3572,Z6923,Z3572,Z3572⟩⟩,⟨⟨Z663,Z4930,Z663,Z663⟩,⟨(R Z1605 u91 91),(R Z5428 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2585 u54 54),Z5826,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3803,Z7073,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4241,Z7332,(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5040,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,Z5531,Z1876,Z1876⟩,⟨(R (R u57 Z2948 57) u61 61),Z6770,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4387 u43 43) u107 107),Z7597,(R u7 Z317 7)⟩,⟨(R u94 Z1116 94),Z5271,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u104 Z2080 104),(R Z5637 u96 96),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3376,Z6848,Z3376,Z3376⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4594 u43 43) u107 107),(R Z7815 u116 116),(R Z490 u76 76)⟩,⟨(R Z1338 u122 122),Z5362,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2401,(R (R Z5754 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3619,(R Z6944 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),Z4949,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5446 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u115 Z2663 115) u116 116),Z5860,(R (R u115 Z2663 115) u116 116),(R (R u115 Z2663 115) u116 116)⟩,⟨Z3860,(R Z7133 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,Z4272,(R Z7413 u28 28),Z88⟩,⟨(R u84 Z997 84),Z5200,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1922,Z5560,Z1922,Z1922⟩,⟨(R u121 Z3045 121),Z6790,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,(R Z4428 u96 96),Z7660,Z334⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u46 46),Z5666,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3445,Z6870,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z557 12),Z4621,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5382 u43 43) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2451,Z5776,Z2451,Z2451⟩,⟨Z3677,(R (R Z6999 u28 28) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z746 71),(R Z4966 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5466 u91 91),Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z6714,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,(R Z7170 u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4088 u43 43) u107 107),Z7232,(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z5001,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z5490 u91 91),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R u115 Z2857 115),Z6739,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u91 91),Z7460,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,Z5232,Z1041,Z1041⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R (R Z5599 u43 43) u96 96) u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3254,Z6815,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4480 u43 43) u107 107),(R Z7744 u28 28),(R u1 Z396 1)⟩,⟨(R u84 Z1227 84),(R Z5326 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,Z5694,Z2259,Z2259⟩,⟨Z3530,Z6900,Z3530,Z3530⟩⟩,⟨⟨Z638,Z4716,Z638,Z638⟩,⟨Z1557,Z5407,Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R (R Z5805 u43 43) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3775,(R Z7051 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4204 u96 96),Z7287,(R u65 Z29 65)⟩,⟨Z869,(R (R Z5025 u43 43) u107 107),Z869,Z869⟩,⟨Z1846,(R Z5515 u96 96),Z1846,Z1846⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6757,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z291,(R Z4359 u91 91),Z7513,Z291⟩,⟨Z1079,Z5252,Z1079,Z1079⟩,⟨(R u104 Z2068 104),(R (R (R Z5621 u43 43) u96 96) u107 107),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3333,Z6835,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z453 12),Z4545,(R Z7780 u116 116),(R u12 Z453 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5348 u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,Z5732,Z2310,Z2310⟩,⟨Z3589,(R Z6930 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4935,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5432 u91 91) u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5839,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3823,Z7079,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4251,Z7347,(R u1 Z45 1)⟩,⟨(R u84 Z905 84),Z5045,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,(R (R Z5542 u43 43) u107 107),Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6775,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4400,Z7627,(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5276,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z5648 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z6853,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4606 u43 43) u107 107),Z7827,(R u12 Z499 12)⟩,⟨(R Z1362 u28 28),Z5369,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2424 u43 43),(R (R Z5759 u43 43) u107 107),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3642,(R Z6957 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4953 u91 91) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R Z5451 u91 91),Z1718,Z1718⟩,⟨Z2678,Z5871,Z2678,Z2678⟩,⟨Z3864,Z7139,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4279 u43 43) u107 107),(R Z7432 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z5207,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5575,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3079,(R Z6796 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4435 u43 43) u96 96) u107 107),(R Z7693 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R (R Z5672 u43 43) u107 107),Z2164,Z2164⟩,⟨Z3454,(R Z6881 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4637,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u94 Z1479 94),(R (R Z5387 u43 43) u107 107),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2461,Z5785,Z2461,Z2461⟩,⟨Z3713,Z7005,Z3713,Z3713⟩⟩,⟨⟨Z754,(R Z4981 u96 96),Z754,Z754⟩,⟨Z1752,(R Z5471 u91 91),Z1752,Z1752⟩,⟨Z2764,Z6719,Z2764,Z2764⟩,⟨Z3886,Z7179,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4108,(R Z7253 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5495 u91 91),Z1818,Z1818⟩,⟨(R u115 Z2862 115),Z6744,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨Z261,(R Z4330 u91 91),Z7468,Z261⟩,⟨Z1053,(R Z5237 u96 96),Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z5607 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6820,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4492,(R (R Z7752 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5333,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2279,Z5702,Z2279,Z2279⟩,⟨Z3546,Z6906,Z3546,Z3546⟩⟩,⟨⟨Z647,Z4732,Z647,Z647⟩,⟨Z1566,Z5416,Z1566,Z1566⟩,⟨(R u121 (R u115 Z2548 115) 121),(R (R Z5813 u43 43) u107 107),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3782,Z7059,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4218 u43 43) u107 107),(R Z7297 u28 28),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z5029,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1853,Z5521,Z1853,Z1853⟩,⟨(R u57 Z2933 57),(R Z6762 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z297,(R Z4367 u91 91),(R Z7522 u28 28),Z297⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5259 u43 43) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2072 104),(R Z5625 u96 96),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3341,(R Z6839 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z473,(R (R Z4556 u43 43) u107 107),Z7793,Z473⟩,⟨Z1317,Z5352,Z1317,Z1317⟩,⟨Z2332,Z5739,Z2332,Z2332⟩,⟨Z3595,Z6934,Z3595,Z3595⟩⟩,⟨⟨Z683,Z4940,Z683,Z683⟩,⟨(R u1 Z1677 1),(R (R Z5436 u91 91) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u115 Z2651 115),Z5848,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3829,(R Z7093 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4259,Z7364,(R u65 Z65 65)⟩,⟨Z917,Z5054,Z917,Z917⟩,⟨Z1902,Z5548,Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6781,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4412,(R Z7641 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5281 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5652 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,Z6859,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4612 u43 43) u107 107),(R Z7838 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1366 u28 28),(R (R Z5373 u43 43) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2431,Z5765,Z2431,Z2431⟩,⟨Z3649,Z6976,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1729,Z1729⟩,⟨(R (R Z2689 u20 20) u51 51),(R Z6309 u28 28),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3874,Z7152,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4285,(R Z7442 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5211 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1951 104),Z5585,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6802,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4443 u96 96),Z7701,(R u71 Z362 71)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5677 u43 43) u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3491,Z6887,Z3491,Z3491⟩⟩,⟨⟨Z609,Z4652,Z609,Z609⟩,⟨(R Z1499 u125 125),Z5391,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z5789 u43 43) u107 107),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3738,(R Z7025 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u12 Z770 12),(R Z4987 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1756,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1756,Z1756⟩,⟨(R (R Z2770 u118 118) u125 125),Z6723,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4058,Z7193,Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4120,Z7262,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5506 u91 91),Z1826,Z1826⟩,⟨Z2866,Z6749,Z2866,Z2866⟩⟩,⟨⟨Z268,(R (R (R Z4335 u43 43) u91 91) u107 107),Z7475,Z268⟩,⟨Z1067,(R Z5243 u96 96),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z5611 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z6826,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),Z4510,(R (R Z7764 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u107 107),Z5707,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3566,Z6919,Z3566,Z3566⟩⟩,⟨⟨Z652,Z4925,Z652,Z652⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5422 u43 43) u91 91) u107 107),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2564,Z5817,Z2564,Z2564⟩,⟨Z3795,Z7069,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z7303,(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z5034,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1862 104),Z5525,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2941 57),Z6766,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4376,Z7536,(R u7 Z310 7)⟩,⟨(R u94 Z1104 94),Z5266,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u104 Z2076 104),(R Z5632 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3359,(R Z6844 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z486,Z4576,Z7799,Z486⟩,⟨(R u94 Z1325 94),Z5356,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5748,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3615,Z6939,Z3615,Z3615⟩⟩,⟨⟨(R u94 Z692 94),Z4944,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1695 65),(R (R Z5442 u91 91) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u115 Z2658 115),Z5852,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3835,Z7112,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4265,Z7398,(R u65 Z69 65)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z5195 u96 96),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1914,(R (R Z5553 u43 43) u107 107),Z1914,Z1914⟩,⟨Z3018,Z6785,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),Z4420,Z7653,(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5289,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z5662,Z2140,Z2140⟩,⟨Z3433,Z6865,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4616 u43 43) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1461,Z5378,Z1461,Z1461⟩,⟨Z2443,Z5771,Z2443,Z2443⟩,⟨Z3666,Z6985,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z739 71),(R Z4962 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R Z5462 u91 91),Z1740,Z1740⟩,⟨Z2735,Z6497,Z2735,Z2735⟩,⟨Z3878,Z7159,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4300,(R Z7447 u28 28),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5215 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,(R (R (R Z5589 u43 43) u96 96) u107 107),Z1977,Z1977⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6806,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4456 u96 96),Z7714,(R u71 Z366 71)⟩,⟨Z1197,(R Z5316 u91 91),Z1197,Z1197⟩,⟨(R (R Z2188 u110 110) u122 122),Z5681,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3503,(R Z6891 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z623,Z4665,Z623,Z623⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5396,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u104 Z2489 104),(R (R Z5795 u43 43) u107 107),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3754,Z7041,Z3754,Z3754⟩⟩,⟨⟨(R u12 Z775 12),Z4992,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1760,(R (R (R Z5480 u43 43) u91 91) u107 107),Z1760,Z1760⟩,⟨Z2839,Z6728,Z2839,Z2839⟩,⟨(R Z4072 u96 96),Z7199,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,(R Z7217 u28 28),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z4998,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1788 u51 51),(R Z5486 u91 91),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2854,Z6733,Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4311,Z7454,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,(R Z5222 u96 96),Z1028,Z1028⟩,⟨(R u7 Z1996 7),(R Z5596 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6811,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z387,Z4474,(R Z7737 u28 28),Z387⟩,⟨(R u84 Z1215 84),(R Z5321 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2256,Z5690,Z2256,Z2256⟩,⟨Z3524,Z6897,Z3524,Z3524⟩⟩,⟨⟨Z632,Z4691,Z632,Z632⟩,⟨Z1554,Z5404,Z1554,Z1554⟩,⟨(R u57 Z2515 57),(R (R Z5801 u43 43) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3762,Z7047,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4199,Z7274,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z5021 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R (R Z5512 u43 43) u96 96) u107 107),Z1834,Z1834⟩,⟨Z2885,(R Z6754 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z284,(R Z4347 u91 91),Z7505,Z284⟩,⟨Z1075,(R (R Z5249 u43 43) u107 107),Z1075,Z1075⟩,⟨(R u104 Z2062 104),(R (R (R Z5617 u43 43) u96 96) u107 107),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3326,Z6831,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z443 12),Z4532,(R Z7774 u116 116),(R u12 Z443 12)⟩,⟨(R Z1282 u91 91),(R Z5344 u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2294 u76 76),(R (R Z5718 u43 43) u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3574,Z6925,Z3574,Z3574⟩⟩,⟨⟨(R Z673 u30 30),Z4931,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1614,(R Z5429 u91 91),Z1614,Z1614⟩,⟨(R Z2586 u54 54),Z5833,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3805,Z7075,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4243,Z7334,(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5041,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z5532,Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6771,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4388 u43 43) u107 107),Z7598,(R u71 Z318 71)⟩,⟨(R u94 Z1119 94),Z5273,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z2081 104),(R Z5640 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3378,Z6849,Z3378,Z3378⟩⟩,⟨⟨Z491,(R (R Z4596 u43 43) u107 107),Z7819,Z491⟩,⟨Z1353,Z5363,Z1353,Z1353⟩,⟨Z2404,(R (R Z5755 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3620,Z6950,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),Z4950,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5447 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u115 Z2664 115) u116 116),Z5861,(R (R u115 Z2664 115) u116 116),(R (R u115 Z2664 115) u116 116)⟩,⟨Z3861,(R (R Z7135 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4274,Z7419,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z5202,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1923,Z5570,Z1923,Z1923⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z6791 u116 116),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4430 u96 96),Z7672,(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5297,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,Z5669,Z2160,Z2160⟩,⟨Z3446,Z6871,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z559 12),Z4624,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u94 Z1475 94),(R (R Z5383 u43 43) u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2452 u107 107),Z5777,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3708,Z7001,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z748 71),Z4977,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R Z5467 u91 91),Z1749,Z1749⟩,⟨Z2757,Z6715,Z2757,Z2757⟩,⟨Z3883,(R Z7172 u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4092,Z7239,(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5002,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u115 Z1794 115),(R Z5491 u91 91),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u115 Z2858 115),Z6740,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4319 u91 91) u96 96),Z7461,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5602 u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3256,(R Z6816 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z398 1),Z4484,(R (R Z7746 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R Z5327 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u12 Z2260 12),Z5695,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3531,Z6902,Z3531,Z3531⟩⟩,⟨⟨Z641,Z4719,Z641,Z641⟩,⟨Z1560,Z5413,Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R (R Z5806 u43 43) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z7053,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4207,(R Z7288 u116 116),(R u65 Z30 65)⟩,⟨Z881,(R (R Z5026 u43 43) u107 107),Z881,Z881⟩,⟨Z1848,(R Z5518 u96 96),Z1848,Z1848⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6758,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z294,(R Z4360 u91 91),Z7515,Z294⟩,⟨Z1082,Z5255,Z1082,Z1082⟩,⟨(R u104 Z2069 104),(R (R (R Z5622 u43 43) u96 96) u107 107),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3335,Z6836,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z454 12),Z4548,(R Z7785 u116 116),(R u12 Z454 12)⟩,⟨(R Z1312 u28 28),(R Z5349 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5734,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3591,Z6931,Z3591,Z3591⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4936,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5433 u91 91) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5840,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3824,(R Z7080 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4254 u91 91),(R Z7355 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z5046,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1895,Z5543,Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6776,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4408,(R Z7628 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5277 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5649 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,(R Z6854 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4607 u43 43) u107 107),(R Z7828 u116 116),(R Z519 u43 43)⟩,⟨(R Z1363 u28 28),Z5370,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2427 u43 43),(R (R Z5760 u43 43) u107 107),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3644,Z6962,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4954 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5452 u91 91),Z1723,Z1723⟩,⟨Z2680,Z5872,Z2680,Z2680⟩,⟨Z3866,Z7141,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4280 u43 43) u107 107),Z7435,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5208 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5576,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z3092 u64 64),Z6797,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4436 u43 43) u96 96) u107 107),(R (R Z7695 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5309,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R (R Z5673 u43 43) u107 107),Z2166,Z2166⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4640,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u94 Z1481 94),(R (R Z5388 u43 43) u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5786,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3715,Z7006,Z3715,Z3715⟩⟩,⟨⟨Z758,(R (R (R Z4982 u43 43) u96 96) u107 107),Z758,Z758⟩,⟨Z1753,(R Z5472 u91 91),Z1753,Z1753⟩,⟨(R (R Z2766 u118 118) u125 125),Z6720,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3962,Z7185,Z3962,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4112,(R Z7254 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5011,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5497 u91 91),Z1820,Z1820⟩,⟨(R u115 Z2863 115),Z6745,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z262,(R Z4332 u91 91),Z7470,Z262⟩,⟨Z1058,(R (R (R Z5238 u43 43) u96 96) u107 107),Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R (R (R Z5608 u43 43) u96 96) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6822,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4502,(R Z7755 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5334,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2280,Z5703,Z2280,Z2280⟩,⟨Z3547,Z6910,Z3547,Z3547⟩⟩,⟨⟨Z649,Z4921,Z649,Z649⟩,⟨Z1594,Z5417,Z1594,Z1594⟩,⟨(R u121 Z2550 121),(R (R Z5814 u43 43) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3783,Z7061,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4219 u43 43) u107 107),Z7298,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z5030,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1855 104),Z5522,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2935 57),Z6763,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z298,(R Z4368 u91 91),(R Z7527 u28 28),Z298⟩,⟨(R (R Z1101 u30 30) u54 54),Z5261,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2073 104),(R Z5626 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3351,(R Z6840 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z476,Z4558,(R Z7794 u116 116),Z476⟩,⟨(R u94 Z1319 94),Z5353,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2334,Z5740,Z2334,Z2334⟩,⟨Z3596,(R Z6936 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u94 Z684 94),Z4941,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1689 65),(R (R Z5437 u91 91) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2652 115),Z5849,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3830,(R Z7105 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,Z7367,(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z5055,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1903,Z5549,Z1903,Z1903⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6782,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4413,(R Z7648 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R (R Z5282 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R (R Z5654 u43 43) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,Z6860,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4613 u43 43) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z1435 84),Z5374,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2435,Z5766,Z2435,Z2435⟩,⟨Z3651,Z6979,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z4958 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,(R Z5458 u91 91),Z1731,Z1731⟩,⟨(R (R Z2690 u20 20) u51 51),Z6313,(R (R Z2690 u20 20) u51 51),(R (R Z2690 u20 20) u51 51)⟩,⟨Z3875,Z7154,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,Z4287,(R Z7444 u28 28),Z141⟩,⟨(R u84 Z1017 84),(R Z5212 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1954 104),Z5586,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3107,Z6803,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z363 71),(R Z4447 u96 96),Z7702,(R u71 Z363 71)⟩,⟨Z1184,(R Z5313 u91 91),Z1184,Z1184⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5678 u43 43) u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3498,Z6888,Z3498,Z3498⟩⟩,⟨⟨Z615,Z4659,Z615,Z615⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5393,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5790 u43 43) u107 107),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3739,(R Z7032 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u12 Z771 12),(R Z4988 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1757,(R (R (R Z5477 u43 43) u91 91) u107 107),Z1757,Z1757⟩,⟨(R Z2771 u125 125),Z6724,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4060,Z7195,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R Z7263 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5017,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z5507 u91 91),Z1827,Z1827⟩,⟨(R u115 Z2868 115),Z6750,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨Z269,(R (R (R Z4336 u43 43) u91 91) u107 107),Z7483,Z269⟩,⟨Z1070,(R Z5244 u96 96),Z1070,Z1070⟩,⟨(R u104 Z2057 104),(R Z5613 u96 96),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3319,(R Z6827 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4512,(R Z7765 u28 28),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5340 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5711,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3568,Z6920,Z3568,Z3568⟩⟩,⟨⟨Z653,Z4926,Z653,Z653⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5423 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2576,Z5820,Z2576,Z2576⟩,⟨Z3799,Z7070,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,Z7304,(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5036,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1868 u116 116),Z5526,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4380,Z7539,(R u7 Z312 7)⟩,⟨(R u94 Z1107 94),Z5267,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u104 Z2077 104),(R Z5634 u96 96),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3372,(R Z6845 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z487 u76 76),Z4584,(R Z7801 u116 116),(R Z487 u76 76)⟩,⟨(R u94 Z1326 94),Z5357,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5750,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3616,Z6940,Z3616,Z3616⟩⟩,⟨⟨(R u94 Z695 94),Z4945,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1698 65),(R Z5443 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u115 Z2660 115) u116 116),Z5857,(R (R u115 Z2660 115) u116 116),(R (R u115 Z2660 115) u116 116)⟩,⟨Z3854,(R Z7116 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4266,(R Z7401 u28 28),(R u65 Z70 65)⟩,⟨(R Z943 u51 51),Z5196,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1919,(R (R Z5556 u43 43) u107 107),Z1919,Z1919⟩,⟨(R u57 Z3019 57),Z6786,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4422 u96 96),Z7654,(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R (R Z5663 u43 43) u107 107),Z2145,Z2145⟩,⟨Z3437,Z6866,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4618 u43 43) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5379,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2448 u107 107),Z5772,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3668,(R Z6990 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z740 71),(R Z4963 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R Z5463 u91 91),Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),Z6577,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3879,(R Z7161 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4301,(R Z7449 u28 28),(R Z189 u76 76)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5216 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5590 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6807,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4460 u96 96),Z7717,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1202,(R Z5317 u91 91),Z1202,Z1202⟩,⟨Z2242,Z5683,Z2242,Z2242⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5397,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u104 Z2498 104),(R (R Z5796 u43 43) u107 107),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3756,Z7042,Z3756,Z3756⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4993 u43 43) u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1761,(R Z5481 u91 91),Z1761,Z1761⟩,⟨(R Z2848 u51 51),(R Z6729 u116 116),(R Z2848 u51 51),(R Z2848 u51 51)⟩,⟨Z4074,(R Z7200 u116 116),Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4086 u43 43) u107 107),Z7223,(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4999,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R Z1789 u43 43) u51 51),(R Z5487 u91 91),(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨Z2855,Z6737,Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4312,Z7457,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5223,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5597 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6812,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4476,(R Z7738 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5324 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u12 Z2257 12),Z5691,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3525,Z6898,Z3525,Z3525⟩⟩,⟨⟨Z635,Z4711,Z635,Z635⟩,⟨Z1555,Z5405,Z1555,Z1555⟩,⟨(R u121 (R u115 Z2535 115) 121),(R (R Z5803 u43 43) u107 107),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3763,Z7049,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4200,Z7275,(R u65 Z27 65)⟩,⟨Z859,(R (R Z5022 u43 43) u107 107),Z859,Z859⟩,⟨Z1838,(R Z5513 u96 96),Z1838,Z1838⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6755,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z288,(R Z4348 u91 91),Z7506,Z288⟩,⟨Z1076,Z5250,Z1076,Z1076⟩,⟨(R u104 Z2064 104),(R (R (R Z5618 u43 43) u96 96) u107 107),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3327,Z6832,Z3327,Z3327⟩⟩,⟨⟨Z446,Z4540,Z7778,Z446⟩,⟨Z1288,(R Z5345 u96 96),Z1288,Z1288⟩,⟨Z2295,(R (R Z5722 u43 43) u107 107),Z2295,Z2295⟩,⟨Z3575,Z6926,Z3575,Z3575⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4933,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5430 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z5835,Z2596,Z2596⟩,⟨Z3806,Z7076,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4244,Z7337,(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z5043,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z5540,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6772,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4392,Z7601,(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z5274,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2082 104),(R Z5641 u96 96),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3382,Z6850,Z3382,Z3382⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4598 u43 43) u107 107),Z7820,(R Z492 u76 76)⟩,⟨Z1358,(R (R Z5364 u43 43) u107 107),Z1358,Z1358⟩,⟨Z2415,(R (R Z5757 u43 43) u107 107),Z2415,Z2415⟩,⟨Z3633,Z6952,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),Z4951,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z5448 u91 91),Z1706,Z1706⟩,⟨(R u115 Z2665 115),Z5862,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3862,Z7137,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4276,(R Z7421 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z5204,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u121 (R u115 Z3055 115) 121),Z6794,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4432 u96 96),(R Z7688 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),Z5670,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3447,Z6878,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z561 12),Z4628,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u94 Z1476 94),(R (R Z5384 u43 43) u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2453 u107 107),Z5778,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3710,Z7002,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z749 71),Z4978,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z5469 u91 91),Z1750,Z1750⟩,⟨Z2758,Z6716,Z2758,Z2758⟩,⟨Z3884,Z7173,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4096,(R Z7248 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z5006,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u115 Z1797 115),(R Z5492 u91 91),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2859,Z6741,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4320 u91 91) u96 96),Z7465,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5234,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5604 u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3257,Z6818,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),Z4486,(R Z7748 u28 28),(R u65 Z415 65)⟩,⟨Z1235,Z5328,Z1235,Z1235⟩,⟨(R u12 Z2261 12),Z5696,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3534,Z6903,Z3534,Z3534⟩⟩,⟨⟨Z644,Z4724,Z644,Z644⟩,⟨Z1562,Z5414,Z1562,Z1562⟩,⟨(R u121 (R u115 Z2544 115) 121),(R (R Z5811 u43 43) u107 107),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3778,Z7056,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R Z7290 u116 116),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5027 u43 43) u107 107),Z882,Z882⟩,⟨(R u104 Z1849 104),(R Z5519 u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u104 Z2914 104),Z6760,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z295,(R Z4364 u91 91),Z7516,Z295⟩,⟨Z1088,Z5256,Z1088,Z1088⟩,⟨(R u104 Z2070 104),(R (R (R Z5623 u43 43) u96 96) u107 107),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3337,(R Z6837 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4554 u43 43) u107 107),Z7791,(R u12 Z456 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5350 u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5735,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3593,Z6932,Z3593,Z3593⟩⟩,⟨⟨Z679,(R Z4937 u91 91),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5434 u43 43) u91 91) u96 96) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5841,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3825,Z7083,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4255 u91 91),(R Z7358 u28 28),(R u65 Z63 65)⟩,⟨Z910,Z5052,Z910,Z910⟩,⟨Z1897,Z5544,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z6777 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4409,Z7634,(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R (R Z5278 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z5650 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4610 u43 43) u107 107),(R Z7830 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1364 u28 28),Z5371,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,Z5762,Z2429,Z2429⟩,⟨Z3645,Z6973,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z4955 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5453 u91 91),Z1724,Z1724⟩,⟨Z2683,Z5969,Z2683,Z2683⟩,⟨Z3868,Z7142,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4282,Z7436,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5209 u91 91) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5582,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6799,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4439 u96 96),Z7698,(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R (R Z5674 u43 43) u107 107),Z2171,Z2171⟩,⟨Z3458,Z6885,Z3458,Z3458⟩⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨Z1485,(R (R Z5389 u43 43) u107 107),Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),Z5787,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3733,(R Z7007 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z761,(R Z4983 u96 96),Z761,Z761⟩,⟨Z1754,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1754,Z1754⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6721 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3966,Z7191,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R (R Z7255 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5012 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5498 u91 91),Z1821,Z1821⟩,⟨(R u115 Z2864 115),(R Z6746 u116 116),(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z265,(R (R (R Z4333 u43 43) u91 91) u107 107),Z7471,Z265⟩,⟨Z1060,(R Z5240 u96 96),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z5609 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6823,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4506,(R (R Z7757 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5337,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2282,Z5705,Z2282,Z2282⟩,⟨Z3563,(R Z6915 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z650,(R Z4922 u91 91),Z650,Z650⟩,⟨Z1595,(R Z5419 u91 91),Z1595,Z1595⟩,⟨(R u121 Z2551 121),(R (R Z5815 u43 43) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3793,Z7062,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4220 u43 43) u107 107),Z7300,Z35⟩,⟨(R Z888 u20 20),Z5032,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1857 104),(R (R Z5523 u43 43) u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2939 57),Z6764,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4371 u96 96),Z7531,(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5262,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z2074 104),(R Z5629 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3352,(R Z6841 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z484,Z4562,(R Z7796 u116 116),Z484⟩,⟨(R u94 Z1320 94),(R (R Z5354 u43 43) u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2336,Z5741,Z2336,Z2336⟩,⟨Z3613,Z6937,Z3613,Z3613⟩⟩,⟨⟨(R u94 Z686 94),Z4942,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1692 65),(R (R Z5440 u91 91) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2656 115),Z5850,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3832,Z7107,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u96 96),(R Z7368 u116 116),(R u65 Z67 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5056,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1905,Z5550,Z1905,Z1905⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6783 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4416,(R (R Z7650 u28 28) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R Z5283 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z5657,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3427,(R Z6861 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4614 u43 43) u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5375,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2437,Z5767,Z2437,Z2437⟩,⟨Z3661,(R Z6980 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),(R Z4959 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1734,(R Z5460 u91 91),Z1734,Z1734⟩,⟨(R (R Z2691 u20 20) u51 51),Z6333,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3876,Z7155,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4288,(R Z7445 u28 28),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5213 u43 43) u91 91) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1963 104),(R Z5587 u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6804 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4448 u96 96),(R Z7703 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1191,(R (R Z5314 u91 91) u96 96),Z1191,Z1191⟩,⟨(R Z2186 u122 122),(R (R Z5679 u43 43) u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3500,Z6889,Z3500,Z3500⟩⟩,⟨⟨Z620,Z4660,Z620,Z620⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5394,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u104 Z2485 104),(R (R Z5793 u43 43) u107 107),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3750,Z7037,Z3750,Z3750⟩⟩,⟨⟨Z772,(R Z4989 u96 96),Z772,Z772⟩,⟨Z1758,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1758,Z1758⟩,⟨Z2825,Z6725,Z2825,Z2825⟩,⟨(R Z4064 u91 91),Z7196,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4192,Z7265,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R Z5508 u91 91),Z1828,Z1828⟩,⟨(R u115 Z2869 115),Z6751,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨Z270,(R Z4342 u91 91),(R Z7484 u116 116),Z270⟩,⟨Z1072,(R Z5245 u96 96),Z1072,Z1072⟩,⟨(R u104 Z2058 104),(R Z5614 u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3322,Z6828,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4520 u43 43) u107 107),Z7769,(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5341 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5713,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3569,Z6921,Z3569,Z3569⟩⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨(R Z1603 u96 96),(R Z5424 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2581 u54 54),Z5821,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3800,Z7071,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,Z7311,(R u1 Z39 1)⟩,⟨Z897,Z5038,Z897,Z897⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6768,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4384,Z7548,(R u7 Z315 7)⟩,⟨(R u94 Z1110 94),(R (R Z5268 u43 43) u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u104 Z2078 104),(R Z5635 u96 96),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3373,(R (R Z6846 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4590 u43 43) u107 107),(R Z7806 u116 116),(R Z488 u76 76)⟩,⟨Z1328,Z5360,Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u125 125),Z5752,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3617,Z6942,Z3617,Z3617⟩⟩,⟨⟨(R Z700 u110 110),Z4946,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5444 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u115 Z2661 115) u116 116),Z5858,(R (R u115 Z2661 115) u116 116),(R (R u115 Z2661 115) u116 116)⟩,⟨Z3858,(R Z7128 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4267,(R Z7409 u116 116),(R u65 Z71 65)⟩,⟨(R u115 (R u84 Z947 84) 115),Z5198,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1920,(R (R Z5557 u43 43) u107 107),Z1920,Z1920⟩,⟨(R u57 Z3022 57),Z6787,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4424 u96 96),(R Z7658 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5294,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5664,Z2151,Z2151⟩,⟨Z3441,(R Z6867 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4619 u43 43) u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5380,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z5773,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3670,(R Z6992 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z742 71),(R Z4964 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),Z6589,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,Z7167,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z194,Z4303,(R Z7450 u28 28),Z194⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5219 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z5591 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z368 71),(R Z4464 u96 96),(R Z7728 u116 116),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5318 u43 43) u91 91) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,Z5684,Z2253,Z2253⟩,⟨Z3506,Z6893,Z3506,Z3506⟩⟩,⟨⟨Z626,Z4671,Z626,Z626⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5399,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z5798 u43 43) u107 107),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3759,(R Z7043 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z788,Z4994,Z788,Z788⟩,⟨Z1762,(R Z5482 u91 91),Z1762,Z1762⟩,⟨(R Z2850 u51 51),Z6730,(R Z2850 u51 51),(R Z2850 u51 51)⟩,⟨Z4076,Z7203,Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4087 u43 43) u107 107),Z7227,(R u1 Z6 1)⟩,⟨(R Z808 u96 96),Z5000,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1790 u43 43) u51 51),(R Z5488 u91 91),(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R u115 Z2856 115),(R Z6738 u28 28),(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4315 u91 91),(R Z7459 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R (R Z5226 u43 43) u107 107),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5598 u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6814,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4478 u43 43) u107 107),(R (R Z7739 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R Z5325 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u12 Z2258 12),Z5692,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3528,(R Z6899 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z637,Z4712,Z637,Z637⟩,⟨Z1556,Z5406,Z1556,Z1556⟩,⟨(R u121 Z2538 121),(R (R Z5804 u43 43) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3764,Z7050,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4203 u96 96),(R Z7276 u116 116),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5023 u43 43) u107 107),Z864,Z864⟩,⟨(R u104 Z1845 104),(R Z5514 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6756,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z289,(R Z4356 u91 91),(R Z7510 u116 116),Z289⟩,⟨Z1077,Z5251,Z1077,Z1077⟩,⟨(R u104 Z2067 104),(R (R (R Z5619 u43 43) u96 96) u107 107),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3331,Z6833,Z3331,Z3331⟩⟩,⟨⟨(R u12 Z452 12),Z4544,Z7779,(R u12 Z452 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5346 u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2306,(R (R Z5723 u43 43) u107 107),Z2306,Z2306⟩,⟨Z3579,Z6928,Z3579,Z3579⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4934,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5431 u91 91) u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5837,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3821,Z7078,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,Z7344,(R u1 Z44 1)⟩,⟨(R u84 Z904 84),Z5044,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z5541,Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6773,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4396,Z7614,(R u71 Z320 71)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨Z2083,(R Z5642 u96 96),Z2083,Z2083⟩,⟨Z3384,Z6852,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4600 u43 43) u107 107),Z7822,(R u12 Z496 12)⟩,⟨Z1360,Z5367,Z1360,Z1360⟩,⟨(R Z2423 u43 43),(R (R Z5758 u43 43) u107 107),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3641,Z6953,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R Z4952 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5450 u91 91),Z1712,Z1712⟩,⟨Z2677,Z5869,Z2677,Z2677⟩,⟨Z3863,Z7138,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4278 u43 43) u107 107),Z7428,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),Z5206,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,Z5574,Z1931,Z1931⟩,⟨Z3071,Z6795,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4434 u43 43) u96 96) u107 107),(R Z7691 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5302,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u46 46),Z5671,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3452,(R Z6879 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z564 12),Z4636,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u94 Z1478 94),(R (R Z5386 u43 43) u107 107),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2454,Z5784,Z2454,Z2454⟩,⟨Z3712,Z7003,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z751 71),(R Z4979 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R Z5470 u91 91),Z1751,Z1751⟩,⟨Z2761,Z6717,Z2761,Z2761⟩,⟨Z3885,(R Z7178 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4100,(R Z7251 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z5009,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),(R Z5493 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2860,Z6742,Z2860,Z2860⟩⟩,⟨⟨Z247,(R Z4322 u91 91),(R Z7466 u116 116),Z247⟩,⟨Z1049,(R Z5235 u96 96),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5606 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6819 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4488,(R Z7750 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5331 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2262 12),Z5697,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3545,Z6905,Z3545,Z3545⟩⟩,⟨⟨Z646,Z4727,Z646,Z646⟩,⟨Z1563,Z5415,Z1563,Z1563⟩,⟨(R u121 (R u115 Z2547 115) 121),(R (R Z5812 u43 43) u107 107),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3780,(R Z7058 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,Z7295,(R u65 Z32 65)⟩,⟨Z884,(R (R Z5028 u43 43) u107 107),Z884,Z884⟩,⟨(R u104 Z1851 104),(R Z5520 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6761,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z296,(R Z4365 u91 91),(R Z7520 u116 116),Z296⟩,⟨(R (R Z1098 u30 30) u54 54),Z5257,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2071 104),(R (R (R Z5624 u43 43) u96 96) u107 107),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3339,Z6838,Z3339,Z3339⟩⟩,⟨⟨Z459,(R (R Z4555 u43 43) u107 107),(R Z7792 u116 116),Z459⟩,⟨(R u94 Z1315 94),(R Z5351 u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5737,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3594,Z6933,Z3594,Z3594⟩⟩,⟨⟨(R u94 Z681 94),(R Z4939 u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1672 1),(R (R Z5435 u91 91) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5842,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3827,Z7084,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4256 u91 91),(R (R Z7360 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z915,Z5053,Z915,Z915⟩,⟨Z1899,Z5545,Z1899,Z1899⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6780,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4411,Z7636,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z5279 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z5651 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4611 u43 43) u107 107),Z7831,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1365 u28 28),Z5372,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2430,Z5764,Z2430,Z2430⟩,⟨Z3647,Z6975,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z4956 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5454 u91 91),Z1726,Z1726⟩,⟨(R (R Z2688 u20 20) u51 51),Z6057,(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3873,Z7145,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4284,Z7440,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5210 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5584,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6800,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4440 u96 96),Z7699,(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5311,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R (R Z5676 u43 43) u107 107),Z2177,Z2177⟩,⟨Z3489,Z6886,Z3489,Z3489⟩⟩,⟨⟨Z603,Z4651,Z603,Z603⟩,⟨Z1487,Z5390,Z1487,Z1487⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5788,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3735,Z7018,Z3735,Z3735⟩⟩,⟨⟨(R u12 Z764 12),(R Z4985 u96 96),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1755,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1755,Z1755⟩,⟨(R (R Z2769 u118 118) u125 125),Z6722,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4056,(R Z7192 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4119,Z7261,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5504 u91 91),Z1822,Z1822⟩,⟨Z2865,Z6748,Z2865,Z2865⟩⟩,⟨⟨Z267,(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7472 u116 116),Z267⟩,⟨Z1064,(R Z5241 u96 96),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R Z5610 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3263 u125 125),Z6825,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4508,(R Z7763 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5338,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,Z5706,Z2285,Z2285⟩,⟨Z3564,Z6917,Z3564,Z3564⟩⟩,⟨⟨Z651,(R Z4924 u96 96),Z651,Z651⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5421 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2560,(R (R Z5816 u43 43) u107 107),Z2560,Z2560⟩,⟨Z3794,Z7064,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,Z7301,(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z5033,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1859,Z5524,Z1859,Z1859⟩,⟨(R u57 Z2940 57),Z6765,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4372 u96 96),Z7535,(R u7 Z309 7)⟩,⟨Z1103,Z5264,Z1103,Z1103⟩,⟨(R u104 Z2075 104),(R Z5630 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3353,(R Z6842 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z485,Z4568,Z7797,Z485⟩,⟨Z1322,Z5355,Z1322,Z1322⟩,⟨Z2339,Z5742,Z2339,Z2339⟩,⟨Z3614,Z6938,Z3614,Z3614⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4943 u43 43) u107 107),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1694 65),(R (R Z5441 u91 91) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 Z2657 115),Z5851,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3833,Z7109,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4264 u96 96),Z7370,(R u65 Z68 65)⟩,⟨(R (R Z941 u20 20) u51 51),(R Z5193 u91 91),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1909,(R (R Z5552 u43 43) u107 107),Z1909,Z1909⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6784,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4419,Z7652,(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5286,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨Z3428,Z6863,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4615 u43 43) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1447,Z5376,Z1447,Z1447⟩,⟨Z2441,Z5768,Z2441,Z2441⟩,⟨Z3663,Z6983,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),(R Z4960 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,(R Z5461 u91 91),Z1739,Z1739⟩,⟨Z2719,Z6457,Z2719,Z2719⟩,⟨Z3877,(R Z7156 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4292,(R Z7446 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5214 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5588 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6805,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4455 u96 96),Z7705,(R u71 Z365 71)⟩,⟨Z1196,(R Z5315 u91 91),Z1196,Z1196⟩,⟨(R (R Z2187 u110 110) u122 122),Z5680,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3501,Z6890,Z3501,Z3501⟩⟩,⟨⟨Z621,Z4663,Z621,Z621⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5395,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2487,(R (R Z5794 u43 43) u107 107),Z2487,Z2487⟩,⟨Z3752,Z7038,Z3752,Z3752⟩⟩,⟨⟨Z774,(R Z4990 u96 96),Z774,Z774⟩,⟨Z1759,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1759,Z1759⟩,⟨Z2827,Z6727,Z2827,Z2827⟩,⟨Z4068,Z7198,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4195 u91 91),Z7269,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R Z5509 u96 96),Z1832,Z1832⟩,⟨Z2875,Z6752,Z2875,Z2875⟩⟩,⟨⟨Z271,(R Z4343 u91 91),(R Z7486 u116 116),Z271⟩,⟨Z1073,(R Z5246 u96 96),Z1073,Z1073⟩,⟨(R u104 Z2059 104),(R Z5615 u96 96),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3323,(R Z6829 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z436,Z4524,Z7772,Z436⟩,⟨(R u121 Z1279 121),(R Z5342 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5715,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3570,(R Z6922 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z657,(R (R Z4928 u43 43) u107 107),Z657,Z657⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5425 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2582 u54 54),Z5825,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3801,(R Z7072 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,Z7314,(R u1 Z40 1)⟩,⟨Z899,Z5039,Z899,Z899⟩,⟨Z1873,Z5530,Z1873,Z1873⟩,⟨(R u57 Z2947 57),(R Z6769 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4386 u43 43) u107 107),(R Z7593 u28 28),(R u7 Z316 7)⟩,⟨(R u94 Z1113 94),Z5270,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u104 Z2079 104),(R Z5636 u96 96),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3375,(R Z6847 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4592 u43 43) u107 107),(R Z7813 u116 116),(R Z489 u76 76)⟩,⟨(R u94 Z1331 94),Z5361,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5753 u43 43) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3618,Z6943,Z3618,Z3618⟩⟩,⟨⟨Z705,Z4948,Z705,Z705⟩,⟨(R u65 Z1701 65),(R (R (R Z5445 u43 43) u91 91) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u115 Z2662 115) u116 116),Z5859,(R (R u115 Z2662 115) u116 116),(R (R u115 Z2662 115) u116 116)⟩,⟨Z3859,(R Z7130 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z87,Z4268,Z7411,Z87⟩,⟨(R u115 (R u84 Z950 84) 115),(R (R Z5199 u43 43) u107 107),(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨Z1921,(R (R Z5558 u43 43) u107 107),Z1921,Z1921⟩,⟨(R u57 Z3031 57),Z6789,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4427 u96 96),Z7659,(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5295,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u46 46),Z5665,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3443,Z6868,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4620 u43 43) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5381,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2450 u107 107),Z5775,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3675,(R Z6997 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z745 71),(R Z4965 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5465 u91 91),Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z6713,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3881,(R Z7168 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4304,(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5220 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5592 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,Z6809,Z3231,Z3231⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4467 u96 96),(R Z7733 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1205 u20 20),(R Z5319 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,Z5685,Z2254,Z2254⟩,⟨Z3517,Z6894,Z3517,Z3517⟩⟩,⟨⟨Z629,Z4680,Z629,Z629⟩,⟨(R (R u94 Z1547 94) u96 96),Z5401,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2507,(R (R Z5799 u43 43) u107 107),Z2507,Z2507⟩,⟨Z3760,Z7044,Z3760,Z3760⟩⟩,⟨⟨Z799,Z4995,Z799,Z799⟩,⟨Z1763,(R Z5484 u91 91),Z1763,Z1763⟩,⟨(R u115 Z2852 115),Z6731,(R u115 Z2852 115),(R u115 Z2852 115)⟩,⟨Z4080,Z7204,Z4080,Z4080⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33610 ok33610)
