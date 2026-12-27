import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s22529 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85769423978524) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 9372063005305799114848) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461164236816) (lf 765702103586127908) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3260685)) (node (node (lf 86321394720901) (lf 98963563135028) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703057) (lf 792708307113869320) (lf 7583703057) (lf 7583703057)) (node (lf 122610245066907) (lf 1071965575314260038) (lf 122610245066907) (lf 122610245066907)) (lf 3342661)) (node (node (lf 117110136283283) (lf 116555749425206) (lf 117110136283283) (lf 117110136283283)) (node (lf 21475344432) (lf 855760900920426508) (lf 21475344432) (lf 21475344432)) (lf 131407143526599) (lf 3219847)) (node (node (lf 86321998758028) (lf 8486484168583169130568) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166948361) (lf 882787997316579350) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 1117002668079775816))) (node (node (node (lf 1597587) (lf 1144013269854748716) (lf 1597587) (lf 1597587)) (node (lf 12416589961) (lf 87968782811168) (lf 12416589961) (lf 12416589961)) (node (lf 14295916739) (lf 891813892429758502) (lf 14295916739) (lf 14295916739)) (lf 3326235)) (node (node (lf 1695879) (lf 1144013269854945332) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 7453376393276635529224) (lf 1482805) (lf 1482805)) (node (lf 140202833862815) (lf 909831584239665214) (lf 140202833862815) (lf 140202833862815)) (lf 3424597)) (node (node (lf 2214780949) (lf 136347495727158) (lf 2214780949) (lf 2214780949)) (node (lf 15235375299) (lf 6272613642368306118676) (lf 15235375299) (lf 15235375299)) (lf 62129454243913) (lf 1116978478823964700)) (node (node (lf 12819095707) (lf 1008922871206674508) (lf 12819095707) (lf 12819095707)) (node (lf 114362699776136) (lf 828753601236353050) (lf 114362699776136) (lf 114362699776136)) (lf 8523800631) (lf 7517011975))) (node (node (node (lf 11074117765) (lf 1117002666804314156) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 5903633718300100444168) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973368903) (lf 8781650069469870669862) (lf 5973368903) (lf 5973368903)) (lf 3309867)) (node (node (lf 10805715085) (lf 98963563511860) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 5903633720499123699724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457250336) (lf 107759119564868) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3514795)) (node (node (lf 50031738707987) (lf 9150539925943575281722) (lf 50031738707987) (lf 50031738707987)) (node (lf 109964384813188) (lf 828750302432985110) (lf 109964384813188) (lf 109964384813188)) (lf 62129856897103) (lf 981883680853491723)) (node (node (lf 1008894837821505680) (lf 9371927890719907987540) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495237412451287052) (lf 747685506053357600) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712122552) (lf 1144050654123114616))) (node (node (node (lf 13490004101) (lf 126450683117612) (lf 13490004101) (lf 13490004101)) (node (lf 4228243495) (lf 7010483398720960593928) (lf 4228243495) (lf 4228243495)) (node (lf 991321) (lf 855780693203468336) (lf 991321) (lf 991321)) (lf 3408183)) (node (node (lf 14161191059) (lf 1144016568389681206) (lf 14161191059) (lf 14161191059)) (node (lf 102816283967642) (lf 7674566187574735667212) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731139264549) (lf 1071971067906162768) (lf 57731139264549) (lf 57731139264549)) (lf 3457393)) (node (node (lf 8043618172539877081226) (lf 1144016568390123578) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177349128326) (lf 7010555464011580047382) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856716849) (lf 9060614198)) (node (node (lf 15235113123) (lf 1035947767908565082) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 855771897110446112) (lf 14966972619) (lf 14966972619)) (lf 3195139) (lf 9150422815860589019164)))) (node (node (node (node (lf 286739) (lf 9371981903129110954012) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 136347495825508) (lf 11745419427) (lf 11745419427)) (node (lf 1008921229322158224) (lf 792723701350400036) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211535)) (node (node (lf 85771370446980) (lf 837768494254080052) (lf 85771370446980) (lf 85771370446980)) (node (lf 3691421747) (lf 999900281473581064) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 12348883032) (lf 122060489179290) (lf 122060489179290)) (lf 3539273)) (node (node (lf 117110136283269) (lf 119853479051318) (lf 117110136283269) (lf 117110136283269)) (node (lf 21475229728) (lf 76972793987084) (lf 21475229728) (lf 21475229728)) (lf 135805726941351) (lf 3441021)) (node (node (lf 2214846487) (lf 8486511190180933402696) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 8781541974282720559126) (lf 57729796874249) (lf 57729796874249)) (lf 135255098540210) (lf 1035944471588290644))) (node (node (node (lf 2483101701) (lf 116553870131244) (lf 2483101701) (lf 2483101701)) (node (lf 101166211170440) (lf 6272523563778688778248) (lf 101166211170440) (lf 101166211170440)) (node (lf 981901281160872082) (lf 999900283486847014) (lf 981901281160872082) (lf 981901281160872082)) (lf 3490077)) (node (node (lf 7600842271574581133446) (lf 954862084565925940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973740197) (lf 891787499989942280) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008928926708908190) (lf 936853183077679166) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 5972959255) (lf 1144040757645852726) (lf 5972959255) (lf 5972959255)) (node (lf 46734412161093) (lf 720657310145576980) (lf 46734412161093) (lf 46734412161093)) (lf 66527500738633) (lf 119852807585803)) (node (node (lf 14966841503) (lf 1117015860944044108) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 101165405372442) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17114800375) (lf 136348770959460))) (node (node (node (lf 13221798021) (lf 7516815404) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 828744803935240200) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376022087) (lf 101166479114282) (lf 6376022087) (lf 6376022087)) (lf 3457325)) (node (node (lf 11879456905) (lf 9150620987438333214772) (lf 11879456905) (lf 11879456905)) (node (lf 16644513972) (lf 7231799293808627335180) (lf 16644513972) (lf 16644513972)) (node (lf 15101313184) (lf 936857580050448454) (lf 15101313184) (lf 15101313184)) (lf 3424613)) (node (node (lf 102815008792731) (lf 8486511182484352008250) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 720658410730946582) (lf 1630279) (lf 1630279)) (lf 69826438291503) (lf 98965375549492)) (node (node (lf 2617548835) (lf 1035944469373681748) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 792721501253402656) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640414) (lf 7822230220953321111580))) (node (node (node (lf 221195) (lf 1144040757645852716) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 720650714149552136) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 96764003287088) (lf 66526426865737) (lf 66526426865737)) (lf 3391803)) (node (node (lf 12013756563) (lf 1035937872303685686) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 738667310608580620) (lf 8523341883) (lf 8523341883)) (lf 13134604253569890156580) (lf 3424627)) (node (node (lf 15944730714125) (lf 109957874286664) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 909828289865531414) (lf 57729259987013) (lf 57729259987013)) (lf 1657386792661942320) (lf 139647037456438)) (node (node (lf 55528357404707) (lf 9150621008329054142554) (lf 55528357404707) (lf 55528357404707)) (node (lf 16040845519) (lf 8191246169420499304480) (lf 16040845519) (lf 16040845519)) (lf 3449251) (lf 9150485866255372320796)))) (node (node (node (node (lf 1204357) (lf 900818886352863276) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 1144040757645934694) (lf 12416508069) (lf 12416508069)) (node (lf 123159329702032) (lf 855774096133701668) (lf 123159329702032) (lf 123159329702032)) (lf 3326223)) (node (node (lf 1302673) (lf 7822320306140008218676) (lf 1302673) (lf 1302673)) (node (lf 3691405347) (lf 7674701293364533772296) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701915) (lf 7674728344649111994430) (lf 69825498701915) (lf 69825498701915)) (lf 3457357)) (node (node (lf 7822230220957683957892) (lf 1144034160575987766) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13356277955) (lf 828744804740546580) (lf 13356277955) (lf 13356277955)) (lf 1108016365720846502) (lf 3359103)) (node (node (lf 4228112411) (lf 109958679789640) (lf 4228112411) (lf 4228112411)) (node (lf 114912455614661) (lf 999881586957287446) (lf 114912455614661) (lf 114912455614661)) (lf 958517) (lf 1008926169741606923))) (node (node (node (lf 4630618117) (lf 7516635180) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 5534689829625983565832) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308436063486623764) (lf 855775194571587622) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309861)) (node (node (lf 3288473613) (lf 981883682330198068) (lf 3288473613) (lf 3288473613)) (node (lf 101167217918116) (lf 936823496263729160) (lf 101167217918116) (lf 101167217918116)) (node (lf 1144036915530023070) (lf 999903577860980798) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359067)) (node (node (lf 5972860937) (lf 900822186766958650) (lf 5972860937) (lf 5972860937)) (node (lf 55530505150469) (lf 855785094202769428) (lf 55530505150469) (lf 55530505150469)) (lf 13282196226605860028488) (lf 7516553227)) (node (node (lf 6509830173) (lf 126451354222668) (lf 6509830173) (lf 6509830173)) (node (lf 14698504387) (lf 84669375381530) (lf 14698504387) (lf 14698504387)) (lf 2039929) (lf 1117019160485757030))) (node (node (node (lf 319495) (lf 116555749425196) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 7674521149379438624776) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12618104419557378146326) (lf 93465468403754) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3211569)) (node (node (lf 14027202705) (lf 9372062981116543303732) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629418) (lf 8191029985643268849676) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 108858631192646) (lf 1859683) (lf 1859683)) (lf 3228009)) (node (node (lf 120409073885339) (lf 1035930175722520634) (lf 120409073885339) (lf 120409073885339)) (node (lf 113812943986883) (lf 738672808166719510) (lf 113812943986883) (lf 113812943986883)) (lf 16040911023) (lf 109960223064118)) (node (node (lf 11208532131) (lf 9150621005030519259220) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 855785095008075808) (lf 6375989323) (lf 6375989323)) (lf 140204310257855) (lf 9150395794262824747036))) (node (node (node (lf 1269899) (lf 837768490630168628) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 738665111585325064) (lf 12819226795) (lf 12819226795)) (node (lf 8120901705) (lf 909831590682116158) (lf 8120901705) (lf 8120901705)) (lf 3375425)) (node (node (lf 3556941843) (lf 116553870311478) (lf 3556941843) (lf 3556941843)) (node (lf 140200551866543) (lf 765688909446594572) (lf 140200551866543) (lf 140200551866543)) (lf 57731273482279) (lf 3375481)) (node (node (lf 1279039888305586188) (lf 8043735289215570313288) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453641) (lf 7231979443291280621590) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 981886982677020730)) (node (node (lf 55528357404677) (lf 9372063002007264231514) (lf 55528357404677) (lf 55528357404677)) (node (lf 53331750395977) (lf 936836690403262496) (lf 53331750395977) (lf 53331750395977)) (lf 3383707) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204363) (lf 1008905279020367916) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 720652914045222924) (lf 12416508041) (lf 12416508041)) (node (lf 745555) (lf 828755801064947750) (lf 745555) (lf 745555)) (lf 3162395)) (node (node (lf 1433739) (lf 9150485879449511854132) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 7305793433487435923464) (lf 12148170899) (lf 12148170899)) (node (lf 123710025195727) (lf 891817185730150462) (lf 123710025195727) (lf 123710025195727)) (lf 3244369)) (node (node (lf 86871553228934) (lf 1117015860944044086) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 675621314945531924) (lf 13624729795) (lf 13624729795)) (lf 62129454243941) (lf 3506559)) (node (node (lf 10805829783) (lf 9150620998433449492552) (lf 10805829783) (lf 10805829783)) (node (lf 114362699792580) (lf 1071939182069088278) (lf 114362699792580) (lf 114362699792580)) (lf 991351) (lf 123152013983755))) (node (node (node (lf 10000343173) (lf 1116994970222805036) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 7010429355525432049672) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295908548) (lf 891803991590617126) (lf 14295908548) (lf 14295908548)) (lf 3309863)) (node (node (lf 3288604689) (lf 1008905280094470196) (lf 3288604689) (lf 3288604689)) (node (lf 101167217803412) (lf 999873891047030792) (lf 101167217803412) (lf 101167217803412)) (node (lf 53332689952801) (lf 891820485338775620) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 1261056276323008520) (lf 9371846811632964010042) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 117111478853827) (lf 855765300040679444) (lf 117111478853827) (lf 117111478853827)) (lf 16040681643) (lf 900818890849321012)) (node (node (lf 123705863938193) (lf 1144050653250650188) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 738678306798600224) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988130267224) (lf 136347495825419))) (node (node (node (lf 1368199) (lf 1117012562409111596) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 7305604282303086018568) (lf 7449485359) (lf 7449485359)) (node (lf 8120967257) (lf 101166881767472) (lf 8120967257) (lf 8120967257)) (lf 3424565)) (node (node (lf 5570224147) (lf 102261292744758) (lf 5570224147) (lf 5570224147)) (node (lf 105015911211163) (lf 7010456379322219577356) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 1071965570348154950) (lf 15504007363) (lf 15504007363)) (lf 3342703)) (node (node (lf 6862900449933387776138) (lf 1035930176393625658) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 927851487757353094) (lf 747680007421476886) (lf 927851487757353094) (lf 927851487757353094)) (lf 140203773452463) (lf 9060515894)) (node (node (lf 11476983971) (lf 1008926170010091610) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 101165808025632) (lf 14027448519) (lf 14027448519)) (lf 140204243140798) (lf 1035913683047727132))) (node (node (node (lf 42334217805837) (lf 981883680853508148) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 6494019600652427411464) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275482) (lf 909834889216999492) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506497)) (node (node (lf 3556941829) (lf 981901273039798326) (lf 3556941829) (lf 3556941829)) (node (lf 139650796044446) (lf 855785093665898508) (lf 139650796044446) (lf 139650796044446)) (lf 61029808365607) (lf 3473785)) (node (node (lf 88521223348365) (lf 954873079682203720) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933703852101) (lf 855766399552307222) (lf 48933703852101) (lf 48933703852101)) (lf 679987) (lf 1116994971498381370)) (node (node (lf 88255274414894044026257412) (lf 9150621011627589025888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 62128917192777) (lf 1071944679627096096) (lf 62128917192777) (lf 62128917192777)) (lf 3326217) (lf 8486511165991677591580))))) (node (node (node (node (node (lf 286725) (lf 1116978477548732444) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 126451354222692) (lf 56628540137507) (lf 56628540137507)) (node (lf 123709085573321) (lf 828759099465662500) (lf 123709085573321) (lf 123709085573321)) (lf 3293453)) (node (node (lf 702640716170477700) (lf 1116991671687888948) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11216124826914795126800) (lf 855785093397463048) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245001371) (lf 114361558040656) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 99516339626117) (lf 1117009263874179126) (lf 99516339626117) (lf 99516339626117)) (node (lf 21475344416) (lf 855760901994168332) (lf 21475344416) (lf 21475344416)) (lf 131407143526567) (lf 3375485)) (node (node (lf 87971467526284) (lf 981894677446475848) (lf 87971467526284) (lf 87971467526284)) (node (lf 57729259970569) (lf 891795195497594902) (lf 57729259970569) (lf 57729259970569)) (lf 1859795) (lf 6711509003))) (node (node (node (lf 1597603) (lf 102258474139692) (lf 1597603) (lf 1597603)) (node (lf 828759099600830600) (lf 101166210785318) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916691) (lf 909828290939273254) (lf 14295916691) (lf 14295916691)) (lf 3375389)) (node (node (lf 1433759) (lf 8265096207105371308084) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 7674737322161552801800) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140202699612367) (lf 909831585313407038) (lf 140202699612367) (lf 140202699612367)) (lf 3473749)) (node (node (lf 1543675913) (lf 139646433263670) (lf 1543675913) (lf 1543675913)) (node (lf 8338874188302428700867) (lf 6493974571253223391252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500755017) (lf 9328574508)) (node (node (lf 14966579355) (lf 116555749425228) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 7010555466210603302938) (lf 1663051) (lf 1663051)) (lf 974951) (lf 9060614244))) (node (node (node (lf 13221601413) (lf 1144024264971190316) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 6124994647185017716744) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376071239) (lf 7010555475006696325162) (lf 6376071239) (lf 6376071239)) (lf 3375405)) (node (node (lf 11879456909) (lf 1116991671688265780) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 6051207673089068548108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401054597152) (lf 999906876395864132) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539297)) (node (node (lf 85231410240267290920763402) (lf 9371900854828492554298) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 954873085387358340) (lf 7010483406417541988374) (lf 954873085387358340) (lf 954873085387358340)) (lf 62129856897071) (lf 98962757812235)) (node (node (lf 123156108132496) (lf 1008922871475208276) (lf 123156108132496) (lf 123156108132496)) (node (lf 1495239061920055308) (lf 7305676353091263610912) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2039992) (lf 1008892084880769052))) (node (node (node (lf 13490069641) (lf 7517012012) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 7305631303900850290696) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 891809490222497840) (lf 53332287332425) (lf 53332287332425)) (lf 3424567)) (node (node (lf 10403111059) (lf 109956263641142) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 720652912099065868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 122052770775128) (lf 57731139018789) (lf 57731139018789)) (lf 3482023)) (node (node (lf 1286173) (lf 9372062984415078187066) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 792716003695263766) (lf 1646665) (lf 1646665)) (lf 62129454063665) (lf 9329049654)) (node (node (lf 8338730055520019054755) (lf 119854284439642) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 7453376406470775062560) (lf 16040714443) (lf 16040714443)) (lf 3227907) (lf 9371783744745506291740)))) (node (node (node (node (lf 548899) (lf 1116978477548830748) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 139646433362020) (lf 15503515811) (lf 15503515811)) (node (lf 114912791167120) (lf 855785095276511268) (lf 114912791167120) (lf 114912791167120)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 9150422829054728552500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 101164197412872) (lf 3959857203) (lf 3959857203)) (node (lf 120410617757850) (lf 122058139566174) (lf 120410617757850) (lf 120410617757850)) (lf 3162443)) (node (node (lf 810733704834072708) (lf 1035947767908483126) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4765294659) (lf 5682272796012252938260) (lf 4765294659) (lf 4765294659)) (lf 131407143297191) (lf 3473789)) (node (node (lf 4228128799) (lf 1008916275210747976) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745161) (lf 7674755344256643710998) (lf 57730333745161) (lf 57730333745161)) (lf 991349) (lf 1117009263874179079))) (node (node (node (lf 4630585349) (lf 119852807667756) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275464) (lf 6493884492663606050824) (lf 101166882275464) (lf 101166882275464)) (node (lf 1744981) (lf 101166210678822) (lf 1744981) (lf 1744981)) (lf 3522845)) (node (node (lf 1187857) (lf 9150539922645040398388) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 8781541966586139164680) (lf 101716973740181) (lf 101716973740181)) (node (lf 1144037465621479582) (lf 999903577189843006) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408215)) (node (node (lf 5972877321) (lf 136347495825462) (lf 5972877321) (lf 5972877321)) (node (lf 55530505183301) (lf 720657311219318804) (lf 55530505183301) (lf 55530505183301)) (lf 66528037642313) (lf 123151745122315)) (node (node (lf 1318945) (lf 126450683117644) (lf 1318945) (lf 1318945)) (node (lf 12175202411205714526218) (lf 855768598575562778) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712130791) (lf 139647037456484))) (node (node (node (lf 7231862348606289805445) (lf 136347495530540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 7010438362724686807048) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376022039) (lf 855777393594843178) (lf 6376022039) (lf 6376022039)) (lf 3506477)) (node (node (lf 14026940553) (lf 9371981916323250487348) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 7453160222693544607756) (lf 1531963) (lf 1531963)) (node (lf 123709957996704) (lf 936857581124190278) (lf 123709957996704) (lf 123709957996704)) (lf 3457381)) (node (node (lf 120407194837147) (lf 1008908578629353530) (lf 120407194837147) (lf 120407194837147)) (node (lf 6912811079) (lf 8781370837496880168982) (lf 6912811079) (lf 6912811079)) (lf 13503584176538181550126) (lf 1116991671687872519)) (node (node (lf 2885984291) (lf 116555749556308) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 8191147090228696973344) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640382) (lf 810733701544968220))) (node (node (node (lf 352267) (lf 136347495825452) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 6272631650169745866760) (lf 12819243183) (lf 12819243183)) (node (lf 8120901717) (lf 1071953475720118320) (lf 8120901717) (lf 8120901717)) (lf 3440955)) (node (node (lf 14161240211) (lf 109958679560246) (lf 14161240211) (lf 14161240211)) (node (lf 4228309023) (lf 738667311682322444) (lf 4228309023) (lf 4228309023)) (lf 13134604255219358924836) (lf 3506547)) (node (node (lf 18143888187405) (lf 1035937872303718472) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 101165136805910) (lf 40136939708425) (lf 40136939708425)) (lf 1657386792259289136) (lf 139647305891894)) (node (node (lf 55528894275619) (lf 9371981937213971415130) (lf 55528894275619) (lf 55528894275619)) (node (lf 8781650092566125297862) (lf 891800694129475616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3482023) (lf 1116978477548535836)))) (node (node (node (node (lf 1335429) (lf 98961147199532) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 9372063008604333998182) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 891802893152731172) (lf 1728595) (lf 1728595)) (lf 3408153)) (node (node (lf 1433745) (lf 900818888232075316) (lf 1433745) (lf 1433745)) (node (lf 3691405331) (lf 855758701897170952) (lf 3691405331) (lf 3691405331)) (node (lf 8523620447) (lf 882809986475393086) (lf 8523620447) (lf 8523620447)) (lf 3490125)) (node (node (lf 954862087519248516) (lf 123152013983798) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 13624713411) (lf 7010438369321756573716) (lf 13624713411) (lf 13624713411)) (lf 1071983720075411622) (lf 3383707)) (node (node (lf 6375596059) (lf 1117002666804543560) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 82470352125974) (lf 110514274869385) (lf 110514274869385)) (lf 2023543) (lf 119853479051271))) (node (node (node (lf 4630683653) (lf 136347495350316) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270563) (lf 5903624711100845686792) (lf 32438613270563) (lf 32438613270563)) (node (lf 12544308434414017740820) (lf 855775195645329446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162407)) (node (node (lf 5435957261) (lf 9150566944242804670516) (lf 5435957261) (lf 5435957261)) (node (lf 101167217918100) (lf 999873890375893000) (lf 101167217918100) (lf 101167217918100)) (node (lf 1843297) (lf 1071961172301643838) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 5972959241) (lf 8486403096093294919738) (lf 5972959241) (lf 5972959241)) (node (lf 97926090784102505085681668) (lf 101165002588180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958091) (lf 136348502523948)) (node (node (lf 270353) (lf 1117019159478976588) (lf 270353) (lf 270353)) (node (lf 981897982089117834) (lf 7305649331493499338784) (lf 981897982089117834) (lf 981897982089117834)) (lf 13872496543863466164312) (lf 1117019160754192486))) (node (node (node (lf 581639) (lf 1117009263874179116) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 675614716802023432) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 855785096081817648) (lf 6510288981) (lf 6510288981)) (lf 3244337)) (node (node (lf 7674638256168252833928) (lf 900822184887795766) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414164371814629402) (lf 675616916899020812) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 1071965570348023878) (lf 6913040483) (lf 6913040483)) (lf 3342697)) (node (node (lf 102815008776339) (lf 102262098395194) (lf 102815008776339) (lf 102815008776339)) (node (lf 127007083520195) (lf 828753600967917590) (lf 127007083520195) (lf 127007083520195)) (lf 17114718415) (lf 116557292929078)) (node (node (lf 11476967587) (lf 9371981933915436531796) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 936849888300892192) (lf 7449731143) (lf 7449731143)) (lf 140203773386943) (lf 9371756723147742019612))) (node (node (node (lf 1400971) (lf 900818886352879668) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 828753600028393480) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 936853188446388286) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 29139004465171) (lf 126450682921014) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200551866527) (lf 7010555458514021908492) (lf 140200551866527) (lf 140200551866527)) (lf 61029942616135) (lf 3408249)) (node (node (lf 88521223397525) (lf 8265096218100487585864) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745223) (lf 7305766419586253045782) (lf 57730333745223) (lf 57730333745223)) (lf 974899) (lf 1008908580441292858)) (node (node (lf 10773132750418740527108) (lf 123152819322976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62127843418185) (lf 8781587015776552484896) (lf 62127843418185) (lf 62127843418185)) (lf 3178761) (lf 9371900838335818137628)))) (node (node (node (node (lf 1335435) (lf 98962757812268) (lf 1335435) (lf 1335435)) (node (lf 12416589989) (lf 720658411603361814) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 828759099599880230) (lf 680003) (lf 680003)) (lf 3195163)) (node (node (lf 1695883) (lf 9371846808334429126708) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 7674728314962298044424) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862875) (lf 8191246185913173721150) (lf 140202833862875) (lf 140202833862875)) (lf 3342673)) (node (node (lf 86871553228934) (lf 1144037459110920246) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161600707) (lf 6125012668180596998164) (lf 14161600707) (lf 14161600707)) (lf 66527500755045) (lf 3539327)) (node (node (lf 12819112095) (lf 1117002666804641864) (lf 12819112095) (lf 12819112095)) (node (lf 936859236700815496) (lf 6125039693076896153626) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147447) (lf 1144037459110920199))) (node (node (node (lf 11074084997) (lf 1144016568389681196) (lf 11074084997) (lf 11074084997)) (node (lf 11745452195) (lf 7674512142180183867400) (lf 11745452195) (lf 11745452195)) (node (lf 14295908500) (lf 8191246172719034187814) (lf 14295908500) (lf 14295908500)) (lf 3326247)) (node (node (lf 5436088337) (lf 9150593965840568942644) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 6272559594774731063308) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 909834883848290372) (lf 53332287299617) (lf 53332287299617)) (lf 3408225)) (node (node (lf 1269787) (lf 954865381221695546) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 81370840498196) (lf 117111478853765) (lf 117111478853765)) (lf 130857051963562) (lf 98961147199499)) (node (node (lf 88521290514576) (lf 8486484175180238897236) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535388872717) (lf 828753601639006240) (lf 44535388872717) (lf 44535388872717)) (lf 2040054) (lf 136348770959472))) (node (node (node (lf 1630343) (lf 123152819290156) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 693629116385280008) (lf 3154468903) (lf 3154468903)) (node (lf 794713) (lf 7305766433879904206896) (lf 794713) (lf 794713)) (lf 3473717)) (node (node (lf 10134659219) (lf 1035930175722176566) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454634) (lf 6272613637970259607564) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 111057654448202) (lf 15504007331) (lf 15504007331)) (lf 3375473)) (node (node (lf 8043492070650799079562) (lf 9150620990736868098106) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486430125394151096454) (lf 747680008495218710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144045712428351662) (lf 9328951350)) (node (node (lf 12013854883) (lf 8486511200076538052698) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 7674701306558673305632) (lf 14966989007) (lf 14966989007)) (lf 140203706269886) (lf 85769423601692))) (node (node (node (lf 80999653353768227677749252) (lf 1008905279020384308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 7305676339897124077576) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 107764488273988) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522881)) (node (node (lf 5704687637) (lf 1008922871206674486) (lf 5704687637) (lf 5704687637)) (node (lf 1144019321196232862) (lf 882806691430170636) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 65428391780423) (lf 3506553)) (node (node (lf 720662262378037388) (lf 9150539933640156676168) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874309) (lf 8781505945485701529622) (lf 57729796874309) (lf 57729796874309)) (lf 13651122103079349665842) (lf 1144016569262653498)) (node (node (lf 12148056227) (lf 9371981940512506298464) (lf 12148056227) (lf 12148056227)) (node (lf 101553310987325458780586000) (lf 999887085186564128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178765) (lf 1008892085954936860))))) (node (node (node (node (node (lf 548869) (lf 1144000075715608604) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 1117019159478976612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085524113) (lf 7010555471708161441828) (lf 123709085524113) (lf 123709085524113)) (lf 3326221)) (node (node (lf 79174300680324) (lf 1144013269854765108) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879694480) (lf 891813890416492552) (lf 11879694480) (lf 11879694480)) (node (lf 122060489244874) (lf 114361558171728) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 117108525670533) (lf 1144030862041055286) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926021586976) (lf 891789699013197836) (lf 175926021586976) (lf 175926021586976)) (lf 127008828350631) (lf 3391869)) (node (node (lf 1302559) (lf 9150566955237920948296) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 8191246163922941165590) (lf 57730333810761) (lf 57730333810761)) (lf 1859763) (lf 136348770959436))) (node (node (node (lf 7158066364012550996100) (lf 109955995058220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166882275492) (lf 104461457227838) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698569923) (lf 936849888703545382) (lf 14698569923) (lf 14698569923)) (lf 3391773)) (node (node (lf 1695903) (lf 954862083760619572) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 891787498916200456) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140202699612319) (lf 936853182003937342) (lf 140202699612319) (lf 140202699612319)) (lf 3490133)) (node (node (lf 5972877333) (lf 126451354222646) (lf 5972877333) (lf 5972877333)) (node (lf 1613893) (lf 828750302298767380) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 5100634123)) (node (node (lf 12819095703) (lf 1117009263874179148) (lf 12819095703) (lf 12819095703)) (node (lf 50033081294923) (lf 792718203792261146) (lf 50033081294923) (lf 50033081294923)) (lf 7986798647) (lf 7517011979))) (node (node (node (lf 11074183301) (lf 116553870311468) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 6272568599774962565128) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376071191) (lf 792726998811541546) (lf 6376071191) (lf 6376071191)) (lf 3391789)) (node (node (lf 14026940557) (lf 1144013269855141940) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 6272568601973985820684) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025113761) (lf 1071964470836527172) (lf 123710025113761) (lf 123710025113761)) (lf 3375461)) (node (node (lf 85232590831888008332066826) (lf 9150566947541339553850) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 116561454579844) (lf 7305631311597431685142) (lf 116561454579844) (lf 116561454579844)) (lf 69826572574767) (lf 1035926879402246196)) (node (node (lf 123156108116112) (lf 1008922872280514644) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695823) (lf 7305703374689027883040) (lf 1695823) (lf 1695823)) (lf 3113076) (lf 1116978477548273692))) (node (node (node (lf 900799099506311300) (lf 136347495727148) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 7674566185375712411656) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 936845485422542896) (lf 66526963769429) (lf 66526963769429)) (lf 3522871)) (node (node (lf 12013723795) (lf 954873077803057206) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 720652913172807692) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170628) (lf 130849266532440) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539313)) (node (node (lf 18143888236565) (lf 954873077803089992) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 855785094336987158) (lf 44535120453701) (lf 44535120453701)) (lf 1657386792662138960) (lf 136348502523958)) (node (node (lf 1351717) (lf 1117012562409193562) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 7674737335355692335136) (lf 14966972615) (lf 14966972615)) (lf 3318163) (lf 900805694092541980)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372062967922403770396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 1144050653250650212) (lf 15503581351) (lf 15503581351)) (node (lf 123159329751184) (lf 101166076330020) (lf 123159329751184) (lf 123159329751184)) (lf 3260687)) (node (node (lf 1187979) (lf 9371783757939645825076) (lf 1187979) (lf 1187979)) (node (lf 3557187603) (lf 7231979435594699227144) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 130854232637544) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 954848892909928580) (lf 119854284357686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033730115) (lf 5903633724897170210836) (lf 5033730115) (lf 5033730115)) (lf 135805189808295) (lf 3506557)) (node (node (lf 6375612447) (lf 9150593976835685220424) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527527676485877768) (lf 8191264178321450680342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 958565) (lf 1117009264881107028))) (node (node (node (lf 1409392645) (lf 6711328812) (lf 1409392645) (lf 1409392645)) (node (lf 101166882259080) (lf 7305541231908302716936) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933972254741) (lf 1071957877524906022) (lf 48933972254741) (lf 48933972254741)) (lf 3195173)) (node (node (lf 1140957193) (lf 9371900851529957670964) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 909801898499457032) (lf 99517816152213) (lf 99517816152213)) (node (lf 9371954918371161129118) (lf 104460584681534) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424599)) (node (node (lf 2214764553) (lf 139646433361974) (lf 2214764553) (lf 2214764553)) (node (lf 55531042054213) (lf 828753600833699860) (lf 55531042054213) (lf 55531042054213)) (lf 13282160193960349040712) (lf 6711246859)) (node (node (lf 270367) (lf 7517012044) (lf 270367) (lf 270367)) (node (lf 13893198019) (lf 882790196339834906) (lf 13893198019) (lf 13893198019)) (lf 17114783975) (lf 126452897808486))) (node (node (node (lf 73735) (lf 139646433067052) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 7305586267904576503816) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375923735) (lf 855777394668585002) (lf 6375923735) (lf 6375923735)) (lf 3522861)) (node (node (lf 11879587985) (lf 1116991671688364084) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 7674521151578461880332) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709957996704) (lf 8781587036667273412678) (lf 123709957996704) (lf 123709957996704)) (lf 3506533)) (node (node (lf 102814874558611) (lf 9150593969139103825978) (lf 102814874558611) (lf 102814874558611)) (node (lf 6912794691) (lf 6272631657866327261206) (lf 6912794691) (lf 6912794691)) (lf 17114718439) (lf 1116991672963498036)) (node (node (lf 6644080675) (lf 1117009263874310228) (lf 6644080675) (lf 6644080675)) (node (lf 7449747535) (lf 792721502327144480) (lf 7449747535) (lf 7449747535)) (lf 1720444884563509310) (lf 8486313007608072929308))) (node (node (node (lf 614411) (lf 139646433361964) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 6493992579054663139336) (lf 16040468655) (lf 16040468655)) (node (lf 6510288969) (lf 882809992917844030) (lf 6510288969) (lf 6510288969)) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 1117002666804314166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341879) (lf 828753600296828940) (lf 8523341879) (lf 8523341879)) (lf 1892455) (lf 3539315)) (node (node (lf 1279039888305635348) (lf 109958679593032) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933703852103) (lf 999900282413105174) (lf 48933703852103) (lf 48933703852103)) (lf 958515) (lf 900822189384204346)) (node (node (lf 29140078338053) (lf 1117012562409291866) (lf 29140078338053) (lf 29140078338053)) (node (lf 1712209) (lf 8781541979780278698016) (lf 1712209) (lf 1712209)) (lf 3514795) (lf 8486457122796149047324)))) (node (node (node (node (lf 1597573) (lf 954862082686615596) (lf 1597573) (lf 1597573)) (node (lf 12416589991) (lf 1144050653250650224) (lf 12416589991) (lf 12416589991)) (node (lf 696403) (lf 999889283538681892) (lf 696403) (lf 696403)) (lf 3490073)) (node (node (lf 1695889) (lf 8486403092794760036404) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 8191210127429340741640) (lf 12550840499) (lf 12550840499)) (node (lf 6510338079) (lf 882809987549134910) (lf 6510338079) (lf 6510338079)) (lf 3178833)) (node (node (lf 3691175955) (lf 1035951066443415606) (lf 3691175955) (lf 3691175955)) (node (lf 14161584323) (lf 7674521155976508391444) (lf 14161584323) (lf 14161584323)) (lf 1108012517094375590) (lf 3408255)) (node (node (lf 6375596055) (lf 1144024264971419720) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 1071939182068957206) (lf 114912455614601) (lf 114912455614601)) (lf 8523817079) (lf 1035947770123173978))) (node (node (node (lf 4630814725) (lf 139646432886828) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 6493920521460625080328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486509076) (lf 8781505954281794551846) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3211559)) (node (node (lf 3288473609) (lf 9371927873127721943092) (lf 3288473609) (lf 3288473609)) (node (lf 828761849185206420) (lf 74773770731528) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690018385) (lf 7674737355146901635140) (lf 53332690018385) (lf 53332690018385)) (lf 3440987)) (node (node (lf 1261056276323024916) (lf 900822187572265018) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 97926681079912863791333380) (lf 101165002719252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958059) (lf 136348770959404)) (node (node (lf 794657) (lf 1144040757645852748) (lf 794657) (lf 794657)) (node (lf 44535388921925) (lf 7674584212968361459744) (lf 44535388921925) (lf 44535388921925)) (lf 1693419988264583272) (lf 1144040758250029158))) (node (node (node (lf 1122439) (lf 1008926169741606956) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 8191029983444245594120) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 936849889374634032) (lf 8120901717) (lf 8120901717)) (lf 3375413)) (node (node (lf 1204243) (lf 954865381221548086) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 6125012663782550487052) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806339) (lf 999907975907491910) (lf 6778806339) (lf 6778806339)) (lf 3285391)) (node (node (lf 120409073901723) (lf 1116994970223149114) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007486189767) (lf 7010510428015306260502) (lf 127007486189767) (lf 127007486189767)) (lf 17114718383) (lf 116557561364534)) (node (node (lf 12013838499) (lf 1117009263874408532) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 101165807894560) (lf 7449862223) (lf 7449862223)) (lf 140204243271902) (lf 837755296490635292))) (node (node (node (lf 1663115) (lf 98961147215924) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 7305658325498614562824) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 104465953390654) (lf 52232909840411) (lf 52232909840411)) (lf 3440961)) (node (node (lf 3557007381) (lf 7516815414) (lf 3557007381) (lf 3557007381)) (node (lf 105015844126878) (lf 792710506137124876) (lf 105015844126878) (lf 105015844126878)) (lf 61029942616103) (lf 3424633)) (node (node (lf 88521223397517) (lf 954873078876897352) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964745) (lf 855766398478565398) (lf 48933166964745) (lf 48933166964745)) (lf 811091) (lf 102263910334522)) (node (node (lf 10773348923200854310916) (lf 1117015860944076896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192781) (lf 999887084515426336) (lf 62128917192781) (lf 62128917192781)) (lf 3211529) (lf 981870487385358364)))) (node (node (node (node (lf 1597579) (lf 1035926877187244076) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 855766400424722454) (lf 11879620745) (lf 11879620745)) (node (lf 679955) (lf 855785095410728998) (lf 679955) (lf 679955)) (lf 3277083)) (node (node (lf 1302663) (lf 98963563315252) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 882780299661443080) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195679) (lf 891817186803892286) (lf 123710025195679) (lf 123710025195679)) (lf 3375445)) (node (node (lf 10134634630) (lf 126450683117622) (lf 10134634630) (lf 10134634630)) (node (lf 15235342531) (lf 6272586620770541846548) (lf 15235342531) (lf 15235342531)) (lf 57731273498697) (lf 85771235917852)) (node (node (lf 14966595743) (lf 1144024264971518024) (lf 14966595743) (lf 14966595743)) (node (lf 110514207752328) (lf 6272613645666841002010) (lf 110514207752328) (lf 110514207752328)) (lf 8523800679) (lf 126452897726564))) (node (node (node (lf 13221568645) (lf 954873077803057196) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 666607517547266056) (lf 12550791339) (lf 12550791339)) (node (lf 117112082825364) (lf 91266445148198) (lf 117112082825364) (lf 117112082825364)) (lf 3195179)) (node (node (lf 5436219409) (lf 9371954894725486215220) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 7010429357724455305228) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1585320401457315920) (lf 936856480538820676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)) (node (node (lf 50031738724379) (lf 1116994970222952506) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561655931074) (lf 5903651740395191353366) (lf 116561655931074) (lf 116561655931074)) (lf 1957999) (lf 98965375254580)) (node (node (lf 1008894837821505680) (lf 981901274516242516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495239061920104516) (lf 7305658338692754096160) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16712122552) (lf 139647037456496))) (node (node (node (lf 1122313) (lf 1117015860944044076) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 6493974564656153624584) (lf 4228243499) (lf 4228243499)) (node (lf 8120901705) (lf 7453340386469849055280) (lf 8120901705) (lf 8120901705)) (lf 3522869)) (node (node (lf 10403094675) (lf 102262098051126) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454618) (lf 7010483400919983849484) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859779) (lf 999913472794493008) (lf 1859779) (lf 1859779)) (lf 3408241)) (node (node (lf 8043618172539944263818) (lf 9371981919621785370682) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1035937878814244998) (lf 6494019608349008805910) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129856913489) (lf 126452897726518)) (node (node (lf 15235080355) (lf 1008926170815397978) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 855771896036704288) (lf 16040730831) (lf 16040730831)) (lf 1148553160883421374) (lf 1116978477548355612))) (node (node (node (lf 81000833945388945089052676) (lf 98962757828660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703087) (lf 7010555456314998652936) (lf 7583703087) (lf 7583703087)) (node (lf 1558295504352788506) (lf 108863999901766) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 99516339626131) (lf 116554944118838) (lf 99516339626131) (lf 99516339626131)) (node (lf 139650795946142) (lf 909828289194442764) (lf 139650795946142) (lf 139650795946142)) (lf 65428391780391) (lf 3539321)) (node (node (lf 87971467575444) (lf 9371900862525073948744) (lf 87971467575444) (lf 87971467575444)) (node (lf 44535120437257) (lf 7453367393773962166294) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 1035937874518523976)) (node (node (lf 12148056197) (lf 1117015860944175200) (lf 12148056197) (lf 12148056197)) (node (lf 101553901283135817486237712) (lf 828753601907441700) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195149) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 548871) (lf 9150620974244193681436) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 1144040757645852772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159329751240) (lf 792723700276658212) (lf 123159329751240) (lf 123159329751240)) (lf 3162383)) (node (node (lf 85771571798154) (lf 8264979113515059462196) (lf 85771571798154) (lf 85771571798154)) (node (lf 1466419) (lf 101164197281800) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 122058139484248) (lf 122060489244826) (lf 122060489244826)) (lf 3293511)) (node (node (lf 117110136348821) (lf 1008926169741606966) (lf 117110136348821) (lf 117110136348821)) (node (lf 175926021586976) (lf 999876089399148556) (lf 175926021586976) (lf 175926021586976)) (lf 135805726941383) (lf 3416479)) (node (node (lf 2214846491) (lf 1008916274405441608) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 891795196571336726) (lf 48933703852041) (lf 48933703852041)) (lf 1728691) (lf 1008922871206674443))) (node (node (node (lf 872488965) (lf 5100716076) (lf 872488965) (lf 872488965)) (node (lf 96768164659336) (lf 6051162634893771505672) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569875) (lf 101166210547750) (lf 14698569875) (lf 14698569875)) (lf 3440925)) (node (node (lf 1695919) (lf 8486457135990288580660) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 8191246156226359771144) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1144037465621479630) (lf 8191291221909447508030) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3539285)) (node (node (lf 2214780937) (lf 1117019159478976566) (lf 2214780937) (lf 2214780937)) (node (lf 55530505150531) (lf 7010483405318030360596) (lf 55530505150531) (lf 55530505150531)) (lf 62129454227529) (lf 116553870049291)) (node (node (lf 14966579351) (lf 1117012562409111628) (lf 14966579351) (lf 14966579351)) (node (lf 50032947060803) (lf 101165405241370) (lf 50032947060803) (lf 50032947060803)) (lf 974903) (lf 136348502524004))) (node (node (node (lf 13221666949) (lf 6711509036) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 6493929528659879837704) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973270551) (lf 792726999885283370) (lf 5973270551) (lf 5973270551)) (lf 3440941)) (node (node (lf 10805715081) (lf 1035926877858742324) (lf 10805715081) (lf 10805715081)) (node (lf 16711622837) (lf 6493929530858903093260) (lf 16711622837) (lf 16711622837)) (node (lf 15101313232) (lf 909835983359918150) (lf 15101313232) (lf 15101313232)) (lf 3391845)) (node (node (lf 87421711769747) (lf 1008908577824047162) (lf 87421711769747) (lf 87421711769747)) (node (lf 116561655931012) (lf 720658409657204758) (lf 116561655931012) (lf 116561655931012)) (lf 69826438291535) (lf 98965107114036)) (node (node (lf 1335331) (lf 9150593983432754987092) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 7674638256163890004000) (lf 5436465227) (lf 5436465227)) (lf 2089087) (lf 810733698457960476))) (node (node (node (lf 106507) (lf 1117019159478976556) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 720650713075810312) (lf 11879702699) (lf 11879702699)) (node (lf 6510288981) (lf 999895880608448560) (lf 6510288981) (lf 6510288981)) (lf 3359035)) (node (node (lf 14161207443) (lf 109957874253878) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 7010501415318493364236) (lf 4228341815) (lf 4228341815)) (node (lf 13134604255219359170596) (lf 1071978764487688286) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3359091)) (node (node (lf 18143888236557) (lf 981894675969966152) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964805) (lf 891813891356016662) (lf 48933166964805) (lf 48933166964805)) (lf 1657386792662138928) (lf 136348770959414)) (node (node (lf 29140078338083) (lf 1144034160576069722) (lf 29140078338083) (lf 29140078338083)) (node (lf 16040714439) (lf 891800693055733792) (lf 16040714439) (lf 16040714439)) (lf 3416479) (lf 900805694897848348)))) (node (node (node (node (lf 1138821) (lf 98959670804524) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1117019159479058534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322158224) (lf 855774095059959844) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293455)) (node (node (lf 1187975) (lf 900818886621462580) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 7305766411889671651336) (lf 3959873587) (lf 3959873587)) (node (lf 6510338139) (lf 7305793463174249873470) (lf 6510338139) (lf 6510338139)) (lf 3244363)) (node (node (lf 954862087049461892) (lf 1117012562409111606) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033746499) (lf 6493929535256949604372) (lf 5033746499) (lf 5033746499)) (lf 1108016365720846534) (lf 3539325)) (node (node (lf 2080595991) (lf 1035937872303915080) (lf 2080595991) (lf 2080595991)) (node (lf 99135754527527676485861384) (lf 936831191771381782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 958549) (lf 1117009265149542484))) (node (node (node (lf 2483134469) (lf 126450682740780) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 630578720528236552) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623812) (lf 7305766428382346068006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227941)) (node (node (lf 2214731789) (lf 981883681524891700) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 936823495189987336) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621381278) (lf 1071961172301512766) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490135)) (node (node (lf 5972959253) (lf 1144050653250650166) (lf 5972959253) (lf 5972959253)) (node (lf 55531042086981) (lf 747678907909849108) (lf 55531042086981) (lf 55531042086981)) (lf 13282196226605860044872) (lf 126452897726508)) (node (node (lf 270365) (lf 136347495727180) (lf 270365) (lf 270365)) (node (lf 14698537163) (lf 891797395594592282) (lf 14698537163) (lf 14698537163)) (lf 139654621749478) (lf 126453166243942))) (node (node (node (lf 188423) (lf 1008922871206674476) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 7453160220494521352200) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12618104422856315781142) (lf 882798992432857130) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3178801)) (node (node (lf 14027071633) (lf 1144013269855240244) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 675616915825278988) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101198496) (lf 999907975236354118) (lf 15101198496) (lf 15101198496)) (lf 3539301)) (node (node (lf 120407060603027) (lf 9371954898024021098554) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 6493992586751244533782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911055) (lf 102263641554998)) (node (node (lf 2886000675) (lf 1035944470044786772) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 8781442900588476366880) (lf 5302214727) (lf 5302214727)) (lf 140204310388959) (lf 810733702350274588))) (node (node (node (lf 1155211) (lf 1144050653250650156) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 7305649318299359805448) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 891817192172601406) (lf 8120967257) (lf 8120967257)) (lf 3350935)) (node (node (lf 1220629) (lf 1144024264971190326) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 765688908372852748) (lf 69823216705591) (lf 69823216705591)) (lf 57731273482311) (lf 3252619)) (node (node (lf 1279039888305635340) (lf 1117002666804346952) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729796874311) (lf 101165136936982) (lf 57729796874311) (lf 57729796874311)) (lf 974947) (lf 102263910137914)) (node (node (lf 55528894341157) (lf 1144034160576168026) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843434569) (lf 936836689329520672) (lf 62127843434569) (lf 62127843434569)) (lf 3547567) (lf 954848890426392604)))) (node (node (node (node (lf 1138823) (lf 981883680853491756) (lf 1138823) (lf 1138823)) (node (lf 11879637129) (lf 855758703843328008) (lf 11879637129) (lf 11879637129)) (node (lf 6107603027) (lf 90166933520420) (lf 6107603027) (lf 6107603027)) (lf 3522841)) (node (node (lf 1302667) (lf 900818889037381684) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 855758702970912776) (lf 12148170915) (lf 12148170915)) (node (lf 8523604059) (lf 7674737351848366751806) (lf 8523604059) (lf 8523604059)) (lf 3211601)) (node (node (lf 450583) (lf 123152819290166) (lf 450583) (lf 450583)) (node (lf 15235326147) (lf 675621313871790100) (lf 15235326147) (lf 15235326147)) (lf 1108016365720617126) (lf 3441023)) (node (node (lf 10805829787) (lf 1035937872975020104) (lf 10805829787) (lf 10805829787)) (node (lf 114912455598217) (lf 8781650060673777647638) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495) (lf 1117012563684425818))) (node (node (node (lf 9463472261) (lf 1035930175722176556) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 828743704423596040) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 117112149942421) (lf 882796793409601574) (lf 117112149942421) (lf 117112149942421)) (lf 3227943)) (node (node (lf 5435957257) (lf 1008905279289163828) (lf 5435957257) (lf 5435957257)) (node (lf 99517749035156) (lf 1071931485487562760) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690018337) (lf 891820484265033796) (lf 53332690018337) (lf 53332690018337)) (lf 3490139)) (node (node (lf 1261056275651919880) (lf 9150485882748046737466) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 97926681115943860034904068) (lf 855765298966937620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1663147) (lf 98965106638900)) (node (node (lf 123705863954589) (lf 136347495825484) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921869) (lf 738678305724858400) (lf 44535388921869) (lf 44535388921869)) (lf 1693419988264583256) (lf 136348502524016))) (node (node (node (lf 1237127) (lf 119853479051308) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 675614717875765256) (lf 4228259887) (lf 4228259887)) (node (lf 729173) (lf 101166881636400) (lf 729173) (lf 729173)) (lf 3391797)) (node (node (lf 1812127763) (lf 1008908577555300406) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 6272586616372495335436) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 8781650087062056714310) (lf 1892579) (lf 1892579)) (lf 3309935)) (node (node (lf 120409073868947) (lf 1144016568390025274) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007486173379) (lf 7305658333195195957270) (lf 127007486173379) (lf 127007486173379)) (lf 140203773452495) (lf 119855827861558)) (node (node (lf 15235063971) (lf 9372062998708729348180) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 999900283084193824) (lf 14027448523) (lf 14027448523)) (lf 140204243271870) (lf 954848888547098652))) (node (node (node (lf 1155085) (lf 954862082686631988) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 747672310840082440) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 104465953521726) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473729)) (node (node (lf 5704491029) (lf 136347495530550) (lf 5704491029) (lf 5704491029)) (node (lf 139650796044462) (lf 792710507210866700) (lf 139650796044462) (lf 139650796044462)) (lf 57731273252903) (lf 3449251)) (node (node (lf 86322065875085) (lf 8486457146985404858440) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 8191210135125922136086) (lf 57729259986953) (lf 57729259986953)) (lf 811059) (lf 102263910432826)) (node (node (lf 10773348927598900822020) (lf 1144037459110953056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62127843418129) (lf 87967910264864) (lf 62127843418129) (lf 62127843418129)) (lf 3227913) (lf 1008892085149630492)))) (node (node (node (node (lf 1335443) (lf 1116991671687872556) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 999887086058979360) (lf 12416491657) (lf 12416491657)) (node (lf 14698586323) (lf 882806693175001126) (lf 14698586323) (lf 14698586323)) (lf 3293467)) (node (node (lf 1433735) (lf 1116991671688069172) (lf 1433735) (lf 1433735)) (node (lf 837768498751226002) (lf 882780300735184904) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 140202833862863) (lf 8781541996272953114686) (lf 140202833862863) (lf 140202833862863)) (lf 3391829)) (node (node (lf 10604437638) (lf 7517012022) (lf 10604437638) (lf 10604437638)) (node (lf 14161633475) (lf 7010456383720266088468) (lf 14161633475) (lf 14161633475)) (lf 66528037642343) (lf 1035913685262712860)) (node (node (lf 10671579287) (lf 9372062992111659581512) (lf 10671579287) (lf 10671579287)) (node (lf 114362699792520) (lf 7010483408616565243930) (lf 114362699792520) (lf 114362699792520)) (lf 1040503) (lf 126453166162020))) (node (node (node (lf 10000375941) (lf 109957874253868) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 666607518621007880) (lf 12550758563) (lf 12550758563)) (node (lf 14295793812) (lf 999890383721447462) (lf 14295793812) (lf 14295793812)) (lf 3244331)) (node (node (lf 9731940489) (lf 1035926877187637300) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 5682272791614206427148) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457315872) (lf 936856481612562500) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490145)) (node (node (lf 50031738740763) (lf 954865383100809274) (lf 50031738740763) (lf 50031738740763)) (node (lf 954873085387358340) (lf 6493974572352735019030) (lf 954873085387358340) (lf 954873085387358340)) (lf 69826572574823) (lf 954862082686615563)) (node (node (lf 123156108132508) (lf 9150566961834990714964) (lf 123156108132508) (lf 123156108132508)) (node (lf 1495239061920104460) (lf 7674593220167616217120) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712122552) (lf 1144050653854679160))) (node (node (node (lf 9740205138888510980100) (lf 1144037459110920236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 828750301493461000) (lf 7449468971) (lf 7449468971)) (node (lf 729161) (lf 855780692129726512) (lf 729161) (lf 729161)) (lf 3359031)) (node (node (lf 12013707411) (lf 1116994970222805046) (lf 12013707411) (lf 12013707411)) (node (lf 104466155389082) (lf 7305631306099873546252) (lf 104466155389082) (lf 104466155389082)) (node (lf 1859747) (lf 114356189331536) (lf 1859747) (lf 1859747)) (lf 3441009)) (node (node (lf 8043618171440365453450) (lf 1116994970223247418) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177416278150) (lf 828759098526138390) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129856913457) (lf 126453166161974)) (node (node (lf 12013887651) (lf 9150593986731289870426) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 8191210140623480274976) (lf 13893198023) (lf 13893198023)) (lf 3187075) (lf 1144000075715231772))) (node (node (node (lf 81000834017446539126980612) (lf 1035926877187260468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 7305703361494888349704) (lf 7583703085) (lf 7583703085)) (node (lf 122610245066955) (lf 108864000032838) (lf 122610245066955) (lf 122610245066955)) (lf 3227973)) (node (node (lf 117108525670547) (lf 1035944469373550646) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259873) (lf 101164465717260) (lf 4228259873) (lf 4228259873)) (lf 61029808136231) (lf 3187075)) (node (node (lf 87971467575436) (lf 981894676641169480) (lf 87971467575436) (lf 87971467575436)) (node (lf 57730333745221) (lf 7674728322658879438870) (lf 57730333745221) (lf 57730333745221)) (lf 2023635) (lf 1117002667811340360)) (node (node (lf 98967120789636) (lf 1144037459111051360) (lf 98967120789636) (lf 98967120789636)) (node (lf 101553901350691461298454544) (lf 765702102512386084) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244301) (lf 9371954881531346681884))))))
set_option maxRecDepth 524288 in
private def p22529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c2e2457b8dda15ea373c6eb0af5178e373857a801b178c00645e18bc20032102c051040936fe2c88dbe9b5f066c6d74d4380e6350a688c0cb1a21347e0678d1e876701d41d9408980de0222042c06f0109083e02c820e848301cc12041d980e607621adc05b06b5019602a8064810701bc041408780de021a08dc0570235056e038815a82b301c40ac415f80e2057a1aec05b06b90d7e02d835e9be716ac2dd4d2b863234aa676c05919d937c60cc8d8780ae361a6f7c4dd0049192606d811d80ae047231ec6e30c91046602b8118840f014431f82070c79047e02b8199023d348e2628d2286c3016c1b04ded833a12c26f5c19d095d2da6067840a8ca315fc2ec461998460aec5b445fb8bf61bfc30c463780ce02c4124802f00f5081e37787010c5e18dc32881f5040e14641414de980420d126f3c071034637726f2c0dd004904660cc81189bc706640544d15807a34526f0c59f1afd18360288206811718340454ddf876e26aa6eec0d107b602a23eac2ed0fa9376e2b083fc8d0703140c145f38d0617ca372c6e50cfa19ec184420584b60812346c7010d19376606681bc89fb0a2427e4dd7804e01fa27ec4fd09f23422308c6110115346e25c8d1a8c0f181c0454d839b06081a6c4c00d011636242f046418d7219026eac057034e046a33fc6ef0cfd374e06d8db08c131824045461b859a022c30d81429a37022c1ff8d1b0c0d37466e28308846b0b3411a4dcf8832123c23c4dcd80d608d26e0c58b1b81372e17483008cd31c1c3344dc98d3619bc3024dc78c821ae43014dc58dea19d26e1c5b50e0b171437987070e0916de2c5841708d616da2f6c5ed0d4936ae2c88daa9b8316542da4d6f8e2a1ace38386b28ccf35bc33346f58dee1bd2307c60f01151abe35786c10e311a7e383869e9b7f0a2c1524671860219c43334dbd85160a8e2c882a29b77167c24985cc9b73197433e86fd19ed36de28d8d068dab030436a47118e261c446864db5892e21626d9c3dd015118ce05f86329b03024404b8d809b63015c0d281189b5f031c0dd4dab851636aa6d6c6ef0c6d17de37785f69b570a8c6b182d29b531c4c3334d938c7a364c1414d35807234d22fec7010bf9193e32782829a1315ec2e28d090dcd369e6bb85cc8be317c438885cc9b4b33e43624d858af636143624da39a5a139a6cdc06b00a2073c6cd82370c6a3686380863c9b3f01446cd4d8f865634ba31cc0b104920a0a319c06f006e020a2f2c037007206022efc6330c72177c2f285f30d0e363a305c60b0115363e6c7805e8d0b1bbc3424d9d8c721ae43434d9b839e081a6ccc1a51b2f015c08f4d958bfa364e38086509b2301d41eb80a89b1f00141a746d580de05e46c0461d8daa18726c6c3910681362e1f084b08d071bfc341461b8c363626380860882bb01c40ae4d8781b604626c2c7130dcd360e31c808b0bca183a0b0c07102c108160e7820482c3038c0b0464f8116193c37f86069b0300fc04146e18ace17ae2f586e09aff35dc2e5466580e2058217cc3e5098d0bde17c80a305ed17be2f786649ac7358c33341dd83b607742c44d7d9aea12f25c4cb8916ae13d45c345b788621a942db85ed8bda1bea6bdc13d02d934362ca85cc8bcf179c3828d0c9af31bcc32bc7070cad17a637a85e90cea0c026b4c0a7095d13062e284c11ad21c126bbc7110be21c0e38185c49aeb356435d41d583aa0092338c5f10ce135ce35f85ed0cf20c0a6b8c5a10b9935be2f88671060535b6338865f8e26197a6b5c58f0d431a842f487098e1217126b4c7070d75359e20c84788cb3196418185e90ce935963888d638e2619526b0c2a503af17140eb86589abf06c46aec3031ab719cc6acc5e70e0a17126abc58b0b6d355608b82c09aa704a416046e98dd215ea313c6271aa31bdc3504d4f8b52175a30ac5ed0c29353634e86b18e261ac26a5c5e90cc60b026a4c69d0d531c4c3544d478dee19626a2c5a708b6045c2274d4384e209026a0c28103660c2269fc57d0b75104638887130db5101e20380950821345e2d082ed057d26c618c8d16935726ac4d885190a4a26ca4d8c9b70a3626c24d5c9af135a147c4d54bef9a7e2f9c1b78bee9a7f0e141b98be49a7b34f4557836f154934f669b8ab106e62a8a69dc2830c661bfc3274d39812a02940de4d37870a0db4554435980b60d6269ac055018e0192699c295056134c604d80a1004934be2c684eb1a5b171436481d78dee1c220eac1d503ae1622695c05b07be0d62694c05b0b7616ac1b04d2787d202a2692c0e10851348e1ed8d21833a12a22e0c5ab0b81071606d810c837f071404881be8b7f16a42df4d1f898a0f6c2074d1d819a0a1268dc6ff0d293466136855a9a2f01d41ef83b29a2701d41898d1289570f6402d839106220d6a253c4ab014a129a688c3d91a21345602a80cb072e0192689c3d7076534461ca840e9a1f171418087050e0e19ca686c58b0b8911de23b8d0b8b8a1ac4684c7130e0507660ec82409a0f162c2da84e71a0b1bcc363c7070d8d340e1258d018b8a1924371870a99ff100c20280a899fb172c67dc6f119f31c4c3884cf78b16166423085b6938b116422a89c499eb162c2cd85b699e71084211802499e309fc2b54cef851e0b9c1684ced83b209bc1074ceb84fe092a2d9c58b0b6533a61f983f91351) (q (ReplayFast.packedGroup 6 0x7843794e5b8b362b562c58e5a957b159c29e85d682cb059455e82cd15a93bc62738e3f8d96196a6aac28905493016037807103012c86581824718212b56037807115aa2af2573c24704862bca56dc1d71b792b5e573824518092aee03a8071093612220b2c07315ae05940b381691641059656b806f00e62aec0b28ada8deb1bb438486a50de9352e20b8430961701d40388b0a965f352c09582bb165d352e51c812b166d35262d38d54973b105422b84309737169c08b845701ee113c6a48430967b0a9432e86a6963701bc038817e9617107c2454ad595aa0aec5858b3d02d62afa56ac06f00e22e6c58d816b15a9159637585eb0ac91b8637086ea963b1bac36584e495af01bc039807115ae2e740b58b1c8ed70b9c174876a964f009c56ec3cf1c7d2b6637585eb0ad12af6037807115b22af4593816915b92e7e6a5871695b32b645cf4d0b9a1611e2777ceef05812c7e32e8b1e9ddf17bc37e4eed85163582775c6ff05813ba61738d5c9dcf006404b811a9dcb1b2438b4ee38d4210ba729c58b1ca52c7e37e85b495b32c7c0b58ad8957b05940b38abc8ee312443b841e18b2235620efc1df03c2162235dc48f0d661aec25f4ee1895e02442064edf81a2103276ec59d0b953b6e0668ed9833602a276bc0cd1dab06740544ed387ce0d7a768c2671d9f074c1204ecd80760192765c5290a4a265a764c51f0a46146c4c847118e221bc2763cce5187a13fc6684ec58a4a13ac68285b49d8733b41134ec19d6602a403882e09d7f09fc6874ebd8ace3aee2f586f89cc7398c67a4d6f9ade11e2162c3b30a750af615e8573058937361218dcc9d7311d41d44dc7848a01ec6e38dcc9d6f142c1074eb5831e035c0a14283805e0a0a759c07304e202a2758c0e90cc93abe2f085f49d5b19cc1814eab80920092754c1cb048e37326cac2530396090c11b4283876e092403f8d9505053a9e0cf8ea581c6046a746c3df1d193a8e0d082d904e20bd2750c0c301093a7e6a386749d3b134c2734e9b882a3a6a38cc4931b7612fc35f87189d37114c6dd8e998862354438b4e9781ba056274ac5910e053a4e13882fc9d23107c21c4e8f818a1032746c31906b53a2e2c78e898d4210c2743c6a108693a1616385c2868f1644375433d867a00541a34e838dd617ac2b54e81851239fe32e82a2877f1a441df4e7d883e10ea72ec5951cb9179e2f386f31cd939ee14a82e09cf31a7c36384e50aea10ba73bc41f087939d614482ed058119ae3358d471b7d39ce6a8866a9ce30b9416e44bd8d7612f2737c151090d39b62ca8d568deb1bd421885711aad39ae0da84c29cd315bc2724e67883e1212732c06700d60932731cdc5060539860dc81b70151397e08382b6849b09fc1264e5d88aa355a72dc4551c9539661f684c68a6714cc2ea46239b52188a72bc62b0b8939562cc85251ca71c142d94e518b1a1c0a724c06d00ce3922727c58b1c9b164c725c7051aad39261fa83be9c8f174416e4e45882e11f2721c06f018202a2720c0430105070606781c09c7f0c3c1bb85f3869e17cc02f4e3d81ba065c0b981589b27090c0e58d929c77029c2054e398336070a71bce150ab537be26f8dee895311cc2544e3587b612ba31fc02101be03841b085018a02141c2c44205839e096c16682390c7e36b415d82049c670334718c26b050931c618e831b0b11186e035825d0c35186630c8c709c5f0f2c3034e2d84d638ae0cd82f49c5313140e14e279ada0c026f1c0571bc5389605181ba9c47134c27441c1898a0702710c1a905e9387e0cd81ba9a4f06a46934113821a044c06f82b09c3b12ec1fd4e1b8c1a002c1a74e1987ca0d82693c2791a4d385e1f2835e9c2b135c28a42d185160b42709c3d91c1138461dd807c9c1f0f641ac4e0d8546195c33983009c170a3c1698da90e0538261888358867f0c4419f4e0780460d0269dc25509ea157c69d860c9c0b00dc05f80849c0709e42ad4e018ba60bf26ffc03f010937d66fa82f49bfb075c1514dfb86220d826fcc5a90b7537de2fb805e9beb09e42ea4dd787b20d826c9c2531b2608da6cdc69507f5360e69684e89a6f007c07282b303fd1c4e2f7857a8e1f0314042470d9ab21982385c67b06051c1e18b83150b111c060c986068dff197c32a46f781820212377c6930dd91ba60288d828bbf014c2ef423580d608d2371c0671bad1b6612d8d9a8daf0e1c69b405f809a017a274c58d09d1050e034814280ff019c03f423780d608da0a2c06902890d3e029834e80f7019c03d43ab80da0eaa1d4c06d075101f6033807c8da30fd41de42a58b220a92153c591054d10d62c784348867163c21944318b1e10c211cc06b047116d62c585b48b73162c2dc442f8b1e10ba275c58d09d513962c684e489cf163427346c98dee1ba2356c6f70d59198e37b86628d831bdc36446458e0e1912312c7070c490036377800c8d171bbc368462f8dde18ba303c6ff0c0d19f637f868a8cf719f433d466d8cfa19b232ec67d0cb9193633e864c8c5719f431546178cfa185a35fc6c10d7d1ade36086b68d4b1b0435246938d821a4a314c6c10c511a4637186908d971b8c36545e38e26178a337c66f0db11b4e33786d28d3719bc34d46818cde1a0235cc6b90dad18c635c86308bc31c042f0462d8e0218b22e2c70f0b891bb638685c48dd7) (ReplayFast.packedGroup 6 0x1a9421a4e57884e055c243416d9cae05b27dac32f082a1a827d9c5911f6310547444faf88a627d27d6ca0d1f570bb44904fa9865e339a7d3c4551f4b10541978ee29f47124c77f470b8e161c6a312c6250ce53e861eb84c68a2f145c6ab4f9f80ea33cc21c843b062603fc01248978a4a14a444b4f9d8b3e125c6d34f9b814a0bf26f2c075087210ec1898de49cc706bc7314f9981ba042a7cbc58b0b1a230a71ece3d09913e567a6877e9cc70bb47314f93933a284428e8a0a9f2309c40d082fa897b1acc25e4f8f83560c0a6e8cdd11aad3e362d082ed0b953e2e0a4817e9ac7358c1684eed8b223bb27c4c6a50d993c7628f8f1c88cb1194234898a9eef15e42184f618cb235527aac4d31ee13d1672b81709e83134c28c8b1c8d431a842194ef58b3a14fc2e44e458b56143a6a6c2ed10e5145e28b86f29a7b34942c446d79a7a1b5a217c4171c8a35342174ee181ee16da76dc0a303853b2e17489549d6f115477a4e658b16163c4554e498a7e3b72708c197015137de6ac86f31b8134de0eb82a68fcf1fa429287e6976f1bcc2d94b9b836205b2088c0dd02212b9e28c8bb695af02dc6fb400184ae000230dc1910c351e9606d8d3680f702e403d479995ce2b5a3c8c3db1dc118fe1f3863e8df300bc37c478780a23d823a1c3771e811cee7aa8f448e63146c765472d81663842394c26b1db51c9e20a8b9a846b097411a4725878e3dda057c02d015d1b8e28c8e9c8c8709dc75b447b85da35c20e0c19d03810f0605686e284df0a5416d4009834600220ecc26f03b1093e680824e80db01b43d2873b0e6207bc033806b0e861cc2001c4ff00050efe0a88488868f0544243858705c101b639d8347091a1c942c8806900da019c3a08e650e5a1bac38186910d620f0423d8325065e1ca47488726868f1cec392859100da019c1a386eb077e3964321472b8046083a1a3c7251c921a441a3464b8b020b6a323c5991ca5190e392806d00ce01ac395879903de093c32386430c96351c358869307820c9419787870f2210f407782a68f2301a40368413083e11f43c8478382a23dea392c7830e4a01ac03381ef0e87093c3a0c64d0b22171239fc0fb17391cee3a1858d0dda1cec03680670d261adc1e0806900da0c94197873f0e8210e27c3c57f0b753e162a68d4e8e83104c20f847d0e813e0e2c285149eaf0a5416e45df818a021a001c0030bbd2546292851f12a13d0e29385210a56281269ecf431a791b5e7a18ab10dae2ad27a1cf571e853e064e8832f13653dfe28c85270a4a2662764c9931d92263a004c0eb00113df601c81c49ef7107c2434e9783463a5a7bcc4db00493dde18683b507513dd601a837b09c60cd20e8c1d1041d063e03480d7031e36227b9c45708b611844e34f7185123422131c4ff04c501ee0b5807a9edf17fc31781f49edb105c2174f6b8b9233ec6ab4f698c6a18326bacd7509853d9e241815a9ecb1afc33c4ab3889a2aca03dc24900f53d8e13f8308815f05ac0574f6180d6073c2f040af815e01f27afc57f08753d061b78f408df3092403f45b98df216e27a8c53f05da3b727a6cf4d1ea135e62da8d7905493d761b9837f15313d6e2268b929e8b3d1465b838b19713d161c08f449eab0dac1bb837519813d4602d80551eaa1b5c7ad8f5115453d6e1b9837515613d567ad8f551ea13d6e02d80551a7a2ad27acc12717253aa612d8ea89eaf0dd47aac37706e2337a6cfc25b1b3d3d4e13f87b69ea3016c7a14f4f95520d9c54f4f4d811e0d8c050840a9e972a9454e836915693d2617a8a8e9e8f166c58f8d549e8b0e0c6684f439e860e1c1c48cd09e8733241c58cca9e830da454d4f3f83ae355228bc657054d144e28b857d0a253cf60e486e88be7195c15140038016000c2f94e0d89a61392673c415085d335e1448e0c976f39fc74e4b5180b6015455b84ff154929c65a88a71024e2eda620c12717e930fe543812914912c960908a4894a32944093812d162129465928123168128ee528812114752f5e0938bd69877335c61f8c3b09e6310266bcce719aa13d466b4ce789ee13fc6734f3b85da35c479cc3011e6f19ec38d4f3582a205f2799c27b044d2c56093812d16291ba612a86e88bbf177c3064f319ada0c0a797c1c904c7098c3064df787f637dc34c4037806e02fc0324f2d99e610f26e3c4d70a75187e0528095038518062a7848189ae143a0a1c31307650026240866480030b341228601028600040048dc68c03187c30e86410c0208d4001807a9b8f094c6e34f2b809e0654307432186421622794c48313613c9e023839f06813c96073811a9e47354433a4f219cc2132a788c0791e213c7e2d685d49e3b165c2d94dd7873a375c1d04f1b88420d0278cc19b1d653c5e2ca85b29bff05fc6ff817c9e2b01e4789c6eb0d220f0a377c29902020ada368c6ef0da13c460b88627086537a60088de89e1f0bb41814f0d8086022256dc59115b51b7e36086de9cff39fc3674f0b8b5a15342eb4f098b7a3c1e04d809900ea01cc2be85ab0b523be2782c0f717393c0e077843096ff134c2c68d08959b01d4038848895932dfc56683b515912dfe1db83b916fd3c061fa8d7c9dff35d425f4efd99f2172a77dc32f09c91b9e37386a5085d392e2c58e4a9df3156c29d4ef78b163bd66ac86f31de716646ab41e19aae))) (q (ReplayFast.packedGroup 6 0x1c40124c0780e201cc1704bff8cca05fa57ac07521fd2bbe0d482dc95d32ba46228af5048e301a574cae9048609245774ae995d209145ff4b07982a2c1c1248c6690470bb41748822a2130ba4169510785ce221286ac14f21a944161338240a09702448254c0d981a2bfc1248c568e5b00c43965103852a0aca880c1a10cc943fe1898024962f029c1204a3da1fa2ca451e8127162d43f65338a53025a2d1a533c1210246299a18fc31f0765277e24b849313bd196632c82a2a14b02448524e658b22399287dc3e506b53d665fb8f591569051e0a3817d033203b287cc5a11ce924be4b182e7125d43de1748302a1eb106420a89be8dff3f1c37f8e74a1c7052c243501981fe053480c4eef8b2a3bbc7364b37a1c62cda879c2e911a543c618890eca1df03f401250ed852e0a6401250eb80861c3a67ec59519f93dae2ca8f6aa1d3041c15c50e799e6009407f843aa1c7438c5ba50e598ea315c17f8bd4a1c7048c54950e18b5e162286fc2ed05d2237a86ec0df01c2162286dc28b0512235a86cc2ed10e9435e1748e4888c70fc423150d5884e121a231c32908c632f2778c1ef1de1434e1f2839ea1a3115c4ea50cf8b0e10e2865c4572195433620c8d0aa197117c4bd50c988ae214a863c51b0a4a231a862c1510915430e2bf8438a18306dc0b98e92a17f113463e50bd8126024417e50bb84ea088a85cc09304d609d485850b7898e133c24f8e60a16b0c441ae50b3919a149c44c50b184563b3411250af8a3a283a856c11716d542ae13582fca10f1c2472986c1210d42a684882b0a13b163472a4eb5865e42722fdc5fb1d693c0e2c681d69a0f21ac0f788cc8b93167c35785c88d3f10542d381171a0e113c09d86ab02fa1a7c781505fa0be0942853c2ed0e163e32852c0950961428e1768d771c9142861768ebea13f35dc7c642f385e6052416e509d865a25ba4b3c32f065a259a2f8c48d0be1426e6ac86f319ed426649080ef201d15ce2b984e6a12f160c815c421200d3de626c8f7889b7136c815509582a20b72359c4970d65424e2cf811708f61abe357844e9a1b03bc84946b38de61bc43598cf91a1a11e2833c58d03de419c3844eff891a3bfa833c6c11a8e0a9c15180ef0aee419c21e5093864a10fa848c1fb03fa0092847c2fd211b09e413a8512a1171a9437d8ef2a113048409484309b9337241fd50878ade139a2dcc6cb0b71421605e856104b2193a816c13b2059092e117824aa107045c5c9508187ea3f52683c5a7022e341a83fc32f065a25b277ec6ff0549341e68384788db73bf436d4d6f8b3e106424b8d6f0b9941f634f8b9ca0f7163475f50798e120a242d386c8a0ef12346d35075827605f2839c4531f5141c61fa8d749eef119c07d87091ac235447bb506f85ca3afa836c0fb1a6d41ae16385bca00709fc80150699ab219cc7b15067864a13a2832c70b1b75359623d8d651f8d418e38a90618b1a356282fc64d0d9d41762c38e708dcb1b942b546bd8d7a1ab46a24e9f9d3e0a92801c1b52005416e1428226a0b3045c2d38419091e373c683cd07089d38fe71f84e8a0af054480c5055858e16fa829c48f097d41466388360967b03ec59e504f82fa05fc01f810ea09b12342274cfd99fa355a33bc5eb0ced412e05284089d6f162c75b504981ce0472823c0cf03864116052840c9afb124c6be504381223a4a6fbc58b1bed1b8613f86e095b309fc56c5041891e40fe0da8efea07b1bdc81dc0430301351620c848f1a8940ce1449032a0730b7481bce930122066c6ff4e9385c23a4c16e503584fe159a819c0fb1ac140c613382daa05f02542574e9b9d362852816c0ef02f940ae1058514a0531454109839ca04f12342ec502581de1bde0be86f70301408e2cd859711fd4086144859b057d407e03880172029407680682da897b373c24784bca03714ac29088c8a033402c16e9017833605f280ac2dd05be01cc806501380e201cc16f4b1b811a025c0e18b1a994f16446ae4bdb97b6329c25d8bde97b712dc25a8bdaa0232f7465284b91955403e1448d60a01b0a6c14e80249ea73d4c399500b82fa060406081c2a013124c2cf8d770b913ce679c85caa00f1454288900587ce0d62801cd5b061139fe12482a69a0f1ab435a45f39a0e1bcc2bb85f28ae715cc73f4e8183de3a026b0c5911ac1400607a81af1ec13ffe48782ed13e13ff648788591ff707bc7ee4ff98a36394a7fbc38506fe0dcc65a4d059a0a16ca7fac41f087239f47f9c313008e0d02778cef1054d3fc60d88f0e9fdf107c024804508793436686813b1ce13fb61768d0e8bd317a42da4feb85da335a7f4c58f1b8510be197842e8d73163c6ac46878d721a1a7f3c32f1dc53f9620b8ee29cf30cbc73c4fe38b3207827f0c28705b51a8619786a09fbf16042c2850e9fbb0a246fec5911bf93ede7db86cc9f77163c7dd4fdb82aa0bcc32884869b6f134c2cb8db68bc70a242d285e29fb311644e14fd79c7e0a9a7eac1b51ae93f4e2d082ed0926369a7d8c58f1f613b8e2c78ee29fa3163c37686a50e7d3f3e2d485d49f9b07bc1514fcb808202227e4c1ef1f8f0a241514321863e0c827e2c45508613f0e0f782a69f8318bc0f94fbf8a7a144a740ce810b89093e03c824e9f7b0bb46ae4f6185da3d827ddc6ed03ae0a94352857908653ee606280829f6f) (q (ReplayFast.packedGroup 6 0x88438e861905c61de4173867118de2d9457c8c1d18160c3c08a81ce8eeb096c51487bb0ece01bc03987350eea1de4173827f1886314c10f87988eeb1cd4007801b0ec60b240ff8c3f18051d6e04c809705e91c762c08f8282cb01bc038817b0eb61c740b287748ebf0b1c784463b8da618ea12dcf070b7508d612d8235149a13dc3cf84f70ebe025c03a801900e6046c3d78117148a293c1e7830f1b3a0d3a3d7c5270f5d293600c80970132006c1078a4d0236290a526c0990036083c2238a76945b026c04c807500e63be2514c481012e423a12dc48104b6026404b82fc84b737cc12d47878136445212dc4810f821d9c17687671dce045c52541cf84b6073c01787868ec701cc0388e7a8e4728a4535824914f112062d684d722bd08d63b18235149a1c8c2d684810ba628b2391ca4d0e46446c04d809709611c8e04c80970afe161c2408e0100e229640398a7b151e0b8c3914a4d80e2296403a8aa0945b01c452c807314f6005c00e800f151e4054391c2cd0ef108d62d585bd058e1c8c276807314f6003c00d8a751b3e18d46d0823503fe29ba11ac07314f6073c0388a5900de28b404c8097048e3aa411a82cb1e911c8e04b8019023629340398a7b042a084453f8a6f0486045c3914763a302025c00c9189012e006428c811b230e1d8a8c4c11b0eb6461e08b8a4ca30b1ea48c1c5190f752a862448aa10f2d460604b80190236293408b875e853f008c010829ea04f122c8138484a2ff167c08b82ed06020b0433a4d2d9a5a1b8a8bdd17b115545f60638ecca18f431c45f851f118145ee197889e963f166c58f8fc68aef15dc1514d859b0a13928bcc1c922ef09543064b1d89a62c728bac01d06c145ce1db8ad6a2e325d42928978a2df27348b6c9d50a3227428b5c2e7128145a64e5851b139d459e40385191015459606280bf073d44d60199134857730ac5b782bb18ed300e13f8c02a2c7153426b85ad0a2145862c68d2c9d2f122c74b84848adf07bc2b7515f8a9a143a703c0131c0d457601f80889fcb11547f24ed787d23b5a577c1a315dd456e17082ab053a043a357c59f0d5e17328acc0410e1d13560238438800b092400580050c6a17f431686f903ea13541938b1c81c3037407084869b6701cc1398db2a2af115c4e84d9d9b3a367a001c3d300054556056805e8c23062c05d8610a2a70f641af467199de0b9c33846ad86561392160c6630d5a0b042bc84509e6f3cdc7874f6f898e033c2644ebb9d7615aa61fc7a90e6a07bc3a64631805e09247b786f88c0718c43014a81a2a630fa523ca470266049c5b14a47948e04a454051538266049c5b55151803e042a8a7c01d0681077e0ef824095432a9c23a8aa0a29b007c08e414387c2050a518c1291461452e239815aa293077c6a14b19824e2c628a3c3410042042a8a2c0d10815384e1c88e12a22f0c3c1e7834ea1170244052840a9ed300447b442d3851e0b4a813c1a302b12c3e0d38d96946b2c3c88b8a34a023032c2674fa1822e23da7b4c02106813cbe0118021053e1c1a77ecd15099d1fe60da87f89d0b06640e14e7597b6404270ed00b033205f2426c039021d212606381c2908f365c08e8091002201921efc3df06320d82296c4f51e5e18ec369852c8fff06d40d787fe904f0db470e47878f0e3da2006c41b001917ce24d84868ae712647d084848adf17cc2b785728be717cc2da4813a116339a227c8471026113c4258fe3089e1184425465f878e0ff2227c847102639d44228415104e03ec22b81170512169c42482a5109a19542d4865f0d520b04813844e9ceb211c40985bb1bf215fc2c9884d0876209c07788498512045c77e8e74908f211c742884a908f211c2928848a10f14942c690869dcb3b942e6514387c20eca8a0c1071cf9432623090c8a27f031c0de513d99e610e289dc3b1090936967248da50dc544e60248af48dff168437f513789fe13d463f4b9f8b422e7c6b84ddb817a376a89ac30b06ce10b41994b0f825a049c5874bcb97962f142268b3e80f7153403d513387ea1302898cc27057631d2813c2e5204d2b760568adc866b19fc19a512f83ca08a2896c58705b92f5e2c0857f02a2391c73747698ed216b43ae4a8996da2f5c544512b83de1b8a894c28b05a5449e27b8b9296ab016c02c805716f62d5427f8b72a24b045c3b24ebb9d7616d2891c12106054486091812114d1447e02b846116d53abe757805e9c2b16ac70a4f97851e0b9c15f407b80b60164289402d805a01ea37cc0b10df13dc62c88f969d0f16447b8420784aa081a597c123165d39fe6ac87090ce6351c73f8308967b163c743473f8e7e0a2c59e4e8981ee3a22313c1af0c4d447601c8064a137162c84d4e5388c2394a78ec5ad0ab2175a6d9c0cf1b650c1613f83048e0b162c3828f1c8c4f105c07b84310c4e35ea76bc26d1dad3c5e24d84ca9d3f3a7c87b4b3396662a1c0918b6a8e231c4478b511b80e201d42454f4b8e763d2a88cc57f0b0203b280fc09701320bf480f400181620002593c0ad164d445e0968121148d445604b84aea22712c426451118a121622887c48d0991406680690190049172620a85c8a21b065c332510b808e043a87fc19b02f5319e012814d202930560c1817f01fa3052592c45b10b929465288a5f164a28da622c24306010b4612182d0982b) (ReplayFast.packedGroup 6 0x236686d82a4907720ec46c49df93be27c25a6c4d7169938a60678f7e9b8b06d46e248d78176235a6edc19d1c5106461e68dda800306440004e0180aa38027f7c0d118293f6601391549d1f0f5c7474d9d803a3f620cfc1731b3905860cf81609c830314720469f88ae1a7a373c58f0dcd3f6e1e69084965f0174597428381620a0a3d2c0110f49299e0928a669fb3003c80f4cb588c2432a5b0c4a51fb52a8e1888b609533074411541d5808a07523bac39514d51d0e3a1877515320e041bc8aa2953332d41c38a988eeb1dd465b4d1b8afa161468d4ce789a6146c22a8ce69b1b0c446c64eb9802607f40308d7b044d371687b8dc51d71159e13e85430acd3e2626990730a323e2477d4fc585ce039a15fc663057d2e3e08b8b8e9e2314fc2b24ce79e22339a7e0c3a11bf60e7a7dcc1b10da5039e1478d4881b7036c073843a9e4b3c946c3843a9f530bc416f4ebd9d7a16d22b4c5251bed10462e584110ad13e0e29f90a69f033f042ff4e89882a163c7444f7f87ba30027bbc46121593d262c68b329e8b41843394f4389a60cbc7d48f119f12139237ac0f70de9332613b822a94f70cbc20a80f71e211dd653d8cc88e233dbc20584c68bc335ec67682da851b07bc57340f38eea2a0a002c1c900a2092401780670c6a00142fe862d0bc218dc0f9828d01e635820c5c18d03161c42680cd0104a12d362a681d90a752b162c6858f12e925ce22d845708be25ca537cb4d14de2b1279bc0cd03850b0e08b82c29e1308fc0f14ef9822e2dd2777cbbb16a6049c5394d7b84ea083a311c13d035e0b9c6bd862305a5286e08b8a1a9dd703d48074ed989a63bea6b6cd6d057d3b562cd8e529d930fd4741471988a61c62273c5910dd61714365865d09cd1b1e0f786c70cae139e2bb84e69d7311bc7364eab8b2241b2754c5911eed3a7e2938525133d268e83f89790656268a517c127025228ba30cc38309c618622abc5ad093e155c2ea4b7d80b643c25aecac916f92d3603b8a6f169a09245ae4e7b98e20d62717c013003e0432710c2751c4138960498e249c37040c07e8f788fdb1fb407b80f5114d38060638f189beb16b42ec4de39bea17621e8c3d11d71372e0bf803f02f9010602280410301371e06e815a9b3f00fc7dc4d9d81ba065c0ad4d778532047268dcc7106b926ce4ef8a008e6326cc4dc8f5111ed148e3988f431a3614a42918a029a373d0c68d8a088dcb0fcc3724d29893a438a68dcf43215d31be82f84e6966706bc6ae4af198ee31241668ba88fdf1fbc07b80fb0f9d1fbe3f780f511512bae435885d07ea212a123c07507c23b52121c24715ee2bac1218af093b7124c4ed4b1193ba124c4f74a49832e44fa51bcb33146e2c440988a48946f04ac0928a3694f729ec1be8aa4943328647a24a5f9502297a359ce6d08321aca62ec2ef051e045c2308eee98b711547d44c5388c2393a623c1a9095d30260848fef016d300613c8ed8974702e45d142479802311c1238c08980309241228c00987f068487f4c1584da0a12605c0bb1c5d1cc676487311efe266a601c04315e902de14a82b6805700ac1be80b697470964305468584aa0f241b784f714fe1a643428dad1c352d8618d843c969f09a410745058a0a14342c445038a064442563c18d158d0d3e27f834e968316c41644b0d8042047257cc0cd1bc52bce1e3830d0755197e2b1865e958f0f2c68d4ac380aa0324054425d80d609743054aa18e0e3aaa05bc0b700bd29fe05e856307fd183627b860c8cd719ac8944a7b94f62a741b88cbc94f70d941b58aae94f311ac7ec495792ba0b9c49448d992460b9c4ab483b85da0ba446c483585da0ba446d4823904620d4173883a83a307441164a5f97aa297c0958b40925f437c4974a75825604c40998b0c94df29bc1238243158d29be5618245169d1cae28583e704ee1cac1b04a6d9f02281246bc3c909760db41ff465f876a197a0aac1551ead1fb63f680fb0f991f4e07d80f70fa5056617482ed11ad03a6074815894d7032c88e4a5985da43ca527c90505ce250a526c03d00c91d0e3a18a4d197e0dac5584a4d86e20d9454f4a4586f63322515c107180928a633d8dca944f0fd426147c1882a3f123d7c07500e601c41718587091519c613f86708f3f06bc0b6475f882e03dc2184115a13604523adc4611c951bd62c5846b0de91b4e79b847a802f2c2c00b806f003a0064007801b021a3054087425b865e2cf208ac11501360074694825b0ece063c3d4853d0a9a163484f87c0879f16447ce425b822a026c8ba42338b2235da08ac25b022a1d7c8c2411584b604543af87b2822b096c08a8231858e17020c7c07500e6371a08ac11504b61d8c77387670ef2013404c808d00ea01bc03980710e6a1d6c17387bb050a09fc5d18c4318b62bcc62e8b61046608c41e7830f015a009c0c74619804e14c48aa86d30bf10f0e03c83c284b7045412d805d0c32003c00c810b012e046c04682c90376294230cc25b0c311dd65e8812716c918661648767012e006408d8619002e00740078071202a1de41738723822e2d9230cc74d0ece0a241728c0501de0a942d381171dd508d61458e9e839f1c8c0e78a27048628aa0e7c245048e29b208ac23504b61ea408a91830f65045604b80190236096c3b3807500de01cc03884ed14521dd413d821d042e)))) (q (q (ReplayFast.packedGroup 6 0x16b42d485d1003e008c6d8835d0a461e523ceccc3197611d45d64795996a46246714789865e2c723b4c00302a21da4737810323051dfe4bd8eb513251df60018acb227600923b4c0b702a2010437b47658b121d860018dee8ebb000c24d8abb0e0a1d6e24d85d48eb3000c8544757800607ec84884dd16b91d3e81a8747a0c21b723a2c2f10aaa175a33bcf630cee40d2399c49b0991130e6b984c28e5f153478f471fa21a060a2dbc19702e606ea0aec2d902b91656001810321dd15be292856e8a2f0c2c19943b3813e0aca02cc059056d0c2608b89c483c3041c04f8e5e82f3027c15b40a180f2094204fc5870875027652e8b3f02562f22047c1cf15d204ac537407b9ebe16ea02dc473076501662c3843c80af16443844055810a05ea001c309000601ec02d8f4d013e0274047805700aa385417e80590efe1efc3b2839f05da045c5ba8a4b21e204cc5bb8ddb1685016628b8e15013e016c02c8513014238dc164857f03c21ef4230817883c311842bf805702f21da408b8b930a4a1eaa0bcc09f013a0bf402c805b0a2614f47b58cf519fa123417484970e9e1d5c13785390909000e1848f4d00b601543be87ad073a0e7c19283ed03c21ed400187b10b2a1e72001c3090f5a016c02a85171e9a1df41ce839f07da07842db87b5013e02842ad809d00b2015c163874505fa1d7480082ed0e3e32bc6188b7519322a4c2a28127165e000c5ee8179160116de3da83250a2e027c04e805b00ae1e742ca87b1058e1d1417e875d05120bb408b90f1173d165602c80550b2a3b1429281e51e663aea0f0cdf90f62118402a8df90e661ec402b872f035606bc51e90fd0e3e132424d85990f2a16dc0f08789020e1d12397cdf90f621eb467b86fd0cf63d8c397473380aa016c7a6877d073e0284047840c86130c246fc84ed0142027c04e855b0e8e1eac3d1875905fa0bb4879873316a91d1e3ad83091bf2027c27680a10ab6145c3b082c70e8d1d8602c80571d8e1d842238b5b09fe2e623b0c05b00b2015c02a8aa902562e223a3c09f013a0bf427680a10ab6016c28c87bd0e8e1d842ce828905da35b427a8b9c8eb70c246fc809f09da02842ad805b00b2015c02a8733188a2e240998a5709ee290a399c129024e29da184c75b013e023c02b805506120a147a98a4686131e9c269805500b21ccc113827b1e8a0c22399c7a70e66015402d8f4d0efe0e7419281e509d21b3c33d8f630f6d311602d805900ae2d648938b82986b32cc61a8b9d89ee327a3adc5970eb52db61738c4519dd2d46083843e94ef016402a8b5114ed2a0664d8b768f833d94183475183ca02da39bc455102517ee2cc8e528bdb14d42ed45178ea217b404e808f00ae015452f8a37037605e40b981631eee015c02a8a3701de2a043e082cb0e6e16642308b6b15fe2e9c6e885170bf618da3e0c7371b7236fc3a747518b861d94047805700aa297c3a8805b022e2d9c5b5844316da376c1cf478da2622daa2f6c5ed231d1d4e14a90948c2b35ac5ce45ed8b861f042f6878d232203bc8928457035604d483e86128bdb464407781ab0bda11842cd8d570df6185408b81348bdb464407787c10b8616643a9913f0bda355a8c8c05700aa28da3e0c09d011e015c02a918f0376041c51b45ed8bda1f028c7c05700aa297a88fc1071f2b10f42c382b28ea33d343a881170b86447c7ca4e1580b6016470a4ec780b60164763518d8b2e147c729518b889a2e528c4cb93089a33428c3cc9b16e94616269851909c9460e2c38acb230308fc170503b808e40ea7a0c58d1e8145d64c6852713f903ae07586f6a2bf322c63f844d16dd31ae2ae856318d538460388e10a2ab0e4c85a4ba586220e4c04a8358948b0da4522447f998233441b28cde87c302f45d2431f88fe0f8418f4ba581762f1217dc0970ec60bea57bcbcd15ee059c5d24e298b1a163c4e64c9b993611342228c989937326c2238caa97170d4c7ef4b5d8b122b2e213842500492b2649582e712bd27165648b5d15960eec5c547e38bae12c21ffc3cd0ac20ffa3efc4cf033a131a382c5d9099238a4263470188aa1c120abc9c513fa114c4ea40ed82ae109c076465f817a0dec32f40e980d21c02056c1a105ae03a2001c0ad00051f563ea87df0fc533ee24b89f699eb33d467d8f8ca29f013c0288b5a8c17440c17b43af875e182a89fc45708c2240a670c41f084e0432632cce10abe319288aca13142a1464506511185ee40347495107888e3082305c499091101ae03582530c1543fe230845b131943de2c384210846424472f4fb7865e3edc77d50f38e163922878c443088a2dca86fc58d0b89432e2c085850a21396604a80a503751ab628e84d30d590ef62468e59077942ce077843ea15f15fc2ea50ad887210fc211810a9adb35b41814bf3827a199e173866717e515ae1fa856a9273296449c50a7801e453a589c19b1bc528e651c812b16250be61ec82f88fe70ba46ae47d38fa61fcc07a88ac9af316646bc47d58fbe1f5284fc523191142167b781bb099141fe4018527101541b60d5910e90e30bb41748870a0bf441c446501f836a1ff236ccc330db231325f9c2e705a5225e44b90b28fbf0ba417387de96572cac8908b48979f2f3c5e3855f17e52f3e2b1855d179d1f2e45b81b10f9537164a98dc514153dfe4fe81b11015) (q (ReplayFast.packedGroup 6 0x38f241fc1af1ec51db66ac8673035e3d8c42047399c56176a38fc7610a751a0e34183b7076a2bea341cc7907762bf230dd1010cca12842ec41818e3e0602237c99304bf15cc77b40099bf200220f0cc0501521e8c34185d2816b123c260400987a602d400490ff03c2163484e898d200621020f0c993107e261c13f81b50b323742004c00908de15cc2c681e10c36118412f461b88c222620f0c10703c210fc21d80491e3515ce230899288df11bc2b985910c36097e42087091a8e097a30dc5911ca9155e083910288df15cc237889715cd11be00485730b1a0a542ab8e5f03ca4274696899887a7426c4cd40b59bf202d215dca471791075617381b51e62039a05ac0b5163602d40ea82bb1ee20f4c23790ff091a186c81f91748c3714944c581b51dfe262a237c9871ee206d44c3899308de3bfa1e9c0b521fe0aec7b880b500120f4c0778647126e3bb444c43d39cfa191c4c69041130907767fa8e6683ab0aec05a8009059207740ea8423084243fc08e8b6b016a43fc64381dd0baa401485f41dd8b5a43fc84f41d580120f4c07f81050576186c01281dd03aa0b241d2c229074a089230dcf2f08710f4e21d8008874b032403242bb92fe002214fcea71c3909ae1d28936816b09ac05a8f0b0a4505ee14f8e7a816b0024554899701de1ce4135817b0936128407f86650236041424f8163059231dc5b78ba9009e035c3b680931e3a019470b8a8b18fe1e0464683d3057633b41348c4918b202d430d42bb857630ac89b88e88f0309b4664476d8f462f6417f8c591586049c5454739822a1db43c08739051635e2573c6471131265e0048f5f155209ac1648ae70bae15544cb4ae780e201cc08a8af10ed9265e13585d7155205ec1648b0f093e1e8c4cb854d0a45265e59a8b6f02422f62135c99702f6128471082f5012609aa4cbcaa9059105ee0048aa915ce37d42ec85db0a463b4c2bf82c9191631fc2268b6f1dce365c3248ea7014602940db843d02f643ac4cb4ae788ca2aa45734af5932e1e8c34180a895cf0b245734465812e028c2324ae7a1720bd2135c26b21612b2e0d09016955300244e2ca2b12ff041c4e2843a92cf259c4bf4aa18186021a001c003230529de0018f2c9487000c708470580061c120eac00303a9271600190f69347000c88842478006091a4cbc0031e4126260018f789303000c70d497b800636424bac003180525c60018aa092db000c89c496b800630024b4c003227925960018db2926b000c80e493380063b5a498c00318cd238e00190189123000c57a488f8006439a41ec00321d9204e00190908f7f000c80647bd800640523dbc0031bc91ed60018f9e8f63000c78c47ad80063aca3d5c0031d811ca600187288f4f000c72147a3800639823cec0031a4d1e560018de68ebf000c6ee40a9800602a2380c00319fd00960018024869f000c679400980120d3c4bc897520aa224441e88e503de09fc1448cd715ce0b947c28976869f0d3c004cdf9001105063b1849b0ed10026004814084bf3f24476414184be0502362c99b12de1dfc362898c8ba7000c85b40098282002465a85d28d9b266c75f88408ba710547f3896f1fc6223a004c1410012174c2abc2950b5a155c73d84808ba72b1429185d308aa1dfc58e89988ba73e94323896e82832b140a045739dee264a232c003014a422c79040099bf20022167c49b08c900262e98009059e25e2232c75d0e2215fc2b940098ba6002412fc25f1336268c232881284bf2b143848d5104be25bc839898c84bf2b1412f40098ba62b14004896d1f4e266a004c5d3158a1b34004877f1e822664368c5ad0eb91b362928ed50e12354462d88e28ba7174c4ba46c587ea32f2349ce79176d1a1e0f78eaa8ba73adc4c944fb827a1d7c73982d289a30b9c66b43bd83de139a1d3c2e71abd0e96498852512690d3e4bc8975059f25ec130c5250bf505064c98d590de60504779425f9ee639520a0c46b132504fe09f81411b11077e03b817a801337e40ef825f0a9a135c2d685d50bae06a40048eb10b11097e291825f12de25944b585971fd1097e29187a303be148c0b0813b067a09841978b8104be0cbc4c18997059e383212fc32f04bd0b3e36686a50d8a1ac420b8f6d088a11e212fcf4113023f944cc41df9bf2077c240916313622d320efc523069e148c3d181df0a46104c5628701065e097c58e899684bf3d0477184551331077e6fc81df12de25b44b289690a4a3fa42cd88e283bf077c4d8848103be1e9c29187a30a6e148c19e8ac5082e097c49a899b132e26444d1859709a62eb462782cf1b09097e20b83a3158a1c0419786d11e82262437684770d260ef20efcdf903be0b34291834f059a0cf412f87a6859b135c2a6853a84bf2b1429187010f46171c20b832f189e1e745d68cbb074a0e9c16682cf192a174c29d8cc509a2137412f8d8521f632e427d8687222d0e9e197893719ce24ca1a7c96f0f2a25aa130c52313261e544c741df83be098429a8d4e84c3077c785826112de25944b4896b0b2e11547fc426183be3c2c3d38f0b067a148c38087a303b2171c1978c9519761e7461b83a5074e098429a8cc51c2e32e427f834f0d0f1a1c2a5470192ea264c4c88701131d1e9e4bf8971130626044b38f408f4725ec4bb87958b2e394a2e8c32f1e81077e13881df0482) (ReplayFast.packedGroup 6 0x27f423789ec956b3b34032803905712ac62d8899b1332267c6d28992908b0cac1968844955f2194293886a955b0cf46f14a9f899e132406883db08152a6e59d8cc915690e1623a8aac86ff2cac0968b18867f1b5c19f837d953e0df41c5837f070a2a6a39dcf4b0e763d746dc498d880e0cf44c64a9f86fa2a7c1c0837915612a7e54f8387197d2a768be8ddc88cb06a42324603880e2a720fcc02f049218dc30181f8945f2b3c5178ae2953b23b44b78b8e931b0df4362c5b1080e1b121beca9d131a0dec1be8ab4931b2abc1c18cde92df266c4b783f5131938468908a5698bb067c6e3908b099d254e4a98a0b18ba247a6fac58708421f9c15b4def8b5e25c2559cd2b156536d66da886e9bcf117c87f4d73907a35ca6f2cc2702562d4a6ccccb5213d1c7e20583dd12f6026c38f4ab39da614ea552caa51566294a231cce9136e275423189fc828f051c55a4a6f9b3229ba6f1c74304d5377669a82b8953b330465e838915390d0e0238342828f2cec09181469bb7008400a810c9ba3044c15c4dc18126028c0de4db98e763d3a6d9c3db099136c64f28497141936464f684971429362e766806502120ae26c2c46d13f935e60e4800522ed31966328ce518d2158466f4c8d880e1b5a588cc8d162135ce3f382b29ad7045c4904d65822e240a6afcd99161e17626abc11712310fc61f889b6962327fc24b8b10991b123c58841c5819e1032022c2b1056601140e24c81990230b427b8c8c9a9f02541af4cef99de0ae2696c5191a4f134c7db4cff84ee175a4d1c5750865268649889a30049116622c89a0988b120c0d18d8a849734cc13781e504952b2e0d787fa9347053456589a292fb1f7c0dd4847801225f20a3cb931b2e1924423819916762ad40968bf680ab365c75386490122066402a40e5823a365c0728146959b1fdc5ea47fb836a1fea3fbc1af0fed1ebe1ae831b08711da63d78c448b6316c412f43ff959a1da205ec0bd07fd209e05d8826815b1604056415d8342057267ec0cf1bb52656004899481b3162c714400d81b2003267dc5911cfd0596773816499ef013475742c18b4e0b02103c1c9040d302e0c68c0a99eb11848ab45e38b22178a413c3c9104d24d680989348fef06d43fb4cf39ec62082677c0470225339e191857f0a2902b62c380ad0be531ae2bf902a931316b44c44a5998d610e249dc32d065624ea4c4c98914b1335e0fd81fd055e1c12664c12317250bee04c82fa8c8f11743234cc58fce204c15c4cc3899e3dca589cb130bb11d66210875898d70cec19c87e70e0931966358c6481d7162486e80ea9977256428d8952993f0d4c38e4c9b9416146c5084c8b82a23a4a63cc989126d036e06d811c98b7116422a88a28bab247c28d89248ab304542d685d509421c042ac8f1d04ea316c28985831c2610e256ecad5139100a664c8a93195e303c5808ca1005213cc56e44db822a15fc26d834e95072d940958a8298cf240429288fc98b7144c2888e132185313e28d859692af0e7c1d08353068920d65778e928b2f20d44ab45719c9615c42cd8597204623cc7f3891c93b7125c4ed40ed853a03b261bc33b067220f257ecc3703fa07ec57e4c49851e0cbc3734c458f7e425261bc2b10572040c41e4c038b2a0ada57ec595107a0aca2efc5df15f902b624d80ac9803429426540ad815a17625dbc48f13cd2eb60d184ae9753186c0a5849b1bc52e76294852b14152e0640980b696df26242884b5d80c63f02424c8491c0a060a5adc09505092d5686e810c969b024c053840c8ff306bc3fc4b35891e27ea57ecf0d1c0a0e8257dc339111d2bc667d89d895cf107c74b484da21621341d04a59869e16224c2c091012a12b24c1c091205d24de20f85888f6f13543db47e782121f9a26ac4d50875234e25884ca912f1c041d0415f81ba057a385c70b0b951f9e08080248fcb0e5426745d38ba61e0e26484a10e011db66ac8d0f0e2a2bea378cd5d025e3582359c0ff004915ce2af830085a70374086425f91a6097c3b6858b05a62bf43f384e1835e3ef2169c57309c1097e3b6800904d6234c12f86b30fca2bf4292889705120bb416989830f061bc424689371cd91f96359825f11a61db413580090fca26148b886f11cb926166e086f18de233e40a88d9d08f612347378587212a3a4c0cd897f9b96000a3f2cdf70a4a225c4c182d385120bb416946b384d600246ce82950fca09ac0048d9d12fe09ac14a825f11a62bf4292898315e21aca49bcb9f02521b4a3f2c1510ea63a4c0d4876885df35740d582ee89c3398c3f242efa0ee1322169c58d0b42125c20c84e084d72964135899311da00244cf858d126e2cd44c2870305de33e46d48d71091a2b9c1694b35926e0a3c1778b2f822e125c5cf4ae782763dea270cee509c23592135c76d04d62bf462e8ae695fb37dc469c00911de2b9c76a426b91a609ac76a4afb8abe172a514c27f14512bc6235917095cf00244ca8e9f13392aa62a7855101512966004893905ee32d419e8c931dee1dfa49cc93905ce29644774a7796ea2a4c0938bdc94df3a9c7ab4a1980f228624c3cf6914ed1db62308ef711d9073e537812b039d11be09e9058801337e41e9800908de1db44c3499796c2126c842476d8b1a09843b64987a1361fa2382c34f0875175638285d491d3107c73e85f30936))) (q (ReplayFast.packedGroup 6 0x447c1f18973189e11fc20480cb0e75313e17b8e1497ab070c5ff42bf8b42172c15f871697a30bdc121882316f232742268cb0948b144c4bccfef0455239619f9145045511fe23f8ff711ca32fc1b68cb892ef3dcc23fc97708fd259e26e8e8b167a352c20983230762259a4bbca45197a0dbc65b48e586f20d9c6654847958a25dc4bc884721462392558c77315612d3e6978a088df7319c48146c5867a1b122d9c523196511a610b90ca84d320ec497872708d214a419684350d461a9436586fb1cd216ca127c24f04d22732527cc0f1926138c65649e392aa282450690d71409272e8b489d488d324bc2348727949e0ba417688d48d5b033c7e04229845a2d3c11443298d5a24e2134c329065a26ba127c32b065a26920b2cce912dd037e5858db91989005e00b80df02ca09a414a8d3322060dac0fe82d31aee0b741708aef1a6607f4881810d1cae08bc0cd82e501de426c2e180d903ca093c52f84cd04260e5439389cb1d7e43224e5c0d91395093e127886e939737847df8b169003278c4e58ee1100109a62e1826892fb25f42674a83a1921fae75f90d084d309a43d280df03ca24fc06c82f71506087410987eb16ca04a46ae47eb85ee1e3462f8ef70fd52e9e4ea8e8910152dde4eb8e8910191a166568c5f186232943428c98927f03643ea883b125e1184843893e95ff326c88a4a83950631d244bc83b125e36dc2cb4269802e037c6e88061001e33bc0b2822d0452362c134889693b732244ed8c8682cb170c0b247fb89a614646b9416596ee0a540b281fd01be440c0868d7702a60b741728d8101de3dcc06c81bf19121fec5668bd5035e3afc3e24acd93aa3a6c4fe47fb837e1fec2928acc8ff706fc5ea8aff174e059c3fd4b7796ee059410e82f7037e037c7b990e496ef05940df87a514bd059606f8017057205946e8493f9ab23a24330893f1f8a240258bcd590e121c546a88e4913d105960308b1681bf005c5bb81fb03fa037c3ac8b0b0136025c1d9816500c62c660dd91128eb30d3c52c41658b860ab43ac816495ef3134630824516051dde5e8812916c912b641d8c4f125d05963f3834f06722c6206fc1bf16ee07f40fd801701be018c10981650566040425687630fce0d3c19c8e91158602942e1840d0ec20e642c483530b5d12b65bb81fd03f60bdc3bb857f069e41ac256477785ee005c5bb81bf01be084c0b282b3043a18cc0fd8bb700e2045463b87d510461dac57b827f0eed2ede5db87e682cb079414a82ad05ee3e541928c37022a34bc0b240df96ee005c06f82b30202386a06fc295055a037c61b8f949bdb13746ee90e096ef005c1588d330b0241ac17b90cf186e12b608a84ad18ed17ee25389b31aae2dda256c5fb125d037e17b8b0b0959005e00b80df153a404455a436586ca3252648c36f06d232426bbc29522060b4c74949ad822e24aa184c5290a5626b4184891e927726dc47b884b137209fc8bf40df8b86037c14a910306d634cc0fe893b021a037474982dd0336297a49dc0df1a6607f43b181fb069e440c3f3829508720c441b58a5f1cb22da436b88ed84be1fa43b98f4913251fae419827f12551dee0518d8b15311dce12f88ed05da267a06fc0df0eb3025c04681bb1dce297a06fc0df056635dc51b40df81be376c1a185c304d6037c6ed87590ee3383c39d438399262a4c1c18cac8eb30df413546ad9076165c6d1916109a61394356832d12760b9c478471f9c7a1faa06fc3b3002e390c06f8e591bda1c4206fc01702021c7c21c81091c0e390c26784c9214a037a38fc5870eb1141e2918a97193a0dd465642fb8b120c6428385050a763b4411540dfa116102c05382410e3d005e0df80df011a1d8c17d8ab51caa005c256cee70136025c0df84ad01e62a243b587730ee21dea72acee714a1390e7fa8ae69c7b24f447b8623134d38de2698d729c57024c1074e29814e2d6a06fc5c301bd385649c8c749b47165c28e883a9ae716346d140df9ae63dcc19e86c5037e037c6b981fd080e0cfc55a821d217a3852305cf730c16294470ec21d21c91e963d2811c9ae7037c0fd81fd1ae6008471482951c3a2ad404889830efa2b0a714c1bf05ee387410e85c31c2936e60108db89c3b008470dc11d1c2f06fc52f4d8b814602441424ac382b63a4a1b5cea71ba60b72089ca9306d6326206fc0df0572044c01c8b1681bf0ac415c80df0b02362c0498091012a046c69982f7037e297c56185bd037e38566f390e49b17362c15c8b17837e192452f4abf86be2c5c559413d8fe2250442989a5137e359403c813d157d378e28c886688df11bc22d89fc94f729ec4354c9b9936147c2928a06849f26e4127880c93b7276c5884ddd9552144a6dcc3b1204d29ee4db89d5101629ec50447279b2227544958727101536964dc8a0d13ae29ec4064cc9999227f2693c4dd0a7533264e389a913ea34b44fc4c8386a61c1c8144c57873218fc6324c519622321a5dbc33908712e3e4db8a09141e349c4ea4b3b865e27524f4c9e91a962742595c40d12ad2bc61aa84d70589276e57889db0a32124c5db49db93b6123c4f54af1965614645784b2b93b627ea58cc39d06a60c7487049df963232224d9c9b3091e277a58ccc83190e315c2b18b10840b30f46288b93176208146564acf87be0c4c1d6840d073111be405892b12be) (q (ReplayFast.packedGroup 6 0x9dc04c8537067a16f454c857f050a353c191427780de005c2ab80d31b3101be2e1806e81332ad454e827680df005c19482b3020e03f415881fd03f6079417b80d308f22bf4698807300de023404b8099022a28b41428583112e446c25883a505f511e607e85af020e0ac406c80ef03fa079400e8757074a1bb438186eb0d4a33e436589e308f233d437190d088f311a437189e88653170c00b80d30b0a28b457e801508f20ca41d8829705321df415681e5023a0bdc44b8b3109b204945b244d981a61614516801715fa0054156831709b2060c26284ea89b33a840428e050e8511e62c085bd0572005c0698585145a2bf400a82970b0e0c5c109822908f20ec424581731dfa1f943c04479802e034c87482b901b20e944978a83125e036407782f708d231dc58b8afe874b11842b84329855a08c614c81810dee085e04280910cc9084e11483a51c562ad2069c017062e085c14a91032182155c1188d3303fa1d8c57e909b01a613641a985130652083410982dd02921c041cf4431883211e435a8d5108621bec84989d689b3036465a833d09b21a4e3b986cc89b3093c63d40d3862e08c400b82170aae34cc14a910321821d8c57e83eb213607f4069869309b20d4c19444d98c921362349c64914be2ad413bca6b1801034e2a8854f0c9243041f580d903ca0b9416e82db029205dc1178aa9096209dc380806301a609ec5448d031b6909de17282768b7329ac26744d985ba03cc0a4806315510ca685e908f010a3e2a13bc2dd02e605242a784b1099a29ac19442178462005c17b82170566041c13b8afd00e601bc0468099022a0a1426c892f15ee1cd226cc11505ee31dc2cc81150ed61c9c41d84610d261dba234cfb113a90bee57b8db5196109de26c8017042e0acc08382b1046211a418d835305f632d413b4469803a005c10b82b10f4a0bdc18b823108d2084c10e85130a9e15443d1877688d3005c10b82b3020e0ac411885b903b211a4135833d0e7511a626c8c83073a142423445b9948a326c1cf833c88d30c4c693422d925e3adc393421785320a5c2c38017023a085c57e80970136301488d82ad096208b404c808d031e190c1428224845b045404c808d00de01cc1428bd0842f0a6408e8231042e0ae41168353154632d451b8277843a2a742dc422d842e0c5c00b82b90e3a084c7ef8277003a0a6408e854f0f46294210bc015003a0a6408e8297062e08c400b8107055a085c1a98357196a0e94321820d0f4616e42348a5e842f3f7c38e8277002e007414c811d05ee0c5c118854f0f4608b410b87778b721ddc423c461125d16e617b90e486333bdc497422d85321c7400b8107055a0c5c1188fdf04ee00742a787a3063208b41cf840505090c6608e826b14be2ad406585b8862f005c18b876315fa0fac2ab831907d6129c4ed85c18b863dca1f5c151084a0ec42454319802e0c5c2ab85c11ee60c6425383eb217a0d94718840d18ca31421f5c017062e0a542ab85c11ee61d8c57e83191a66440c1b582dd02e60fac1a98e1d13190fae289821314bd0f9e6938ea302fd0eb61d683ea86cb029c7cd432986d60b740b98a5e86330c5c14a8319063a0ca218cc231002e0c5c14a831906520c7485e8c150ec62bf42ab854f06a63dcc5ad8313062a4314253840d13bd0ca629a82da8633170c18c431d9c0609e47cd4319862e005c14a85570ec62bf47b9833d0d8a101c4bb831b0a02427a18bc01707ce0c5c00b832906320c741a88364863b211c194831d00462afa423c329002e0c6418b835706cb0054010801d0046349c120809301460d923bdc4f509e630ba3a1c0931531182e2bf857d06450ca600a8021003a008c18b80170652349c12080930146029c1b2c08517aa12bc3be432989ba0c5c00b860b1c8a0ca41b28063159d0d9618988e507350ca600b8313223e25cc203831709ba182c72280170626447c1d88743080e008417b8e0506520d9442380ef03010d961b28c91191e0dec64b4365993a0d946544743a23e005401087430ef6211c3329024908f2b1442386ed0d4a259a305c313075a182c643839891cb0eb41d880211d1e103404880cf17fd182e2038c74862f005c18b83e796362bf218bc5c3062e008c321831b002a008400b831907ce182c1a985af167a1e3468c8c71010a2eb4112460b802e0c5c188911f0046190c18d801507ce09ac7b983a511ca2c3454e909f0c160ab42804bad855a060218cc07506322bf259ec48509160fa45d6494f929e0b9c48d43178b860c5a3c6c093012a156a3c0c5870b0a0c8c5168afc889f0bdc2278c5f1602091462544ad89b2339a18bc017138a319c627878100c238140318b5b064a0e5c60a8cb303ca084c1a283171ee60bdc3c684ad09d732846528cad1bbe2c02256c4ad09d51e3600b89c505ee1c7428a80550566164c3c680ef1c962cf2659c017138a3dcc227822503b22ba2227c2f7104632846528cad16020edc2274b5b96b60e623c0c017073a0e7c3c090eb07ba3fbc2068a45045a0234067850915fa1c1c1568182989f005c4e28f73080e313c2dcc33d08fd13ae41d892f0b7213aa5adc3dd190d2cf659e89028f031e042ad8b5b1531326e1cc8c7588fe09aa633c01700ea2bf418983e318ce31d4643c40d00c60e7263ac01700ea2bf4189839898cf005c03a8afd0626) (ReplayFast.packedGroup 6 0xb6c411811284cf33b468d8ab2828f005c1638059055e089c0a3825f8b621dcc4cd899f13321fa40d790f2828f051c36b80d11c760a120a3cd4f1d1a305414280a704ce349c1ad40598132005c02c821f0432051c01b831703060adc60281b703722aa48654147802e016410c821f044202641638147016e00dc12f85b90679097e26b825f18d610f212fc26b05ee09a465a8cad18be2c04607852904922aba0a3c0391a6a0aac5358065011a024485e814704be0cf42668e432149097e13580950122097c74888d284bf376c1ac847e828f135c2598f091d260b4c6e380dd0efa123419083110a2614f40a384eb04be0be422f85bc85f341fc0d78bee84bf117c342414784be051c22e8f6b173a16f20a3c45d0d09016602c89c5067a051a15dc0d11c6240c414241c190ca3eb4341414780b22d4400b82c70316070431382f7196a0e0c4978529028d070600b82c700b22d440c582af055607043b8873b06360d5c2829145044d027e437809f1429070600b82c700b22d441be818b81b216c4349409f84fe0aea02cc05905f2062c00b81c10682027c02c82f90316005c0e086470683135c15782ab0212040421b831103bb180c2c441c185f2016400b82951c26070405b82110a2614d406982da8383005c0c5829514de0b1c1a084eb00b20be472082af0202034c16e82db047a422c561845f03ba12340e0879509b211e217cc0590132062c1a08017058e13ac17c810906221b5a02cc4d703160d0400b82c70cca0bdc135892f00b2044c15782ab06fa383c695802308421404282853b220a089a332c4d70316005c3b18295087e335c190863784163c220c5c33d0cca0bdc00b82c7068218dc0c546839d7e2822332c0170cca0b1c1a0818b067a189a332c017058e0d040c58ddb06461dc400b8323058e0d041be818a8683005c163859904be0d042948e528c8f16e410882b685f310ec36b857f0b0e0be473d405989ae10f42bf8421200e084402c43418682191c00b852b816e1d8c66b45298a5614a44a94647867a0d0400b82c704be189c17b863784d20e0e65a83828c4f005c163837d196a29bc39d83d916d228f2301c50908e311c4113450989ae082c0ec8509112214ea1a0c637002e0b1c12f862702120c4436b8341042a11c67f785128683005c1578637058e097c313810906221b5c7208101023a0264069908b210a0704301834108e216f21a0c45d19590c4618883408c6f005c1558627058e097c1be873b08720f642bf8e7a8c4f005c163825f06460df46ed87708c0714ac294847109b2218a27dc95f101624ac4ea84fb13d9160e4e689e512aa189c40144eb8ee6266c4c9907b108113665178a7104920aea23cc7c5106621bc231c1af0da50c262c68fbc84ef29c451782bb049220cc3e284e110dd062e06c877316661fa2069d0bd06ca102a04cc017058e034c2918479006e088410f82190132058c15089c51ee6305c5848c69187a00bc31b824903923e0204cc30904ee148c04c826b05ee10fc1928de7074a32b204cc30905ee00dc291803914d60194048878d1b0e453c0c5892f195a0264654430984ee0a5405b86ef0072019404884d91585062e12f852308ba06fc60b8ce5161231a45fb8cdf00ce09243ff818b1fb509de2758295016e00e403282d32085034e00b82c708f2088410f821904ee034c72f8b5114561c7401e8b7c81a70c2413582f7006e3dcc30182b70e3a344419e84630b06034c60b8c691612092441146039ee609ac17b8d3514d60cf4231858301a616f65fb82ff18d116e621d857f212d09de00b82c708f2088410f830909d605e418484eb037e09ac17b803914d6019404885b91b0e379c4c18f7b04ee24bc73a85fa84ef0bdc2c1859904ee32b2275c1bf04d60bdc7b9826917ba32b43fb858309d50c2601b8295016e00e4535836b00ca024485e8e9305b616e40838753067a3dcc4c286c508c611fc4d8853518ca0c245888ce28b730374048815b05a613664c181dc88f311e44e284d886ff0dfc7088a3e8b0714ac2948dc513e515c61188043030113ae2938f7e89b3005c16384eb08f206fc26c8e07214e3da41358de7191a0c4408e87e7147913ae23c89c508f2005c16384d91c0e3da42b8831114de323427545718ec61f9c5c044eb9bce16c430144d9880e0df44764479802e0b1c7b9898c88c7118c1278cbc865b368c393883b065a0e92232cb2118990e962cb892f107638342cc84711a0906660cc8f2486cf018c68a897c86870d0c06c8ef71bc22dda1a1c7d50e4e1bd4497432982121d62190c10912d109de725892e82270c8413b81128647376c1a14321991e2a341ba8c92862f34d42dc42fb95ee1b6213bc38106ce2a3a134c7d50e4e03dc1344217935e200c5048865035e09fc37241778c8e24ba079c58f2145034e7b98cac813325bc6748d84810b31c4698905080df085c0c0401780de0a5400b876315fa0c5c04c85c301a616bc383832118e234cc88190c103fa021416e82db029208f438082dd02ee0e6c10e80f318e631dc34189aa81e703cc4d5868318aa0bfc5e940f397b20bfc62c4085a17a0c7404283e6813301bc14a9103002e0dac18b90c10ec62bf41f58277013203cc85e836508ca102c4694277802e01bc88180fd1a6607f43b1876115fa0fac0698295062e155c17282db047a))))) (q (q (q (ReplayFast.packedGroup 6 0xa647ef8b8b2196047441e82150432076401f804b064a0e440fc897d0156062c0e790c88317319462f8c0f1b26312a04fc2f7002e0b1c0f2821b042224fc2888593013e32b462f8caf1c96157c5d3409f81b2027a0bbc01d056d054e16d80e705f9026600b82c7003a02dc10f829503fa1d8c537803f042200144ab8405012e2aa404c80e785b606841704099802e0b1c00e80b7043e07f4537803f000a255c1088535012f100c05b876309ae144c2888353102603b488c8153058a08f4380403f837e00b67b98a3c805335646f0866101ce258a00ec02d020e005c15582af000a13b4163802905ee00fc03182210432381400e8775072e144c5ad86490132135c28a857f0a26153c2a8853d1bba1e8c694817f0346025c423815588c207ca04bc2f7045a461a00ece050206041c04b834507260c541898023003a144c6f6855104821f7c7b9822d089d025e17b84ed06c60e641a983550c92025c04cc07100e60454102884702ed025e08384d70b2a078c11d80a90a6a025c3ef8f72812f0bdc632822d012d00fe07e8103020e255c01f820b01320e741a285090e0d02661a98643031e165201fc22708e23fbc0688353031e097c2ca4029805a040c083801705560abc0778005058e1d8c01f859506a60fac04c8215043208344ab839d0e1e344c18a87070a06055416e813b02e605243808f73005216f46298fff136610c20aad08f03360f9a014c02919590266002802d0ec6005c15782ab007e16541a9810309ae041c16385130a2a15fc04c847100c60e5c6f684ad029214e48ad409986a6135c28a857f0a26153c1f5895700c608847028ded02922bbc8ad82dd1c0213347b98e4f13662c1c5758cdc812f32bc6568c0f1862293c296402d802e001401680990432135c04b8775072e430c28a4097800a005c15782ab005a086404c82c702aa088426b864900c601840c58847012e0e4c289846103ba2c2c57380d30a72078a0eec2f7108e0d9c0ee409787320d5474882f70c92040423081dd0872025c2bf8b6f0a7a07ce0f98a0d10de41ec50a41f39bc216342b689e5165e24820eec1bf0bf6129c5ed418b85ee18cc0c58393063213b464c8ca5160232b46078c5f18620f2403380b3022a072437481851bb9062e7488399069226c412141558ec600fc1944099802e00b410c8221000a018415582af01de135c1638e2f16aa043416985930c6602643ba85130a7a15440aa82f70482062c42390c90f321184621827f21a1062e57488230315055606c82dd02aa0b942308de100b1062e06c8e4b1afe01620aac0d905ba0b9472580590226172c20a8e988133036404c81f31bd23bdc62b8ba6813337a40778e9305ba2bbc1728daf099a3dcc62b8ef7159900b600b82ab055e135c002802d013205540808109031610dc1c881dc83170e74748835306aa062c202809704be1f9a04bc0971631097e26b820b03c608ec82d424385ee3bdc497893b192632841dc8b0083173b7c2068227011a082c3f341559bb6062c04c8017058e00b46cf82af01b205540f9c847013d055606c82f71dee24bc02c8c9316022a4c6568c0f1bc218642af8154813300b417b801705560abc26b8005058e07cc08081090c92026419c84371e4e162428285010b26089c0c7827b004a078c11d8d1d048611844978d0f143a04ac50b424385ee392c4978a7683e707cc04c41f98e4e1cdc49741f39bb6062e023834482ef119436c415581b2343a089c03313ad00b600b82ab055e00143b1802d008e00fc0698ddb0689034e19c87e6807f135c31b402d800a0e74002802d002e0aac1b58763055e0b1c1a980990576089c105820d0a0a0ca43808d2501b20554172819b007e027e86484610fd500fe77b803f013d02661d08004807f03640778413007d0166406886f035e369201fce8b00671fc42708902805b005c15582af000a0b1c1d082bb044e082c1ce83a1057606fc1b5876309ae0d4c28687e71ee603645aa803f1dee09da002c099000a058c00b82c700b2148c150802d006e088410f82190066099c0c180b703720bdc032803d16a20cb46088c9518c230cc5818249039221140fc4033820629ac0328095020e0cf4089818a805b001400b82c700b200b41338c05006609ac0fd81fd0552034c4d085af0e0d034e17b83250a4609a2019c02d002e0b1c02c824304cd00b60028017058e041c0c5833d000a041c00b82c700b2148c01682f7065a2a5c64a8381195900b607e8103020e005c15582af0ec61d841be82bb044e33b42f082db22b6008c18e836502a20b12002c017058e016429182a101a6099c12f80370442087c10c80b705ee00b4192803d216a0e940328c9d182228945818c6118661e340e4800504c616ca016c2f702ee30445128b39160631846198c95006609240e481f30c5e17fc0168d5c84bf005c163805901a6099c12f83250a4609ac85a828505ee0e942834285802e0aa40fd8059058e1d8c7b48dee84d70c941338523016e0bdc134c3a5216a141a133cab10ea209aa12fc059002e0b1c12f805904870df48a9873a81a7005c1638059055e0aac069803914d60194046809504be044c19184370dde051e3b090e082270d7c23f40d3802e0aac15782c700b2051c10a915d19da148c121825f022642d436b8e0701a617844118506822733b413386d701a6) (q (ReplayFast.packedGroup 6 0x2b9408f8ad2811314ac00e83570b1a426c1638367056e16041ad40879f962a8431980870112089c0498013041d0d9e10f801d1ebe357c1bf8b131a4625f40468cd686b7012c6ac82bb05ca1b7417f8abc86af0b1c84d87a9063a335c05b43558c2a27321a4c57f0be50d0e7d789cc86831e0c661432d828e35640b68613135a04d20b6c1471ab2357430982e5026a0b747d0813b20e205b43fe419f8356067c7388d5c8647202c03c8ac08643051c834431d900606bc134c9e5100625545f989208483187c6908b1282eb04ec7b98a3d035605d40e1809304822ba413442fb975217ca0adc84b10ce214c6968864818b17146ba867b1ec62baa019c0ef00660bea02cc0b7052a1d8c062403381b2356436e804b05ca0b7406e815b15de176c29e803300b21b8458e884b065e214a025cebf0096357218dc1bf0b1a1fdc50d892084ef17146ac867b0d5609dc41988591a8a217218cc95f125607544fe43158482350c05180a70aaa0c5218bc14705750c563f185dc84d7202c135895e86232b2486884fa83f314d40fc42fba1a22e3a17cc0d9057717146ae867b1ec620e41738832850b1c843bc87670c461e5a13bc1471ec5052e0a589f484d724ac31189ec84d320e4333883284cf12948714123946a2c8c52e8123167d098e38880a52109097e3b183eb15f906860da81a081cf2c2c073424389362aec86a8afd004600543be422d803a126c399875d1ede389472c857f148617ca106c5ad0a9a135c288854d0b5a1cbc71085d6840b254465d41f9a292175a0f9c99711d10776021806e83b3126c72b877c839f17b416d41c189ae34f20d2c4dd0b5a1534638850e80072f5c0a880030b1106860d787c2831708448b14177836a41920acc159129d05560ea8838829724840ea8954828f06bc80f41139a9610d419789a681db163458e40e78ec224da062c6ef021237d43b2409f85c2039c6e3409989261b4a019c8670066201a04bc6b90ce500ce0d78676803b0074002c017058e001404b8099141228542c68032813324bc04c8a0d20f621ba04cc0330b1a278c4aa886514521c6a04bc01d0b32001400b82c70132052c04b89530a3637da04cc017058e0074002918d012f165c2cc858b013e026404b8959124a41846ae85e7051e19846a9409f8b32052a04bc58b0ad2026202cd03510c900ce49781c101da356438485c50b3a198433987150d8219b46bf8e4910d624ac4af8f9716da13d474e4005800a271400e8017058e00cc02c8aff1426275c50684d31ae6025c3a84059800a027c0198017058e036400e80c500b203b428c859d12560bb46c88da681db283c49390a110cd016600b82c70066031406c829500b200740768097016e079410f837f035638dc7de8926812f005c1638033018a036400e80ef012d03b642989d52142240a062c0d90381027e14a8151106a0ffa019c01d0b32005c16380d900662bfc6e14033802e0b1c00e8df70066149404f89ca80673adc019409f9cb6175204cc8611406428448e403381b21bec4e590a31391001600b8763003a00141638033013e026405b81fb03fa1d6204fc29500b21d8c04f80b71cee03b419c8812813f107c60482950ec6005c1638101028d026614a876302020424561876101ce08fc04c4033802e0a5402c801d058e036401980b703ca087c062809f0226055457f8a131c6e28320aac1c102aa05dc28c880b09c224aa0bbc80709c2249a0aac1c106fe06ac0aa80f7012d05567de87dc82972bfc72940c5816e07f400b829500b21d8c16380ed0b5e1d5a04fc5991ca6027c6db852515aa273a04fc8010a3e2b7202ccea71d26069416e4033803a005c163803321360162019c0ef01b2426c01981c1082a025c35089aa81330d3c87040978e12025c3608a0f1db226da04bc7030e1233e43608d510e620cbc4d18efa809706bc3e2402d81ee214a014c029026604a4525402994c204ac5a1401d8052271402581fd000a005c10f895722b200a400e802d058e060c0d5822d01b23572025c01d0052301400282b7009630dc5a8404b80520074602801d056e001400b804b00c2086464f883c80970014014801d056e00b414c85810b0e012c41e895706a62e2c3878601073a1544189857103061e8c59e404b802e0adc14c8297058e012c2a8854f012e010c04c82270a160e7c04f903b0306052c06787a30385027e14c85708133010c68e8182812f0e741d086431fde089a025c0150b02161c26b85111fbe085410681d906aa14ec578804b207625d41c8814b1e52060c57a81ab1ee62ba4632882310b621b438c885080970e8402580c51d1e34a4054402d8052271400e80b703fa00a400b82c7000a1d8c14a8a6f043e255c8ac80970aa2054c04c82dd02921c044b2802c813330fc17e4097802e001400e80290ec602dc0fd81fd043e255c53782110a26025c1a98355165642f44984029802e0014014809f05ee13b416385df0316026410d821102aa154476782fb022a335a0aac18f19ad026600b82c7003a00a404f8e7d031605dc29e80991cfa055204cc099031724bc4238ef682ef135c0c78177041637d421d41779ebe144204fc01d005202dc0fd876303fa1c1204ccef703e500a604f8099002e0b1c29e834301b2211c89f84610051027e00284d7031e026417b801d002e0b1c2ef809f02ee) (ReplayFast.packedGroup 6 0x426c06c82d305ba05b4172804a81cf039c010802d1a66440c0fd81fd0ec60d3c5db40e7805a0a540109103013e08bc69980ef03ca426c07380d901c2148c01f86eb169e219431e8cea81cf00140168295004234cc0fe876303f60d3c88181010ec2162484d87a504c609aa016c021005a005a070c24f0efd037e2c68d82815b00842df4087967626da022ca6d1356146459d403f8dda1bac35286cb09d215d4269843313a100ce3c787b30f0a1ea42e887ba805b00b40108033055a0a5c14c804501cd00ce022802d0532047414b8587213600cc056902700ea0ec4012905503e6018401f4033804201142df8032808b00b414c82970b0e008406f80210b7e011484d802d01de0a1414b82ad021200841948055852e084a022c021076500b601085bf010e015401680ef0042426c0b680e103fa338416980450be606fc7b9814702b6297c13f821d1791038684d802101de048c717849b01c2039e0868039045100b682a8021056a3f2c0438055213608b4016408780aa426c09a80ef22ba040408480e70b5223a40df8155010e05bc02c41359cfa015602a81370042057c8ae80ef213619242df80d9026a04f47da871e826f00842df8055026e07940fd909b01de0a1419485230012085c6c7871e826f008415841358b06115c4e6405580420aca019d09b01b20c44384866302f206bc17c402180660154010909b058e041c7b980ef199206d42348cc901b2031202ac01d006601540a0909b058e00cc010810701b2007402a8763055603bc0f98363022643448648ebf033e0b941a0823d04dd044e0a689b70f7224ac50789ad10d628244ea85a509a61054089832f0dce1a8c34e86a705220a4c36586a90c2e13a42288135026e07c41a681b319ed053606c815b1d7e3ec46ac82e5137e35944e886ab039e10642d1904c80ab00cc010810701de0b1c84d805502473dcc0a5805904b60226481894103aa271a037c0d91ee60c64664908100b101560198021003a0154399849b02e60d245894055a1360b1c0198021020e007407e810301de01544db892b141e257c50489d521a2169426984151891015606c82f9035601540ad8fb11d7e45ac48140559986132438784a117fd0086019802100aa01bc14a905680df00cc02a829f058e426c03781e5043e2714091406f8066008402a829f003a0b1c84d82b70b0e0a5c13389c5201621247b98a3d1e6e05d202ac0210066007403780b700aa0ada037c0330042007424d90d5180a07ec0fe877c80ab126c86a85870b020bea010c033003a0b1c84d802100de07f410f82a900aa022417989c503e63dcc51e861f0d5a070a044c03300de07f402a909b058e087c0f280210112048e7b9814b010a2a6c4d582271675022684d82c700662d441928085829609dc697406f8066008416382b7053227147b9811d052e160405b801d21360c541208a3d04423814574815480430b1c01080b700de00cc60281fd0dee0534409821b043e07ec5378295003a426c0f9808903064564265848d03720e6c0918084837300740198021180a02dc0fe86f7029a204c84d82c700de07cc044818322b2132c246821b043e07ec537829512e2048e2e7837f024624ac4f6869f13a9048e0918bcf0ac62c5451d4089852a0bcc60281b901120bc43d587010aa60d4424f83ac81130a54179826f039e08f424f81e080df271401940218066301400e82af03f607f410f86f700de008404483451bae00243b8833e855f00cc00e82c7056e160414c861b03021bdc0be903d1c0a00545898b511bae0d746918aac84d7148c6f3826b135a2e4a135c009080e379c6748cde84d3083c6bd8cfe83e7148c004833d196a093c66041559066055442e416f828e2862044c34f14b2261a016cf73037e0164043814715c62ca403c802c810f1f743f081d50ff901664d4893d03aa23da019c2c72136016404380ef055603640f980331ee60cb2019c03300b2021c0f9876305560074167849b16c2395c0e7810d05e23ae43808e331e2d00ce84d82c700b2021c0f9816d05560074019808902dd07ce84d82c7010e09ac02c80d9045a07ca043c2c72136016406c80871ee607cc0df80b714de087c51e408780b20b1c84d801d02da021c3b180b714de07ec0fe821f043607640b781af146a09fc3e2416f81b2012c6ac87090b8a0b9433986c10c563d5c7b1813b1096219c3e2885910ca214c864842f02de0ee48c24087a1360b1c02c808702db202c0d78a7a811306bc40385191005021e84d82c7045a0aea02cc0890c920aac0778087058e426c02c81bf063607cc0a3816d135609a44d6832310d509a6163909b0c9209a20b6c14702da26b45a4416d828e35640b686731ec62c920f9c3170631016600e81f3003a0224157810905560b1c84d826b0ec6027c11f875900b2098e1318c5d1c8d09ae077826b05770c742c682bb20c206bc33081798fba3f143f04089811239f40bc42778632089e0a5851912b627e40ea892682f30b1c0df909b010e05e44d58227135a21ac4058f7f08de01e45378ac0844f0b1c84d822714de09a618d82690a320c84433426986422192113c2270b1a0c5a113c7f704d105e60df817904ee26dc435880b1efe01e45724179837e16343fb8a20811339f4044811519ae05e2044c087058e426c04489b7135a21ac40581af00f2))) (q (ReplayFast.packedGroup 6 0x3bbc7538ba080bf09bc06582771849001e614800716a6111461340078196309461483cb04de02ac04a8093011a001c5dd80c715f229cc60d802700be17e434d827794fe30aa031ca73004e032c61283cb04de45ca003c0670196309461483cb04ee19f4605800700c6308c1db83aa80c7013453980631a5509de13780cb184a02ac34a83fb07760edc60f8c231a56309c1c9813314e509be0658c25012a0d8c613837906da307c7048c2084d32e847538b5284cf058c0b38ba101ba3d9a114c5391831032e06580d1045508261048eee842b3bbc108c12d0413361c59641db8b4a0bb429f8f38838709fc7f5418b845e3f8209ec7031aba17146d481ab0cba04f20bcc58f0b8905064338003119216444938e811409023e22d81788107353444d401f8386461a00bc4832285005613b801500060a44041801710fe231c2d082ed0ed9005e00182910402005a00ec87d0a32220200bc0830dda356435286610e2a099c28c88811152345c1768d5d0af2422415e4015800609a41358015045209dc08a8ced002e007409f81410bc1007610481db02a5005e0018ced0b7601ec2bf858109aa042c00f80dd1af60b8a00ac22904ee09a410a821904220804001818b04de33b400e85bb00f6005c06d857f080a135400a810b003e023c712820e803b0a4400e887f117e1fe4184401d8b3a0a4c440888915960bb400e42938a321f2c41d90f284df000c135418b84d2000c1358219022a08a413b8ced04de16ec03d8017080634fc2bf8105087204fc19c82090e02062c69482c484df09dc1148115042a0864108826e8523232c4678519118909be67685bb0afe15f421d816d0c9204fc104818b0a760f7c1cf870f07ae0714047418b834a09ba047c2f7011e00a2041c58d031500567208015010509be395839e84c7116c6be422984d2000c131800304de08a2142d0631f1909be13788950a32224a137c5270a4222fa114c8c104de08a213bc269000637e4135426f8a4e1474463426b82be230a134c0031681099e43e8f511181098e44c901b04b5097e009915084b7426c00188cc849f15741fe424ba13624aa121c473094d090611483d28463358c6df42299bf226741148231131636ec38a9061132108ee35c8eac846323ac6fc899d0b4208a44c8858d05dd08b608b8d49173e198c24686751f1e1322114cdf9133a0bb4475422788863d6a111c58d0b22224a10dc87303de209210bcc39088a2d5a016ce7d087610fc211802c809301240e9421380060b220fec129025629a20fdc04103a7074c00181fe83e307bc0f841f983de388a0bdc17b06b107ce2c88d3683e3000c44140b18b1a09fc680406b816201aa0f0c61f0f1a3b6c2ad41dd947a29d40ee8a67025e29020eeca75146228ca0eccc8b096100a60148a76838743c4540408f811e208a0e0cb37147204c40928a4a837306bc7c141a587ba156a0cfc7ef0fa614fc3f6418b8b1e16444524181883211da0bcc6bb1b9d05d66f1886a82df041481d843c82db041419d843c82cb16343c4415f919a1464464415b8db640d2070c407067a03820aac74719e1053645d84671155052e4dc832f13ad03860708f73197a05944fe83f11335051e22a84588283161c26a413f95f625a2042cd9d0f7e02140a9413d9b7e40b4894413782a225fc7374135821224c2091c2dd053a413a089cc9d09fe30ca086c4d30bc5042611f893482070b9478541018cfa366a034c29b00d103f619d843e81cf0cbc21940d38e1a345a062c4d303de35ca05bc23b03c502b621d84d5228e10e2025c5ad009501a626f8f08809f01a409f400d809e003204fc0bb158d005600a8dd6811336cc2674085847e238a037c9390696165a02cc1a30151015604890448097135c2c4872f063e0b32022c5550aa602a201fc9a908a6269200ec28f1ad9005e01984c68007007482a8002800b271c19789a88007001400e8017052a1d8c01f80451302040c0018017000a00742d68295007e1d8c02289810b1203f40838429002e0a540d28004808b426c002801d0b5a00fc022804b00aa3dcc0df8649002e0a5426b85890826051c5a38d651ad63f9c7d040558da20012025c017052a1d8c0028c09020231e2022c017052a00fc0228005003a16b46ed81c0808b001400b8763052a007401f81090202262411f809e807f001400e80172206062c05b402d8302077481e40218e263f1200bc01d041a00160108017015a008400b8005005a0a540109103213603bc2ab825f007e036486490d104fe1bac31e906f049500fe0f98363022500ce8698fc0805b008400b8033005a426c01f80ef20aa01ba01fc033005a008484d82b903ca41540a5805901120cbc04240338042005c00280210486012c07e810301de00b484d803f0562161c2c08585052e07e430d8269008a05fc5898cfd0b7e127c02a80330f46155429d89b102860e62022ce051d42088a01fd09b03ca415406c86eb007e1b2c5368355008a3a7201fc0d9007e0d52025c2b3057207f4118402d938a00160108017004216fc0168005004234cc0fe81fb0ec60764025909b004200b406c910301de3dcc0b68cc9028e0312025d0552136008401682951a66440c025836b03f61d8c002826b01a63a42025c021005a34cc0fe81fb0ec60764002c005004216fc01680211a660a5488180e703fa) (q (ReplayFast.packedGroup 6 0x33c263400189363dbc0cd8abb093600044b5827907c602ac17a400183360b94046809f04ea0bc424d8fcf00060b243ad857f0be63a9c09d848507be0894000915f03ca05040188dab0409027e24d875b0afe17cc55d809f0151023655d80cd011a38b40cd872901661d6c5eb81ba8167066c24d83e301570efc0dd408d819a126c2ec85db0afe09b424283e30119027e0538e5902a21ce2046cabb0936290c4b586510be5022e35e905280ff33ec0b8406380c620ca03ec5910dd901ae5bc8c9d088e32b2033c83905d221ba032d00f1241018e0f8892080bf3dc46d3405d8c924124072404d8006220201dc58f0b2221da01cc0f701ea21da018d0c704d5009e013884e8057104c23e402791f6000c45185910b8a19747e489c2802f16443784001800244dc640400b98b60532003c3e9015100060318bbb0002002c5394001800230940318bbb004e13146148c270056309c0008c2500c62eec0038a6b00ca2cb40088125002d00ae1ca84431841009e0008c251a2a009c5968a6b072a308401585c1184d00ae0318bbb184e00046128e911a46110c614402780c62eec613812516a6001c7424019a13614ba000c00100c62eec61386d5165a049408f8b528003009c5a98001183e018c5dd8c271bca04945398b2d003234d2013c063023e2eea00cc393220d002e6138de5026237c4596400180020dec615400195da0eec01880010016009c015807518460c34199800308560064007873d021e03ec596402b84f629cc02683bb006202cc0318bbb1446019c0158ad70bea17dc25985fd0e5a0f040b18dd91c66061460e825d225e340a013c00114e62bb4340805e801700045398c1b15da05741dd85ff0d1e1a641e08191048a30b460c853915e6308a000caed077600c4000800f007600e45fe8b2d1856138c0138c1b0df218c42ff800b0669009e1dd803100c62eec03380270cfe0cdc2168c26804f0eec0598063177617fc34c872d07f6058c0b484b314922e8200bc11916a5000657683bb006202cc6158001043a2ff42718017185a157401386990cfe1a2c19b853108d6309a00bc063177630ac08a800700ca00040338aed043a2ff400b8ba109c6000c02e83bb00620fb45118933185201ac317867f1eea0cdc005830b085607dc61080fb165a18fc426406b877602cc2ff86990e5a0fec0b48d59096a184c09c4067879a0f2c61689331851005e0038017079a3054616401780c62eec0cb8c2b09c60eec01880b300ce005c39684b30bfe3764317867f02e63dd419b8b2d001603ec0fb406780c62eec0cb8003064a001c0b181bd096642b41fd81110d322cb433f80f7066d00066158aed077600c40598c1b044a158c0008ba100d6019c1fe406b87920f1c1e58c2118463ca461440018ac604541dd80b300c62eec003806b0cbe064420083fd184630b425983c5079625ac6148c1d048e3704139816300023062035c3bb006202cc033c6970bfa01fc12281d31831018e0318b530252309a031c649165a04bc613405f8bf23f6200bc3bb1b921cb2003c00714e6309c6f28131165a02446c34007984e001c13780cb184a02ac04880bf018e2bb45dd84bb002e307c1dd805f02c605ac0b38b2d1742099c6e38c2308e60f1c080872480bf02fc57680cb184a005c60f83bb184e031c5dd84bb0192306c13780ab0e5a181434d80c10801005e00b8ba51841005e05f8aed00ce031c5dd80c91836309c00380cb184a02ac02f8c1f00c60edc61183130286005c2398ba102ce061c035814501aa035c6ea8b5280d70f2402986210c3a1a6c045827d11ad018e0658c25018e2eec05f8aed184e024441386970bfa02bc59684471b0e2d4a02fc0c7177602fc576826f0196309405583bb0062209c34c86970cfe17f42238517226a01f45a9842b165a058c7be4027879a093a003c0070196309461484b91776031c066822a800f30a40038c21011a2bb402f8bbb018e009c0318c22804f031c5398027017a032c61283cb04de2b5c0668c1b018e29cc0338053019630941e5826f015602441dd8539183e3064129806b1b4219043048f2b03262d4c7528ba080d709141298053046e36540e38bfd12da05740358193032a2e840718b5280bf019c02980cb184a09bc02f809f018629cc06480c11835017e05e80cb184a0f2c0618a730192306c12b8253183a306402f86970d1a14e4611830f076e0f441d4844d174211cc5a982d902c1030e02e81ab0122085205ecc2d017a306c0668bbb019229cc048844d04222d4a05ec06700a6032c61283cb04de02ac12c80bd0d2a181c074819504d103062b18c2a811b030c05f822a800f30a4003808d1846030457680c3041103066148007011a308c0608a730192082660d825904a608a461640c1819630941e58209183603345dd80c1025a2cb2104c26f00be1a640aec5f71fb1030602e809102b902360658c250796024404686990d2e17dc34685fd0182306c06180cd01922bb45dd83b7015e08220aecd871ddd030613780cb184a095c1298c1d18320304576815d183e3f645d28a7282bb1c94396847308ea058c0ae8ba0818302fc0608a73177604b47778dd31659023613780cb184a02ac1fd83b715da030c13b8c1a800f032c6128c29079609bc0038aed017e030c0608c1b04ee29cc02680cb184a0f2c055869501d2) (ReplayFast.packedGroup 6 0x372c3b4412b90ca000c7b8812b05ca1a0a095c00311863dc450487031ab21ac43398f63035604ac2468d67027642640be412b8bb216040e7409d8052027417f8be7168a04ac53140d583de03520e1c00100ed06f6335801682d30bdc00f81590b2e123c61d41038b4e0b0a06bc2131c2d02ee001825e815714fc2084077800601dc457800300ee21e400180771162084405d81bd102e0bb483d40a98b2202a203bc0ab02d2035c03b40ab921205a40da810300ee07bc10d80ab12190616290800882d3070c4848185038601dc10889d9040a05a46aa41858446040c03b8fd1137a26ec0c288f8838708740e142239be6084210ec077020607bc1118591043a075c15380fb11f1088e08181ef00ee08741088df30b76242c2bf84d3087610e407783251c7e0a9a10ec2051f91070e08181ef00ee27740e1890684370a241768658842b11b40044103842a01dc42a810309261b4c415421580ee20ac1448161105505b60b6813e8423426c00188b31ffa2792104c3f30011081617686550cae33e4339847b20da0c0a054c0a90181071e00188c4831b195432b8cf90ce615cc2e540b9817206340e341ffa13645ea00cc3630031046628c81188283426c0a041eb924614fc48f41d39fe218945cd418b851205820b2c1af1e0a3c8c7874099836a0262060cd590b8a1c540e940a98b1a356438a86610b3a134c74390f9089611ea041c51901510026120800301822044004822301063afa060c0c10012059442185911d0223ba0b2c241054200242c886eb0e1201b431e8d47104a086c75f8ceb05460b940c5893882c30bb411641479ea2074a036c591214601b2020c04103fd044614d918081db41bc78540358222000c2d480ed118603b400185a9113e16b40a0803500620592088c59315aa00d2076cfd1006b00d400080030b5239942d685932136050487a88ab12063d544e64035806a051c00185a91cca393201ac5a9006a240c48c88f70b5224842d485ad02823e2449540358b5216b40a08147006a009c4d489fd022227d201ac205051240cc2d489cd134a16a40a385ad028208148b689d507ea134c3c580031cca164c0b085430a822dfc8388f011ae603b4764841d0836125401a81eb01720792102c5a90b5a050400180b31156032c4618f89113d051e2d48f72807f051c01f41fd92aa07bc44541f999b6338c23a8bb083ef110c8c54113822630d2093caa7170a049c5f4419b833642aa0e9cf8d08f60f5417682890cf619742f7830106063f1c68b80b9031a074a089c77b022502fe65884b717c101b603680be83e301b45d141e780da1842006c06d001907960368d8883a701b479e41cb80da18220e3c06d0c9d0276523809c82d70d946234103836a215205dc5c71bf206f203bc1bd00ee426c6fc89ec80ef06f403b8df910b2071c4f28ffb121d01de0de81cb038e074c2b7890904fe01dc28f89e122c608040818e27204101de036859b04fe15bc3c982cb163e17a47a385b51d7a3aec0f3826505d603bc37986fd079a191433d8f63035602ec30786410472093403b816b03061fd20e9c26110ad072e6fc81c7213621644f2894503de09fc268890e838f000c6fc88b3038e000c29288ae838f37e400188b30b32000c6fc8e53116506f684d89f1037a279c00188b5122237cc4f585bb00f615fc07784391aaa0c9432d86cb230a27ba0dec9c100063f4445a4195800623020c9c5790d5d01661ed80588323283400089f4830f03bc0f9418584fe076a0b8c0fb004d05a6077807a80db000c03640cd819a39da0b3ca6b1a2a10f20b1c8d90165042e0128b1b021505167ac81fd0289058628c856482bb3dcc6064007833a001a0add09b10d5053608f8b0f0991051652b8133169100e601c87d701f61f1a0a1c6d7216a0df209cc003119d04c600180b2825303d4401408f81de000c01880f501f604a484d81390286023c21f817d1d4e3bf40ee408fa13603bc001803101ea04e40a1817d01de000c01880fb0252426c098814513fa04ec0478e7d13d9051600181410a323dc46ac86731ec621920a1c0ef000600c407d909b0282050c0a285191ad505160778003006203ec84d89ad0287050c0a085a5000600c414481410a4604a408f80031ee210ec21f8413042628dc1c98d0909de2d9a0a1c921028214644954131800600c407d812901de04bc090812d2136148c0a0843b087e41245298b6b043204c209cd167100504c65298b59072613dc5c14129a13645ba08cc5250281044628c8f42821f16342e280df0cba15da080d09b106503de0018f7081d315b438140e5a1361cd2071c2530396373206bc5911fa502fe6ac87150ce61c2433182ed1fda0c0c14080be81ab3f5c0fc40cd82a240f2065d09b1199032653c83428187164480440c18b62264c4ca88e705da090400188931be6263c72490f30e2a1c5c32b86631aaa048487c40bf85123e3423d8fdd1a2e0f540c68f3c817b245417689fa8153169429f80a8816702cc84d8df9117502ce45b858d117a206445c90a110f502ae7a28f6281530bb40ad409f8e8207bc13f82510b22075c153816b20d1005e04f89471be6252400180170a32252a00bcdf905ee056444390db002e32b204fd09b1299000624d872f00021cca046c81f01f6214a000cabb093600042ec85db0afe17cc0cb80450936)))) (q (q (ReplayFast.packedGroup 6 0x23cc494800310fe3a5467c84931b760a9c2cb80850fb102ae6fc8079013a2474489892303d6000c061801c80f30274203809d09560fb4192839706760ce45a68df90156163428c80e913f626d400188cb00f2165c4ae8eed1dd2382c1d38f1301de06ac09d81df101104ce07780b181ee10ea03cc085101221a40f78079016103a66fc8055169a0bf408a82850abe0bb4074847b0e3619ec09c815f02660c1a0afcc5f0ebe32aa09cca950ebe29f2074c48d01833c9400f40ab9bf201545a682fd015616446fc80e90182281a074cdf9169a069402a82fd051203a44fb811502723bac03f8804827316941448113040206d46b640e98a7e0bb415f8201022502ae0d283ed0006071c45f82ed01d202ac00a827b03a103a608982ed038d0276255809d072e06340af8319027206540018df9117e23147a882ed0e2e33e433180e91a9106562dd858100f619246fc84050806163428c800311960bb459982af0f9904e66fc813900f616ec0ca858d0b0219246fc840508060bb400182af16661f3a18cc15f0b2201ec0778f3e82bf0504000800302be0a2406d808f0426045c1528b6b16ce1954220810c831b027419c833b072e0c940c642d3827619542f880c8831b0634000811904950636001840508060fb46fc85bb0b02164c0c6801d0b220b4c48f81eb15b220b2169c01d0b2201ec32483ed022a146447a82d30fb63c5441842d39bf224b415782e505d204d446e42af9f3a0c4c2648029055e0bdc3d6815105c1063603d80ef1bf20454492892910fe24741698319031a3f0c41743199bf20b9409a859685a721fc3ec809f105d0276162807b0c9229ac04e84ab05860b4c08b89250576247218bc2c3022e0b4e5c182d914a50276162807b0b76192407785811bf212ac0c2809d0356131406785b716d20c4c1b282dd05a6258449682e7003d0b4e169804d046a2372169c4970da502760448a6b1bf2102c3c6809d05a613cc16c8ab6862b282c48f82ed00510c4e26280cf01a316dc064409d8c9229ac6fc84ab0112102c06890bd01390b161098d1506260b1454382d91c2631f2162cd1506260b141698e1315090c4e1898d15151632241778e1318fd0c4e642831318fe0bcc64443139c1202546428c89058e2934545431187ae016a187c497091e088a186c0f701990bfe0d782ff01950c26176825085ff35643398f63039900261c6800885f70e3c00442f986de002217ac3ef00110bce1b6800885e30dc400442ef86ea0022175c38900110b661bb800885a70dcc00442d186d20022167c3f900110b1e1c38008858b0e2c00442c388be002215ec34b00110aee2938008857311cc2584077890e01da15bc48900ed0ad6245807685670ec403b42b1893201da157c49d00ed0ab625280768557128c03b415182a201da154c42500ed03ae213807681571674055405980e20162008c01101d50a9e0d8913281b3073413580cb00ba09441098f63022e0c040d58b5f05ca036454f41ff8232050405981ff0ad61b7c8c2407d80fa18a402f429f8006064214cc00303c9089e88e843c842f32b42238b7883ef07dc11382171711089e279822683ef07dc5c4844519a5085e10b844509ea334214bc25d018a0982149c32b00110a461cc847f0011050e0a1800885030a2c144820484fb07348078100837b06f405940218b4e008213cc25d03de098213bcdfd03c9053e0a7807684eb07bc1538d0d021d000684d800084df426c6ab41fda13607f2031d09b00c5023684d808c80cf426c0334175a13605d20afd09b02bd052e84d814a84db426c68340e1a1360382002d09b0009021e84d808684d7426c3a64269a1361d2a133d09b11ed098684d884a84bb426c44f4259a136202a12bd09b0f89094e84d888a84a3426c441424fa13622aa126d09b1205091684d88528483426c42e4239a13621ba11bd09b13f908ce84d8918845b426c50a4229a13626e2112d09b12c5088e84d8a00843b426c4eb421ba13620e2108d09b12bd081684d88de83cb426c46841cfa13620320e6d09b103d064684d87d082f3426c3ee413da1361fc209bd09b13a904ae16c8f9082532eac6588475194503de20f807681b3174c3a2823d0c950336242807681933dec03b407f85ca04d441d40018002032202fc1af01ea01fa000c001141a3eac02f83cf00ed01960e681e48003000c461800100ca200a000c0cd00022552066c00311863dc449082e70279019607a806480bf017c40181af019228340668f6112410336094805f80be03344aa81910006230c02f80cd12aa3dc409e40cd8002283202fc59f01b203344aa8fab02a21ea402f848d068e39bc2c382dd04e20ebc3d1813680bf000c02f40d98006230c4fa8fab046636ea066c0cd13ea21941658ecb01ee273406c81791a1e19b400188c305a22b6a07bc1cf05963b2c2e380f70b3e06ac09587150b9a12346d884cb1cee43ac0c1412b8cd235642b69075221103de07b87f2819b000c46180cd0256081403b41079e6a01da016c1070059073e0778107039d081620f843b228203bc0e7ceed118506461738920825727340018ea9118503362c8848f08b640fa064c0031185000600188c30b8e2194095807700020fac0c889af124228240e786730cf2195c35f8d5501de3cd406681ab0192289a0e7c27f02a23d8c18081ab05ca) (q (ReplayFast.packedGroup 6 0x201ac03500820a7c00181cd0d7219cc41f4041800a010400580e900821cfc020821100160814036822480830104002800304a501060018251019639941738ebf0399002e0058003019616440eb800b0006032c0208dbd04da0002005c0430082000c00580008087010414582cb00060004106814102320a3414b8f411dda174419280ef087e0912020c0430082000c02280050321011602280430096095c02785910dd61b2c0a0912b0001013e2c880ec8097001402040458086010400282588087000c0218f7100060bfa021ceeb00fa0402020c21b0006094c02b8d47050207f4151403f892e2cd201ac003049d00c60a880768057073c03681788023000c062400f84261c8a005c25d0b1a032c0e6826904fe1c0c83087090d621b74360800b028200c406b8ed91e821fec3708e830ace02cc1278325064e0cc41da81e90a820fdc0e18439009e00aa005c2cb0419001600180750022004c04680050016054408a80411b96057c01a8d1d001e0ab415587a704260572007c5330185002e002807500220234000858d0b8a1bb433d86b70d7e002c082800f035600fc82980fd0429003e082800f1b96060c09d8149008602046b3843d008a1234857400b811a00042c680750dda1afc35b85c50cf6004400581ab1b9604ec6e780b3031a009a005c00b007f3d8c11b400ba0a600fc05a400580ea004404680010b1a0014187808705ca1064685813b1b960b740d58587050e05bc06f8309009602aa002c07500220234000858d02a204546e581ab001607bc070804b000a043a070c14b021d012e2498fa3098200fe0ab83f5007d002e0f280b300163e8a008c0e5180e012c09a82e500220234000858d010e054481b40879f3a3afc116404b8022039403a80010b1a012c08a830f0dda1adc6b3813b2071012e0728087002201d4000858d01c20d4c02580e705ba04ec0a8830f2199039e1b290bd02561ec46ff404b85b642340a9401181ca301c04384d7009616b411f8011004a31c424040e5810e00042c6858101ca1cbc2a6848d031e175c3df82d505ae0b3409c83a3030103966ce87bf01ca054409c40e5850e000c046800101ce037e0f281ef04ed021e03a808716360a6c06f4087811a0004001858d00ea021c08a86ed0d6e1bac2f585c50cf6050408d8c0701be008c088813502760b9409b81271acd037e001814100ea0234000858d010e0d3c375811b0bd603143fd80d704f1031683380ca810f000c000814109a60314136808701bd03160a080750002023408c80c504ba09fc0ff40d784fe04642b5407581ca000c06b8075011a00042c690df1f3a193432e82e506120b6c0f78fc7045e33ac12540e58006035c03a808d0002163414390df0cba0392073d0df0cba1634072cf9d1f9a0c2206cc0e50991035e001800101ae04dc000808d01ce02342c6827f1ab60362073c58d03de3afc17284e71e16046206bc1e5000202340f7810f03e60c94859814a80eb054409c811100ea301c16e82e1032609c429b81fb01860ad460182b101d61e8c827407582a2044409c8587052a0a7403b82b500820ac403a8537004a0b7c6e585e50f4638cc06b40e581120ae2046c0e70472023409d80e51ade0436176810081cf023409d80e5000607340008e510d6210646b3848d0e5e04040868140811b09840728003039a1644046824501ce03bc0be903d035610f482e8d5c81cf000c13e408d800607342c887091aa210ac20b808d01ce0002072c003039a0394130819300020914197808d1f75065610a84bc8327054407b816f02a204e408886b30ded06360f78fdd04ce0cbc0874175a25a01da0afc23d1f5104e615482b3056904de12580cb04da3f72093c119060a12e4678411b846e090405981ef0ff5045658d815101ee0ad4088816f0566238a074c21d026e01b412640d7859242ea061c151056d030606e914a8157088c0548232813b412403b408f83262e7a03ccab9070a296a031c06317ca2fc416c8a6480c7018c17882f914d1018e53182eb17d5016e02d8df300f1016e02d833b0589016e000805b05760e4403c8325013a000426d843b01de000c1f6806307da023a031c0010b1a09e4031900f039a3c540c8409d87220ce41cb8079022a223c1058513042625e202dc09d00b6000c03c80cb0ab208b400080a9049502768458f691b1a092c08d8d15062d016e2038391067601e426d80ab1dbe0e4419c839700f2016c2408791019a03243db820b0139016e2069165038a0154276805b095212040608223092e365c137812714aa2b445938b8c818301542478d9708b62e446208aa481570f6405280011a2a02ac6c380c105760c5c12540c1867202940558d87008e345403c83d907ba144c08a820b111e035a055cd1500f20f641ee8513014a0454203833b1b2e077469c820b027d0276109822a811f1634375810f0d2209740e683c3032101e603c80010282000c0188325011e03540ba408585821c5a03cc09d0156412c25580791bf2030c71a80c080f301e4055808505da37e47c940c3a17a0d9420740ab813a021403c84ab072e01545a68df905fa02ac6cb9047062902ae6fc8055169a0bf41f68e351b2e007c2c682ed13fe116c7ea408580f201342c8809d122e0fb46fc8263125901e604e80790156163415d851906760ce45a68df9122a) (ReplayFast.packedGroup 6 0x16c035401380160bdc009401b87b205ea00bd04b1c69004e065857f018a10e421d808700b6327432482168017002c0098075098e039403d8291000a003a009c00b05ee01d40cc8013000a021c00f801b13062932009c075087203dc30f824301c2007a005c4cf0262133c17b82a121b6004c00b84190042014424b800b19562f7c38a8657025e058a028c91b00ea169c4fb8b7f13f50086267813b00a203bc03d4017899e0324058813b01de0142009c243002e436c246859105420bdc009859f0b9a1c5432b813302c5004e04f891b00ea27dc01980e513f6036c03e807f015a134c08b8021002611045b940298052116c03e807f015a0e4c00940519cea06f2026c1b50f8239aa023d0c3019500760708108801b003429f891f001a14fc026883103de00744808047064a043a023c187087d0076006853f009a1a1c418400d801a000c29f85c705da1d2402280b3019615fc00c88a9003a23040b0858d051e3e740c988888033171c02280b3022e0bb40b28457082a1f3c849848d092e053401882f716e9003605482890b22167402384f900e643e402b86c9001a112c79d400d803216742a3804700ae351c7e381ed00a213e4101807321f20a242c886c905da35740c4800d03e101ce2c8870c808f0a242c880d280330a242a3853f0a92167417687a11a9217bc331871b0cea173418180b90601005614487150e2e1c6c32b86630cf60a9489190f8802730c46528cad181e317c64c84f722f2158c00c400780e601d43c6827303c2001c0d284c6800b01ec19c8075000a0d842558e19098e187a002c3391be210dc077833b064a01d4023839700fa02b404680c7000616dc00a807901fe0014263810b1c72004c0f08168800b12340ce80050572035c06587bd07d234c42c081e3045e01d40d580b701a2044c06788db0da62572068c5971076035401140cf822608c4463867110fd02de03a81ab1046044c434881d046a20da00ac0c9056a067412381bb01ae032c3da8581016d004600a8010815b0864008407f8442004203ec21f0021011e0078339008e3c9c0678cfd01a1011e0078339008e0c441cf4047801e0ce402383251e4e033c02d8cfd019616dc2c080df000601fc72c807c80ff02340778075111e044417b81290b2e01fc01180d5104501f600185b7011a37c403a8e2504be387c2ad820f05ba03aa03cc1bf00fa131a007cd35000610dc7f980ad02e60ad40078d1f00b607e403c82ef0209003e69a800e808702c402180c88213016c1ce4105998e335423a8bae820323fc07d887e807300e43e940fd86ca0d7a00ec01d0f9d02f605e82cf14220bb4492400586ca001207ad0bd1c7103b60ca80bc81d70bdc075401b81da006c16382f3151d03b65488c9705de3292011c87120bd006e54982f11931004e011801b002604d2075c01f0b2e07dc61d40e98046004c08440e7891e125c04f40e587ca03861b08dfb084210e2000cf870001037e783800081af34fc00040cb8b760002062c5ab0001030e01782490c6a36b4316865303ea0aec31c40b5920202bc0aa8828815f000428c8df311fd02ae0a882de814f05440ba403985da00e204ecea7161e0272051c1170071028617b836503b101b603687c88083260c0a880410245013e0528095014e0f6c027409f800627fc4fb82bb01661e6c42f81ef0e9e09fc36386730dba35047b1830119e206b413282f50412079c0e5866f0bfa027c77880af18dd027e269854a810f42d43d7401d803a023403a88cb119e06bc462851909a6000446280870b760c94861408d9bf20002043c8cf09ca1b3c33d8cf280fb39640ce82b8803b01f4001887d10ea163400e80b30362124c8998880803b000443e858d1ab21c546f9887f003a131c2468ef5110100760008df310fe21f42c683ed11020074788407d80fa000c0598463091a01ec24b808680f701ec0004087898e0c4c264407d9f72123424880c9016204ec07781d280db00046fc806d120a000c45682890fa63582036c001000637cc036807d10ee06e4453407d8002000c0368df30b2206bc80080f5046a23fc46a90f305ca01f2040c0011be602542028b5c80fb00042dd858105ba04ec3cf40759be60002036c8a920022402020c0410486054416e85870569019e145828911c1017e0b880b2803318ec00c404f92f60c32025c15105b9011646780991101010e0b981be804f116c22b8026806b00d45e5855f16962fe42238bec805700ac4ff403597d62fec2218bf68057116c2478bf48023170c000400f800216ec2d58142800b06a415c40018002003c002803521be197413a400b8b3e17342468497019100160088005001e002c000858d006a019c10d82390b3e3e740998dbf05a619aa007c00300020044002800b0b1a00d40f2826b04a60ba47ce80f7005605b40f2825305d2453417b800f04a100ae12e80010526002c0f28011000a094c17482f704a2084c63681171ed204745b240118022000c005804304b200ac0c84043800216340d785c50cf618ac7b1805f0195004600580430002163402280111666095a008c58d006a41ec7ce8010808b002c0008229039e08b411c827f060219cc32280a103de0a62008c0f70021010e08682388083091c0518d68806b010401a825904b601f40ad403580863f4401a4043806a010409e8245013e))) (q (ReplayFast.packedGroup 6 0x51c2a283d50cc61a2433a83010abe158400482fb00a6112418580650af5005e008800f194d004e000800f000a004c0bb805e8027003c008800501f601d4040818b00021d54080800d21e605340d58121025e13245ba879d1729003e0008011000a03ec176800e8023004c002808d0022000401580b305ca03bc01c8023008a005c05981b50036022c30f8deb014d005e44281b5092612fc361867b1ec6203a008c00100260234008887708ae105443e8fe700410046000801305ca0014077808d0072008c02e80170032045c03a88cb002200740834011811a032c2c08b9305b600440038b5909ea2e5200ec17d0292036200cc2ed0025005e1768024802702340028013002e06ac00e80cb0b26006401280290a7a1c2a014c025024a032c2c0811f035603bc014823b000201d403688a7036e003426380a116f500a601280cb0afe020408f8075098a00a408f8075019a01dc1ef8197037600c417b80eb015a0702014c00108ae125c453800d172d00960008457115900660468029019615fc00c801700ea00941b2819b1c0600b200cc001119e0064454402d823e420c08f811716c6157c5ca4025802e00a408f8ef8803b005c014811f00ea0234059802b01ea07840228025003a045c5bc4025823e045c5bd4017800200a4002808d002e02cc015802501321f4a015c001004d0096077801b836a02640ea808b020e223200bc00501de023403a801b002e05340ee401b80021f4c03680a3033e443c22b85c8802f004c03080ad00fa032c2be8581010201d4046800501de1324267817d01123bf462281a300b20e5403882b90c1602840a7802503c609cc0898017118d004e0008029011a0014077802b0586004c08b802f0fde233c016808f018a123424b84cb013a041c00d402f811a00bc00088ad0b1e3afc410402f8052045c01582c30026443c047401b85ee006c5a18b7916e604b41688a4b1a2a2dc2009c029023e01d4046802d0026232c0c28117057a2de407e8b86802702340148075002600b646788c7001a0af408b80851db900ae05981b5000225cc059808d008a02cc16784c280530004407888100763afa010d0d91141007e000804b0b0e0104018401d8abe15740264005800a007400188c1000222a422b84151fce227200ec003000a023400e8615000222b440a8017010621da00ec81b118a09fc00b81db10f9005e03a88cb10fe004e000801304fe2054079881c8027000417681db0602025c4534005800a403c000800f920220a447e80af0779002e000890111fa02d410488f0800b115c7d9400180ea003c002807b0c92133c000843900b634540a24005802e004c005807f0009002e0008166800b004c00b807d006e00741af800b000a1fe400f82bd18262c14631824903410016009801700fa00dc00e835f001e00a40028bb5178e2f9457080ad00410016009801700fa00dc00e835f001e001416582f915be2ecc5e283e1005e09242b180ad177a081c12a81c901c60a0c69d8bc317c614e45f640298026005c03e8037003a0d7c0078beb179a2ee45728a21015a2f0415e8d7880432efc12a81c90186183200fc1851595007600b8013000202545268226802f000421d84390672135400b80050016000c7cc87bc802f000421c808d06ca05ac21d84d50016004c0018f99019202b4172864900fe45540078e03002e30ec3fc80350056287c7ce4017811a0d94701800b02d6000421d84d5002610e40018f99019202b4324915503ee00fa005c013000a2c6c023803d001604fc03e80ad00d1002e009804722aa002c0078037149a060c0bf80ad01220254324813b095202343c690bd003e005c0738c3a802f02f40764013802e004c00080050196023421c84d50876160419c801d1f82026c0528365026a0304749401d800210e419c843b09aa02340098005003a026c0528365026a030404680cb06ca16040008439000a0b8c71480491d85007600e80cb0b02023400280551d2500760008439067210ec26a808d000a01c406e801d0049004e00080050026032418683df002e02343db839f009e007620690bd01d1005e20381428027002c007801307ca013c15583e90066018c3ff87f9057a003466c8ccd05d62aaa009c00f011a260c25781a7002600cc00e8144802710240a1400b822a001604680170026005c00584b30c3e37ac08f800500ea0bdc1af801e800b011c005845b002e01d4259861f1bf637ac002804300de039c6674017801612cc00b80510f0e090c07b80b108720ce4010802d00d61f9a010c00b00a212cc12180f708720c940108075016203bc06888228043005c00584b300a2090c058864905ee008407b80290871014600582f700a2015c005883b091e124c07b80b101920c3407787b700d600b401180671e060a92035c0bb0161015e005845b036a2fd2028ce75019601442bf805b0871006e001801a802f002c25980cb0afe031421d80870c92005c0a180ad223a024c04a89830ab603aa00bc0cb018a021c2bf8439001612cc17b801700b60144037821519a1014605f8cac8017002c0ac800f099e014403d8a6b0c92032c2bf843900b60512028c00b02b2003c26780cb00f615fc324843900b60e5c0a2400f802601d404380cb00f615fc007843880270014023400b85ee002c00980db0043032c2bf84390722) (q (ReplayFast.packedGroup 2 0x13f45cc4013883216442789078801f1604065400d809602ac0a885870a6e0ad2005c00100be009c0da808b003d00260008011000a03ec007800912020004002801101f600547c6800d00ea273a004c00f0022001407d80f101f216440098017024204b40d6812f0366002c14480151f1a168487c8d710dfe) (ReplayFast.packedGroup 1 0xc00880730002001400880fb011a0024482811705121f4c2c88fc51a92040c4a182e5001601740068419001e0b6c16e814900ea274c06c80070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22529 : (runProg 6 (evenMask 217) (s22529,get4 s22529 0) p22529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h32 h43 h46 h54 h61 h64 h76 h84 h91 h96 h107 h108 h110 h116 h117 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have good : Claims4 f s22529 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5044 u114 114) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5852,Z917,Z917⟩,⟨Z2056,(R Z7510 u116 116),Z2056,Z2056⟩,Z3376⟩,⟨⟨Z284,(R (R Z5324 u91 91) u120 120),Z284,Z284⟩,⟨(R u32 Z1202 32),(R Z6835 u108 108),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2334,(R Z7753 u28 28),Z2334,Z2334⟩,Z3641⟩,⟨⟨Z476,(R (R Z5470 u91 91) u120 120),Z476,Z476⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z7005 u108 108),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,Z2651,Z3868⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5682,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1833,(R Z7270 u116 116),Z1833,Z1833⟩,(R u121 Z2957 121),Z4508⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5207 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),(R Z6341 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2117 121),(R Z7590 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3449⟩,⟨⟨(R u71 Z329 71),(R Z5372 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,Z6863,Z1288,Z1288⟩,⟨Z2437,(R Z7783 u108 108),Z2437,Z2437⟩,Z3710⟩,⟨⟨(R u12 Z547 12),(R (R Z5497 u91 91) u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1704 65),Z7070,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2672,Z4116⟩,⟨⟨(R u71 Z745 71),(R Z5710 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7322 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u57 Z3031 57),(R (R Z4681 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5256 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u86 86),Z6749,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u43 Z2191 43),Z7631,(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3524⟩,⟨⟨(R u71 Z362 71),(R (R Z5405 u114 114) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z6902,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7813 u108 108) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z618,Z5549,Z618,Z618⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z7192 u28 28),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z2831,Z4283⟩,⟨⟨(R Z808 u96 96),Z5767,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7421 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),Z4732⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5298 u86 86) u114 114),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1146 7),Z6784,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7703 u116 116),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3574⟩,⟨⟨(R u65 Z422 65),(R Z5430 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6941,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2564,(R Z7845 u108 108),Z2564,Z2564⟩,Z3829⟩,⟨⟨Z651,(R Z5585 u120 120),Z651,Z651⟩,⟨(R Z1817 u107 107),Z7239,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2888,(R (R Z4358 u91 91) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5823 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z7459 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3319,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5050,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z944 84),(R (R Z5860 u114 114) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z2078 u102 102),(R Z7520 u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3384⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5337 u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u57 Z1239 57),(R Z6845 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3660⟩,⟨⟨Z486,(R (R Z5482 u91 91) u114 114),Z486,Z486⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z7032 u108 108) u116 116),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,Z2657,Z3876⟩,⟨⟨(R u7 Z710 7),Z5688,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,Z7277,Z1837,Z1837⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4570⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5212 u86 86) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6719,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2131 u107 107),(R Z7594 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3456⟩,⟨⟨(R u71 Z333 71),(R Z5379 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1316,(R Z6867 u116 116),Z1316,Z1316⟩,⟨(R Z2449 u107 107),(R Z7789 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3716⟩,⟨⟨(R u12 Z553 12),(R Z5502 u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1723,(R Z7078 u108 108),Z1723,Z1723⟩,Z2680,(R Z4223 u86 86)⟩,⟨⟨(R u71 Z751 71),(R Z5736 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R (R Z7360 u28 28) u116 116),Z1893,Z1893⟩,(R u121 Z3045 121),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5265 u86 86) u102 102) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z6754 u28 28),Z1088,Z1088⟩,⟨(R u43 Z2200 43),(R (R Z7650 u28 28) u116 116),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3531⟩,⟨⟨(R u71 Z366 71),Z5410,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z6909,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7823 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3778⟩,⟨⟨Z628,Z5567,Z628,Z628⟩,⟨Z1765,(R Z7200 u116 116),Z1765,Z1765⟩,Z2843,(R Z4304 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5774 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z7440 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3232 u61 61) u64 64),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5306 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6791 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R (R Z7728 u108 108) u116 116),Z2256,Z2256⟩,Z3591⟩,⟨⟨(R u65 Z430 65),(R Z5449 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1557 32),(R Z6955 u108 108),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R Z2585 u54 54),Z3837⟩,⟨⟨Z657,(R (R Z5657 u102 102) u114 114),Z657,Z657⟩,⟨Z1821,(R Z7251 u28 28),Z1821,Z1821⟩,(R (R Z2902 u54 54) u64 64),(R Z4366 u91 91)⟩,⟨⟨Z871,Z5830,Z871,Z871⟩,⟨(R u71 Z2023 71),Z7471,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3333,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5196 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R Z5867 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7537 u116 116),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3390⟩,⟨⟨(R u71 Z320 71),Z5353,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1250 57),Z6851,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2404,Z7771,Z2404,Z2404⟩,Z3675⟩,⟨⟨Z491,(R Z5487 u91 91),Z491,Z491⟩,⟨(R u65 Z1689 65),(R Z7043 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2661 u116 116),Z3880⟩,⟨⟨(R u7 Z719 7),(R (R Z5695 u114 114) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1845,(R Z7287 u108 108),Z1845,Z1845⟩,(R u62 (R u57 Z2972 57) 62),Z4623⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5219 u86 86) u91 91) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z6731,Z1025,Z1025⟩,⟨(R Z2159 u46 46),(R Z7601 u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3495⟩,⟨⟨(R u7 Z337 7),(R Z5394 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6876 u116 116),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2453 u107 107),(R Z7794 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3733⟩,⟨⟨(R u12 Z561 12),(R Z5526 u114 114),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1731,(R Z7128 u28 28),Z1731,Z1731⟩,(R Z2692 u20 20),(R (R Z4243 u86 86) u120 120)⟩,⟨⟨(R u32 Z774 32),(R (R Z5744 u102 102) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u117 Z1914 117),(R (R Z7393 u108 108) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3071,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5274 u86 86) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6759,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u43 Z2213 43),(R (R Z7683 u108 108) u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3546⟩,⟨⟨(R u71 Z370 71),Z5417,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6914,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,(R (R Z7828 u108 108) u116 116),Z2507,Z2507⟩,Z3795⟩,⟨⟨Z635,(R Z5572 u114 114),Z635,Z635⟩,⟨Z1792,(R Z7211 u108 108),Z1792,Z1792⟩,(R u117 Z2864 117),(R Z4322 u91 91)⟩,⟨⟨(R u65 Z840 65),Z5781,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),(R Z7444 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3256,Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5313 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6802 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2262 12),(R Z7735 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3614⟩,⟨⟨(R u12 Z443 12),(R (R Z5454 u91 91) u102 102),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1594,(R Z6980 u116 116),Z1594,Z1594⟩,Z2617,Z3858⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5664,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1825,Z7257,Z1825,Z1825⟩,(R u57 Z2940 57),Z4392⟩,⟨⟨Z883,Z5837,Z883,Z883⟩,⟨Z2041,(R Z7481 u116 116),Z2041,Z2041⟩,Z3341,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5201 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1004 84),Z6041,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7568 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3441⟩,⟨⟨(R u71 Z325 71),Z5361,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),Z6856,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2429,(R Z7778 u108 108),Z2429,Z2429⟩,Z3691⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5492 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1698 65),(R Z7051 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2667,Z3885⟩,⟨⟨(R u71 Z736 71),Z5700,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7292 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 (R u43 Z3021 43) 57),(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5233 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),Z6739,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7614 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R u7 Z342 7),(R Z5400 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6881 u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2463,(R Z7801 u116 116),Z2463,Z2463⟩,Z3756⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5531,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1740,(R Z7143 u116 116),Z1740,Z1740⟩,(R u117 Z2761 117),Z4268⟩,⟨⟨Z799,(R Z5752 u102 102),Z799,Z799⟩,⟨Z1931,(R Z7409 u116 116),Z1931,Z1931⟩,(R (R Z3097 u28 28) u64 64),(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5290 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z6772,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2248 43),(R (R Z7695 u28 28) u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3566⟩,⟨⟨(R u1 Z402 1),(R (R Z5425 u91 91) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1487,Z6923,Z1487,Z1487⟩,⟨(R u121 Z2547 121),(R Z7832 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩,⟨⟨Z646,(R Z5578 u120 120),Z646,Z646⟩,⟨(R Z1813 u107 107),(R Z7223 u108 108),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2869,(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5817 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),(R (R Z7451 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3260 u125 125) u128 128),(R Z4961 u91 91)⟩⟩,⟨⟨⟨Z267,(R Z5319 u91 91),Z267,Z267⟩,⟨(R u71 Z1175 71),Z6818,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7742 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3618⟩,⟨⟨(R u12 Z454 12),(R Z5465 u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6992 u28 28),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2626,Z3862⟩,⟨⟨Z689,(R Z5669 u120 120),Z689,Z689⟩,⟨Z1829,(R Z7263 u116 116),Z1829,Z1829⟩,(R u57 Z2947 57),Z4416⟩,⟨⟨Z889,Z5845,Z889,Z889⟩,⟨Z2047,(R Z7485 u108 108),Z2047,Z2047⟩,Z3359,Z5037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5045 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,(R (R Z5854 u114 114) u120 120),Z932,Z932⟩,⟨Z2061,(R Z7512 u28 28),Z2061,Z2061⟩,Z3378⟩,⟨⟨(R Z294 u86 86),(R Z5325 u91 91),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1205 u20 20),(R Z6839 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2336,(R (R Z7759 u28 28) u108 108),Z2336,Z2336⟩,Z3642⟩,⟨⟨Z483,(R Z5471 u91 91),Z483,Z483⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z7007 u116 116),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,Z2652,Z3873⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5684 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1834,(R Z7274 u108 108),Z1834,Z1834⟩,(R u121 Z2961 121),(R (R Z4531 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5208 u86 86) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),(R Z6409 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2119 121),(R Z7591 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3451⟩,⟨⟨(R u71 Z330 71),Z5375,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6864,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2441,(R Z7785 u116 116),Z2441,Z2441⟩,Z3712⟩,⟨⟨(R u12 Z548 12),(R (R Z5498 u91 91) u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1706,Z7071,Z1706,Z1706⟩,Z2674,(R (R Z4196 u86 86) u91 91)⟩,⟨⟨(R u71 Z746 71),(R (R Z5714 u102 102) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z7344,Z1871,Z1871⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z4682 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5257 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z6751,Z1077,Z1077⟩,⟨(R u43 Z2194 43),Z7634,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3527⟩,⟨⟨(R u71 Z363 71),(R Z5406 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z6903,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7815 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3764⟩,⟨⟨Z620,Z5550,Z620,Z620⟩,⟨(R Z1762 u114 114),Z7193,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2832,(R Z4291 u114 114)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5768 u114 114),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7427,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z4930 u86 86)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5300 u86 86) u114 114) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1148 7),Z6786,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,(R Z7716 u116 116),Z2253,Z2253⟩,Z3575⟩,⟨⟨(R u65 Z424 65),(R (R Z5443 u91 91) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),(R Z6942 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,(R (R Z7849 u108 108) u116 116),Z2576,Z2576⟩,Z3830⟩,⟨⟨Z652,Z5586,Z652,Z652⟩,⟨Z1818,(R Z7244 u108 108),Z1818,Z1818⟩,Z2897,(R (R Z4360 u91 91) u120 120)⟩,⟨⟨Z859,(R (R Z5825 u114 114) u120 120),Z859,Z859⟩,⟨(R u71 Z2019 71),Z7468,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5054 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R (R Z5861 u114 114) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7522 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3385⟩,⟨⟨(R u7 Z317 7),Z5338,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z6846 u28 28) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7766 u28 28) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3661⟩,⟨⟨(R Z487 u76 76),(R Z5483 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1663 1),Z7037,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658,Z3877⟩,⟨⟨(R u7 Z713 7),(R Z5690 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1838,Z7278,Z1838,Z1838⟩,(R u62 (R u57 Z2966 57) 62),Z4581⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5214 u86 86) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6720,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2136,(R (R Z7595 u28 28) u116 116),Z2136,Z2136⟩,Z3458⟩,⟨⟨Z334,Z5380,Z334,Z334⟩,⟨Z1317,Z6868,Z1317,Z1317⟩,⟨(R Z2450 u107 107),(R Z7791 u108 108),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3718⟩,⟨⟨(R u12 Z555 12),(R (R Z5506 u91 91) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1724,(R Z7080 u116 116),Z1724,Z1724⟩,Z2683,(R Z4227 u86 86)⟩,⟨⟨Z758,(R (R Z5738 u102 102) u114 114),Z758,Z758⟩,⟨(R Z1894 u53 53),(R Z7368 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z3046 121),(R Z4690 u114 114)⟩⟩,⟨⟨⟨Z87,(R (R Z5266 u86 86) u102 102),Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),Z6755,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u43 Z2202 43),(R Z7656 u108 108),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3533⟩,⟨⟨(R u71 Z367 71),Z5411,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,Z6911,Z1447,Z1447⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7825 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3780⟩,⟨⟨Z629,(R Z5569 u120 120),Z629,Z629⟩,⟨(R u43 Z1773 43),Z7201,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R Z2851 u53 53),Z4305⟩,⟨⟨(R u1 Z817 1),(R (R Z5776 u114 114) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z7441,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3233 u61 61) u64 64),(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5310 u86 86) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z6794,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2258 12),(R Z7729 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3593⟩,⟨⟨(R u65 Z431 65),(R (R Z5451 u91 91) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1559 32),(R Z6957 u116 116),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R Z2586 u54 54),Z3840⟩,⟨⟨Z663,(R Z5658 u102 102),Z663,Z663⟩,⟨Z1822,(R (R Z7253 u28 28) u108 108),Z1822,Z1822⟩,(R (R Z2904 u54 54) u64 64),(R Z4368 u91 91)⟩,⟨⟨Z873,Z5831,Z873,Z873⟩,⟨Z2024,(R Z7472 u116 116),Z2024,Z2024⟩,Z3335,(R Z5010 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5197 u86 86) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),Z5868,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,(R Z7550 u116 116),Z2083,Z2083⟩,Z3433⟩,⟨⟨(R u71 Z321 71),(R Z5357 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1251 57),(R Z6852 u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 Z2407 43),(R Z7772 u108 108),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3677⟩,⟨⟨(R Z492 u76 76),(R (R Z5488 u91 91) u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1692 65),Z7044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2662 u116 116),Z3881⟩,⟨⟨(R u7 Z720 7),(R Z5696 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,(R (R Z7288 u108 108) u116 116),Z1848,Z1848⟩,Z3018,(R Z4625 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5220 u86 86) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,Z6733,Z1028,Z1028⟩,⟨(R Z2161 u46 46),(R Z7603 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3498⟩,⟨⟨(R u7 Z338 7),Z5395,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6878 u108 108),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2454,(R Z7796 u116 116),Z2454,Z2454⟩,Z3735⟩,⟨⟨(R u12 Z564 12),Z5527,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1734,(R (R Z7133 u28 28) u108 108),Z1734,Z1734⟩,(R u118 (R u117 Z2748 117) 118),(R Z4246 u86 86)⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z5745 u102 102),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R Z1919 u102 102),Z7404,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3092 u64 64),Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5275 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6760 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2243 43),(R Z7688 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3547⟩,⟨⟨Z386,(R Z5419 u91 91),Z386,Z386⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6915 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z7829 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3800⟩,⟨⟨Z637,(R (R Z5574 u114 114) u120 120),Z637,Z637⟩,⟨Z1794,(R Z7217 u28 28),Z1794,Z1794⟩,(R u117 Z2865 117),(R Z4330 u91 91)⟩,⟨⟨(R u65 Z843 65),Z5782,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),(R Z7448 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3257,Z4951⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5315 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6808 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R Z7736 u28 28),Z2295,Z2295⟩,Z3615⟩,⟨⟨Z446,(R (R Z5459 u91 91) u102 102),Z446,Z446⟩,⟨Z1595,Z6983,Z1595,Z1595⟩,Z2619,Z3859⟩,⟨⟨Z679,Z5665,Z679,Z679⟩,⟨Z1826,Z7258,Z1826,Z1826⟩,(R u57 Z2941 57),Z4396⟩,⟨⟨(R Z885 u20 20),(R (R Z5840 u114 114) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2042,Z7482,Z2042,Z2042⟩,Z3351,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5202 u86 86) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1007 84),Z6173,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7578 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3443⟩,⟨⟨(R u71 Z326 71),Z5362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z6858,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2430,Z7779,Z2430,Z2430⟩,Z3696⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5493 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),Z7055,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2668,Z3886⟩,⟨⟨(R u71 Z739 71),(R Z5705 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1867 u116 116),Z7294,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3022 57),Z4669⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5234 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1062 117),Z6743,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7615,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3506⟩,⟨⟨(R u7 Z343 7),Z5401,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z6889,Z1358,Z1358⟩,⟨Z2472,(R Z7806 u116 116),Z2472,Z2472⟩,Z3759⟩,⟨⟨Z599,(R Z5532 u102 102),Z599,Z599⟩,⟨Z1753,(R (R Z7168 u108 108) u116 116),Z1753,Z1753⟩,(R (R u117 Z2771 117) u125 125),(R Z4271 u102 102)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5763,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1937,(R Z7413 u28 28),Z1937,Z1937⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5295 u86 86) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6777 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7698,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3568⟩,⟨⟨(R u65 Z415 65),(R Z5426 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6934,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z7838 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3826⟩,⟨⟨Z647,Z5579,Z647,Z647⟩,⟨Z1814,(R Z7225 u116 116),Z1814,Z1814⟩,(R Z2876 u120 120),(R (R Z4348 u91 91) u114 114)⟩,⟨⟨(R u65 Z851 65),Z5818,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),Z7456,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4963 u91 91) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z5320 u91 91),Z268,Z268⟩,⟨Z1182,Z6822,Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7744 u28 28) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3619⟩,⟨⟨(R u12 Z456 12),(R Z5466 u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1603 u96 96),(R Z6993 u28 28),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2630,Z3863⟩,⟨⟨(R Z700 u110 110),Z5670,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1830,Z7264,Z1830,Z1830⟩,(R (R u57 Z2948 57) u61 61),Z4420⟩,⟨⟨(R u84 Z892 84),Z5846,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2052,(R Z7486 u116 116),Z2052,Z2052⟩,Z3372,(R Z5039 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5046 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R Z5855 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2074,Z7513,Z2074,Z2074⟩,Z3380⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5326 u91 91),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z6841 u28 28),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7761 u28 28) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨Z484,(R Z5472 u91 91),Z484,Z484⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7020 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2655,Z3874⟩,⟨⟨Z705,Z5685,Z705,Z705⟩,⟨Z1835,Z7275,Z1835,Z1835⟩,(R u121 Z2962 121),(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5210 u86 86) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6593 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2126 121),(R Z7592 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3452⟩,⟨⟨(R u71 Z331 71),(R Z5376 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6865 u108 108),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2443,(R Z7787 u108 108),Z2443,Z2443⟩,Z3713⟩,⟨⟨(R u12 Z550 12),(R (R Z5500 u91 91) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1712,(R Z7072 u28 28),Z1712,Z1712⟩,Z2677,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z5715 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1873,(R Z7351 u116 116),Z1873,Z1873⟩,(R u57 Z3033 57),(R (R Z4683 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5258 u86 86) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z6752,Z1079,Z1079⟩,⟨(R u43 Z2196 43),(R Z7639 u108 108),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3528⟩,⟨⟨(R u71 Z364 71),(R Z5407 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),Z6905,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2489,(R Z7817 u116 116),Z2489,Z2489⟩,Z3775⟩,⟨⟨Z621,Z5564,Z621,Z621⟩,⟨(R (R Z1763 u102 102) u114 114),Z7195,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z2834,Z4294⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5771 u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,Z7437,Z1977,Z1977⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4935 u86 86)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5301 u86 86) u114 114),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),Z6788,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R Z7723 u108 108),Z2254,Z2254⟩,Z3579⟩,⟨⟨(R u65 Z427 65),(R Z5444 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z6944 u116 116),Z1553,Z1553⟩,⟨(R Z2581 u54 54),(R (R Z7851 u108 108) u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3832⟩,⟨⟨Z653,(R Z5653 u102 102),Z653,Z653⟩,⟨Z1819,(R Z7248 u28 28),Z1819,Z1819⟩,(R (R Z2899 u54 54) u64 64),(R Z4362 u91 91)⟩,⟨⟨Z864,(R Z5826 u114 114),Z864,Z864⟩,⟨(R u71 Z2021 71),Z7469,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326,(R Z4996 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z950 84),(R Z5862 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7527 u28 28) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3386⟩,⟨⟨(R u71 Z318 71),Z5339,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),Z6848,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R (R Z7768 u28 28) u116 116),Z2401,Z2401⟩,Z3663⟩,⟨⟨(R Z488 u76 76),(R (R Z5485 u91 91) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1666 1),Z7038,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2659,Z3878⟩,⟨⟨(R u7 Z714 7),Z5691,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1843,Z7280,Z1843,Z1843⟩,(R u62 (R u57 Z2970 57) 62),Z4582⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5216 u86 86) u91 91) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6724,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2151,(R Z7596 u28 28),Z2151,Z2151⟩,Z3489⟩,⟨⟨(R u7 Z335 7),Z5381,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,(R Z6872 u116 116),Z1322,Z1322⟩,⟨Z2451,(R (R Z7792 u108 108) u116 116),Z2451,Z2451⟩,Z3719⟩,⟨⟨(R u12 Z557 12),(R (R Z5507 u91 91) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1726,(R Z7097 u28 28),Z1726,Z1726⟩,(R Z2689 u20 20),(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R u32 (R u12 Z764 12) 32),(R (R (R Z5740 u102 102) u114 114) u120 120),(R u32 (R u12 Z764 12) 32),(R u32 (R u12 Z764 12) 32)⟩,⟨(R u117 Z1909 117),(R Z7375 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z3055 121),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5267 u86 86) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6757,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u43 Z2207 43),(R Z7658 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3534⟩,⟨⟨(R u71 Z368 71),(R Z5415 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,Z6912,Z1461,Z1461⟩,⟨(R (R Z2505 u108 108) u128 128),Z7826,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3782⟩,⟨⟨Z631,Z5570,Z631,Z631⟩,⟨(R u43 Z1779 43),Z7203,(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u117 Z2862 117),Z4308⟩,⟨⟨(R u1 Z821 1),(R Z5777 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1987 7),(R Z7442 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3234 u61 61) u64 64),Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5311 u86 86) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z6795,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2260 12),(R Z7733 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3596⟩,⟨⟨Z436,(R Z5452 u91 91),Z436,Z436⟩,⟨(R u32 Z1560 32),(R Z6961 u28 28),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2613,Z3841⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5660 u102 102) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1823,(R Z7254 u28 28),Z1823,Z1823⟩,(R u57 Z2937 57),Z4376⟩,⟨⟨Z881,(R Z5835 u120 120),Z881,Z881⟩,⟨Z2030,Z7473,Z2030,Z2030⟩,Z3337,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5198 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),(R Z5872 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7561 u108 108),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3437⟩,⟨⟨(R u71 Z322 71),Z5358,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z6853,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2408 43),(R Z7774 u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3689⟩,⟨⟨(R u12 Z496 12),(R Z5489 u91 91),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1694 65),Z7048,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2663 u116 116),Z3882⟩,⟨⟨(R u7 Z723 7),(R Z5697 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,(R Z7289 u108 108),Z1851,Z1851⟩,(R u57 Z3019 57),Z4630⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5221 u86 86) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z6737,Z1044,Z1044⟩,⟨(R Z2162 u46 46),Z7604,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3500⟩,⟨⟨(R u7 Z340 7),Z5396,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1338 u122 122),(R (R Z6879 u108 108) u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2459,Z7798,Z2459,Z2459⟩,Z3737⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5529 u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1735,(R (R Z7135 u28 28) u116 116),Z1735,Z1735⟩,(R u118 (R u117 Z2749 117) 118),(R Z4248 u86 86)⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R Z5746 u102 102),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨Z1925,Z7406,Z1925,Z1925⟩,(R (R Z3093 u28 28) u64 64),Z4706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5285 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z6761,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2245 43),(R Z7692 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3563⟩,⟨⟨Z387,(R Z5421 u91 91),Z387,Z387⟩,⟨Z1484,Z6919,Z1484,Z1484⟩,⟨(R u57 Z2515 57),(R Z7830 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3823⟩,⟨⟨Z641,(R Z5575 u114 114),Z641,Z641⟩,⟨Z1797,Z7218,Z1797,Z1797⟩,(R u117 Z2866 117),(R Z4332 u91 91)⟩,⟨⟨(R u65 Z845 65),(R Z5786 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),(R (R Z7449 u28 28) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3258 u125 125) u128 128),(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5316 u91 91) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z6811,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R (R Z7737 u28 28) u108 108),Z2310,Z2310⟩,Z3616⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5461 u91 91) u102 102) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6988 u108 108),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2620,Z3860⟩,⟨⟨Z680,(R Z5666 u114 114),Z680,Z680⟩,⟨Z1827,(R Z7261 u108 108),Z1827,Z1827⟩,(R u57 Z2945 57),(R Z4400 u114 114)⟩,⟨⟨(R Z887 u20 20),(R Z5841 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2044,(R Z7483 u108 108),Z2044,Z2044⟩,Z3352,(R Z5030 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5203 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),Z6197,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7588 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3446⟩,⟨⟨(R u71 Z327 71),(R (R Z5370 u102 102) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z6859 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2431,(R Z7780 u116 116),Z2431,Z2431⟩,Z3707⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5494 u91 91) u114 114),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1701 65),Z7056,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2669,(R Z4100 u114 114)⟩,⟨⟨(R u71 Z740 71),(R Z5706 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7295,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z3029 57),(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5248 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1064 117),(R Z6744 u108 108),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7628 u108 108) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R u7 Z344 7),Z5402,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),Z6892,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7808 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z609,(R Z5540 u102 102),Z609,Z609⟩,⟨(R (R Z1759 u102 102) u114 114),Z7173,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,Z2825,(R Z4272 u102 102)⟩,⟨⟨(R Z806 u76 76),(R Z5765 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7416,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4726 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5296 u86 86),Z141,Z141⟩,⟨(R u7 Z1143 7),Z6782,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2250 43),Z7699,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3570⟩,⟨⟨(R u65 Z418 65),(R (R Z5428 u91 91) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6937,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7843 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3827⟩,⟨⟨Z649,Z5580,Z649,Z649⟩,⟨(R Z1815 u107 107),Z7227,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2884,(R Z4350 u91 91)⟩,⟨⟨(R u65 Z853 65),(R Z5820 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),(R Z7457 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3263 u125 125),(R Z4964 u91 91)⟩⟩,⟨⟨⟨Z269,(R (R Z5321 u91 91) u114 114),Z269,Z269⟩,⟨(R u32 Z1191 32),Z6830,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7750 u28 28) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z472,(R (R Z5467 u91 91) u114 114),Z472,Z472⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6995 u28 28),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2631,Z3864⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5671,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1831,Z7266,Z1831,Z1831⟩,(R u121 Z2955 121),Z4494⟩,⟨⟨(R u84 Z904 84),(R Z5850 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2053,(R Z7491 u28 28),Z2053,Z2053⟩,Z3373,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5049,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z940 u20 20),(R Z5856 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7518 u108 108),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3382⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5333,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,(R (R Z6844 u28 28) u108 108),Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7763 u28 28) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3649⟩,⟨⟨Z485,(R Z5481 u91 91),Z485,Z485⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z7031 u108 108),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,Z2656,Z3875⟩,⟨⟨(R u7 Z707 7),(R Z5687 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z7276 u116 116),Z1836,Z1836⟩,(R u121 Z2963 121),Z4563⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5211 u86 86) u91 91) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6717,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2128 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3454⟩,⟨⟨(R u71 Z332 71),Z5377,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6866,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2448 u107 107),Z7788,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3715⟩,⟨⟨(R u12 Z551 12),(R Z5501 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1718,Z7073,Z1718,Z1718⟩,Z2678,(R Z4215 u86 86)⟩,⟨⟨(R u71 Z749 71),(R Z5730 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1876,(R (R Z7358 u28 28) u108 108),Z1876,Z1876⟩,(R u57 (R u43 Z3034 43) 57),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5262 u86 86) u102 102) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z6753,Z1082,Z1082⟩,⟨(R u43 Z2198 43),(R Z7641 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3530⟩,⟨⟨(R u71 Z365 71),(R Z5409 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1435 84),Z6906,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7821 u116 116),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3776⟩,⟨⟨Z626,(R Z5566 u114 114),Z626,Z626⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z7198 u108 108),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,Z2842,(R Z4302 u120 120)⟩,⟨⟨Z811,Z5772,Z811,Z811⟩,⟨(R u7 Z1981 7),Z7439,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3211,(R Z4937 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5305 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6789 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2255 12),(R Z7727 u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3589⟩,⟨⟨(R u65 Z428 65),(R (R Z5448 u91 91) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1554 32),Z6950,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2582 u54 54),(R Z7852 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3833⟩,⟨⟨Z654,(R Z5655 u102 102),Z654,Z654⟩,⟨Z1820,(R Z7250 u28 28),Z1820,Z1820⟩,(R (R Z2900 u54 54) u64 64),(R Z4364 u91 91)⟩,⟨⟨Z869,(R Z5827 u114 114),Z869,Z869⟩,⟨(R u71 Z2022 71),(R Z7470 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3331,(R Z4999 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5193 u86 86) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5866 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2081 u120 120),(R Z7535 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3388⟩,⟨⟨(R u71 Z319 71),(R Z5352 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z6849,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2402 43),Z7769,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3665⟩,⟨⟨(R Z490 u76 76),(R Z5486 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1672 1),Z7042,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2660 u116 116),Z3879⟩,⟨⟨(R u7 Z716 7),(R Z5693 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1844,(R Z7283 u108 108),Z1844,Z1844⟩,(R u62 (R u57 Z2971 57) 62),Z4584⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5217 u86 86) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z6727 u108 108),Z1023,Z1023⟩,⟨(R Z2157 u46 46),Z7598,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3491⟩,⟨⟨(R u7 Z336 7),(R Z5391 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1328,(R Z6874 u108 108),Z1328,Z1328⟩,⟨(R Z2452 u107 107),(R Z7793 u108 108),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3722⟩,⟨⟨(R u12 Z559 12),(R Z5508 u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1729,(R Z7103 u108 108),Z1729,Z1729⟩,(R Z2691 u20 20),(R Z4234 u86 86)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R (R Z5741 u102 102) u114 114),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u117 Z1911 117),(R Z7381 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z3069 u91 91) u107 107),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5270 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6758,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u43 Z2212 43),(R Z7665 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3545⟩,⟨⟨(R u71 Z369 71),(R Z5416 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1464,(R Z6913 u108 108),Z1464,Z1464⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7827 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3783⟩,⟨⟨Z632,Z5571,Z632,Z632⟩,⟨Z1788,Z7204,Z1788,Z1788⟩,(R u117 Z2863 117),(R Z4314 u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5780 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),Z7443,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3254,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5312 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z6799,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2261 12),(R Z7734 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3613⟩,⟨⟨Z440,(R Z5453 u91 91),Z440,Z440⟩,⟨Z1566,(R Z6978 u108 108),Z1566,Z1566⟩,Z2616,Z3854⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5661 u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1824,(R (R Z7255 u28 28) u116 116),Z1824,Z1824⟩,(R u57 Z2939 57),(R Z4380 u102 102)⟩,⟨⟨Z882,(R Z5836 u120 120),Z882,Z882⟩,⟨Z2036,(R Z7479 u108 108),Z2036,Z2036⟩,Z3339,(R Z5018 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5200 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1002 84),Z5993,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2089 57),(R (R Z7562 u108 108) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3439⟩,⟨⟨(R u71 Z324 71),(R Z5360 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),(R Z6854 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2413 43),Z7777,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3690⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z5491 u91 91) u120 120),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u65 Z1695 65),(R Z7049 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2664 u116 116),Z3883⟩,⟨⟨(R u71 Z733 71),(R Z5699 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1857,Z7291,Z1857,Z1857⟩,(R u57 Z3020 57),Z4644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5230 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),(R Z6738 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2171,(R Z7610 u116 116),Z2171,Z2171⟩,Z3501⟩,⟨⟨(R u7 Z341 7),(R Z5397 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6880 u108 108),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2461,(R Z7799 u108 108),Z2461,Z2461⟩,Z3739⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5530,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1738,(R Z7141 u108 108),Z1738,Z1738⟩,(R u118 (R u117 Z2755 117) 118),(R Z4254 u91 91)⟩,⟨⟨Z788,(R (R Z5750 u102 102) u120 120),Z788,Z788⟩,⟨Z1928,(R Z7407 u108 108),Z1928,Z1928⟩,(R (R Z3094 u28 28) u64 64),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5286 u86 86) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z6762 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7693 u28 28) u108 108),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3564⟩,⟨⟨(R u1 Z398 1),(R Z5424 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z6920,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7831,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3824⟩,⟨⟨Z644,(R Z5576 u114 114),Z644,Z644⟩,⟨Z1803,Z7220,Z1803,Z1803⟩,Z2868,(R Z4338 u91 91)⟩,⟨⟨(R u65 Z847 65),Z5788,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),(R Z7450 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3259 u125 125) u128 128),(R Z4956 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z5317 u91 91),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z6814 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7739 u28 28) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3617⟩,⟨⟨(R u12 Z453 12),(R (R Z5462 u91 91) u102 102),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6990 u116 116),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2623,Z3861⟩,⟨⟨Z683,Z5667,Z683,Z683⟩,⟨Z1828,Z7262,Z1828,Z1828⟩,(R u57 Z2946 57),(R Z4412 u120 120)⟩,⟨⟨(R Z888 u20 20),(R Z5842 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2046,(R (R Z7484 u108 108) u116 116),Z2046,Z2046⟩,Z3353,(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5206 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z6337,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2115 121),(R Z7589 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3447⟩,⟨⟨(R u71 Z328 71),(R Z5371 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u91 91),(R Z6861 u116 116),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2435,Z7781,Z2435,Z2435⟩,Z3708⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z5496 u91 91) u114 114) u120 120),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1703 65),Z7059,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2671,Z4102⟩,⟨⟨(R u71 Z742 71),Z5707,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1869 u108 108) u116 116),Z7298,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 (R u43 Z3030 43) 57),(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5252 u86 86) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R Z6746 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7630 u116 116),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3521⟩,⟨⟨(R u71 Z361 71),(R Z5403 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z6901,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7810 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z615,(R Z5548 u120 120),Z615,Z615⟩,⟨(R Z1760 u102 102),Z7191,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2830,Z4275⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5766,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7418,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),Z4730⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5297 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),(R Z6783 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7701 u108 108),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3572⟩,⟨⟨(R u65 Z421 65),(R Z5429 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6939,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7844 u108 108) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3828⟩,⟨⟨Z650,(R Z5584 u120 120),Z650,Z650⟩,⟨(R Z1816 u107 107),(R Z7238 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2885,(R Z4352 u91 91)⟩,⟨⟨(R u65 Z854 65),Z5821,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),Z7458,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3318,(R Z4965 u91 91)⟩⟩,⟨⟨⟨Z270,(R Z5322 u91 91),Z270,Z270⟩,⟨(R u32 Z1197 32),Z6832,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2332,(R (R Z7752 u28 28) u116 116),Z2332,Z2332⟩,Z3635⟩,⟨⟨Z473,(R Z5468 u91 91),Z473,Z473⟩,⟨(R u32 Z1614 32),(R (R Z6997 u28 28) u108 108),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2632,Z3866⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5681 u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1832,Z7267,Z1832,Z1832⟩,(R u121 Z2956 121),Z4506⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z5851 u120 120),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z2055,(R Z7508 u108 108),Z2055,Z2055⟩,Z3375,Z5041⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22529 ok22529)
