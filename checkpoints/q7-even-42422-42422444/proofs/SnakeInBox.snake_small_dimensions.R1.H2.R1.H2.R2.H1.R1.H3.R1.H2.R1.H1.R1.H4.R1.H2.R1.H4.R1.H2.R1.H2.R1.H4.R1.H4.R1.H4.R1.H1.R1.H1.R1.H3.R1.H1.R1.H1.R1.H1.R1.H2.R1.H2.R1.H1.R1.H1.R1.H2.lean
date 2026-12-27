import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112161729380396) (lf 155653) (lf 155653)) (node (lf 101166882275464) (lf 15033253984) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906480325) (lf 7453151213295266594824) (lf 15906480325) (lf 15906480325)) (node (lf 3211529) (lf 1071978764487688286) (lf 3211529) (lf 3211529))) (node (node (lf 112161730035853) (lf 9150566944242804670516) (lf 112161730035853) (lf 112161730035853)) (node (lf 131954281685164) (lf 1130511268005314572) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (lf 3293511)) (node (node (lf 48929945329673) (lf 9150611986836148224064) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 1130494776672829472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 8191210134026410508308) (lf 1876069) (lf 1876069)) (lf 1117004865827602456)) (node (node (lf 10625756950164750401552) (lf 136353133035596) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 117111747322053) (lf 1130525564072607792) (lf 117111747322053) (lf 117111747322053)) (node (lf 974947) (lf 1071944679626948640) (lf 974947) (lf 974947)) (lf 7379562406379015110684))) (node (node (node (lf 1089541) (lf 9150611975841031946284) (lf 1089541) (lf 1089541)) (node (lf 12483649698) (lf 9150666050922397696102) (lf 12483649698) (lf 12483649698)) (node (lf 16107798728) (lf 6272586614173472079880) (lf 16107798728) (lf 16107798728)) (lf 3326223)) (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (node (lf 29140413874196) (lf 1103478675661520916) (lf 29140413874196) (lf 29140413874196)) (node (lf 1117015867454554312) (lf 720652910891106316) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3219847)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (node (lf 174826644299822) (lf 1130494776941264932) (lf 174826644299822) (lf 174826644299822)) (node (lf 57731273252903) (lf 7969741119849947774998) (lf 57731273252903) (lf 57731273252903)) (lf 1117012562409111576)) (node (node (lf 11476983971) (lf 8855464092651374805076) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1130511271360757822) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 882806693175001126) (lf 2056419) (lf 2056419)) (lf 954848888681562140))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1103473177297993736) (lf 103915728511117) (lf 103915728511117)) (node (lf 46734747664404) (lf 747672309632122888) (lf 46734747664404) (lf 46734747664404)) (lf 3211553)) (node (node (lf 46732801155093) (lf 1008908577555529786) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819161239) (lf 1130494776001740822) (lf 12819161239) (lf 12819161239)) (node (lf 1126021967331868826) (lf 5903633724897170210836) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1026906483658555416)) (node (node (lf 88521223397517) (lf 1035937872572366920) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171377) (lf 134702523793446) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 7969714100451206758426) (lf 66527500738633) (lf 66527500738633)) (lf 1117024657037197336)) (node (node (lf 11611185285) (lf 1026943867054456918) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 138003608223814) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040055) (lf 855777394668585002) (lf 2040055) (lf 2040055)) (lf 9150593952646429409308))) (node (node (node (lf 106507) (lf 8412670159695316156468) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 134699302060040) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 882780300735184904) (lf 65427317907527) (lf 65427317907527)) (lf 3211569)) (node (node (lf 954862087519248516) (lf 900825484362317888) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184565) (lf 1130534358420930582) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510329888) (lf 7969714097152671875092) (lf 6510329888) (lf 6510329888)) (lf 1080962874132037656)) (node (node (lf 1269911) (lf 9150566957436944203852) (lf 1269911) (lf 1269911)) (node (lf 15235375299) (lf 1130507971483648042) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 747685506053357600) (lf 1957999) (lf 1957999)) (lf 7379508363183486566428)) (node (node (lf 1892519) (lf 9150593986731289870426) (lf 1892519) (lf 1892519)) (node (lf 119860459299010) (lf 138004682096744) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007277) (lf 999917876880851032) (lf 2007277) (lf 2007277)) (lf 7527082324569524437036)))) (node (node (node (node (lf 548875) (lf 94565114232876) (lf 548875) (lf 548875)) (node (lf 32438747504683) (lf 8855473108646722584676) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 5682272789415183171592) (lf 5302214727) (lf 5302214727)) (lf 3326217)) (node (node (lf 647185) (lf 8486529193584326639668) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 1130525561656688652) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 666609715362562060) (lf 66526426865689) (lf 66526426865689)) (lf 3178841)) (node (node (lf 50029725442067) (lf 1116998268758081600) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107357) (lf 138001058627616) (lf 12685107357) (lf 12685107357)) (node (lf 55531914428452) (lf 999880487445512212) (lf 55531914428452) (lf 55531914428452)) (lf 1008922871206674456)) (node (node (lf 12953329821) (lf 1080980466318360660) (lf 12953329821) (lf 12953329821)) (node (lf 125907571875973) (lf 138001461477438) (lf 125907571875973) (lf 125907571875973)) (node (lf 811059) (lf 999887085186564128) (lf 811059) (lf 811059)) (lf 7822320292945868685340))) (node (node (node (lf 4630585349) (lf 1080958476085968940) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 16107044970) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 7453178234893030866952) (lf 5839167571) (lf 5839167571)) (lf 3326229)) (node (node (lf 10403094675) (lf 864793390150582330) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1130507970007253012) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354476007624) (lf 828753600296828940) (lf 136354476007624) (lf 136354476007624)) (lf 12885426187)) (node (node (lf 120409073868947) (lf 1117002666804428872) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581247) (lf 138001058660388) (lf 1581247) (lf 1581247)) (node (lf 130857387704486) (lf 972878684648833046) (lf 130857387704486) (lf 130857387704486)) (lf 1117015860944044056)) (node (node (lf 1351717) (lf 9150621005030519259220) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1130525565012131902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859763) (lf 999900283486847014) (lf 1859763) (lf 1859763)) (lf 9150539909450900865052))) (node (node (node (lf 73735) (lf 8265042163909842763828) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 1130500272620437512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117112149942421) (lf 7453250292487068925960) (lf 117112149942421) (lf 117112149942421)) (lf 3195173)) (node (node (lf 99516339626131) (lf 981886980462428218) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974287270054) (lf 134702523662358) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332690034775) (lf 675621312663830548) (lf 53332690034775) (lf 53332690034775)) (lf 10469212184)) (node (node (lf 103914654638229) (lf 1080973869248757832) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 1130511269750145062) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61030076604459) (lf 7453250302382673575962) (lf 61030076604459) (lf 61030076604459)) (lf 7084324429206577840156)) (node (node (lf 15369281669) (lf 15033172054) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 138004682096710) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121139304) (lf 972878686393663536) (lf 8121139304) (lf 8121139304)) (lf 9150611967044938924060))) (node (node (node (lf 1155085) (lf 9150539922645040398388) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 1130484879725854732) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 999873890375745544) (lf 1777753) (lf 1777753)) (lf 3211583)) (node (node (lf 10256777027746147745798) (lf 112163071557696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576115739) (lf 1130496975293464602) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272225) (lf 738671707447132180) (lf 15101272225) (lf 15101272225)) (lf 12482723864)) (node (node (lf 1826967) (lf 8486529206778466173004) (lf 1826967) (lf 1826967)) (node (lf 46734412161093) (lf 1130514568553513002) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108085478) (lf 792721502327144480) (lf 16108085478) (lf 16108085478)) (lf 8412526031313100505116)) (node (node (lf 11208532105) (lf 8855473103149164445786) (lf 11208532105) (lf 11208532105)) (node (lf 14631395522) (lf 630578719320277000) (lf 14631395522) (lf 14631395522)) (node (lf 3162371) (lf 1071978769453793374) (lf 3162371) (lf 3162371)) (lf 98967589650476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879283881033772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1117018059967381604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 7010438362724686807048) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 1140957193) (lf 125356405981236) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 1130485979774369812) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 8781316788803793485836) (lf 66526426767385) (lf 66526426767385)) (lf 3211615)) (node (node (lf 10404368996933625331722) (lf 136352327729216) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685058221) (lf 134700912394272) (lf 12685058221) (lf 12685058221)) (node (lf 1099008066820260036) (lf 972858890352525332) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1117009263874179096)) (node (node (lf 123158188531868) (lf 981901274113589332) (lf 123158188531868) (lf 123158188531868)) (node (lf 125908377182341) (lf 134703731900490) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 7969759141945038684196) (lf 2056437) (lf 2056437)) (lf 900805694495195164))) (node (node (node (lf 4630683653) (lf 131952938975276) (lf 4630683653) (lf 4630683653)) (node (lf 24741830492172) (lf 1130480481410842632) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295916739) (lf 828750301493461000) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 14161207443) (lf 7822320309438543102010) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 137998642249748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 50033349713947) (lf 7969786150348663422988) (lf 50033349713947) (lf 50033349713947)) (lf 16643981323)) (node (node (lf 18143888236557) (lf 119860189937736) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 137999715713060) (lf 4362584112) (lf 4362584112)) (node (lf 62129454243941) (lf 972859988790263830) (lf 62129454243941) (lf 62129454243941)) (lf 1117018059967332376)) (node (node (lf 10773132750418740527108) (lf 9150666041026793046100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 134703328313412) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 972868785957175334) (lf 2007269) (lf 2007269)) (lf 85769021210652))) (node (node (node (lf 1122313) (lf 918833285802065972) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1103489669972656136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 909828288926007304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227943)) (node (node (lf 117108525670533) (lf 9150611983537613340730) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989973884518550) (lf 1130511268676403222) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1576312652513853518) (lf 828747003763834900) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 11543085080)) (node (node (lf 846764701413228692) (lf 131954818023496) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1597507) (lf 1103500667102363686) (lf 1597507) (lf 1597507)) (node (lf 58830449360938) (lf 972878684917268506) (lf 58830449360938) (lf 58830449360938)) (lf 8264916049926136627228)) (node (node (lf 1368103) (lf 126450951569494) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 138002266128458) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905708437720) (lf 104465953521726) (lf 136905708437720) (lf 136905708437720)) (lf 9150620974244193681436))) (node (node (node (lf 81000833945388945089052676) (lf 1026919677798563892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 1130491476795719692) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603545) (lf 8191327221019652587528) (lf 48934106603545) (lf 48934106603545)) (lf 3178821)) (node (node (lf 18143619768341) (lf 116561118134336) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559979) (lf 1130511268944838682) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181475939) (lf 765693305211404308) (lf 7181475939) (lf 7181475939)) (lf 12885426200)) (node (node (lf 18143888220177) (lf 8855473095452583051340) (lf 18143888220177) (lf 18143888220177)) (node (lf 97926090784102505085681668) (lf 1130534359763107882) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958118) (lf 7969849211738563002400) (lf 1958118) (lf 1958118)) (lf 9150395794262824747036)) (node (node (lf 12416589989) (lf 9150666044325327929434) (lf 12416589989) (lf 12416589989)) (node (lf 5167988748) (lf 5534689829625983565832) (lf 5167988748) (lf 5167988748)) (node (lf 3227907) (lf 107759119417412) (lf 3227907) (lf 3227907)) (lf 9150422824656682041388)))) (node (node (node (node (lf 1335443) (lf 9150593961442522431532) (lf 1335443) (lf 1335443)) (node (lf 102266125508770) (lf 136354743648356) (lf 102266125508770) (lf 102266125508770)) (node (lf 16175079629) (lf 8191029983444245594120) (lf 16175079629) (lf 16175079629)) (lf 3211535)) (node (node (lf 3288473609) (lf 1116991671688314932) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1103472078591655956) (lf 1482805) (lf 1482805)) (node (lf 123709622493385) (lf 693631313126834188) (lf 123709622493385) (lf 123709622493385)) (lf 3285391)) (node (node (lf 12550643867) (lf 954873077937373256) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 1130525562998865952) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 828750302432985110) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 126450683002904)) (node (node (lf 2886000675) (lf 8486511196778003169364) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 16443179112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056439) (lf 101166076461092) (lf 2056439) (lf 2056439)) (lf 8412634117704157593628))) (node (node (node (lf 11074084997) (lf 837768493851426868) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 1130488177992351752) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 7969714090555602108424) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 29139004465171) (lf 9150503897146556252218) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416508055) (lf 1130491477466808342) (lf 12416508055) (lf 12416508055)) (node (lf 122610245066955) (lf 1071957875780075532) (lf 122610245066955) (lf 122610245066955)) (lf 900805692213133336)) (node (node (lf 17594132414476) (lf 1026930673317609544) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691421873) (lf 137999715991588) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129454243913) (lf 972859989864153110) (lf 62129454243913) (lf 62129454243913)) (lf 15435874328)) (node (node (lf 15369281699) (lf 119853881704534) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 134703328591940) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147495) (lf 792726999885283370) (lf 8121147495) (lf 8121147495)) (lf 9150566931048665137180))) (node (node (node (lf 9740205143286557491204) (lf 112162266251316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 1130514566271811592) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1071957875511640072) (lf 52232775720983) (lf 52232775720983)) (lf 3195179)) (node (node (lf 954848892909928580) (lf 12483117114) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581241) (lf 1103500666028621846) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 693635713455046676) (lf 1843297) (lf 1843297)) (lf 1008905279020367896)) (node (node (lf 1319067) (lf 9150539935839179931724) (lf 1319067) (lf 1319067)) (node (lf 13624713411) (lf 1103512761730449446) (lf 13624713411) (lf 13624713411)) (node (lf 15906676941) (lf 972862188887408666) (lf 15906676941) (lf 15906676941)) (lf 8855211860285916020764)) (node (node (lf 1324114368627269638) (lf 868438) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99739700883462732043010058) (lf 134705073422430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056411) (lf 12348883014) (lf 2056411) (lf 2056411)) (lf 10469851164))) (node (node (node (lf 112711552966797) (lf 1116991671688151092) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 1130500272888872972) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 5903624713299868942348) (lf 66526426882121) (lf 66526426882121)) (lf 3162439)) (node (node (lf 48930482233367) (lf 9150566950839874437184) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150620029098) (lf 137999044902938) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 101165002440724) (lf 15369789603) (lf 15369789603)) (lf 1026930672914726936)) (node (node (lf 35736342700049) (lf 1117004865827848268) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571876035) (lf 1130511270421233712) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584153648) (lf 8781532972581023940640) (lf 7584153648) (lf 7584153648)) (lf 8043618171436002656284)) (node (node (lf 828759099600830600) (lf 9150612004428334268512) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480331) (lf 6493920521460625080328) (lf 15906480331) (lf 15906480331)) (node (lf 3318163) (lf 122052770775110) (lf 3318163) (lf 3318163)) (lf 9150485875051465343020))))) (node (node (node (node (node (lf 286725) (lf 954857684774584364) (lf 286725) (lf 286725)) (node (lf 101166882259080) (lf 9150666047623862812768) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758931085) (lf 7969660047360073564168) (lf 13758931085) (lf 13758931085)) (lf 3227913)) (node (node (lf 918828892453707908) (lf 119858847760436) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 134699570216972) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 828743704692031500) (lf 53332287332377) (lf 53332287332377)) (lf 3342663)) (node (node (lf 48930482233353) (lf 9150620994035402981440) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559227) (lf 1130496975696117792) (lf 12953559227) (lf 12953559227)) (node (lf 57731139018789) (lf 855765300040679444) (lf 57731139018789) (lf 57731139018789)) (lf 13690830872)) (node (node (lf 10625756967207516209168) (lf 1008922871206690900) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907840344261) (lf 134701986414640) (lf 125907840344261) (lf 125907840344261)) (node (lf 974931) (lf 7969903254934091546656) (lf 974931) (lf 974931)) (lf 8412580074508629049372))) (node (node (node (lf 872488965) (lf 125355869110316) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (node (lf 16107962572) (lf 6493947543058389352456) (lf 16107962572) (lf 16107962572)) (lf 3178773)) (node (node (lf 1812127763) (lf 7379562422871689527354) (lf 1812127763) (lf 1812127763)) (node (lf 3557064724) (lf 134702523645972) (lf 3557064724) (lf 3557064724)) (node (lf 123159866671304) (lf 7969714092754625363980) (lf 123159866671304) (lf 123159866671304)) (lf 1116987273641295879)) (node (node (lf 12550627475) (lf 1008916274136924232) (lf 12550627475) (lf 12550627475)) (node (lf 174826577149998) (lf 1130496975964553252) (lf 174826577149998) (lf 174826577149998)) (node (lf 61029808136231) (lf 8191102048734865047574) (lf 61029808136231) (lf 61029808136231)) (lf 14630469656)) (node (node (lf 12013887651) (lf 9150611997831264501844) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 138001460543550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056403) (lf 101166210400294) (lf 2056403) (lf 2056403)) (lf 8265096193911231774748))) (node (node (node (lf 11074183301) (lf 7527172400960118521908) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 1130494775062216712) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216432660) (lf 7969741112153366380552) (lf 48384216432660) (lf 48384216432660)) (lf 3244321)) (node (node (lf 46732801187861) (lf 102261695627322) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454247) (lf 1103475377260806166) (lf 16577454247) (lf 16577454247)) (node (lf 1126021967331803290) (lf 6493929535256949604372) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1035913683047514136)) (node (node (lf 86322065875085) (lf 8855473093253559795784) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 138001058676774) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642313) (lf 720660609754202138) (lf 66528037642313) (lf 66528037642313)) (lf 16107044888)) (node (node (lf 15369347237) (lf 1035951066443415638) (lf 15369347237) (lf 15369347237)) (node (lf 468422744657674308) (lf 16442523718) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 2023655) (lf 7969876238833885413418) (lf 2023655) (lf 2023655)) (lf 123155772080156))) (node (node (node (lf 221195) (lf 8486457135990288580660) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 137997836943368) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 8781532959386884407304) (lf 52232641372183) (lf 52232641372183)) (lf 3244337)) (node (node (lf 1237015) (lf 9150485886046581620800) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 1130491477735243802) (lf 16711622837) (lf 16711622837)) (node (lf 6510280736) (lf 8191075026037589147668) (lf 6510280736) (lf 6510280736)) (lf 1116991671687872536)) (node (node (lf 1564827) (lf 119860458373196) (lf 1564827) (lf 1564827)) (node (lf 1017928978064244931) (lf 1130511270018580522) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129856929895) (lf 8781397864592202580000) (lf 62129856929895) (lf 62129856929895)) (lf 7527082315773431414812)) (node (node (lf 15503515811) (lf 123159932829786) (lf 15503515811) (lf 15503515811)) (node (lf 13691871426) (lf 5460866824533992112136) (lf 13691871426) (lf 13691871426)) (node (lf 2007229) (lf 118759604682840) (lf 2007229) (lf 2007229)) (lf 8412526040109193527340)))) (node (node (node (node (lf 286739) (lf 1116987273641639980) (lf 286739) (lf 286739)) (node (lf 58827026571307) (lf 9150621013826612281444) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 5903633718300100444168) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 385031) (lf 1026919678201331764) (lf 385031) (lf 385031)) (node (lf 12148170915) (lf 134699570495500) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 7969660049559096819724) (lf 66526963769417) (lf 66526963769417)) (lf 3227993)) (node (node (lf 50031738724379) (lf 12885770304) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 1130507970812559392) (lf 12953559221) (lf 12953559221)) (node (lf 57181383196708) (lf 81370840350740) (lf 57181383196708) (lf 57181383196708)) (lf 1026937269984591896)) (node (node (lf 15100813469) (lf 1117009263874195540) (lf 15100813469) (lf 15100813469)) (node (lf 125908377247941) (lf 134703329247300) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 8781650066171335786528) (lf 679987) (lf 679987)) (lf 900805693153017884))) (node (node (node (lf 1409392645) (lf 1116987273641803820) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 16643981418) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7969687068957837836296) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 12013707411) (lf 9150449853951027707962) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1103489670777962516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454554312) (lf 7969741114352389636108) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 14227767303)) (node (node (lf 981886983818403986) (lf 13422477384) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564859) (lf 1130507971080994852) (lf 1564859) (lf 1564859)) (node (lf 135255434215590) (lf 101165136936982) (lf 135255434215590) (lf 135255434215590)) (lf 15033171992)) (node (node (lf 29140078338083) (lf 126458065109076) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 134702925938750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 101166210678822) (lf 1728691) (lf 1728691)) (lf 116558702215196))) (node (node (node (lf 188423) (lf 9150485879449511854132) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 134702523547656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307415701) (lf 8191120055436793167880) (lf 119311307415701) (lf 119311307415701)) (lf 3227941)) (node (node (lf 117108525670547) (lf 9150566947541339553850) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287270038) (lf 138001058545686) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909938767) (lf 7969669061156398088212) (lf 52232909938767) (lf 52232909938767)) (lf 954857684640038936)) (node (node (lf 103914654638221) (lf 1117002666804592712) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305052832) (lf 134701315047462) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 60480320979018) (lf 7969786158045244817434) (lf 60480320979018) (lf 60480320979018)) (lf 7379472334386467536924)) (node (node (lf 125905692565637) (lf 125351439925334) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 1130522267282505802) (lf 14564270217) (lf 14564270217)) (node (lf 8121139288) (lf 855780693203468336) (lf 8121139288) (lf 8121139288)) (lf 125354795368476))) (node (node (node (lf 42333143932933) (lf 116560312827956) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737416605713) (lf 1103464381473275916) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348821) (lf 74773770584072) (lf 53332287348821) (lf 53332287348821)) (lf 3244351)) (node (node (lf 1252047977019793414) (lf 954868679890862144) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 34638576050203) (lf 1130500273828397082) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958062240) (lf 828753600833699860) (lf 123709958062240) (lf 123709958062240)) (lf 900825483422728216)) (node (node (lf 1827007) (lf 1026932872340865100) (lf 1827007) (lf 1827007)) (node (lf 55530505183301) (lf 1130525563669954602) (lf 55530505183301) (lf 55530505183301)) (node (lf 16108085478) (lf 972878685319921696) (lf 16108085478) (lf 16108085478)) (lf 8486313007608072929308)) (node (node (lf 12416589991) (lf 126458467762266) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 7453115184498247565320) (lf 1679437) (lf 1679437)) (node (lf 3187075) (lf 130854232637544) (lf 3187075) (lf 3187075)) (lf 7084387488397454164012)))) (node (node (node (node (lf 1204357) (lf 9150566939844758159404) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 15301689444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 675614715594063880) (lf 7449862223) (lf 7449862223)) (lf 3293453)) (node (node (lf 2214731789) (lf 8855473082258443518004) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 1130488178797658132) (lf 1466515) (lf 1466515)) (node (lf 103971162662587912732344344) (lf 7969669056758351577100) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277151)) (node (node (lf 10404369013426366930954) (lf 8486421118188385828936) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 137999447277600) (lf 12685058205) (lf 12685058205)) (node (lf 1099008066820260004) (lf 999880488116797460) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 14227767320)) (node (node (lf 1335331) (lf 9150566961834990714964) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 138002266783818) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007267) (lf 7969786163542802956324) (lf 2007267) (lf 2007267)) (lf 9150485866255372320796))) (node (node (node (lf 4630814725) (lf 136350985551916) (lf 4630814725) (lf 4630814725)) (node (lf 26391299260428) (lf 1103463281693196296) (lf 26391299260428) (lf 26391299260428)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 8265042167208377647162) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1130534358286712852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51683154083914) (lf 792710507210866700) (lf 51683154083914) (lf 51683154083914)) (lf 774704900767711256)) (node (node (lf 15944730714125) (lf 9150593976835685220424) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 1130514568150859812) (lf 4362584096) (lf 4362584096)) (node (lf 66527500755045) (lf 999881586957139990) (lf 66527500755045) (lf 66527500755045)) (lf 15301640216)) (node (node (lf 10773348923200854310916) (lf 131955623329876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 138001863196740) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007253) (lf 999890383721447462) (lf 2007253) (lf 2007253)) (lf 1116978477548617756))) (node (node (node (lf 9739988966106397196292) (lf 8412634130898297126964) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 1130511267736879112) (lf 3288719403) (lf 3288719403)) (node (lf 1098995421161226388) (lf 972878683709308936) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260711)) (node (node (lf 117110136348821) (lf 125356808634426) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 137998776188950) (lf 12953526453) (lf 12953526453)) (node (lf 1576312102422495310) (lf 7010456383720266088468) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 900818886352863256)) (node (node (lf 846764701413228684) (lf 136352864600136) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4765294659) (lf 1130525563401519142) (lf 4765294659) (lf 4765294659)) (node (lf 16175177957) (lf 101165405372442) (lf 16175177957) (lf 16175177957)) (lf 8412490002516081475612)) (node (node (lf 1324083581831888902) (lf 1117019159478976598) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 50032947060803) (lf 1130534361910591562) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905708437688) (lf 999906881764573252) (lf 136905708437688) (lf 136905708437688)) (lf 126454307012636))) (node (node (node (lf 81000834017446539126980612) (lf 1035926877187522612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 1130493675819008012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348809) (lf 972852293282758664) (lf 53332287348809) (lf 53332287348809)) (lf 3195205)) (node (node (lf 13745439023113) (lf 1116998268757917760) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648939) (lf 137999044624410) (lf 103916399648939) (lf 103916399648939)) (node (lf 7181492323) (lf 7969786154746709934100) (lf 7181492323) (lf 7181492323)) (lf 954873077803057176)) (node (node (lf 35736342732825) (lf 9150621000632472748108) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 134702523875376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974385) (lf 8781505950983259668512) (lf 1974385) (lf 1974385)) (lf 98966515908636)) (node (node (lf 11879620745) (lf 131956025983066) (lf 11879620745) (lf 11879620745)) (node (lf 42336164282380) (lf 5682263782215928414216) (lf 42336164282380) (lf 42336164282380)) (node (lf 3252619) (lf 972885278631592004) (lf 3252619) (lf 3252619)) (lf 7379562415175108132908)))) (node (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (node (lf 11544125602) (lf 1080990361923174502) (lf 11544125602) (lf 11544125602)) (node (lf 16175079625) (lf 675614717875765256) (lf 16175079625) (lf 16175079625)) (lf 3244303)) (node (node (lf 3288604689) (lf 12080463924) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 1130493676355878932) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930389) (lf 7969687071156861091852) (lf 136904298930389) (lf 136904298930389)) (lf 3309935)) (node (node (lf 14698127515) (lf 8043735289215570313288) (lf 14698127515) (lf 14698127515)) (node (lf 35738356244527) (lf 134700912672800) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 7969714098252183502870) (lf 1892455) (lf 1892455)) (lf 131948912230424)) (node (node (lf 11476967587) (lf 9150593983432754987092) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 16845832296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 828755801064947750) (lf 2023651) (lf 2023651)) (lf 918820093004709916))) (node (node (node (lf 13221568645) (lf 9150422829054728552500) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 1130491476527284232) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 720650714149552136) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 46732801122323) (lf 8265096210403906191418) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577405079) (lf 1103472078725873686) (lf 16577405079) (lf 16577405079)) (node (lf 122610245001371) (lf 855760901994168332) (lf 122610245001371) (lf 122610245001371)) (lf 918820090991050776)) (node (node (lf 15944663597068) (lf 8855464086054305038408) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691389105) (lf 1130534359360454692) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755017) (lf 828750302701420570) (lf 66527500755017) (lf 66527500755017)) (lf 131948912394264)) (node (node (lf 125905692565667) (lf 1080983764853276758) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 1130534361507938372) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147479) (lf 972878685991010346) (lf 8121147479) (lf 8121147479)) (lf 119857237147676))) (node (node (node (lf 9740205143287027277830) (lf 954862082821095476) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 1103500665089097736) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 882780298453483528) (lf 48934106488855) (lf 48934106488855)) (lf 3244331)) (node (node (lf 954862087519248530) (lf 9150666026733141884986) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711688377) (lf 1130525562327777302) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 828750302298767380) (lf 53332690018337) (lf 53332690018337)) (lf 1026919677798285336)) (node (node (lf 1319063) (lf 116561923440716) (lf 1319063) (lf 1319063)) (node (lf 14161584323) (lf 1130534359494672422) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 8781388857392947822624) (lf 15906676909) (lf 15906676909)) (lf 9150359765465805717532)) (node (node (lf 10847144907794593103878) (lf 1117024657037197398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 138003608305758) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056379) (lf 130854232637510) (lf 2056379) (lf 2056379)) (lf 9150666010240467468316))) (node (node (node (lf 94568470126724) (lf 12080300084) (lf 94568470126724) (lf 94568470126724)) (node (lf 16174686381) (lf 134702523580428) (lf 16174686381) (lf 16174686381)) (node (lf 48934106505241) (lf 6051198665889813790732) (lf 48934106505241) (lf 48934106505241)) (lf 3211591)) (node (node (lf 48929945346057) (lf 119859653066816) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029082) (lf 1130534358689366042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007363) (lf 972878684514615316) (lf 15504007363) (lf 15504007363)) (lf 1035937872303685656)) (node (node (lf 53330676293657) (lf 13691076684) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 138000521019440) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175194289) (lf 909815090625691680) (lf 16175194289) (lf 16175194289)) (lf 837755299711893532)) (node (node (lf 101166882275492) (lf 125359358771296) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980237) (lf 828743704423596040) (lf 13758980237) (lf 13758980237)) (node (lf 3326211) (lf 1071978764487606342) (lf 3326211) (lf 3326211)) (lf 109962706092076))))) (node (node (node (node (node (lf 548869) (lf 9150539918246993887276) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 8191020976244990836744) (lf 15906480269) (lf 15906480269)) (lf 3260681)) (node (node (lf 139275) (lf 9150593965840568942644) (lf 139275) (lf 139275)) (node (lf 3959857203) (lf 137998105100300) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 7010429357724455305228) (lf 66526426865737) (lf 66526426865737)) (lf 3162443)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 1130500274231050272) (lf 12685107381) (lf 12685107381)) (node (lf 57181383442500) (lf 909808493555925012) (lf 57181383442500) (lf 57181383442500)) (lf 116554004594712)) (node (node (lf 10625756967207516176400) (lf 1026937269984608340) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 125908377215173) (lf 138000521297968) (lf 125908377215173) (lf 125908377215173)) (node (lf 974899) (lf 8191327234213792120864) (lf 974899) (lf 974899)) (lf 9150449837458353291292))) (node (node (node (lf 1409359877) (lf 9150620983040286703660) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107962568) (lf 828747002958528520) (lf 16107962568) (lf 16107962568)) (lf 3195157)) (node (node (lf 5570256915) (lf 7527136375461634375738) (lf 5570256915) (lf 5570256915)) (node (lf 99517816152213) (lf 138001058529300) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007636) (lf 720652913172807692) (lf 136354476007636) (lf 136354476007636)) (lf 981890277923356679)) (node (node (lf 14698111123) (lf 1026930672914841672) (lf 14698111123) (lf 14698111123)) (node (lf 12953575611) (lf 1130500274499485732) (lf 12953575611) (lf 12953575611)) (node (lf 135255904018658) (lf 792716002487304214) (lf 135255904018658) (lf 135255904018658)) (lf 1026943867054456856)) (node (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1130514569895690302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056371) (lf 909828290939273254) (lf 2056371) (lf 2056371)) (lf 8412670146501176623132))) (node (node (node (lf 13221666949) (lf 7822320306140008218676) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1103475376321282056) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 8781397851398063046664) (lf 119311307530437) (lf 119311307530437)) (lf 3277089)) (node (node (lf 83418980732527781374738436) (lf 1116994970223034426) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577257623) (lf 1130496975025029142) (lf 16577257623) (lf 16577257623)) (node (lf 1126020317460381850) (lf 828744804740546580) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1080949679992307736)) (node (node (lf 103914386186389) (lf 9150620998433449492552) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 1130507971215212582) (lf 106115557105825) (lf 106115557105825)) (node (lf 13282196226605860044900) (lf 8781370839695903424538) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 16643981336)) (node (node (lf 12148056197) (lf 123152416637014) (lf 12148056197) (lf 12148056197)) (node (lf 14564270277) (lf 16845176902) (lf 14564270277) (lf 14564270277)) (node (lf 2039929) (lf 1071950177185087530) (lf 2039929) (lf 2039929)) (lf 8486529180390187106332))) (node (node (node (lf 352267) (lf 954862084163272756) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1103512759717183496) (lf 7449600047) (lf 7449600047)) (node (lf 4353854988144777773126) (lf 909801896486158344) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3309873)) (node (node (lf 1252013892092182534) (lf 109964048269376) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16711688377) (lf 1130493676758532122) (lf 16711688377) (lf 16711688377)) (node (lf 15101321433) (lf 720657311219318804) (lf 15101321433) (lf 15101321433)) (lf 12080021528)) (node (node (lf 1826971) (lf 1008918473831350348) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 134701583482922) (lf 1613893) (lf 1613893)) (node (lf 62129856929871) (lf 8781415878990712094752) (lf 62129856929871) (lf 62129856929871)) (lf 810733700605444124)) (node (node (lf 11879637157) (lf 9150612001129799385178) (lf 11879637157) (lf 11879637157)) (node (lf 14631403723) (lf 5682227753418909384712) (lf 14631403723) (lf 14631403723)) (node (lf 1941693) (lf 1071975470918910040) (lf 1941693) (lf 1941693)) (lf 810742498040643628)))) (node (node (node (node (lf 548883) (lf 11543429164) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 6493929528659879837704) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 647215) (lf 8855464075059188760628) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 1130534357749841932) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 8191020978444014092300) (lf 53332287234073) (lf 53332287234073)) (lf 3277145)) (node (node (lf 50031738707987) (lf 9150666030031676768320) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 1103489671583268896) (lf 12953559213) (lf 12953559213)) (node (lf 125909316706469) (lf 7969903248337021779988) (lf 125909316706469) (lf 125909316706469)) (lf 1035944469373550616)) (node (node (lf 15101075617) (lf 14227783764) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 16443179078) (lf 117111747289221) (lf 117111747289221)) (node (lf 64877763379250) (lf 1071944679627227168) (lf 64877763379250) (lf 64877763379250)) (lf 8043681221830785957916))) (node (node (node (lf 2483134469) (lf 11543593004) (lf 2483134469) (lf 2483134469)) (node (lf 26391299309604) (lf 136355548954736) (lf 26391299309604) (lf 26391299309604)) (node (lf 6107619411) (lf 8191047997842755108872) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1130525562193559572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 7969759128750899150860) (lf 1794139) (lf 1794139)) (lf 14227767307)) (node (node (lf 1286173) (lf 8265123239698251857992) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1103489671851704356) (lf 1581121) (lf 1581121)) (node (lf 135255904018598) (lf 882787995034877974) (lf 135255904018598) (lf 135255904018598)) (lf 1035953265466703896)) (node (node (lf 55528894341157) (lf 1117009263874359380) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 138001460822078) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 1071957877524906022) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008892084881113116))) (node (node (node (lf 319495) (lf 109963242962996) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 138001058430984) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070630109380) (lf 792708305905909768) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162407)) (node (node (lf 117110136283283) (lf 119859250413626) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986675349635222) (lf 1130507970141470742) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12913153249393756520526) (lf 675621314945531924) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 94563771711512)) (node (node (lf 103914386137229) (lf 13422641224) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194036617376) (lf 137999849930790) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 60480320978986) (lf 792718203792261146) (lf 60480320978986) (lf 60480320978986)) (lf 7527046286976412385308)) (node (node (lf 125906229436549) (lf 1117018059967332438) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760746287240) (lf 1130525565817438282) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121024600) (lf 972874283515314224) (lf 8121024600) (lf 8121024600)) (lf 1035913683316555804))) (node (node (node (lf 42334217805837) (lf 981883680853770292) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 1130485979237498892) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 1071931485487415304) (lf 48934106603593) (lf 48934106603593)) (lf 3277119)) (node (node (lf 1252047976952643590) (lf 8043735284817523802176) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 34088820293658) (lf 138001058578458) (lf 34088820293658) (lf 34088820293658)) (node (lf 1859683) (lf 7969741118750436147220) (lf 1859683) (lf 1859683)) (lf 954868679756480536)) (node (node (lf 999903581619568790) (lf 9150611993433217990732) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55531042054213) (lf 134701583761450) (lf 55531042054213) (lf 55531042054213)) (node (lf 1966319) (lf 101165808025632) (lf 1966319) (lf 1966319)) (lf 810733701947621404)) (node (node (lf 11879637129) (lf 1117012562409242714) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 7969624018563054534664) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195139) (lf 909834881834991684) (lf 3195139) (lf 3195139)) (lf 7379535393577343860780)))) (node (node (node (node (lf 1335429) (lf 119858310889516) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 9150666049822886068324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101173961) (lf 7453160220494521352200) (lf 15101173961) (lf 15101173961)) (lf 3326221)) (node (node (lf 3288473613) (lf 9150620987438333214772) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1103469879568367636) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 828747003226963980) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3318163)) (node (node (lf 10404369013426299748362) (lf 9150503904843137646664) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12684992669) (lf 1130514567882424352) (lf 12684992669) (lf 12684992669)) (node (lf 1099004218327990436) (lf 693636810684973078) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 123151745466392)) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 134704671424600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007251) (lf 972878685588357156) (lf 2007251) (lf 2007251)) (lf 109961632350236))) (node (node (node (lf 9463472261) (lf 837768492509249588) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1130484879457419272) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 720650711867850760) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 1220629) (lf 9150485882748046737466) (lf 1220629) (lf 1220629)) (node (lf 12819308711) (lf 1103466581167652886) (lf 12819308711) (lf 12819308711)) (node (lf 51683154083866) (lf 972878683977744396) (lf 51683154083866) (lf 51683154083866)) (lf 810733698323546136)) (node (node (lf 18143888187405) (lf 123158724870216) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 1130525563267301412) (lf 4362469408) (lf 4362469408)) (node (lf 57731273498697) (lf 8191264178321450680342) (lf 57731273498697) (lf 57731273498697)) (lf 1080990361923141656)) (node (node (lf 11611185315) (lf 136353669906516) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745223) (lf 1103500669115629636) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007221) (lf 8781650069469870669862) (lf 2007221) (lf 2007221)) (lf 10469687324))) (node (node (node (lf 79791760533807327459983364) (lf 918833287144243252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 134699301781512) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070629994644) (lf 999900281473581064) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3309863)) (node (node (lf 117110136283269) (lf 8855473085556978401338) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515701) (lf 1103492969447112726) (lf 1515701) (lf 1515701)) (node (lf 15101321435) (lf 693635711173345300) (lf 15101321435) (lf 15101321435)) (lf 954862082686615576)) (node (node (lf 846763051944411276) (lf 954875276960628812) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 134701315325990) (lf 5033730115) (lf 5033730115)) (node (lf 16175177933) (lf 7969849208440028119066) (lf 16175177933) (lf 16175177933)) (lf 8486276978811053899804)) (node (node (lf 10847144907794593103878) (lf 15435874390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 1103503968992739416) (lf 58829979623499) (lf 58829979623499)) (node (lf 1121531563521802424) (lf 107764488405060) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1080949679992946716))) (node (node (node (lf 95118293049477) (lf 98963160743988) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 1130494775330652172) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769431) (lf 5534689831825006821388) (lf 66526963769431) (lf 66526963769431)) (lf 3227973)) (node (node (lf 48929945346069) (lf 12885606464) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399583387) (lf 1130514567479771162) (lf 103916399583387) (lf 103916399583387)) (node (lf 15504023779) (lf 792714905257377812) (lf 15504023779) (lf 15504023779)) (lf 109956934729752)) (node (node (lf 53328528777241) (lf 126457528238156) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115941660810297348) (lf 138001058758704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856913457) (lf 882793492593016864) (lf 62129856913457) (lf 62129856913457)) (lf 7379535384781250838556)) (node (node (lf 12416491657) (lf 136354072559706) (lf 12416491657) (lf 12416491657)) (node (lf 5167939596) (lf 5903624711100845686792) (lf 5167939596) (lf 5167939596)) (node (lf 3260675) (lf 999917870841004102) (lf 3260675) (lf 3260675)) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597603) (lf 8486529189186280128556) (lf 1597603) (lf 1597603)) (node (lf 12483657899) (lf 1117019159479009382) (lf 12483657899) (lf 12483657899)) (node (lf 131956429390024) (lf 5903651732698609958920) (lf 131956429390024) (lf 131956429390024)) (lf 3260687)) (node (node (lf 1204243) (lf 9150666023434607001652) (lf 1204243) (lf 1204243)) (node (lf 3557179428) (lf 1103473178103300116) (lf 3557179428) (lf 3557179428)) (node (lf 136903762026697) (lf 828750301761896460) (lf 136903762026697) (lf 136903762026697)) (lf 3252619)) (node (node (lf 102814874558611) (lf 8265096218100487585864) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179870104240174) (lf 137999447556128) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 61029942616135) (lf 720658410730946582) (lf 61029942616135) (lf 61029942616135)) (lf 136347495612440)) (node (node (lf 12013838499) (lf 123159530176596) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 134706147819630) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635)) (lf 9150503880653881835548))) (node (node (node (lf 10000375941) (lf 7379562419573154644020) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1103472077786349576) (lf 130303739125901) (lf 130303739125901)) (node (lf 48384216547396) (lf 6494001586253917896712) (lf 48384216547396) (lf 48384216547396)) (lf 3293467)) (node (node (lf 29139004497941) (lf 9150539925943575281722) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259559) (lf 1130493676490096662) (lf 12819259559) (lf 12819259559)) (node (lf 120410684874907) (lf 909804097522712588) (lf 120410684874907) (lf 120410684874907)) (lf 85767678558232)) (node (node (lf 17594132365324) (lf 9150611991234194735176) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691389089) (lf 1130496976098770982) (lf 106115691389089) (lf 106115691389089)) (node (lf 66528037642341) (lf 7010483408616565243930) (lf 66528037642341) (lf 66528037642341)) (lf 136347495776280)) (node (node (lf 125906229436579) (lf 1117012562409111638) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 138002265882694) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798679) (lf 101166479114282) (lf 7986798679) (lf 7986798679)) (lf 8486511165991677591580))) (node (node (node (lf 13490004101) (lf 8043735278220454035508) (lf 13490004101) (lf 13490004101)) (node (lf 4228243499) (lf 1130522262853320712) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 7453367386077380771848) (lf 52232641470535) (lf 52232641470535)) (lf 3309867)) (node (node (lf 954862087049461892) (lf 136351925076026) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2039993) (lf 134700241584150) (lf 2039993) (lf 2039993)) (node (lf 6510329944) (lf 7010483405318030360596) (lf 6510329944) (lf 6510329944)) (lf 1035926877187244056)) (node (node (lf 1564833) (lf 1117004865827684428) (lf 1564833) (lf 1564833)) (node (lf 15235326147) (lf 1130500274902138922) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 6272640670563140157472) (lf 15906480301) (lf 15906480301)) (lf 94568469331996)) (node (node (lf 1368227) (lf 16107044950) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1130534363252768862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056429) (lf 111063023288394) (lf 2056429) (lf 2056429)) (lf 136349911810076))) (node (node (node (lf 112160656171140) (lf 8412697181293080428596) (lf 112160656171140) (lf 112160656171140)) (node (lf 132504104607917) (lf 138001058463756) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 6124985642184786214924) (lf 66526426882073) (lf 66526426882073)) (lf 3227975)) (node (node (lf 18143619751945) (lf 9150593972437638709312) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 1130493677161185312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007331) (lf 101165002719252) (lf 15504007331) (lf 15504007331)) (lf 1117002666804314136)) (node (node (lf 53330676293649) (lf 9150666036628746534988) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311491) (lf 1130514568956166192) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177905) (lf 972865486348402720) (lf 16175177905) (lf 16175177905)) (lf 9150422815860589019164)) (node (node (lf 96768164659336) (lf 126458870415456) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871749) (lf 7010429355525432049672) (lf 130305886871749) (lf 130305886871749)) (node (lf 3350935) (lf 999917871512141912) (lf 3350935) (lf 3350935)) (lf 918828889097732140))))) (node (node (node (node (node (lf 286731) (lf 116559775957036) (lf 286731) (lf 286731)) (node (lf 25841543503907) (lf 136354475212896) (lf 25841543503907) (lf 25841543503907)) (node (lf 1062962225558880396) (lf 666607518621007880) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293449)) (node (node (lf 385041) (lf 123157382692916) (lf 385041) (lf 385041)) (node (lf 1482931) (lf 1130514566540247052) (lf 1482931) (lf 1482931)) (node (lf 48933972287513) (lf 7231790286609372577804) (lf 48933972287513) (lf 48933972287513)) (lf 3195211)) (node (node (lf 32437539397651) (lf 1080969471202246720) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107373) (lf 134702523744288) (lf 12685107373) (lf 12685107373)) (node (lf 57181383442468) (lf 972858889278636052) (lf 57181383442468) (lf 57181383442468)) (lf 981901273039798296)) (node (node (lf 87046201075363972785569808) (lf 1035944469373567060) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111478853765) (lf 1130534360165761072) (lf 117111478853765) (lf 117111478853765)) (node (lf 811091) (lf 972865487422292000) (lf 811091) (lf 811091)) (lf 105563585773596))) (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1117024657037197418) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 693629114103578632) (lf 1728595) (lf 1728595)) (lf 3227925)) (node (node (lf 10134659219) (lf 8043645209526441345082) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 1103486372243030036) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354006204616) (lf 7969732107153134878732) (lf 136354006204616) (lf 136354006204616)) (lf 1080969471201902599)) (node (node (lf 14698373275) (lf 1035937872303800392) (lf 14698373275) (lf 14698373275)) (node (lf 12953575611) (lf 134702523777060) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 7969786155846221561878) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035951066443415576)) (node (node (lf 8338730055520019054755) (lf 8855473099850629562452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1103500668712976446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859795) (lf 972878685722574886) (lf 1859795) (lf 1859795)) (lf 8855392004271011168284))) (node (node (node (lf 13221798021) (lf 900818887292551220) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 1130496974085505032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530389) (lf 6494019600652427411464) (lf 119311307530389) (lf 119311307530389)) (lf 3178789)) (node (node (lf 83418980840616371454885892) (lf 12482953274) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855785096216887446) (lf 1130500273559961622) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1826911) (lf 7010438369321756573716) (lf 1826911) (lf 1826911)) (lf 1116978477548142616)) (node (node (lf 88521223348365) (lf 126457259802696) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118384) (lf 1103489671985922086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801099) (lf 828753601236353050) (lf 61030076801099) (lf 61030076801099)) (lf 6641602571436743295004)) (node (node (lf 15369412773) (lf 1117015860944044118) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 134706147213382) (lf 13490495625) (lf 13490495625)) (node (lf 66528373178456) (lf 1071950177185366058) (lf 66528373178456) (lf 66528373178456)) (lf 1026906484061798428))) (node (node (node (lf 614411) (lf 8855392017465150701620) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1130534357481406472) (lf 1450033) (lf 1450033)) (node (lf 4353854988144777773078) (lf 972852292208869384) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3162431)) (node (node (lf 10256777027746147745798) (lf 9150503900445091135552) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 1130494776270176282) (lf 1531963) (lf 1531963)) (node (lf 15101321377) (lf 828752501322055700) (lf 15101321377) (lf 15101321377)) (lf 1116994970222805016)) (node (node (lf 1564823) (lf 123158993305676) (lf 1564823) (lf 1564823)) (node (lf 55530505150531) (lf 138000118366250) (lf 55530505150531) (lf 55530505150531)) (node (lf 13503521126143398363182) (lf 7969786161343779700768) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 8264952078723155656732)) (node (node (lf 12416508069) (lf 125358956118106) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 5903588682303826657288) (lf 119860459299010) (lf 119860459299010)) (node (lf 137455329968316) (lf 122058139566174) (lf 137455329968316) (lf 137455329968316)) (lf 9150395803058917769260)))) (node (node (node (node (lf 548899) (lf 8412697176895033917484) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1080989262411546724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 828744803935240200) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 9961593105863934033926) (lf 9150611980239078457396) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1532083) (lf 1103464382010146836) (lf 1532083) (lf 1532083)) (node (lf 66526963769369) (lf 666609717644263436) (lf 66526963769369) (lf 66526963769369)) (lf 3162463)) (node (node (lf 10404224881745549475850) (lf 131954281152576) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953559197) (lf 1130511269347491872) (lf 12953559197) (lf 12953559197)) (node (lf 130307497435301) (lf 909808495569223700) (lf 130307497435301) (lf 130307497435301)) (lf 1080980466318344216)) (node (node (lf 123708011454621) (lf 8265123246295321624660) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 16845832262) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023669) (lf 828753601907441700) (lf 2023669) (lf 2023669)) (lf 8265042150715703230492))) (node (node (node (lf 4630618117) (lf 9150666019036560490540) (lf 4630618117) (lf 4630618117)) (node (lf 26391299309580) (lf 1103458883646619656) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698586323) (lf 693629116385280008) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 10403111059) (lf 7527172404258653405242) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 134700107366420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 765688909446594572) (lf 52232909840411) (lf 52232909840411)) (lf 704519)) (node (node (lf 18143888236565) (lf 9150566955237920948296) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 134701180829732) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 8781532967083465801750) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1080989262411497496)) (node (node (lf 55528894275589) (lf 14227947604) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 1130534361105285182) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 999890383050162214) (lf 2040053) (lf 2040053)) (lf 1026906483659030556))) (node (node (node (lf 581639) (lf 7822338320538517733428) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1130507969201946632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070630109332) (lf 7453277314084833198088) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211559)) (node (node (lf 99516339626117) (lf 9150593969139103825978) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974287171734) (lf 1103489670912180246) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1576312652513886286) (lf 5903651739295679725588) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 1116987273641295896)) (node (node (lf 720662262378037388) (lf 9150666034429723279432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869298094524989600) (lf 1130514568285077542) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 60480320782378) (lf 101165405093914) (lf 60480320782378) (lf 60480320782378)) (lf 7822194192156302082076)) (node (node (lf 8412526040113556504708) (lf 15301640278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 134703731245130) (lf 1663051) (lf 1663051)) (node (lf 136905775325369) (lf 972881985465417790) (lf 136905775325369) (lf 136905775325369)) (lf 8855473069064303984668))) (node (node (node (lf 80999653353768227677749252) (lf 1008905279020646452) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 1130488178260787212) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 8191264170624869285896) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 1237139) (lf 9150539929242110165056) (lf 1237139) (lf 1237139)) (node (lf 32438948806682) (lf 1130507970409906202) (lf 32438948806682) (lf 32438948806682)) (node (lf 6913040483) (lf 828755799856988180) (lf 6913040483) (lf 6913040483)) (lf 105558888153112)) (node (node (lf 1318945) (lf 125358016593996) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 138000118644778) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108085478) (lf 1071957877122252832) (lf 16108085478) (lf 16108085478)) (lf 8855247889082935050268)) (node (node (lf 12416508041) (lf 14630600794) (lf 12416508041) (lf 12416508041)) (node (lf 5167988804) (lf 630578721601978376) (lf 5167988804) (lf 5167988804)) (node (lf 3219847) (lf 972885277557702724) (lf 3219847) (lf 3219847)) (lf 8043618180232095678508)))) (node (node (node (node (lf 1597573) (lf 1008900881645305900) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174915785) (lf 7969669054559328321544) (lf 16174915785) (lf 16174915785)) (lf 3162383)) (node (node (lf 2214731785) (lf 126455917625396) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1130491477332590612) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297449857048) (lf 7010456379322219577356) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3228009)) (node (node (lf 10537361555) (lf 112163608428616) (lf 10537361555) (lf 10537361555)) (node (lf 7084401006900703232156) (lf 1103500666699710496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074083391570215076) (lf 7969687076654419230742) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 125351037157400)) (node (node (lf 2885984291) (lf 8412724220483030745172) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 138003608961118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007219) (lf 999900283352629284) (lf 2007219) (lf 2007219)) (lf 7822338307344378200092))) (node (node (node (lf 10000343173) (lf 8412553066105004310580) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 1130485978969063432) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 7453205256490795139080) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 29138736029715) (lf 918836585679126586) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819308695) (lf 1130488178931875862) (lf 12819308695) (lf 12819308695)) (node (lf 50033282596890) (lf 101164465848332) (lf 50033282596890) (lf 50033282596890)) (lf 837755296490422296)) (node (node (lf 17594132414484) (lf 8486529204579442917448) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691421881) (lf 134701181108260) (lf 106115691421881) (lf 106115691421881)) (node (lf 66528037642343) (lf 8191327228716233981974) (lf 66528037642343) (lf 66528037642343)) (lf 1117019159478976536)) (node (node (lf 12148056227) (lf 1008926169741606998) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 1130525565414785092) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 7969786166841337839658) (lf 2023543) (lf 2023543)) (lf 981870487788011548))) (node (node (node (lf 9740205138888510980100) (lf 9150503893848021368884) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 137997836664840) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 101164197412872) (lf 52232775721031) (lf 52232775721031)) (lf 3326247)) (node (node (lf 810733704834072708) (lf 126456320278586) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622837) (lf 1130514567211335702) (lf 16711622837) (lf 16711622837)) (node (lf 15034212570) (lf 7969687075554907602964) (lf 15034212570) (lf 15034212570)) (lf 98961818288152)) (node (node (lf 846764701413179532) (lf 8486457149184428113996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033746499) (lf 137999850209318) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 8191327230915257237530) (lf 16175177901) (lf 16175177901)) (lf 774704904928591900)) (node (node (lf 1324114368157466630) (lf 136347495776342) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979639883) (lf 134704670769240) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905573990584) (lf 122058139484230) (lf 136905573990584) (lf 136905573990584)) (lf 1116978477548781596))) (node (node (node (lf 112710479093893) (lf 1080962874132316212) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124835161333678096) (lf 1130496974353940492) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287348761) (lf 5682263784414951669772) (lf 53332287348761) (lf 53332287348761)) (lf 3342661)) (node (node (lf 18143619768329) (lf 981890278997311552) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 1130525562596212762) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 855785094202769428) (lf 15369789635) (lf 15369789635)) (lf 1008916274136809496)) (node (node (lf 53330676293661) (lf 1080976068272013388) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853827) (lf 1130507971886301232) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129789796400) (lf 882793494874718240) (lf 62129789796400) (lf 62129789796400)) (lf 7527109337371195686940)) (node (node (lf 12416589961) (lf 1026943867457142880) (lf 12416589961) (lf 12416589961)) (node (lf 13758980293) (lf 6272559592575707807752) (lf 13758980293) (lf 13758980293)) (node (lf 3293443) (lf 118754235842630) (lf 3293443) (lf 3293443)) (lf 105564659515436)))) (node (node (node (node (lf 106663500726404) (lf 1026915280154820652) (lf 106663500726404) (lf 106663500726404)) (node (lf 102266125508770) (lf 15435907174) (lf 102266125508770) (lf 102266125508770)) (node (lf 15034056904) (lf 6051225685288554807304) (lf 15034056904) (lf 15034056904)) (lf 3293455)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (node (lf 3557179412) (lf 1130496974890811412) (lf 3557179412) (lf 3557179412)) (node (lf 136904298930377) (lf 7010483400919983849484) (lf 136904298930377) (lf 136904298930377)) (lf 3187075)) (node (node (lf 120407060603027) (lf 9150539933640156676168) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179870104240174) (lf 1130534359092019232) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 61029942616103) (lf 828753600967917590) (lf 61029942616103) (lf 61029942616103)) (lf 704536)) (node (node (lf 15235063971) (lf 8486529211176512684116) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 138004682702958) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603)) (lf 112160655638556))) (node (node (node (lf 11074117765) (lf 9150449850652492824628) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1130493675550572552) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547348) (lf 828753600028393480) (lf 48384216547348) (lf 48384216547348)) (lf 3178785)) (node (node (lf 46731190542357) (lf 981886979388653626) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259543) (lf 1103473178237517846) (lf 12819259543) (lf 12819259543)) (node (lf 1126021967331868874) (lf 8191327223218675843084) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 981870486713761816)) (node (node (lf 88521223397525) (lf 125357748158536) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 1130500274633703462) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454227529) (lf 720660607472500762) (lf 62129454227529) (lf 62129454227529)) (lf 868376)) (node (node (lf 12148121765) (lf 14630469718) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 134704670638150) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 1071957877793341482) (lf 16712130791) (lf 16712130791)) (lf 1008892085552283676))) (node (node (node (lf 13422895236) (lf 8265096207105371308084) (lf 13422895236) (lf 13422895236)) (node (lf 7449468971) (lf 1130525561388253192) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470487) (lf 7969876220142187741192) (lf 52232641470487) (lf 52232641470487)) (lf 3178801)) (node (node (lf 7822230220957683957892) (lf 7822320312737077985344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 137998776467478) (lf 12953526453) (lf 12953526453)) (node (lf 53332622901280) (lf 720657308937617428) (lf 53332622901280) (lf 53332622901280)) (lf 98963160465432)) (node (node (lf 1826977) (lf 13690912844) (lf 1826977) (lf 1826977)) (node (lf 14161633475) (lf 138001058709546) (lf 14161633475) (lf 14161633475)) (node (lf 1080994217999302828) (lf 828753601639006240) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 7084360458003596869660)) (node (node (lf 15503515811) (lf 16643981398) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 134706147213416) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056381) (lf 1071967774337515594) (lf 2056381) (lf 2056381)) (lf 7379508371979579588652))) (node (node (node (lf 112161729912964) (lf 981883681927544884) (lf 112161729912964) (lf 112161729912964)) (node (lf 16174817457) (lf 1130507969470382092) (lf 16174817457) (lf 16174817457)) (node (lf 53332287332425) (lf 6272559594774731063308) (lf 53332287332425) (lf 53332287332425)) (lf 3260743)) (node (node (lf 48930482233365) (lf 123158187999296) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224218816401005428890) (lf 1103473178908606496) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1035953273856082082) (lf 855765297758978068) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 13422362648)) (node (node (lf 10625612834976674545680) (lf 131955086458956) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 125908377182403) (lf 1103500667773452336) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507124990128) (lf 87967910117408) (lf 132507124990128) (lf 132507124990128)) (lf 102265050841116)) (node (node (lf 101166211170440) (lf 1117015860944126048) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 666607516339306504) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 1071975465952804952) (lf 3178761) (lf 3178761)) (lf 9150503889449974857772))))))
set_option maxRecDepth 524288 in
private def p26869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x574580809b1cce15d45ab4ee1969e148c5de4edf8d421832733ce6704e53b7604a8eb714e93b6e291851f17893b665738ed78a3e2be276ac03f00f53b4e047861b0be619440ec4ed18d4219625bcc18f069d235e2ed8b7914351f16098808f00e2185c34f860a8ed700d403d47558eaa1dac0d687c491ab176c46b47cf8bb617644f488d502161f3a767c05f1d9b177c765c035006e0552754c40d08222ef22fec683011e17f431045f98c9a19542f585f90bfe1a047544ec98c36023a763c08f0c2e186c2f585f30bfe19f4754cea900ad3b1604783a50c363b0e34e867c9d83195434a86809d7f075475cc193044102160b380849d6f176473a4b79841a2352042cac71d72021475b8e5d1d6a204459f826302d6058c0ae8b8115d62c14051809714923af40fa8b850a3e2de275ec5a50b320b325bcc035009a177c2ee85db164a06540ea864f0caa17bc2fc85ed0d023af400e835104420044124803300fe100c5bc4ebd8bb20fa45be8b7b1d770d5c23183aa9d73397475a8811167e098c02685db02c62bac031808f0c3617cc3288b850a3e07540c9819904422d7275bc811167e3a4c73b8b5d033229e472e8eb504c601340e986510be6186c030815d011e024c5824eb588222dea74ec54906ae12bc1ee48119cba3a7440882b5058205ac5ba825f00ca29f41138095172e2b2c209804b011e185c2f5865f04e615d45cd4e9d90223a4c73b8e9c9d6718bc0724e9f8826057c5b5466180a60004072427584ea023a138c06f04e218343508660902320440f388111d0a39740b5816702c605740f48acb1d3e2dd2758cead011d3a7e7538e9e9d573aac0474eaf8d3a18ba756c62f0d3a186a74fca4d0096096404c8b0915da3a7c07b80a31d57187471880e484eb187c13a86658bf21992754c00507493a9e031806515d13a1e0a38e62957b1a7c31548118bbe177474282491cba05ac0b3816302ba3a74032825f10222c9455e8ae515fa2cd404d841315363a1c07b8b2903de28fa54dc12d025e01ec01e8a9a902339747428e9d04be01940ae816702d620445828ac71702104c7528ea714913a1e0258e869d4f07bc5ba4ea58096009c04b80f71d47014c732c08f1cca17fa408ce5d1d0a3a740cb815d02c6059c0b585df0bba092411282b510213a8623180ec9d3f2b2c5cb804b0826023a408c5d91596012c4088e7517253a7615a8b5e9d3315d45b7481184be01942ec840d0a92204410886590bde1864047809b15c612bc58c4e858bb639e60d082209cbb39745ad8e99170e3a7473c8e85046e2dc412d8065009a05ac5ee8e61011e186c2f986511cd53a7674c8b8702ba2c7c04b8a6702ce16942cc81f705993a6674c8b3b16b606540b18afb00c63a7474d809b02ba2c7a74ece6102d62f7274dc255009a39ce739808e9d333a1473c823b047e2dc45c3806504a605ac0b3815d17ba2b8458f8e610096026c047861b0be6194472e8e6b16b539fe73f864c9d2b1a7c3264e85951a39e4749815d163e024c03085df0bba3a545b8824f02d6059c0b18bdd15c22bec0988e8501ee3a62742c04b1cc23a14047825b03ca2d6a74cc1f314cd3a5e35086389d2b2a3473c8e9302ba2c7c04980610446176c2ec823504422cec00e802d02c62bec098806f0c1617ac31b816b02ce0fa45ee8ae117a6028c25781109d27177c2ee85db049a0944748c19b04413a3e34f86789cf339e45cf4e8d8c7e0602742c0a300963a12739ce730c3d3a2e732863e9cf339dc5b8815d163e39e45c382b7056a2b845ad804b0332096c0f881f703a62cec533864d004e025c07b8e898bd617fc0294e799cee2dc473c82251676089c546803f163e07d45338e89025a01ea744c0490136094c032816b02ce058c5ee8ae115f6398407b8e878146023c742c6170c32186c2f585ef0be618fc31c862f0302044426480e69d0703940298e818c5639fe34f85fe9cfb190473dc6a10c4939e60b5816717ba2b845e48463101939de2ed821c9ceb0fec1f24e7383a639c62fc86549cdf13c42a54e6d8caa023c2fc861e9cd706640e94e6984e2399e047865f1ccb1a7c30b4ab3825a04bc0988ab3151a398e01e807a9cc3103c5e44e5f83c2149a71dc1c71c75397615a8b9e9cb715c42bf4e598b660e042264e5782ea137a72ac5b90a76171a729c10b026d393e2da8e4e9ca317042e9c5af05b6174a232c5bd07421192727c28705590b962e082e49c9b16bc2e94e4b82f6137a724c17b0665175621684b485cb16bc17285d48ba316bc2e84e478bb60bec17e82950435391600c801b09fd390e009801b072906760ce819b1c6d390671b8e3f8336086a71ec19b0472086271dc5b505be0c2c1554e39814e035a17fc5db060e0bfa71bc5db05fd199e34f86669c6b0c342f34e338cfe38c634c86309c5f0c1414482aa833f06740cf85ac9c5b0f2c02f4e2b8792017a714c15f1c451a3e34f868e8baf029c06c449f893e175a713c5af0bad38962ed88d89c4729642578a5e9c4316d40e385189c3b0d6470e4e1f878e017a70ec3f707c106f60e681bd003d386e18a85e69c330f542594e178342086270ac3d50a9d384e2d5859d1c2305840b182ca9c1f0f5425b4e0d8b76382e23e85ca9c1310c4219801e9c0f172c2c2829c8af309b42bc4e05899210b42594e0384da08b21e1c3a10785) (q (ReplayFast.packedGroup 6 0x2b2c0f58ac69e33025c1378b049d73176c73581d31d722c0a330c0490c0e1a5432a81d30016000c74146078092181c31986609e2f104c73041d182c2058c2d2859903a20b4278ac6990cd93a4602485d90bb603dc072817f013a3a42745c08f1d160612744ce890c2d3c4e7858a6c9e23103c5694e91825a04aa592c5db164a3a445ae4f0f9e1e2bea11ac19b04693c3e1758b709e1b0fa45be46758d3a19d2310c62107521a0e33786829e17176c11b821c9e1318640474f07813a04aa782cb5d05d62dda781c379037908d62ed8235043d1976079865c9e0317bc0bf4eff85d6043a77ec049012201bc02a8efb8bd6183a77cc0a301c93bde175820e9deb10b426484b49de70194107465d81fa2ae2309c65d0d2a184a778c23f1da93bbe1d98af08bef197400886950bed3b9e34c861c9d7b15ec2b64e9b8c3e023a514c285053d0bb61768a291d7a3b9c74d4eeb9dd62eba776c3e917493bae2ba8bac9dd308845b04ee782c2177c2d285990bba0b441658e8503ce09244164ee5850a0bba76ece0d13b13a6e51482ed1dba3a6c5734edd9d0a20b42ef85dd0492079c5764e9b94523af42ef81d11d360b641a34e9b9d7a3b8476e8e9a9dc316942cc82d09dbb28a45758ebd15de0cbc4854ebd9452058c0428aea94530bb475e85910b4a16842cc85dd105a09ec514816302ce3b7477082cc9d7b16442d285a10b32177475e882d04f628a476e82c91dc307940f08af90a26287c2988a129dbb16442d085dd03e20b7457c8513145614f450942ed85da389276dc1e505913af62d2859902c20b2c0b085a50b323ab60f582d09d272e240f381eb165608945bb4e118e762e9259ccba5081a2eba176c2ed1c220c642c885a10bba2ce47568ae51d7a0b547494ebd8bbe16442d285a10bba0aac7494ead95da07c416c8aeb12160cbc74dc15b15c53a4e44d81ad0a26284a708c16106322ce25abc1e705a12d360b085a50b320b2a59cc5910b4a16842cc85dd05960b4416e81e703c228ac2898a1f0b72284c29985c885db177c2c885a50b320bb4142889b05aa0aac70885a50b322bbc0b382cd120e07944084a938bb2176c5494b338bb2176c011802514fe2aa4549c0a9028604aa534c40300fd189631286a10c01288e574854915e927467118a38810b27441338085143716842cc883093d3094c12a8b3c93a3099c042890783c215c246bc40f1699235646a88d714d204bc53748d7826a04c454948d5952e2b8c0998a70906314ac2b8482784ce02123e7c285053917ce2f98ee514ed180e2ec83e50e760fac011807083b7066429181da8be708ac1138b228bdf190c2f5c69d0c0509ae2088b4c84b3012c0478ead01d902164088e5d0b421664042816704d617ac5a78ac11dba14bc5a685f3167a0194208804b04b217742bf8b570aea147446b8e668bd7059c40885a50b320b342f7826b02ce397404288110bba16842cc85eb03ea15fc29387cf15ae29645e885750a3e1cd407b815d16291f3e76d87cf104e3adc74947cf9db617cc511857511aa08345b745eb8bde09ac04288111cba177c2ee85a10b3215fc29385eb16662ce42f985750a3e092459188d7104d17ae2d085910bba144c0fe85df0bd617cc12487cf0aea158c5b78225104d1f3e418822504562d9c53b8b6f0a4600d4504807f0a060ffc5b145f38bb617644b845eb832a013412c8ee117a217cc0ea85750c9a17ac32f815d04e6026c58a45f38446089473b8b688bdf059c72e8085102217bc7758ac08bdf204404285991cba168429785ef0bba15fc2f945ef902216642d08e5d010a09ac3e78167120e012c297806504b20664735864f0bde196410885dd0afe242c774826d178a148c50d49079cba176c4e8890716d22d3c110815d03262c540b5816301362f3457a841300c63a6a483ce5d0b42166429785d90bb605ac1f4801d0442241c59e49d18bb6176456b8ac512e3088400e83e88f9f059c40887ce920f2d9c5b5852308c627423e7c2d91d791cee2ec83e507f62a122f9cb570aea2d3428e8a1a84df026c04c8a3a84d702144088e5d0e763b9c2f985490f9e026c135833d12e109ae3e7873b0be6066472e8549009a019c04282590bba39ac32785ef0cb20844135826f0afe241a3e7ce5d0be61cec20680670f9e02124b8c5dd0b4216642bf85271dd22c723e7c1991d3517ce7768ee70e76013472e840d00ce021412c87cf1cee25c40ae8b03011e186c2f9865113d2291c0fa8b6f1646147c0ca81d493d30134047861b0be6194430b85eb0bfe03dc029800316de147c0ea49719cee026c0ae8b028f9f3b9c39d804d1cba1034033808504b2177c2ee82230f9e09240fa8b6f148e15d404c8e668f9f3a4c39d8e5d081a019c04288110bba176c2ec85a10b3208840ae819302c63a6c04d8ae30afe149c58e85750a3e27a43e78a1b07aa01e44b84eed8e763974206806702ce021440885db1dda2b14110815d03262ae404d8e9a9ddb1524775c5dd0b4216642bf852715be3ba62ba851f14353b9e40881671d793b961128a729dc700dc02f473b90222d0c72e8811010a0c6439d8b01067a17742bf8b570aea0ccc487473b9cba204404281671dc62cf42a48ac10096103403382590bba026c2bf8b570aea399c1128b2103ea290c07b873a9dc72b04025840d00ce09642ed821d0446) (ReplayFast.packedGroup 6 0x3a9c511808f07d2186c76c8af306a20d6434e8af10cfa3c6a53ac0eb0092176c1108f0b032629bc0308ed70cf11fce2098e6d0416056c0248063011e186c34e86510fe63ae458047f3882639b40248063011e186c34e867d03b6180c30e86990d26185c34f85ff0c16176c53a8a91095e2da410e8f0b04461fcc5434a919cda082c0ad84cf16ce03ac2ef85d91e1608d40a987bb02ea04c454b8a7294eb104c736804900c6023c30d869d0cfa076c301861d0d321a4c30c86a10d0e082c0b385d90b4216642ed852f14ea2d145a784af06ae0f7446684d313d613cc22ec2e908c211742c64a7588260124031808f0c361a7432885db0a463afc2ec8b69095e27aa301c0490bb2176c1f4801d06a20d641108b63167a3c4c5b341db882639b40248063011e187434c866d0c361a74328867d0c2e1a7c305820b02b6059c2ec8a9107ca0fa41f5835106b23adc7968a7503b62a14098860294eb018c5a48a75005204c403841db8092076a796c04916022c4c5878f138a463c6a548c5d91e222a445d24f1185d60c8a32ac5d90bb619545854e6d8416056c0b38f2f01d617642ed8097013202445718b0b16322c7c5828a711e163adc5818655962a0bac2a484af1191082e797820b01d6012455b8ac115b6018c7968f110caa2b147368ae104c63ccc33c809901223c4c5634f338a462b4a736c20b01d62adc7978adb0bb619545628ac1043a3c447968063009215c42b6851b1e6219e412a827b158d19e673681d48cab082c7978adb1e222b0479680eb156e018c024825b0cf22b842b8856d0a36075432a86950c3e023c798c0990af62b1a33cc20b1582096c7978adb1e2203ac55b85d90cf22b5c548c4af0a9227ba33ccf2d01d62adc03180490bb20f941f48ad307d6006c00b835106b2148c568802907660e9433c867b0cfa1a7c350869d0ce217b430d83710022023c21c80a1012e02445488ab914da051c06c4f2f82d205ac7704f2d8bb6064c0cc822115893c662088b128c67098c0248099011e185c30d869f0d3a197c328827703aa158c485420b841603ac78c8eb30c662bbc0ae8ae29d67057c0b58b0a8c67038c1058f191e4616942cc82d11d66082c0ae863304aa096c1318b0516062c7c73b827b0ad918ce02480a31d72195434a863301da118c5894f239752057458c4f1981c616942cc831905a13ba657b815f15c53ace10580e30b4a16645808eb182ba0b4254bc049152d198613086609d230bac18e4e898bd6198a741c0a300c618ac0874b218bb6064c0cc8ee891af100c03e463b81ee025c02dc04900b518ae2ec86390d421904306c18109b2135a105c0f7012e038c07580490c1a18ec57380631df218ac318869f0d3217fc30e820b011e235c5908a97804e014a46bc0970092014c010802314ea3bc403d8b3f047627a23f9c0231d05082e2d2859911ae082a31dc0f7012e03ac599863b15d62a5c57282350fe62ba254bc0f7012e03ac02481950cc2181c131869515f61954744463b966618ec07b809700923be4315869f0bfe2a5c53c802300a52cce07b809704aa198254bc04901ee3be431886990ca618ac34f85ff012e2a5c330805304c6000c0138b331d13075c28d85709d0704c40374b3396e208d459d4a9781ee025c3f9c25b0cc119762b88b868c1b18342ef816f01d6054c31dc04901ee18ec77c862b0d3e17fc31886990ca603dc04b80490cc2014c12a825b04c6000c0138b2503ae3c2c28d857116e118ee07b809701d6198412a825b15d63c2c574460d8bbe05bc0758153025a03dc071804915ce018c0518ef90c5e1a7431d81110c1a3adc5a7460d8b4a1664257820b96a605ac16840eb8b4a16640b0816305a205640b185df0bb217747428e91041603ac2058413081e39845b3856d178a2c4c5d18bbd0af60f9439d8eb707ee0d2c1268b7b082e2ecc1978227077e1fca105c06500c2019c53b81d19d6e2da2075ce8503a205640b1804901d62d84581809701ee1834047861b04161a740008eb28c1b3a14132825716e23af45ae420b83a205647428b0301ee025c74440eb83a205640b18161009217642ed820b01d6197407b8b091616183454b825d004602a4047812b0c2e04b434f860b00de089c79140eb841607440b1804901d6000459980e504ba3ac2075c20b03a201242ec85db01d604ac04e8e8284170564028809704de02441058b0481d7056402880eb1e32058c0758f211d4701247514f2184ba094c5bb40eb82c60124075820b1d12023c12e825f1d7a2eba744c0491d1118365388a93152d082e08282ed02b2025c5388eb71e422c52075c12d020a0bb4024809101d6082c75140eb81223a440e88163009201bc307860d0d3a1a84317861901d6023c2318f2b84ba2e8a748ce8503a205640b2816300922ea458c8b6b012e019412e8f2b011e185c30d869f0d3a18fc3178e91065e2e5c0f58b809e573a140b28b6b00ca07440ac8b1901ee17642ed8f2b179a0fa45e0801b06b210440958bb717ba04b401483b31d6e15b4544857b1dfa089c5c04f2b88122f02794cbdd0a922f32793c04900520efc02a4f2584ca2dc2791c1eb16093c862a48ebd163d3c7e19782769e3b118c4634f1b87660e920e8c16102ca2b6c7888163159a07445608e85158a09740ac8ab9012e0124032808f0c3a1a643368321065e))) (q (q (ReplayFast.packedGroup 6 0xfac3e28b7116c60994563808e8f8b0d4400b801b0fe603ac0cc8e851d4e012412e808f14fa2b1c5788a8105d6008c56f87c502b62c3a56fc5db1e3a2b42563c6170d3e17fc0248ac694fb03ac0cc8e851d4e1fcc024825d011e185c34f85ff14fa057c5db8ac780522ade1d9805694fb03ac0cc8e851d4e1fcc024825d011e185c34f86710c16177c0a98a7d161e29c401483b306e201c421c80d911a929f612e87f301d606647428ea7009229f40b48af7176e2b1c5444a7d84ba0c643f980eb03323a14753804902da29f45688a6d156e2b1e01487c494fb03ac0cc8e851d4e1fcc024825d011e185c34f85ff022a03dc4088af100520ecc02a481185d63a0c09881eb14f91fce32e81991d0a03ac208840f16422bec5b88e5d17ba3adc5d7815f02d22a341758b1f15c204c43bac0f71d05197675e81148c433acc79143ab856a2b2a08ac19901d6012408a8aeb07562ddc0ae816702d620445828ac7170215c407b80a30a362e145bd83b9081e118c0738e3307510eae0cc8e85022a2d740758aeb0bbe17642ed82eb07563ad45c3856d170a2dec1dc840f08122e045be815f07ca3adc582841702a629e40988774875704541d58b7a8acb152446c43ab81d606647428ea7022a2d7412e8049011e186c34e867d0bb22e141dc83ab074a0d441ab8f0c8757146c28e865c822b03ac0cc8e851d4e01242ec85650fe615c42b6851b0ae6188412b8ae302b6057c59e808f0c361a7433e811515ea2f6c56f8ebb08c62f441d5835107d12bd61dc8af4822b03ac0cc8e851d4e095c024808f0c321a8431c8af317822d9c56982eb0146045473384af044e2d2639d8bbc967b17740cc8e8501d6177c2ec85db167a2bcc5e08b67178a102c1758bbd07ca1cec75b8e1d082e089c1268bb3077e1fb259ec5dd03323a1407585df0bb2176c20784091dd22dac5ed8bcd05d60ee41f28eb7082e2a241268b3c95c7188412b87f30ada17740cc85710a3615940758e851d4e177c2ec85db15c62c0c58e8b1305d60ee457a8409162a0f9475b8417049a29c459ec2270fd92bd60248ec68c431fcc0cc85710a3615940758e851d4e01247598af516062c2c58e8b131632094c0b383b9081e2ae404784630c412bd62b28eb30fe606642b8851b01d63a14753804902b605745668633175a2e8c5d483b908c6103c2fe83a895df0bac45647f383323a1440886330aca03ac75380490bb21fcc5778afb163e3c3c0ad815f15c22f740518e61011e186430d86a10d3a18e433e8115095e2f4c1f48bc906a20d6423183a307662eea577c04901d606642b288111d0a18cc3f98ea70bb22bbc59e8549121e023c30d869d0cfa2d245718ee915ea056c1f48ab715e60d441ac84631dde0e8a487cf190826243a5a4c2eb01d606647428ea700920c8e047861d0d3219b41914b3d9d4e2c0c5748e9f02b6057c0478ac516d6186c051869d0c5e3a845b34aef9d4e0bb45778b031d3e056c0af8ac516d6028c12c846316cd2bbe1758e24921f10440af8bc08fe73a147538eb316162bbc5d4815b159a028c0edc1db1746118c12c475983323a145b080eb1d4e01242ec8027032e004410883510a923bb22b2c1990fe615b440887590aca0cbc77545658fe606642b688110bbe05bc1a58759121e3a1431980eb1d4e01242ec85dd0bb62cf42b28afb16e23c3c3f588a71152093473483d71d6e2f4a2b2c0eb03323a1475380490ac92cf607581991d0a3a9c0248baf0acb39a42b2890a921f15b4775826d121609b42ed88ad0ada03ac0cc8e851e1e083474c47598bbe05bc0cc87f30ada20441a58759121e3a141978e9316c11d660cc8e850fe615b440886330bbe05bc1a580eb0bba243c1978b3d15de01a40988153049a1d6259ec32f175e2cf420684111c212cf607581991d0a3a9c0248e668fe717743f9857e964b03dc77c4b219d522f242048bd296032ea40b48acc9567185c0474a759d6e2e923f9c90703311fae197864785d61faa319cf2104ae2d82301c08f1cce185c34f865f1e3e2d841128b2a841702642bd8b048333286c0cc41db881e2e8a0ccc20b02ce06640ed826304ca2d120edcb5b04c22eba0ccce6d0416056c0b38f2f01d601242ed81db16b62bec58f8baf17ba3984031808f0c2e1a7c2ff864703322dc4110821d0326066c1118b3b004e19e402b81b30a6a2f820ccc0eb15f6018c0248e61011e186435086590c7217641758199041e088c559810f022600042578bd307ca0fac3e28eb71519076e736820b02ce3cbc07581db16a62ea457b860316d60bac3198411178118ce3018b6b033203ac57b80630092176404786190c361a8434e86590cfa08542a48bcd07d22f041a883590a463c6c5db460381d62bdc03180490bb2176c110801d03260fa45e6840d0cf2148c5e041db9cda082c0ad81670092177c2ec84130fe60d2c0ed863300c6023c30d869d0cfa180c53a8b01168a2d3c5488b3e95cf0cbc47d4a7594ea177c0b3815b069617642ed8193032a2c841108b2516062da4548c32f095e23ea53ac4130092018c73946a9895e2df2319c5df0416059c0ad834b082603ac2ed8ae715de2b8c5758ae9065e088435481930c65076e2ef820b02ce056c3f9834b082603ac03281db15ce2bbc5718aeb03320cbc31947f3882639b407580490bb21fcc1768ae714ea) (ReplayFast.packedGroup 6 0x852083c0a5012e082c2b640a581d602940838af284270bac5d141158bb2176c084c2eb1199041e052811501d606647428ea70092041c0ae815f1746084c5b38109011e187434c866d1e21076e2ed8564821b2b6c2578ad6820f041c086816902d6029407581991d0a3a9c5898ad303b603dc31542139e56083e7428b6683b72b4c5b38ba301463bfa086c10d0cba076c4878b1e83b702940988bc9081a2d22086c10702d205ac09680a5022a03ac0cc8e851d4e2c4c5698b67174604c412e8a851de23a945984107820e0664075816d056a02945c741078332045405281091d0a2d9c0758ea70092059c5d182eb04ba023c08386190d4218e432c865d021e0004005820f044603ac0cc8e851d4e0124047861f0d2a1a6c30e86990cda185c34f85ff014a04542c885a10bba176c5e4831f065a0a040f2845d0ae6015c28985670a6a234a084cebd1e2e2f02083c1991d0a02945b38167174609740758ea70092023c30e86990cda2e8c12e82eb063e2c4c2ed81730dd1029607581991d0a3a9c024865d0fe6029457d8ae90426097c04740e78a922e92052c5d9021a041c2ed88cd021a041c2f680a50212039c0b58eb30eea2b32073c10d0bda1fcc32e80eb03323a14753804902da39740ed808f04be039c0518ac483b704343174109821a17b43f9865d02120f740b580e708c104362f680a50cba066474285d902de05743108b61175e076c5668463174a152425789b8820f041c2f680a50fe6197407581991d0a3a9c024810d0756023c31885d902da151c72e43ab8bda029407581991d0a3a9c30c86a10c72044405183ab1599043608385ed014a1fcc32e80eb03323a147538049021a183404780e70c6305ac5b0825f175d039e0cc8e8501d601242ec816d1cba097c5818ac516d6118c25780e716d218c41f4869906a20d6433f83a307662d8a306c0a50bb2185c34f863f0c5e131c0b58eb3160203dc306462f8c361a7431785ed033203ac024816d056a2c2459285ed0bb22b6c2578ad707d22b1c1ac8ad08bdb02943f9865d01d606647428ea70092038c0b38b0116c22ebc12f808f0c321a8434381db1d3a2e920edc0eb03323a1475387f30092029432e8baf16c2097c04785d907d22b1c1ac8ba0820f029432e80eb03323a14753810b020e17b40b7815b02ba18845668b61175e097c0ed45ed87ba05ac32e83dd1cba059c0cc8e850bb211842a3c25f09a72b145b58463137d11861ee816703320ad43f980eb1d0a3a9c024808f0c361a743178b091596039c2318b9687bb04b405287f30cba045407581991d0a3a9c0248b61175e2c2c12f812f0262023c5548a7f0c323bc473186a11656088c2f686590eb10f6e04786170d3e17fc02b42138cba03ac2ec82ed07d22b1c1ac8af081cf012407b80e6814b03ac0cc8e851d4e1fcc024865d14fa023c30e86990d26186c34e862f0c321a8434386390bb2176c3e282ed04262dc45b4835715022c0c57a83db15c62dac25783dd119a0444269854705d20294230858c87b7185c34f85ff022a06647428049025a04bc7788a9f164600f401388d7156e2d8a109c65d0f8a0bb407581991d0a3a9c3f9804914fa023c30c86a10cb20bac1ed820f0446084a1edc65d01d606647428ea70fe6012453e808f0c2e1a7c2ff8115000611741dc80568427084c32e87c505da0bac0cc811507b60ee422ec1eb17350f6e07581991d0a3a9c3f980490cba29f404786190d4218e430b869f0bfe04540f280570002008c013810f15fa2a6c53942138cba1f1417682eb01d606647428ea70fe6012453e808f0c321a8434386590c72056c0af845d118e2edc56d8bdd179a0d540518549021e084c1ed812d04460fac0368081151111760af815b0cba1f1417682eb01d606647428ea70fe6012453e808f0c321a8431c845d008a01044638adb155a2a240518133021d11760af815b0cba1f1417682eb01d606647428ea70fe6012453e808f0c321a8432c845d0326085479482eb118d11760af815b0cba1f1417682eb118e19743e282ed05d603ac0cc8e851d4e1fcc0248a7d011e1864350863908ba007c04e810f025a235c343865914462f345448357150d117632e87c505da03ac0cc8e851d4e1fcc0248a7d011e186435086870cb218e42d085db0b46005c1a8836308ba0bac3bf8a231022057c546481185d6176c4088169151b15945e6481185d603ac18c85db02da20442b28ad690230bac07581991d0a3a9c024808f0c321a8434386590c72028c087812d11ae20445388b15150f1524109806d07b5204608a819901ee2042511c2eb022a06645ee815f02d22c7c57080f710223a0c09688d68eff0bac3bf815b118f17642ed88cd118e12bc2318ad685db066474280eb05da288c57d477f86321dfc09688d7150e04c432a8b1e950f2a1c54684af0a920f723bfc2eb0bbe176c087800b041e088c3bf8a6902a511763e280eb03323a1475387f30092197453e808f0c3a1a64349861b0d3a18bc2ec85db16e22ba45b48a8116062b8c5b584af13de134c466854708b92b8e07581991d0a2ba40248ae295eb06647428b0301d62ba402485df14ee054c0988adf16d62b8e0b48b2515892b7e2ec84af0f752a060ad815f158a2dac23184af09a529f612e8f248f8b1fcc32e80eb03323a1475380490bb20f941f483f71d6e)) (q (ReplayFast.packedGroup 6 0x8d6130804d1d2239ac328869d0cd504360478163011e16942cc810d041f059c166410d83ee0434047833b02d6099c18c80a50bb2274419888f6821b0434047816b02ba019c10782351e1639dc11181f7014a28e451d89d1147e28c4051802d0262024c03781110c16084e34f8636841f07dc0528a470a923af4533410d811e0adc05281f7146d023e047810d169906660308095045600b4037410d811e04340cc80a514b207bc269419982c216942cc819903b707bc168419982c202942ef85a50b32293c524815904ae0d2c0cc8e8505a106660338161014a29241378a371476012c1978199146a027c078816514be102c7554199814a291c52485df0bba2a4c518824d044e1fda086c0a5021a07ac0f68a4c822b006c1cd410d89a6023a084c0a5149903ae2c885a300be075406e83cb0899039e025804d1581023e052808f01ce28e40f78aec81cf023c05280eb01ce023c74285df0bba042408a810d03de07a41248b9302be0bac2ec85db16ea2e5c25787ef044a2ca2086c11505d60424073808f1d0a02940cc810d03ce2932086c0a51492177c2ec85dd0bb628fc124810c833302947144115811e3a140528a4703de2d7a084c08f03da02940f58a4c81cf039c04780a501d7293c0f78b8881cf177c084834b011e3a142ed80e716fa2c545b4832f15dd039e04781090bbe0d2c0758199041e0bac08a8e850bb217740ed81ef03d2039c124807f0426105426b42138bbe023c0848e85069603ac0cc820f03b617740f482491d9e1daa0edc2eb1d0a07a40ed85df0bba09342ed8b87163e17cc3f5420f8bbe0d2c74285471d4e17745ae8b711606103404d832f03d215fc5b785750d4e180a0ccc907011d04562ec85dd0bb600dc01a8ecd0076235420387790ef60f543bb40eb9d0a02942ec85db148e292451d80eb05d6066419788a9114e15b452b83d5114a298c20b840311460ec452941098212023c0b484608213023c052810903da293a084c08f014a04240f68a588213023c0f6821281cf2e5c257811516bd023e047820f14362bb457d8aeb014a28e42c885a10bba07d40ea8ae50afe2be42898af10aea140c50b408f841e023c5d2810902be09ac0af8ba9095e2e240528a4f0b2216842ee81f503aa2e8428b80e716562ddc2ef85d90bba2d841248225101e140c5d641d58076387a084c08f041e2c2c0ea8b3902122ddc04d8b4504aa01340318bad0a3e3b4a135cba9095e04245bb85dd0afe2eb42ba82ec83ab2e245bb8b0b01362d1412a804d014a293c2ed81f5165606542b685730ae2146c0ea864d0d3e197c1398223044a0c7a0bcc5730ad9023e2f6808e821b08943f7408f9436083c08685df0b4a16641a58179169e2df458a804d065e026c0478619179905e62d285990c32177c107834b143609ac59f8b0507ba2e040268178811f029452c8b1500c617642ed8f17011e23ec456861702161a7c3c3863f1d9a060c26d8e2d179509ae2ef820f0696286c2ec861f07560cbc2fb8b5b04d62d4c25786a502f10eae2ec85dd163e2c64257857f07562c722fbc5f7009a10342ef834b02f20cbc2d085990a5e2f0429189048bef026c026810d00c62f7478b808f0bee186c34e865103ea074c0ca8b3a8c3f02942ec8a3b13a22b9a30ec04d03a905e608680630bb212bc47d872302f605e4267808f1dce1a4a0ccc0a50bb6299c5238a3b0a920bac0cc45ed8b4a16642f6461982d20b42075c5df0bba09340528a47149202942ed8a3b01d628c2306c61d011d17de2d28599059117b60ad82d0842702942ef89d114be28ec08a8a471e16054c1098a30841f16642d282d10b32286c2d281690bda16642d0852f014a17645218a6714ae274410745ed83ee0b222b2c32f02fd151e790863316b9134e0b08ee088c316942cc81eb0595117674785fe87bb3ad45c343ab8aea27ca18fc21d16c10bb62ec89f284b7023c1058618842b096c735421382622b7a107c52313d5082e3508686800b023c30b861b0d3e1a742ff867d000a0e8a0e8c5d907d1066619788a8800b001402b410d84ae098459f41099cba2eba083c02300e503ae11387ea81cf16842cc8e851061029607580a5013202440738aeb14de3adc75e82ec81cf04242ec85db119a041c0ae80e704260664073820e8213039c05280910e762ef4073810702be12bc5e040e7820e057c0ae815b014a02440cc8e850bb2176c10a810d03a204242ec8ba9159a2ebc53f84631d6e039c4dc41d18bb2134a086c10702be056c0ae80a5012202640cc8e8503a2043418f82eb07ba0eac257820b17010f761ee8eb715110f762ed8f1c8757231c5e6420b83323a140528091020e057c0e8815d063e0bac0ad810d0146085404380eb1d4e0d5c2578bdd0a92082c0f28b34863f2ea453f84af14e904360868eb714d907465b58a77095e074210ac10702be056c0ae80a50132066474285d90bb615b479882150af63c145c08463117d085605280990ada041c0af80910af629e45c08eb70d51041e05280970332041c15a8b08820f029404b809114e23adc58a81991d0a2c0c0838b1f0a9217642ed8b0b042a0bac1aa88c9161e0f4c20188b6842b029404b809114e23adc58a81991d0a2c0c0838b1f0a920264582808701d63a9c585865505d62c640b48ab90146082c0f28afc8417012401381970bee) (ReplayFast.packedGroup 6 0x1dd61a9877496d3314c07c8c0e96cf03c46074b6396c603dc07e8cc496c7336c0798d1896c315ec1004b5f8ade0b7616e8db31b5e14746da42dd85ba37e428f8dfa85bb14842918e0081c30b740704a7f862a29fa5aec3050bcd2d6e27a852a8bf317e430e4b53860e0bea5a7c353075e0e8a131c2630c392d3622680dc969300d402f4b458612179a59fc3610b592cf61c880430a2d2a161818a848f4b2cf459f86c101821e9259fc0bd01861c2a59ec6db0ed202fc4304b3b80da04f259cc5db0606179a59ac49d1cb12cc61b68b2b89e21412594c507164b16042e44b23885e139c0ac84c09643054c0a8803d00fd2c7e27a8510963b14d458cc4ef0a092c562b184f30a950e261bc8389003d04560098114962730fc587cda116170ecc6d14b09837e091a582c0bf15e92c0e1b785049603154c2f34afd99b633440988c8295f71264226440d881a159c3158e9a95f313c42834af78902241a576c48315d92bd62148471087d2bce278820d15e30f542a84aef8856120c060843e95d7008c3c3c4090f0d2ba65758ae919ba04cc64f4aeb95d634f251fc5b5147d29de1868a7695db10ac21f4aeb99a604d464b4ae9825e04c46424ae78266328a2fec5fd07452b9674080e495c7010403f4ae1834606942d645e980fe0c5403e404d809a06542f44adf80ce102c3194adb812a026c5f34ad7807a2b4e11b807e95a3130470e4acd83360862565c03900bd250e2a0853d128524ee29b853b0a6624ea563c53d0a152b162788508958309b41984ab9895e0f6255bc04301b92ace051810e8ce700c43394aad8132014a312c3bd0876189402a4aa9813e028c63b46258c4a0312202c40500fe155c2114a9f832e08a47794a9b89f62a4e2e185ac951b104428e83a495130a1c18982ac950f01b41fa4a85864a2a0614782f894ff01e40ab4a7d89de141a53cc42908d610fa53bc279069d29d60df82aa81c3170472640db81c2004c06d4a738b821742538c44d14df169c2884a6d885e3962533c42f08990e761718e2687270e4c00b839c94c716842f34a5f8ba229762cd851294b310bc2274a57885e114a529c12102a9293e1c58452949b09fc2bf4a4984fe0d32523c4810b95290e2d385130a22011c1ad8394947f0c2c2f34a3b850e0aba51cc38b0a2d28de26384c0946b14f42e44a3188de10fa511c18f0691286e24785ca93a3048426049b989f2007a487c27f069d241e21f88f78b06172a46bc17b09c5235627c84f7003d233621784be918f0c1c2f348bf8b76172a45bc4690b9522b606982b09153030c09d48a788de172a452c1c70555228e18c83329063019c03287f6902316dc2e5480f84f20d1a09cc17702711fde27885508fe710ac25b4007809a1a047618e711d92001c30e47ef80ce103431947eb808201f23e2cedf0cf51e1e1ab83b90eff0e943bdc45d00ad1de609a806e8eef00a404c83bf00ad1dd601483b3074a117402a4759806a01f2349c57b0ad51a2e2ae8406848701bc3458180833f16b40cf801f09ee073a120ce87028e00f41218241047e1a4c39dc5b30bcd1ba601380568d530c4c15546a7868a179a125c24304950c7678a831c87530ea40eb46a5850e0aaa350c3410bcd1a7e77d80708d3b2af4746469b8af60a0234cc02300a515f62be85e68d2f15542f34695851e38da349c0d901c202ac155468d86a60e8a345cedf0c810ea676083a88d0f17bc0c046858046180a2fac0e91c6217d233ec5af0bcd03b623180ec8cf318cc74646778a0606ca339c43b0189085602b8e7f042919be2f580568497101403f424784961794123466d8bd6014a18fc12f004a0c7a335c35d06b616b2301c0531d02180a122c2450bcd06c60d886370cb509c604a802d045609c232ec36908790b3e07b8602858f0b1c2cf82ce8cb3076432acec1074909c603082708ca3013433c40eb806e03aa2fcc04f0bf119360328ef68c97095c78f464980c23bf2083c061020d02960528e22893f16bc24f40578092015a029c04900a50166024805880ab012402a410f80c6043a0e9c04d03a501ce030807284230194108411180c604421d3c04f074d0e9602783a480df018403743a3809e0e8a1d4c04f0751044e031811283af01340eb41d9809a0762076c04b01d903a602580e887b3019c1ec407180c201c22f8c69d0be1191634e86968c731a7434546378d3a192a313c69d0c4d18ce34f8ab28bd31a7c2f446318d3e1a12317c66f0ced18ae34a869a8c431a64349461f8d321a3230dc6990c89185e35086728bf71a8432440118bf600422fac5f5002117c62f880108bd317a4008431f812e012418f431d85d6097418e4215809a0852301c0a301cb012c07245138b62144a157c5b5055d0ac62da82b085f7176c17d444f8b66113a260c5d90981130e2ec84c2898b176426244bf8bb212fa288c5b10a2114662d885188a2b16c428a45178b62145a22ac5b308a911462d98450889b16cc22644538b66114a156c5b505590ace2da82b2855716d415543018bb60c0217ec5db05f90be62ed82f8821b0f3c08645f78b7e17422f9c5b51c5d17b601d8e2a8b33029452f4591814a29722a3c0a514b1134e0528a56899702945244461814a28da1eec0a514690eae0528a3886470294531431f9e02014a176c063014204bc0874273880a179a135c4cb0645)))) (q (q (ReplayFast.packedGroup 6 0x1ebe23787ae9c47388c22042f7824e0bda773c429087d272e50889cb097a1f1a17bc2f71dcd3bb62148eeb86de10f2774c5db051e2a6a773c4c10b562d4a17bc23905ee3b86260835f07c5231e09088c68f031e0c1b687809db3070c1244ed786560be211cc239060e0fec13d824c9da70fdc2268431085e0fa250fc30d143d3b3e20b84a89d9b032c00f42ef803e0d641774ec78a7e142a760c2d9058d3aee2298ea78152035a749c38105dd25c611d823703f10bbe06b8452847308e4177897093df27bc1e78ea7140139862378481138136d605a843e937711d44c243c3840a1fda177c3c305dd264608287f291b319f451548d384f60942430c0dd02a90f0e2ed8079062a179c08c85970786054a3dbc01b002e0372297c36107d10bbe11c852f040a0f3c17787b710c21fdc75d887d0216234a3dbc205079e21843db48c9885226ea3dbc7f713cd0bbe29782ef0f6e1f6410288d902163b923dbc2390a5e0bbc46487b7132221fe0618a2890fb36d42a842ef847214bc1778861906e088241cc3611cc120de0d28e9285df08141e7886110721fdc177883710fa042c3b44839907221fc3b6810b0fe53af6240846f138914be75e852e9d7f0d942884ebd8bb60c1c2d885e69cff132426f4e6186b21442297ce9b047208141e7852f1cfe3982297c89b0a5e26ba3d8c46f0f613aee3fb87ca9d7314f42e64eb79702172275ace0513b93ace1c18e6a8b7f13d42df4ea982ee04f2753ce0513b13a9613c8e689d3716bc74cc3070bb6179a741c7d9135e3a644ec45bf8b7e1492714c0c301821b2252ec4831c5128c64fa8a2512a6277c1d084c91be914be4f7842b0a5d285e0bb84de897b10a45184239847201e425e811b062a055426084370442005406e44bd80f20c540908153098216ac1e1c15d16a508e625e84c10b2a169c1e182388a9f11d445f4239935e176410283cf0bce08e452e8e60878712f44638e790982169c2ce8595079e0f0c74d8ea50ada3a0c10285270fee285c50685630a9d3a96752822103362972752c205079e10643fb89cf0f963a644fd4ea18336145a74fc5c71d3b16ec43d4e9b8bb208141e785e7047229743fb8890878712f446383c309813a0e7498220943f09e4128452f8fb2030c74143c39136169c2ca85d90bce08e474d8a5d083227642b68e790b4e167450984150a5e253450f853506da11b41e14e9b93b228043ec8e99818629e2518c0c314612bde0618af69d27066c28948c7898216542ec88c69cff39fc7438e9188de22fa743c7f714313a0e4ec8a31145539fe3fb89ce9c3f072c28b44bd9c3e049c1e78205020a3a1c25e4a5d87ee145a25ec5d90bce08e425e8105040a0f3c73f87f71d0629747174e8d8fb6030c4d84e878b6239fc3fb8e839dca234a73fcee511b1387e08285d9040a0f3c0938e1f0b62179c11c8105079e39cc70f4e7783520a8a739c3f70a3139b606182a29cd7070c28c4e6983860942733c177026d39863fb89a49cbb05ec35a4e2f95c20882715c47f090211ac4944e2988fe11ac37a45d189461742432c4750e09218643087f710c9389621f8e238b160a7a70fc89b05df15442c484f105de20da708c47f0902212a6fdc48109061b8a121c0930485317e2998c5e963b0dac58e4bcd84ba3c425d2c0a1179901ce0168072970b2e945c249438a66250a3bcc02b0ef10c7e07e831e8c9b0974326464b8136192a324c0230c912f460158bd095b7026456d4a7d8a6229f2083c091020d37e62ec85db0256006c1f48163011d34e61448d389bef373403f4df387ca0f8c217835908a537c61f283e3003a0d7c4e8821e9b9b005410d4db58b0e12da6d9c121098536c62f28daf824213042d58e369a83048464c4d3f851e0b2257ac0c115e9174e2df85d29a7b1274226859d0ba134e618282f89a2316a4295466181ee19822fcc289060a0bea001c0030bf1337602180de99b737746f585491b79334e1b78ac4983b381c3b94ae7983a2b9c6a04ca18b7a16ec5124c9f8a7e14e42a18a0a9937251c2b1894c928b26a41b78972927714c429f853d128924de49e893b126d1d4e1e58b4883a7065413081d28e9f1d343a9836f0e9d326621784c0992f13f400f41a18342086a5cdc31517352ab60128aac98c311c423b847d1335317e2dc85c884c7148c1314c15895e305262dc42b0879311e26083e8983b04d40978c9a97cf118c0744be587ee387452c839497c309b419a4bdd83e2144a5edc3bf17612f4e21c84a2978b025c5e2466d8cda190a5e8c135012601c25e6c02b026603125e5c5a708a52f265378452978b03dc343805280e708ac0394bc18aa62c7a5decbf117770ee46664bb782ee138a5d9c3b50776316a5d7cc03076a301a5d6c3b9076e34425c2cb851bde0f046f84b85877a2e125d4cba5177e0ef45d84ba587660ee41db8df2974736c469c8b331b992e8663583af18c12e6e2ab85e69727319c62f83b118e52e3e07c8184971308a4623410d821a151a5c3c687152d2e161df8df69703161414f452d89ea144a294c52d0b3614a25bec57d04012dee5bd8d3f026632825bdc135025e32625bbc35707b12dd65ba8bf517c604c45f94b7596ea2f9c0998c1c96eb04d40978be48eff06b42854003801e000c3bf4b718aa614421b9c37316df185c3004465885211925b5c55b0bcd) (q (ReplayFast.packedGroup 6 0x1aee05f86e4849b09343e942f78b1e164c292424d80d60f3c126832d07ca3c4417b458b932238da17bc24d112216c459c424d80d609341f28f0d05ee105c41e42f78e9a105c20c8848849b01ac448819f90720fa2035c19f0aae155417b806b0f5601ac0cf8555079e0934430895a849b155c403406b833e15542a98557079e0bdc035824d0f8e1db43ab879f0f3509362aa85530aae09343f280c31b9a030c404424d92d6218440f406b879e09342c58daf033e154c2ab855505ee1aec035824d0ed20f3c3d746bb8b161ec4126458b849a01ac0cf85570aaa0bdc2c585530aaa1e640d682a301821aea2c5c06b049a067c2aa8553018625ba126c19f049a1d1c2c542db851e2a1419285c105b60684164474786de0f3c1f7458b8aaa155c400424d8aa6155c411406b849a067c2ab855505ee067c2ab83cf05ce154c2aa87470fc601ac3f042f790aa36c2126c3cf033e15542a988591b5e22420cfc2f7033e1eac18481b1824213042d589c4833f162c12681b11dde16c41ef85db0f2a0fdc28885a70b52166c0e4819e84670cd43c182328f2b1464289838f1371162e0d884190b151e0e09a82a28b1709340d882f70b151e064dd89968e9f09fc1a345d188ea216a2c5c86b135e201c4d2899d035a2be4562858b136a16bc20b8b39124223c41dd8bb68b17150420b892085ef06c420c81b1082e174412681b105ee1d4420b858b0f861e543ee847f0e9e14b40d48c1c8ea30c2409084c10b4e16ac72082fb0a2e0ffc0ae81528e9316a4720458b8362106417b85b11672162c061874911fe29e447a47498b1609340d88417079e1d222e8c5c10ba11d263a48a0110360a3c454474994ba05dc06181371dc210fa2c5c2f70b622ce442081b1082e221c445884c8b0f11bc24289228787170c77e42f78362106417b858b036209343a887830786291c2c343c38f060f3c1e187830ebe1d240d68e5d0b5e2ce420b8781158939763c28b390b2a236609384c08e93176c3ad8f0b0e911d7e2ed87711e161d7a3c1ca470f063c543e4475185ee162c0d8824d0bb61d4472e8587061223622c3c76d0eae1f5c0d6858706da105c3c84e5d8bb628443e383090cf91d4617b858b036209341e78e6107860f3c3b386b38d6606b4562836d082e0a8c3a5c0c10d711ace3a8874b06da11fc22180c10d651d9e3b38e6f0ac215fc1338e5d066939862ed8769061219f450c476981c21f2217bc58b03621da473084191d7a0c2409084c10b560bec0ae8151016a0bda75ec7bf09023bda3a5c4170e9539863b4858b036210647304a478bb6291a730c3cf1cc23af41e1c3c313953af677b846f09021eb2730c7cb024213042d58e6106120bec0ae8ebd02a11da62c585db0ed2291c3b647698b1606c41e78768948f0c240908f048ed31da42788551040a3c344e584170ec11da61478769061204844e2c32b05f5162e0d88a470b16271478e4f1f835a39b278ec4190186038478cc9ff14f2275a4e2c0c315ee241c23784191389162e12681b1148e162c06183cf1e321fdc1028a851e3a373407087f49e3b0a3c06188a91e37038420b87f906da110c23f841910313c6678c8f1b024e3c0278dc0e112013c6614783cf1e3222a606182a3053e16242a88205045208944548331020a0c641804f1981c220822c5c1b1148e030c78c844185460a7c2c585850882140c2e44f198362291c6fbc4191bed291e523889a9e2f038444c4f158b5e2ce2789c5ab0601291e52388910fa60f3c788c7f7040a2a1420b883d1e1b15045984a47879e224473785610afe1064133833502ee05cc36c488b82ee11fc27147d381c222823e6c46f10dd1d362408bb68363222c4e581b10e9a1eaa3d8c06d079e0fc23a6c1b1049a0f3c4ad8861100d06c644589cb049a06c4786874d0f361d5c3cf8a9f0f8d1e7e0d6836f0f3e1f5c2c3c5090b0e13bc21e87cd08d217da3cfc5090b0e1ec421e474d953e1d323a7c7d30f8616e4523474d849a222c4e581b10e9a0f3c3cf8daf0f951d361e7874d0e9e0fba3d7cf111b5e1ebc77b4f118f3206b46e68ef71e1f10ec5624f0d8e8e2a7c1e7876d0ec61da46d7c36f0fee0fcc1148cd293970c246d741b1953e09340d88f0d079e272c06183cf101221842ed89790b5e0a3c2e083e3167f0d7c59f48098ffa207c1b78441085220224e5c5c5018604b47878f1100da0fcc1b789ca9e2337344b54f0f81861ff440f836f088611bc4044f0d879e2a7c3f241b1953e06c2429c1a90a5906c60d8824d10a53c2e181867c9dc3109c08284c090a7214c061896f00da22a40828ee090a70f3c4294df795ee27ea4b7c96f1b9b06b415148539046214c40041b183622a7e41c83e290a70dbc1f7406b80d61fda0d8c24d079e3734173885310b201ae1b78e6f04be0fcc669806d00d6065c0d88a9e90a70f3c4294dcd8fee214e42987e310c301b41f8485590aa37346fb88609e0b13042ca85e690c30c2409088609e030c0c147832505f53bfe2e18d3e9d7b02d4483488b849a0f8c00e821a846301b411848558032086a3f2c7e5111621541b7806d07e5231e01f807c85ef3af4483424d8472231c17b824c9dfb0784295424d860e093277dc0c31c453be608288a8849b09ec124824d038201f277bc5cb0b061734703843d0a061f2a778c1a905393bbe21b81290981) (ReplayFast.packedGroup 6 0x27620d8c38b06ca25240d8858b8fb20e2c4af41b190a620f20cec3f1036206744fa89bf0e4611dc271817b05b623ea0cec3090b1611a422a80d10ba611a422685a7084e20244af8e0f1c1204140ce85149013132423b8e190e05174e4ec84770e7d162e40489490b16214c4af83d513be277458a85d313a9214e5638ef48b1720f42c584e2907b132470284df07aa23a40bd870290130c242ed8855130228ac1ea8e0513bd162e47a817b0e3d0fc64b583f106ca0e2c1c283910f22162c1c28791107a27cc4048930907b0e143c8838b06ca1f644bf89171013150c2e6479188ea122c495458b86122184404883d0f22162a41ec3d507e601a40aa81050b96160c25b48098aa620244298e0687e325ac0d8897b07e222442e543f192f60c2445f895f07aa138c1f8816f00d221840ab41b18ab206c420380770ab220f24bdc47512ef123c38f48099012172a4b5cedd0e7d259624688d692730c242d885db1601222e23484548f7f28044f187bf06ca0e2c4b387d987aa0fba3dfca0113c606c418485db0f7e281c4e4842d10aa28143ec896707aa12dc58a810513fa13d428a81a91c820a0c14e48558aa619f23dfca0113c60c243df8a050f3e259c1ea8b1513fa13d4500888b084e16ac70781051c8214523dfc553178227f42dc87be907b1444414c5a709f213dc40bcecd08a51ff677885148fb3156420383090e92050c3ec47498a221d2428c47d98ab22f223e3c0b51ced1efe2e5846914e11e4614785b10bb613d42e185ad1c12078c29541b1861206c40b285bf82d6391a0d8c2990f2206c40358d41079e1efc2b685bf0f8e2c544f58e0513a91f1e75a89f28f7f0c242d885db079e179c2ac83e706be0d64774888b145a2c54512479180d606c46a08a0506121e441e78b150ada16fc4fe47918b62176c2f3855907ce0d7c1ac888b140d1d46147830902320bea1fec55907162c7a0d8c3fd0ea206c44d787bf0f8e03843c847bf902e1efc78f89f6846709b411947d5816a05bc0a841b1861206c44f747c795ee1f623cfc5b10ab21eba3cdc26d10791d46500875107fa3a0a3c8c7d701863c623bfc31906611d5e27a85148ea30ff43ab89cb10aa15643a84757861216c42ed85e70ab20f921fec9ef1a8210bc26081050b6601ac1e7879f0ffa1dfc1b283fd0abe1e441f7879a87fb0d942d983fd07021d5c3c8cb3913311d5e3ab87d50f8e283c3c8477f93de10bc22980b50ffa1e7c3bf84c1020a20a449c82db133124e64158dcd142120a64f78d410fb11ff63bf89ef1a8210bc2608105079e27fc4b2842f166a01ac212479f80d61e7c1c5838508391e7e03589ef085e1dfc226879f1456127420e479f93de10bc22684691a8213043bf879f0bb6156451587d9176e3c2c48547d384560a8a3cfc105085e0f3c4b285590f3d1dfe03589ef1a8210bc2608105079e25ec44583650efe1f4c1f7896b138a1ff23e9c97710521f4c3ea477f86ca0e0449c8a130efe20b24bdc9ef079e2cc45a2836507de25ea5a2c9ef085e222a598c42f0716222a507c1ad1d8d252626e84c913b124e64a4853d0a8624e24a4ca0f0a822522563c1051e01291e0dc8e08938b06b456349bb88aa26e623485cc91b316ec2e442ef8ab21442035c8d907ca01ac46c82ee9333266448549a58aae3a624ccce67017a1cfa4cbc35907c525964b287bf0fa6205a177c5b30aaa1ebc17783e891b301ac21788d88f3f0e2c28c879f1d7526462e184fd0b5925d60d6883292df068417c490789f21442454c21b1c6d0bbe00e835f002e006c17748918b7626fa445c44d08a611a4430c0b5103d20f60bb8334907310bc2268a5906b201141cb482389f206e4289481f9702172a404c5b912e91f962a98a9e8fc713e40dd85128fc3170c0f082d08db71b6c70688708fa701b41f9813b06ca02d422947c388d211323d8c469089d1e7e2178767808e1a560218452849b16bc2ed828f0b8216b20cfc767043502ee0cf899880d701ac12680bb00d61a523c1ce0513151d7e14783008d2b0f3c4ca899d047338144c6419f88ea261a06fc42b085226f205dc06b017615541f240bb8176067c06f85af0f5e1f620cfc695017601ac11c819f0ebd1d9e27c8ea08ebf284c359c89b105a28ac3cf8a00817702ec06f806b0f06067c12685af0b8a0f3c1f287af0f961acc3b3875e8f5f176c5a247839d3602ee05d869580d6093231ec047073102ee035819f017518ae08282051c6d162e4f585b90b95159e1b484b388fe316a220c1e11dfd02ee11c80df00d60f3c3c187af01761f7474383090b1502ee215857305ce1a5473787f70882097c05d84b30fe6104c087863d0c56317c2b346958f9627ec18484810b9616043f98551020a081434a47af93c627d44f388150f3f12043ccc1ad1c0d1e0e3b9889111060c243fb858b840a0a3c2c5476988de27223a6c0c1120d1d1e26489ce81bf01ac0cf80de849b10641f240df81be08e444d80c314263734416423980d608e41f240df80d6067c3a687470472093403580df08321da206fc0c3025a176c1e78e6f07d2007400d801706be037c0e78783082e1e640d68ac515320a84674836d0506147454d89468f33030c78d478395f22cc40d684170ff51db60d68af88ed30f3c4f389fb1c0a273a3a6c06b049a030c3a38441033e37da3a3c06b07c9))) (q (q (ReplayFast.packedGroup 6 0x13c42a6465d86121e0c45444b3835a0a7223fc36f18b50de60a88153052f00f406e419f9236246423b86f2823b067c32e829702390ac6383892308e21bda14bc3090512048471b85bf1be2130a0d8c48d123d067616a85f2823b1e7c14b85c5036211fc08e819d05620a5c2e281b10512267450283791c7623fa1bcc81b140209b41bc81050efe17e2158c79f052e17140d8819d05620a244d78481096638ec48544b391ae1cfa158c19d052e17140d882890562265424084b31c7623ea259c8d70e450ac60ce8309052e17140d8828905621c544ad83d5107a12cc1f74715890210ac14483090e0710fc171c0b505b70b541564297852e03845154297852e27d43fe870311050a5e14b8a070ffa1c0c4434297852e0b6c0d882891c750b6e16d82978f3e11fc0ce830905c606c44888833136a2b1c08285f9052e0c645608a2c85c71ff40ce83090e2a0b8c43547158ffa10ac381885910223862381c30905c70a24171411d86120a24158883d0aa60a5c5b8811d0a250b8e17188a4823b047478144b386ca071c28a447f896606c41448e3b0f3e11fa32ec30905121564414811d056220f4288851306fa06f223fc19d08fe267423f84b3141e281a2b3ce7b0cf511fe0ce847f124223c44b2871288ff11fc47d893112ca1c8a23fc309033a12cc0d8828905622c042b38553020a197423f883d1d7e316a2b3c289160204142b389f511f624c440a870313e5159e32e856711d226044bf88010e07150c2bc465d90ba245a259c7fd0cba27bc3f2837d0e06221c32e89ef0fca0df438187fd033a21ac32e89ef0fca0df438183650ffa220c25987fd10991c0e2ac883706120a2471b811d037a0b5c2f9465d8cba259c0ce865d12b619744b18e510cba245c23f88e912be1c0c2648e4a8cbb067432e899d0e2a24b41b4870711ed1c56215893506d210f4383c46d090e1c5232ec3eb061206743fe865d05122c04082870711da253677a898c923711cc246870491db06741f583090ffa19741448b01020a1c1c42eca9310b91c1e0ce8e5112361c1c476491b923624c2158c0cf039a0ac248dc36908fe23de21e8429137d1976443888310d610ac32e884c90bb159c4a647fd8532067a3f9caf700820552383c91b12ca1c1a3f2c9ef0ab227fa0cfc0e1033d1f5621f87d509bd1e0e00a801912d51d261b285188aa3030414f437992ce2a4c4f1419f8f3e06740d8842302420c242a98379033e16ac3f284c4833f067c71b437992f6154c5b8882906f216ac11cc3e3098906c611c81b11102067442e8e9110d906c60ce82390aa221a43cf8857110a10ac44c81b11c31196e26384dc8aa308e40ce855110d61204147819d0f3e08e43f9886a8aa3067442f8e9110dd0a5e2a988290e920a5414b838884731e7c11c89f50aa2196c503846b13bd196e2a8842b087e02d45638105051e2cc22a8c19d133626b44ac83d50f0508e611c85508b0b065c2f8865b1de515462a889b7090223dc240843d06ca172c2c285b913d613d43fe49b7833a26524c7c4890e9915460ce898f1d2226da11cc79f047215442408b81051e10ac21f80b51662041477a8e0f13b12e061478481085610fc05a8b31020a2e02598c30916612e0677a895e8aa30a3c500842b0612259c1ea8e0f020a38dc10285510b122e025e4c5530a592e0618488a9002a0a7c05a8af6966b154c28c423997022cd40ce89af07aa08e25c0c19d12b52d160bd8334966b06744ce465d88fe19723f9c30908561fcc21f8105016a2cc6454801515ed1fce3f9885907aa226a580c97b1c8222a400a801d072a145257bc07f02a92b1e3f9898107aa28aa549c42b1c1d067e0cf821b14e3005400e839490fb0f5443e4a478b6213d45494a0f926a278c507848518b5284e0e48518941f259c1b4893493ff144441ec4f909ee20f24e5c9cb10f127be2ac801700ee0e3c2c549cb8906121c49949c5891e1c4a4bdc5a909f222a24b5c0dd13892126424884b110a11fc434484990923844245884490932124242885e90f31ca437e847f0e21161e2c38e2b0f221c44630898a8b0f25ac2c38878906f20dc41e496b9306266c23c891c90f324cc23689c682330464780419d833a0e2c1c285db0612093420e48559132215c1ea8880905322a441b8e368db313cc2b1854c8363132443c419d861206c40ce8d3d033a176c18488550db21072408c883099221ea36cc5db061221542ac8bc912f62cd4212419d833a27bc069896b114220442cf85a90db2227c29b8829112d1b6645086d91d3d20a62b68524902306744f780d311421b6406889cb105216c42ed88110b591b664fb86d908fa21ba4fbc48f08ea1b5a4f7c4531397169c4cc851490ef21dc70686e0938b0c2417d815d02a126660e48a4692f7156418485a70b5610c451c8e410286162a4b5c55312931444430c5a709f213dc22980cb01a2007a429c6cf08ee202a41ec3090f7e007c08e88a89013202423e84911245202637b84790e291efe14a8297003d174e1ea8e048b170fa420343f1839214521b1c363003d09362d88b00833b0c240ce81b19a8204842df419d8f7e0c241f8819d06ca0e2c1bf8385072206c44b189f5126226fc1fa847300d2138c0b781570196112400f84f9049906c60d885d3070a0e2c1b2858b099210b42398e19122d174e1c2894d08e6) (ReplayFast.packedGroup 6 0x161c255894d110d06c66fe8df5077231c2058c5530a2606a440881b10786154c4118117071e0df400f80ef022e0df42a98823090a144c1c7801f06ca16c445288090b3a168c72d81f103ca02c2424cb570595202605980b5129a2022242c5530a2606a4408885d036321240d887cf09092176408810510ba0f0c4a6497f83d20b321c7c553071e284a408c1170b62204208bc5530b62045c18a81c311bf298c289489b89ee0dfc288483d861e063c48741178aa6208c41e895f11362f041bf841f11be045c449496f81222baa08bc44b09d2053c08b801e9137226c4b7497b81fa03c4606496f8aa6396a4afc55312730e44509489b9272087444d84f90372077414881a69137154c4af883d07220dfc766889a92d706a43e7496782ba023a44dc55312be107c571883d07220dfc00f818b1135259616381e50a26258e2d4859b059520f62a9883d1782396c2a9883d12bf14442cd85a90a3207940f8820e92bb3a5c300483d8aa620f42bf89350ae12176458885c92b70c3c0c78156907b107c721883d15c611a4376818b12b520f672186ed083e09fc571893504ce25740b7833510792576253895b89d605940a7494d839a172a49ac4f5078524b62e1852a8ddb011406e41cd99421bb2064c1cd0191248e1438a9a845b0834116491b9b3232dc1148dbc92172d8c6188b6717f5241673e80c4810b021426548fb87ca023a47bc37f0862114a478c5530a2523b60b582fa917722ec6db8cb10452364a45dc8bb044a08ac65648bb994e089c6c848b38aa639ca377c11f0ddd1c0e1068ee4891726f438189d6890b122c45984851175122e240848a91d323a46708c0301ee332a475c09f01d123a64728c1701fa346a472c0f101e630e22a4c83b0fcd08462a4821083a3074404748e186be0f8246fc41900fd032618980c89193361c5d18c72916323244194239886e047c11c489982361302443c4d7110d03260de828d0191202622189b48193032415647918f222022245c48b116102c616680b10b5920ee41d820d11312326515820d11b922a6064801e851b0a2c146801e914b0a444524837808229a2323cd51106e36ec3238dce914b0a4c00f4879823613120d8c9cb10f206c44cd420f841e0b2244dc117029d224e704801f0196113a443ca31140d217646e8ee5114121062d582c8907b24444828e5511c920de6e78dc9065e35aa0cfca5d033d20b639184c90e3d20a6022839501ba0a1c335481b82d20b1a055c0ab015a16b2377c43709811bb62dc89d48dd71bb4375848708da1bba376c8eb11be11ec37646eb8dd611c447047d58faa11bc244871e902b11f438747d58e2611f44c647998faa1e6424384711251200e4d8874108e2276a382c47913b11b3624287048d971b2c23784890d991b2e401847d0d951c16248870487f30fe42f347d593161c4423d891e8f331bf4236871c8edb201440584710d9d1d46299853d11251cfe1008acb03f51c1e29a8a208e070f544ae442b88562322378c2df121d1ace13482aa8d5b172c355c5bb13b915de1b785768cbb20bc0d6889c8bf30cac3a8457786da245225bc2df0691103629885630aed05f623e89c0823b13cc2a6411982fa046408e82e3939e3834399417d8cba04661478119140210340be82e302320c2425b89c90b76172451a8541140a105c49a44fb89f6325a206c0e10232281a0bec17d081a17e20bec17d0bf118c64c8801e8b7f11f4395440d82321da44ce42db86f6114a0bec119117e272208cc119081a0b6c23a89d88233103416d848f08ea04640be86cd08d206b41518ac5016a16fa16dc119081a1e6445f880c82330464206863105b627da318c63105b612b4383463182fa0b8c206854f137d11fe0d6847e8c57131c26f447f85460a7405a85890e7e114a206c40d01c211fc78081050c5511fe070840d08fe0414070862b9dea277a2dfc36508a911fe184883705f510362fc80e113ea0b8e21785be85b705f418480d305b509a60db81c5003d06762e181e109f614aa0bec1190bf203840be819d090209a43598f0d05c618c423f884d10b2105c75c889e85c7205440d888284d3067424083090b9a14cc171826908561c0a134c72313d605ec2e1826885c723ec37882e315d90676403819d10d606b44e28e06833b26540ce8105129909a619983190c550676184884082fb17e418481211c8205f42408269105a06743cc889a84d317e40be84810612048471b82050fee0f3c2628db3084e131c3ea417d8612048471b820505f60c6472088f10d5a201c35589af033a21ac0d68e030eda1fdc19983310a6605f4134840d0ded1976070811d143117e60708a0701c220a42fc865d114227d457787448cbb19742d585be8cbb17e4090865c8bf317e40708a068bf30464414828901c20c242fc883c908339040ce483d93ea20f416d45f981c204842fc8837863220da41ec0b515da1d1241bc7451c922442414c0e11369206e0d68dcd1e1e381a318c4811c0e316c28185cc8c1718c4305457795f215dc11286f68c570b5431548118aaa1eba315c28f12de34fa25bc9e31392259c21683d5096e18ac3fb47fd88d63bb238ac4c90e290b5e2e082d71c991f960bd879f88ee138a3c1c0c105451dfe1368b448e7f0d94284471588ee137a383c8111082392c37245bf82420c242df89d08def)) (q (ReplayFast.packedGroup 6 0x1a645ff43d389d6301424c84450f162ffc2318bf102c22fcc64c8ad1099e1e3212cc16f01260754034895b030a0cb426c825902c20e7c27283d30306126c31f8bf1180a1a3c207846309a1126e1e983b902c2126c35e860d81ee333224dc3b902c2188466643d382c22ffc66480231789096604981d500d2256c0c28061065a13645b381830c86190431f8e971dbe1a3c24d8bff004601c403783d31932342470e8d05081609621e9c22307d601242728169089e29646838cc911c2040c55980a31a0a1afc17383d307a217c43198193040e0864678449b865a024c0c284d903aa2d9c0c186411d2e183424d469998062fc407c845b0d79126e5de80a3022212b470e849b09ca2eb45d7460d830a07545b3806912b605a464c8e1d0f76126e24d83b9180a133e2578c008937344c2578d0e84b312bc2674185830a126c12c8131026a13645b181350c19188668984631a1518360b0832d0c1a2eec664460d8046024c306418584b207540c28131026a058c5f94259830a05bc5ab4185893607540b78259030a112c2758165089604c43ef8d4e830b096409a81310126075419684d913de06145f98023109906160b78185073f0594275418582de07540b0849b075a04c409a825913de0d24181830d069a04b4196844509ca08743108185025612fc1fb84cc830b0eb4049806109b2004c00d809d072e0fdc0c286430c7e3abc67c804f0d320e7c319825d19dd0e7e1cf8409081e03a469a46999a022f9c663462189360eb40b78259069a0e2c266c27f084109660ea812d02620eac24d83ad0b660d040b7869909d6136404981d50936112c5c08161025a04d4196834b0606133412c8bff1992008c306c0f71099096604980610c1a2fc46028bf9081e095c12c460d809e024c03083b91a26333467a840f01ee095c74544cd97fa33fc1dc8d0284b3013c319860d0c7e18840c280f7180a118c2668259095a3c1a5c0c131026a2d9e5f98b6399aa0ee466c484d8cda061234cc49b026a04c40ea84e50d32059466a8bf3076e335a34cc165008a05bc2d9849b075a0754096813107560d041a5830b065a1a6406b47df8fbe0edc1da8c2e8fbf30ac1dc8d588d33139426c809d014e1f7c34c80f701f230aa34cc09300c21f7c02581850c86186c2f58eaf01d21a6422d839f1aaa352c12b860c8d331a6461347df9812345c1db8d1486830d0425b43ab9bf20eaa25bc5e7080215f224dc16f109a17943ef849b096d15f62be8420893705bc24d8b57889605ac2754b4585c2389a3f6c16b06951f7e26c832d0126075424d804508961fb43ef8131025a2d5c3fd8b450c09000e2908002968b0cb45a247ed825a3a9c3f64b5782de13ac0b28e3918111f7e24d844b008a04b40ea832d09b210e475387de915f116c249432788420c9c5c047df81c6011409880930fda2d5c3ef484d82de126c22584eb008a04c404981d5065a136421c8165075628fc3f688af0fbe21345abcb8f0c8617ac31c87fb0926116c61348af825a38e2426c32d0fda04c40498c0916ae1fea3f6c131025a035c05387ed0fbd210e1ab840907491fee01180548fdb040c07c8c088fbf024c6158d17004603dc5b1449b826a07542d983dd16ce113c234849909361fec59c8e35147e1f7c1c587ed0ff2212c23f893c8fdb207c42647df826a1f7c4578a2910851f7e03687ed14521f7a3fdcb67089e126420087fb0aae10825c0c57d06952d9e0b7809303aa04d4098832d09b21114275816517e6335c011810316c701545abc605168b186c0c247fb8ff601b448b49ef968a0584668497b93de25ec5fc4b4582de242a598c047003e0dfc5714b1f9d2e1902482c09f01e204d401589050309185631786149603056c0a84651806e38e2004c03701b9001e00383a50012003c3284af786c213144cb851495df154c5264aed969207e2571c047039d2b1e0e384f515370aac2f2851286c3169c262836107c51db6365876c924716d44914691899a044474b8690952738242264a7586520d32518c30b146129a618581c71461298e13f8a5d9792396a51cc2d31c9d28c616986a494430c3413e834a80231a0c00843db80920f6a4aec025014204bc04b811112ba0152507c40f169d28062048357074527fe05081108c4b009431249f78796139420f49ef81fa03dc661458d87022b8a14dc29b0b191a16048868493c70c2417d42638822065413149d18702114a4e5c10b1de917be04b817f0bde01524e2c38516e126f607980f1187526de1e28452935f01f4128499d8b8624b42d482d09337154c1c28b1e929b0c3475248df81e223aa345c0790d151bc618586f091a7156c73548b38ab228e2039c09500e51de604987788fc7156c3f147d380963aaa32ac097170d098e291865504c50cd63e98334910f011472180d890bb070c2964849862229d240bc51110460e221cac0450729204614280bd053d121605f843e87e30a4c14884f5033a0e241f888a4822f33ec62980f31a5102c62d8855301620c4c0e388de8163154c08b80b1062a01e40e188d28163045c20c8117071e154c41180b10716226c28885a7102d02c608b838f0aa6208c05885190a2216a42cd84f7090a007c377816902d62122242c0b117821212404cb85172502c608b838f0aa6208c1be801f0162169c27a850d090a047c45984c4890b) (ReplayFast.packedGroup 6 0x14c2ff8abd059e320c15c8c8f18ea180c0bc8b8f18ed0b3e0ae816702c631e41678c748aeb075c5f1432f977a32020bccbbd02f10b3e1678c7682f315d46488be3012e32146408257065e181c332817904ed15d65f18097190a2ef464085750c96198c5c485eb152e31ea5dec1eb19051a061888e4e874b07b41a640ed81da075e0f78c8281db3224076815b18e903b663e8c8f0a422ef464585ed190e0ec41a9815f191a103c1d286811ce219fc71881d7001603b25decc7d191e075464383bb19120d4c0ae8c8502be32342078326977717142544baf84ae18ca5d6cc83057231d25d1c1f719052e4e2b583e3003a08844d2821a971f056463c4b8983ce320a57ec2ab1c9e010c06c40a5814a2bf25c3cd6b186203ec68c48bb81f604040818cc08e271aec38946479176191a505c353151925164a28a0a8fa701943e94b5597be2f0c2918b5496b3011c1cd43ff808216c42d9835907fd2d2e5a5851f0a422f1a5a5cb590a3a2d2a5c0c00d07451aee71486bb0ee51e8640486b88f172e043d084870f152e0623d84710f112dee51f830f01b52da601d805e96cf09fc1014b6383c208025abc1c708892b9e0b98136830b2b9c0c2481f817a207a4a6c55b12992c9624c844e95bf0c2c51c47d384ba1f4a2a6c55d1c351176011845d054113ce2798563041a153254dc1f515352b462a98a9b83aa1462524c52118d9060e5bd818293df07bc29549d38b3e34424d3cc7b0a06321a4d0c1310301203e186880e8f2b15643ca497b8b36167c54d495b83c209ec0fe8b49048e088400a805e8cfb155c33e490587162f2c45948ed886a1ad2446c55b0722387a444c2370ed521762d785b3094d1d463a888890a6e2232426c4af110116262c4829c905b3a3c3444505964a14123f5c45d14011b5e24486d68fa3063c27547bb88ba01621ffc3ff07351e0620187ea817716c405d84890f02106c3e8872d0e5f14dc39747818912120441685330e4902ee2d885b30f76106c05d85330f01210637181ad0e6120b624084890e4d1fb63d480c10ee11f463dd853d0a661f423efc9a3136214c44d447d189121cd23ddc5b10b661eec29b853d133d1eee2d885b3134214cc4d3478d8fa214c43ed473789121c5a395c82d0e551b0616f874e8d7b058416846b78b66386a25cc35f09720fa235ac4c50d33059425f468f835a2ca2337c21705fd19b604c8a96810700f404146598386156c2894621871611322f8c16511d909c6197825704e1134e2d984d18bb2179a267c03500fd133601f807e87a7011422640c58ab62172052c3d3014a031225bc5590a31118605480ad0981111616a86a487a704d406243ab93a61cdc23889a886e709840ec43418b3a2102193c52104c2196215dc02906aa0fb41b982a18122015a0ccc2d9030f07840fd4183830632220c2cc8b19ae04c4670418399be04c466a40c5993a04bc64a40a5826634ea000c1d5014a112c062800105b201365b4810301ee34a2000c0c502de029422584eb030a024c0ea832d09b216cc0c386430c8218fc2f58eaf1dbe096415d832706820eac0b2804d0002060c042808e83070eac2d98a3f02de024c0ea8185014a031419684d9030e190c3208edf04b20aec1938341089613ac31f85eb1672059402686b70f9e1ad2063c01901ad000622585b3167202d413f842107d601c400080c7147e1adc35a82850541031e2c8846109a6116c074404d967200b403883eb099a00b40378223033201841e98183018e308c6278c4d1c2e028c1ab804d18790eae15d816f075602921e9cd27181a0edc69243ab889613ac2f285b30bba12dc3f6434182de029422584eb00d20d021cfc0a301d10c9e0c282bb02de0294034844b09d60d0435c42bb865a13640c28093030e190c2f580c5014a112c0ea8069075a0e143fd843909b20cb40c386430c720eb415d816f083613ac193834182ca02da193c6c10d8a14f417286c68577306c63988af18d509661fb8996840f02ac06b41ab814604420c1c02d00a503160b780a508960312063c02d03322e2403740c582d213aa05bc30f02a502960ea816f04b2031407f80a509d605a447440a589ca111424c8259018a024c0ea818508721364196890507a605bc03085b3014a30642308c131216013c20781830c8218fc74b8633016e30240b18c1104ae0d044bd40b7983204144ff8ad1182902962228259012607540c2802b09b20cb41e980610b66058456880b70306190431f8e971dbe27fc176807100de031c0d5804f0c66029462884af18a906ae63484af18c9031e1e88c6f081e3192052c22305ce029410480c7189612bc62440c784320aec57040b7812607540b08259018a0f4c015806912b60614030832d09b216cc21c8c2d184e3094614804f06ae060c32186410c7e189c76f8adf00de088c05b85f1018e064c10381ab0532308460f821915c6143c59c40b7816e0b4c3b940c5812607540c2806912b60964015843909b20cb448283d302de16cc0c386430c82189c76f80c5174a01c404e83eb073e126422284e5064e059c21082d914910c9e1d5816f18120c9c4cb84be864f04ac1818326873f13ac1cf816918110f4e26c832d01260964015818501fa19b40c34259812607540c2806912b609641e98023065a13640c1866f0c85126e07b85ee87a705bc1e984e502d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf242294c4b81962f32220c32505b2110249bc93701ad31261438adf1892029c1664c4984d228c24e0c9c11c1a1c9261ec0a901b130e614482df10911b0618586c0986301e40a94aed9712113a51cc27915da287a3e8ca390fa130b6147816902ca016e02d82d098570cd409e488b86ca02d444546138c260552270c4c909c124f62548454924b212c369847d108d1be649e86f908fa2492127c315049d30a602f81fe96d32da40ff4c278b4e0f0a612c0d315111d2e3a580bf818602fc3694b7b81863b9a529c105040a3b922c4c1ad0b11093e2ae8079049d15de48f8577127924ce1848a52925324cc494464d8bca2dea309c15902ad01be55c814701ae036c0568e58805b00b4114819700de184c32648a9819e22a2611c35306e130861a98262983f155439d4b79861e2de2112c0d3044a16ac2274c1d8ab61ada60acc0b01ea2fd2609c365163130460698454981f05442f4814e981b0c5403c855d04a13026069831308a616ac1564c0387060bba5ffc5b30b0e2f5a5f9cd69196604c46a64bf1860e0be25f1c49908a92f3670484528697120c1a54bcb809e10447624669887620b2089cbcd05d619a474b811286eb10ec0188374979317642d68437886e10d400f4bc79b1a35fc2918d60978b12a441c49698896036a40ac46f1029255e22c839e9227244c4ab836d12d11b8603588cc8d8b181c36280c30dc12ef65128a2d175b14c450c4ba39c660e7a5c7c025012e03f402947bb87661eea499c791126611dc37e47bb8d1a00a43dd4a8985aa2a2241ec2df10792e262d58431086609a411249298f221c74494848d138d2e1e21980d696ef07740ff4919862a1f723d5c27b062a17940e187ab1cd51fb60e1827b166a1eae3f1878112311c4e07c8bf08d771aec38987ab017a21aa371c1791bc507060da81c1003d1b1e36387ed017e02f443446c78e221b1c06186e28aa30a142a84b6f99ca26f468e426184c209746cd4a37820a28da2d2c59f0b2e16942d58e2e91db0f7c4764a638aa6298a5b5c40916ed2d4e2ae8eb28ff702443fd42a180460a82507c457141d27fe09789fe839b17140e64ab9828e1c1a554c3cb1dc520a6721882891cb03d4472479985621e624c8c2911321268604989a08643099419043398672179a505c3b1141513ee06880cb09f529ce24e8a72952f155c35b4a71823215743d746df8dbe3c5a51cc16b064d288e0f0856a90eb042c25a46df90ea16ec2e5847d0dbd13d627a88b2942707847604a098aba3a624dbc5b116d512162148484930702fc59d491d8ab60c3413c8ed884fb0c3413e4563944a28b42b18a2a9233094412383070441243e252841b094d1c2618686cd8e9e057448742b1856211e436642b1856211f4244891885631bcc23786f4833f067c158891d0e1211ec4c14865889621924d3c4e9083d257616a80da929f01142258e4301b9250e6af8d1f01ee30fa49dc1e50afd185601783710c2a01c22c4c5890a0d24de02181fe86c703442258362924703fc33948ad81fa25721c4c5a905260a441c48b7089ff187427f8e45002a035a25bc383096d219e6798ccb180633845998cec8d331a640954865808a1edc1cc46398032007453887950731124e24986890c723a3c32183a301120602416c40f09b6115c1d1882d0925205e12e82611ab91e9e281805916de0dd2312c0a10c491dbe2058ab8874b0e947604631850e248c3184769994a0fb46bb4707807a01f20bcc179193e1c1c2a0853b14111c1e64f8a150a02327c38346a591aa1452332c817104623541c48a12871b0e342294663861628c40218a388cc30c540a846578a261794352464f9ba236f41758d5286230c440df844485a70c2c1438a3105a63b6c1a3461d8036005c06b46078c0e02fc060876e8c0f1e9c05e8866890731842418489091e260a301c7db017a22722fdc5e5068d120e63089c718c2120c4c54575899227721d4c30306910d2e1a587290e2211ac38e4117822e0ea46628101181d0ea607d80f517f50d2e1a587690e110d2e2408864865f16742d582ca864f0c3c511427d84fa0d1a167c5570aba1082026c04d170d09c61c08454844b0c4c4564211936e113a0ecc5a90b360b220d9c13504e10656187834a82f324dc4a1893b129d03b625d83e8815f08845a9821a811b0a4c05782c100b72d4c0d083008043025c0818054801f097c1084007800e32040078ba317c5001e647800f17c603b463c817918fa095404d8021075a0f2c1e38c8b1912321c2908353000e02342078657191a1a0c0b483a708b631d2010c17918fa0954647800f17c6075402f8acb134e00540108c7b032a016c30e864f0bf606cc1118225043631fa02dc5211911003e647817918fa076402d809718f2056c63a815f191a0574642800f1911075e2bd8424801f14841dc8463064e003c1d4405b83b205e463e8c890a420ee40038261190a0b3c0eb8e8100b50b3e0ae816718f203dc63a41d981120764646840f191107660bc8c7d02d205ac0af8c75059e3212046c08d02f231f429081d8859f198463c417982f231e4076815902be05745f18c77191a32140318c8303d6079c6478c8118f6026412b8027059d05e60bc8574859f32241dc840f07b505e60bc80f71759075e0b3816302d631d45548be7191905e65c48c7b065e075c5f180270132) (q (ReplayFast.packedGroup 6 0x18921d2c2d907490eae04d8bae871b27041d540c981921a120fcc0d305be0e3437941bf85be1a0406a8c3904f206fc73c8450837f06fc02f81f88e9b0f8c45f439b808a0e6a228c1bf08a22c223a4c799094e378a3a3c5ab086610c413482ae871b2e2416d8656851b1c6457d428b8516211c1c6828c8e8707841074739869612946f1472588d21c3238dc2df061616ac21984310d651c661c38377108e3824592470d8026173237dc0130b91085e0e182790405077e0ef82168deb0b7c3e846f386260b7c0c78b79064e195c13c801700fe058c0a9423f847e01fa2e8c49914ce29b445f837707c5085e10b81a6891f20544c484890e3512062ac898488eb120423a885e890312042e8447589021f320bec475091e05f223ac71708ea1c9236ec38516691b4e06b801f06ee2f32361c1270d5a130c2d585f08d5b049c26241b5802a06d44d746ab81a62bb232bc685038a06dc32b468586261aa415980cf0519195e18988a9051a0ab22a1c5570fd914de1b4891288df179429644519692080a21ec74713cd10a605e86f2872b036c00342ef84b21312171c37d05dd02ae05580d8856b00fc0218156821b080c15a81fc802710a41718013070a24d41ca810d13321132009c0130a8614dc1718935128d004e009843d0d56172c23e89dc887b004c3a1442b89322bec4cc810c885310a422882e3085614dc21e846f05aa0a1c5638e0d130d11be49a8862887b10a417184890d0a10ac29b84510df6225a215c0131366004c21482e3091211bc16a8287038e28ec3548b570cae17942d38e2106ca011406c80a9014e258c0b584c1085610f2237c01308a2227a214c0130df610a438785370e1910a637d82e308a211bc29b86dd13821c6416a81c7147610a46da44518d861ab429b86fb13821142361c6c30d5a14dc37d870c8d871ab437d81cd114e14dc38c46ad8d5a004c635846e8d5b263c237c0130e1e004c356846f0e351ab600986ac8d0b0b540e38a3b16ae02d42f287490885191e16c851584f22de2228c74d13550b062ad8e34824707240dc801e821b14542d3844c811b13dc27c884680b70cdc2f340138026106c17184510aa6004c49c805b0b8a02c420c807d04f61eac734405b85c6004c2e280b108a2154c20c82c100b6226c046895f1046382449a81cd003e043445b844e821b086c20c83e31dc602a40918571065615fc18b81e5021a1cea091c1d10ebe0c5c39d405b8aa6208c44d895f003e2294704808d0a2616842cd873b062e0cac02d80ef024602ca02dc0a70152016a228c2e30b8a24d41c4c1cd0f32172a046c329184d004e1718553011a208c33280130d0a0e1470483890196114a1c4c685011a0b8c2a986650026208c7048385071238840d8845108d2266c63743898d0a0234171838913360e141ca86468d0b1bec2e2834b18dd12f6026872b0979191e59a83cd03ea154c2888b35079a166c4bf44bd997e31c469b86851aad0e562348c6e872316ec4c6408d811a107a160c82305aa0a1c0e38e210a260abc27b8847072906c605380d700861464289839111a9023637d85c505c602c42a98bbb0f222614411838f141a0644493808d05aa257425e81b101de23a20d8c5531535023637d82e30aa6208c1c789270b8a02c45dd8985141a06443c881b1014e02340e384bd15962722046c2e30aa6208c1c78927014e05844c2851916d2270c04682c1097a39e44e48b4903da091c32341b185c6154c2e280b10df62eec4c28a0d032206c40e380db097a2b2c48544bd8da614ec361870d0dba12f438c46d38d721b4c37a84bd0de506c62e282e301621bec2a98bbb141a06441c787910a26169c4b18739062205ac0b1805f00f61304026872b1aae32fc0d88d8502621ae239cc2e30aa6144c4b185a90b4e1ce42e280b11776261406d8163016528362b88aee9393314c67d80fd1ad5270e39c80a7147526161c58a6f0c41249e00f88d506fa2dc239cc51906fa1e5237dc93505c513ee72280aa85c71bec39c82e309f6106c4e446fb8a8214cc39c84fb05c6073420d89271c161bea39bcc5f0e6e26124e0c9c1130e11f438649c1891211bc38c47278e4e38344e147398e72270450685b90e72286c3994a0d8e7213ec506473989f614cc39c89fd091e31be0e685ca98d3123c23a871898930ddc4494c2785b209fc0c6834c8f4306143d049c9927e14ec506497782b60b1a103c4ff040d24961f088ff803a086247ac189069122fe21786b490e317942bf484781aa31a2384c16509890f4e1e9844e8daf07540fe44fb8b8a1b5c27d854f108e22fc23c89248a9f07842e1887089f70a6436b82e30e12153c2e288bf08d213ec3cc8c27089e113430e804508320e5a27dc4690f32309c22784fb0785235e248892a917f1b5c45f89768daf0b8c384841b0a9d1b5636b86d508fa216a36bc46f0dad1c2616c827f0e1206645b1803905b207842e1819d189231bc0e74871850e0b541074847908e1504438454f91ae23d42a788fe92ef273c2a0892a91af235c2dfc5bf12ee27222dfc4750b7d235e45f871f11ae2722637c29106520b22636c377003d04ae054812a85c70b8c636853d13b931b6171853d117e11f43a14c6b9c1a2622634c0cd003d0ea619283a898c313542754c5f88fa11bc3854c5188fa1cca627c329064d078e0f1892c989b) (ReplayFast.packedGroup 6 0x32ac5998c92891f0dfc423417d8a9e05f21c4c747089d0dee2da80d5019a0dea0becc6f091e0e24234817d08361244009866b036e071470485068cd731bc247838908d205f420d8491002619ac2ce8507889a0d9458c8b2b0e0a25020becc6f002605f439384ef0a0e0e2463784690e4e05f4009866b0b3a304c226466b888a177c1c482d518de0a1c107846903ba0b54143866b1475172e2f2857112750e262e28389039a123c2e2841b0696172a412c4370a151f0e2278419095106fe0df82fa8e370f2422744bd89ae12f237cc50b058e14ee0b481611931142e0b1816b0981123e38d81c5036e06a4386848f08d2004c704844f0f860d9429d850b0923171424886f88e3707e416a880d05aa1c34234848f147607e438d853b0e311c9e63487268cd7033406a85b5003e19ac38d448f8a9e123a406c1dd050207ea404c0130ffb07342e4448f8e1a171439b848f071a16e451a47199dc61c621bdc5df003e17941bd8b3f00f6101a0bdc17b02e61f023f6c21b1dad1e464a5891507aa24ba355c909081a1fd22dbc9df0e8a26d42388485890a1d12117c06d045d14ee1bb8846855b1d143ee8833122205cc2db40c981920ab46034125824a02ca29bc3690d5614ec29b474187c61ad238dc0d515251c6614082028deb234410688208de3389c1a545078352141a373c50b14311aae29d8541133d0da6355836913451b363fa806d11cd1b0656289ad12f23bb44eb46b3940e277c4c087fd13690da61b4836d12d91aae1b5836d12b112164ef89b5090a1f72331c5310e810a36704828c8c6337046e582271975168e41c88be8aeb2be453e8a1c887f1cf439086e70e621c0457986ce81bf037c21f430b8a62209216fca2715f22852169c5631bd10aae169857483f32b7c16f81f9189e28c4152830b05be0aac0fc8a31036e168a306c1031ad90aae1558329068e079416345b7930226d44c187dc8b47021438c871b15f507e656f830b05be1b340fc4591945626044da8cd314310e5e26b8396856725dc1a641f9946207e4728834b094a20340e3839d115107e604282b3019a28c40e281b703f21674636844c8abf07342e342b3810a127423482df101a28c40e3830b03f20ca42db8449058e07941a6856906ba057c1ce82b28893056c1a442b38b8e0aca0fcca3105be0a9419481f9087b056c165439d80262ef21cbc2251bc10d6e1ad883286bb05640af8c9886b71f742eb8b3b13010b8662b8d6d01ee34aa169c2d305c214c421e42e193d613244ea42d393fa14c44fd42b38ac63804112ca0713ea13244ef41f9859207941a641bd8896221a069c257116d03265b780fd0c1902ae4048b851766225a042c08505be02ac1858acb056502160558085019e017a055ce5103f22d1404281bd044a0b7c055837d019102ae1858085037a089416f80d30fa212342c88a31008e02ac1cc801b06b618c437140d381a61aca112c1bd010a29a43558392837b0c2c5ab81bc834f08740d341bd810a1bd40428c110f3202ac404880d02f21e42055c2d3010a02ac0fc835d05c206f2055cb4505a6021418580b1072e034c11280ab089d0e5e04280b105a61e641c985910aaa28fa169c2d3010a07e41708c0906bb20f425141f9810a129c0fc84a885a7021416f8b4518121e642c88a3f0aaa1f4420f408585be0212156c9bd183502ae2d18431008e307c1cb408581560c2c3f6808485173c0419281bf82c20b1a0dec30b1c9a389c2cf844b0559021651881bf01560a2c2da8adf0cc60a1c06682d3089210640de83970d8209fc1ae80850b5a0b0c10042d381560b4c0df828b09d21bc20dfc83101562b7c06681bf037b0dfc0de41bf815620c40df889b073a20340bc8323147e10042af489b88962b7a418c0ab10620b4e226859d05a520c6145830b09d20ca41a4428b81560c2c1458e51095212342c88c1f083d0a2e0558831051512362468928837f06fc05548319ca212a23c8c9290ad2226c6ff448d8f22123207dcda701f6347a28fc8310a3e14846ed48319b4614746d64625920a310428e8c4481570c2c055862505be3b8c1594625815620c416f8b6681572b2c16f8913168a1e642c88831061616d4360827f038e07141008adf0c4a2d8c1618e450155244e72884a6920b147c52448b7813209dc7448052906320c42e28799094e004c454c2df1bc5229e00d801701b1227e0128023000d226e64d8950912f2e145d047ed9596017c06a82b28d670dec3f6448d8d661234239871c8d671ca423d89c685171074185871b089a113c1bd80cd05161aca431c5590e7515d62ba8a04906320c42348b450f3120c616f8e51094e1f34406c5c305a70ca416945d78e8a281c0ba87dc8aeb15d44f942ab85560ab402185d68f9b158c3e6442b870a10aa3fbc6d108fa203238bcc51139d124624884790e2d161647688a484bf0f544188e6f0fee097c2c2485f942e28dc733481591aa23c23f6c28b05591bee2dd86fa8e1f105c05846c58d8a181c38747cd8ad237923d3cee30766315a3a5c0bf0e961d823cac1c7096d1bce036820d195d0236459808d12090a2e2d5828a8d0b0cac616464d8bbe1932340c2e30f2908e600d823885c713dc17142db88620b6a1b1c44706c5001602780048c73009c3d346318b6a18c2312c28715f9000e1dc800288a3005431c41018202))) (q (q (ReplayFast.packedGroup 6 0xc3c19488f481a303440be43698b56083a1b3c1e10b8601741c3820f03fe16ac34a4363913a14c444a4361910a37ec434435b94b2295c254838706ee0f245bb801e864b010c0e7431196d207fc614803708a50b7e0c68a7485af0d340ad8a1285ab0a440ee820e858b3124549428d9cb22e1c138425f90ca04ea0dbc2c51bc506be0538378830f0d9428240b981060a040c38083017206bc00981b7039b1734282888b1d6d06de00988d910a106be04180b9002614140d781b71d6e030c2e485bb12a906de4278e9110a106be3b187971d6e10ec2e640b9810606dc00982d5039a004c173868f16523adc28281af016a0d941b38a570b9216ec3da86af13b226fc05c825e836f0b5c00986df051a004c59585c90b9a0d942c185bb08d2299c41a886d036e383a146c28d16550b5e00985051d6e0d9405a89bb05ab004c282836f07221722146c5c906de16ec42d41cd9d3a17220b6c70d0b7e05b45188281030f1b6c3e587330e2e207a0b6c01302da09e40c3416d82da004c5188199039a1a3c3ae86d10fee207a0e6c2d9093202043f486e510f60a3423e8cb48333004c0fc85cc82db004c518816d04f206640e687d50b8d05b616a886b10b205b437242d58d1e3adc40380c30eb90b363d28eb90d890b1636587370d1e1b520efc4fd03bd0a560658362836306c406d41df852a077a037c03d00dd0abe2d78bfe855b0efc31c42a986de0dac490428d8ee601b442c4281926a2022134c28f0d7a0bea11fc543062d07e60fc847d08f21bfa0fcc8d70e3d061e16c81870ff906fe1478303064a2a140d081be838f0c9411041c5831229d20dbc86d02161d920d3c4eb02d60d320bdc61d0e9905b658184890b02171a09ec8d5179103be45c83d51195037e39083d50e0103564b689e507aa2842067c8e712120f5447c40cd807e08fa046c41507cd020e2a782d701de0354066808d0626020c16a8a8916ae111405a80cf035206dc0b684190696195c06f812b886e0f7c43c40df81be26d206acc25011b0354066808d010610641a5848481ab023406685b501aa04ac154813d0bb21a5a09ec08d019a105c20c82d50106123425483968257035416a8e4f011a172c0668417050e083c2ce87c281ab0c4404680cd082e0a1c16a81f91476111406a85df027a166c77181a718520b1409588ed108d04ae20b812b083201ec0c8848d095212f2046c08d010616da046c17b03520334046808302d905ee066817b05aa0c440fc81c511da203442341c582f6020c2b1856903f203340e284150322135c11285d71b15071616a831103f21c62046c1c7011905ee16a8083147606a40e3816d94320e7416f413d850e033460f820f03ba0dea09dcdd90f4e3752066c0e1019a30941898b57010611140d48590819b0334077c2d50be606dc1448849060a1fb2066c0e1010616d409e85d9050e033421f831103f20ab2066c13d01de16743a088a701de04f40418311016a03342e8835a81df033409e82d5050e020c2da8e4f147606a40db81c7038a03bc14085cb02da0b3409d8bc882db0b547278a3b010606a40e3813d019a03bc14085cb0b3a05b4163816102d213020b6c2d5147604f40e281b7104903be0418a3b03f210bc1c48453164a0f241bb819104d203bc4858744827705841b040cd81c2020c0668799094e04ec1c9836902da02d46f78443131626a41d0891e82db033416a8311010604ec1b48393094e1e6451d81a9159a1b042838dc28277033409e85d905aa0a1c0e38b57055e1794443817a819b04f42ec81f905aa0c4414380830b6a0a3445f80cd178a10fc0b682c50586168c05a8b23027505b621786f8827713940b681050fba04ec3668ae70e89033606a80cd027a071c5ab874d06fe1c12146c13d085e37cc35a413d81c207e40418311027a0ab20bdc5170b361aa209ec083062205ec05a80d5027a06dc247828d06b5123e041813d038e123a09ec17b01060c4405a813d0aea106c1ad4575810605ec06680d5027a2054247ca191302254c58e8a24827b0b540bd80d501060c4405a81f9091e04f4210880d0519123e22285e501aa0334188828711aa145c24781a783ba069a0bdc0e105aa0c4451d81c70352020c0bd85c50aea106c35986aa8aeb06a42ba836986d215da2e2c2d51476020c0e381c5036e06a45e683650aeb19ac50c417b85aa28ec0e381a9010605ec140c5c5143105ee0fc808305aa0c4451d81c70502158c2b481c5036e06a45e68575051a089426b81910ba605ec6c5457586ca05e437342df8aea0b7a382c5e511aa145a37ac9cd134629e44fc46ab92da1f24410850704611716335894514fa289c4be8cd31361141e37a8a10887f1d3459f88be827b10fc140817b0b8a141c09e806d12fa25cc45c84f312f11aa65ab85e50b6a20a4710447188e2268a335c509158a13bc50e45d38e021c7439087290ba61cf22e2c17b0f661f0438a87b88a0f202c40988190597214c73f418383060ee45ba4281921a2404355890282fb0e1c52b4083862205f404180130b8a0b540e3808d0f2a1d22041c17d16ae1794710817d038e0b5451d8045050e1aa404185c503f2141c4538887187a036405680a70e8225ec165815d0502106c1e283c7069612f2140c281078e080a283c17d038e0b5451d8045019a0e1446a88f1084112466518cb117da) (ReplayFast.packedGroup 6 0xa04026408d85b201340468117021639440bd80d515960c420bdc4a70f321f4406d86c719f5042e72884a9091a10fc72882d9126a1f3206ac2d9009a023472880d5091208040ff827f039224d4627807b043e1f74085861d02f615a42b183e718b236b46f58cb91bb6377c290896e821716c408b84530a1e0ce435382c702c20292046c04d05b207740f081b703da07a40df805d096e2024085808d16f206d423c408d83c20232085c4b71012394416c842b070a1b747048bcd0d4a042c0548af6837f07a40f08b49129a068416c894d037e39444048a630ad2158c4588dbe836f013416c821703c205d60be880902e905f616c846682eb394416c844481ab39442548481083d023672882d90696129421f87cc809b0b64026817506520b6406a828b009a0194728832d064e203c046827f0d760b1c0b08341154633f40be821913220e720becceb19ee334411a8cee81ab013403282d901aa05d60be80da81ab0ca416c880f01aa05d400981b682eb0b64407832703c239443638cfb071a023413f81e5100633f46738531052605b623889cc81ab11a438682d9064e078472886c7011a09fc1ce8cfc811b0b6416f404d85b2019402684990fa205d4046811707a6035c05382b2811b0b64032808d03da0b7a046c065009a0ca40f081dd05b212643e881750c3a203c19283cd070e0e0406b816d01523c0470b818d18c23c0416c841b09321f44728808d06ee03520bacb2517c61674219838705aa1b4a032c2d900ca05d40ec800901b6029c15982d903da07120ecc2d91ca205d4252834b00ca083c0ec827904fe07cc6ca8de30026080c50c420f9ca20d2c25282d683b30b647288175094a0d2c67d8de3002607143634175809a019402e82d902ea06740f088a5041d05d602680651ca20b640ba81d904f209fc0f6811704be0ace19482c684bf07cc1d6816102b6194429d8169016e133c2b783811cb211a412f82250556157a12fcda91b2e37a46eb8c211ba5076616c81d906520aca0ecc2d9009a01940ba85b300ba077470481d9057a0b0c2d6825f09fd09de404856283b3077402e81d904bf0f2c16241d985b20d340ad85fb00ba077470481e90c3a057c0ac84c103b2287c1e5806e83b33c0416c8e511c2e0e2478082d903b105d602e812503ba045c1bd41259c121c6c5e64065809a39441d682d900ca170c0f08b6305aa09e413f81ff064a073c1b3825e80cb013472883ad05b2019413f812502ea097c194864d072d097e1a584a518a60cb467d802504be0cfc6b589c90bde04b416686c684bf0b1c0b08d51063e056c6b54175824a01940ba832905b20b1c053817d05b224da0bac32904fe394416c82c70a76056c13b412580ca09fc13c8e5105b2079409280b502ea0d2c2528de31b2a004c37a8203861606b41b1417582ea0b641014175824a01940f282791c2e05d416c817c82eb0ca413c8e631ca209fc12f880905b20e746b6891b02e9097e30e827f05b205640af815b06ba07662b7825f00260fa40ec412580ca079413c8e5105b204941a584a51bc6365467d80130d8e0a4c0c489c88527210436742039e0205641d441258652019413c804d05b20494187818902a2055c709858d08a5049603281e504fe013472882d9040609dc29d835b085e0a4c092427785b2135c12f80131ada315c6f38cfd01fa1caa12fc2d90215080e13f8e5105b2056c1ae832f021627440b641178b3a0da2032c32900c9042e2b484d7044a0b4a032c2d904020b64728806502160d2c2528dc9022e071406d41179a52314c08b8cfb155a027c57241d99bb2379c695864f19b6118c461410b82160c3416c85fb0e75042e16c8065065e0774206820280cb0b640ad834c809b0ca40858e5105b2203c03281d907520d3413f84eb02ca05a450982c7074a01340bc8e171ada315c6a9825f1ba234ac6de809701461f4a0ecc18d0215019616c8e5104ee01940f081d907850c766d1840f1b51019616c834d04fe0d241d484a7101e05e46b6825f00ca2b2c0f683410621019616c8dd1065a019416381ff1b56058471e8d53046a36f212fc56f1bb210446f540659c2e36f412e806518ae07946cc8027012e0f6c75180fd04be33f213bc4e90217394404ac31d06520b6424684a9169232d408586e30ae609fc6e4809504ed0c76728848d09520b6462982d70dc615cc13f8dc901320ca413bcdc9065a373c12b82770cbe199c19085711bc90b5e194810b85b207846d385c305aa110428d832d1b9e284c16b837302c209e410c86531aa20c746dd40d58f9223444f280d50a0e042c6a44505870a25220e5c7e3003e072c34044bd8b4e223470442478382091a247c2050db1071e50880d5162906d62ad830d04f2247440781b5038d12262ad81c30b62247451c8e851c69121644087e710ae1b7c41d8e1488fb10ac0be84799ca21b1c06d841510661f744c0806d0102001a10fc0e1126a15641c581bf120e158c2b4821f12a6277c51288b107423712233c329071111262648466888b24d40df844287e3170c1f887428887158c08eca2b11620474512443f926a283221bc55310460e3c171801e881b073c5718694841f170c107439788920b1a185c30b105d0e4630e82da871309fc16b874f0ae221c21bdcc4d089d0dde4198a2b145a1034512417590321b3c0ba875a82fb)) (q (ReplayFast.packedGroup 6 0x3cc1c080fa82930edc22d81078fd61fea07dcda70012075461f83b70dfd03ce6d380091b42057c0ac815b1b52351c68f84591746283a008c3eb087200245a18aa9089630fc6d080290022368c5898c230c5e18243fd8055195202641208d9c802336845548c3f0022357a042c45b08ae347c039c1691b51018e1da8daa80232c2c04b8029001201546d186010c2e308a004c0091abe004461f80fb00c632a40088c3f0012357c0af815b1b52347c03983ad078a368c18e8da108c60c2a039c011187e00246af84e9029205740c8806319522d045a1841f084a0fac2aa827d0d4e2ce46ce8085020e01cc1138d8f159a366a042c0091abe13a40a48b4103222d0c0088c3f02b6347c0798ceb010a109420f85550d4e367406d844b1b420acc3074149825a00246af84e900c632a40088c3f004602445a08b4304b605245be8425075a0a843008edf00e20fac211425b8012357c008825b187d00460048d5f03aa00441e58aa909d2028e051893d0955028e27484a31c9a1674229401183aa028c0088455006e020c0564011814600246af801109ce36a46d381d51b42097c1d6841b093e36ac6d18353141e19ec30b808301b633ac30383750a7a1b1a12fcda70012357c771825e814700246af818b002307541358ceb1dc600dc0418da3015a00446d38e27090500460048d5f027e351c6d08353009e369c0318ca9005e0184162819302be056c6d48d1f141e028c00840ad81b6035c056844c84d700246af8da701ea00b212dc26b19d5018e0048d5f00c6051c675825b187e09ae079802c84b700246af80630282051c675814b16920f2c6d380f51602347a031c26b187e01243c08da10012357c5a1815902be05740ad8d471b52367c68f806301e633ac1208ab91b3a0fac1fd809904ae36941aa840b04b61dba135c0091abe2d2401a87590796020c6d3828d01b6097e0ad8ceb01ea347a08bc0a704a903ee0ad80fa805b056c68f4009805a30fc0048d1f01f203c46d38aa919d500260b0802d187e002467580ff1b4e03561e581691b5233ac06a8da10062351c0978b4900be32a400b809304be36940b48117188d03561e4803b185207cc39f4009805a30fc0ea80a7005a30fc01b80830012017c0b3834101a9044e08b844c805b00b4028816f0206369c15a8da901fa33ac4a180a7012e368c1358d4702260a1c21c844b19323684589802906a6020c06b861d007a32a4098825f0c2a36941f583e6850f020c06d41138106059c4f1812d1a8e36a4053809700a209546d08b1300520d0416488990b82044c3db8297094a129c654841504be0f846d241139b460d4c014812d02ce367c6a3831d1b52025c024816f08720a1c65481530616097c30a8315022636941f58924850f10e409681671b3e368c04b804900a20a1c08982df0052059c04b82890c02015a144c01d1b3e05bc30b8c2307d60f8456b8da51b3a0d3454842879b4600a404b877b0d1909ae028816f02c2250a016c05102de040c6d382b501fa33ac4a180a704d632a415f828f05220a1c1448da3063a0b5c04b8131020a367c6d48049005a0884089cd9b04c2044a144c0a704aa2c3a06ec08301b900b66a38d9f06163684022844b01ba0a941448d8f005a16946cd430b86a611741d1426b80a205bc0818da7056a03f46758943012e01240b08d4700c6059c6cf803d1b52029c1478291050e229406b80dd06a204b422582df1b3609840898da3063a2c4c2fe411385d6018c135811285bf25c410c42d782c2351a16ac1350d3a237a169c1611a3d0b3661f8da3077236aa161c3c11b550af60b28d46856b05a44a142b38bd61ddc6d541d195622abc2f3415594a605520e5c46d08c9006e18a801b186229fc05481c30d01006e03c83150396020c0e8801b002e0df434584e906be2d3430941d1862a156c2d885e702ba07420e5c2b505660b8c0e583e902be1bba15ac3150e1e07fc33e42b38d160e0c212426786660cc40b7826714fe1f1c60642b1883602c2154c50501610a4e16c8a76817f0a4c3b080bf10890a4e3a584290f110a2e22b83af141e19fc30f849484c700d412585e70bd2105402f425f86aa0fb43b7860b00e1095622586ec848b0d8c44740c7802a031a11ac23503da07cc28f8d991b56098c6f5423598b2147462b421f895a135a10bc4af0d21083e041804c840717242dd892a8307166c2d48ead12c5000e207800281a71b240c18ae916ea2fcc44f80d284032dc427b83e28337013c03384091d91061e0ab815301520022023c013008d05d608c821c808f078449685a7030e26e4226403f8072106c100403981c2080456685db061209340cd80470072010c01f82b509d2115420c89330612176c12680ab12a60ac40ba420182322b320bdc17b07620efc61a419b8336020c0e741ff8b4219620f2c1ad1589076624c8270838b00fc2f482450999000e04c8255000506fe0128786836f2af47478463081e2e045f341b591d222ec0da88e501fe302a0dac8bb0e262fd20bac92102ea316c498417b9aea0ee46194175927e0aa448b410b91d21bac45d878b02e63052046ca291169013616c804d011a042c1f8817b101205d20bdc2d90a2a2d4c0da417585b211f2085c2d90216119c16c8e510e72004c252834b07e21f32085c2d9070a0fc4469817481ab0f2c226408d811a) (ReplayFast.packedGroup 6 0x351a03fc093002233ac09a813f079600245e98ba480c305946d1801119d600240448da8808b368c5a08b4300c2011461f83cb13ee108420f8da901b232a401a807f17361d62022c0611b4600446758097026217fc3028e8f0c36011409681351952051e03e8145802e0f8a022c009028a368409f84231b56282c6d6857b1b3a03a4022413f801204fa0a2c009078a107c09fc4d9030104c60088b8f19d501866d1816f002233ac0048d47014204bc0308c3f004a025c09886430c8217ac74b8055022203ec589413182de368c0308c3f012e004467580251a8e04bc1e780090302136420f83ad078a01544568da10bfe38147478abd073e1a3468f8169063901866a38011079627dc20f8da900c232a401a8c0f00f9044e0088ceb07d60fec5e88ca8820f0d6401d83c717c903ee2568e1c81d3026c2b240d989b2036406ec1591abd03660088ceb0012024c09a81810c863abc044c1611a3e118c4754061802233ac0158061081e013c26c8009014204cc0448da709d2357c04989a1048619e432082231d2e044417684ad05ce08241f388ff1b3502260088ceb0142103c00484570d2212b470e8da1010b283c2b3867280e7118c169407182d636a40088ceb001205746af81630136351c09784af03022c7c4ff404380261c42008c0111b4500b61dd8daa804700a40104011804636840168da70022136400483af008610e40388d1f08b622bc3448abd036e0e7c15e8da880e3010c011802d087236841a98da7075e00240ad80731abd01160b18d9e804700b46d380230012368c3c08ca904b236940ea8c3f010a041a016c071005a368401187811952112c022801109ca36a42748d5f001206f461e80d907ee351c2308da5026212bc35f402d8022008c0168c3f00e2368c00483b30dfd01c600884990087008c143402d9dc612641434023804632a40a68b41168609cc0168da1004632a40a38d5f029a00f4096801116822d0c03f802f044613640048b411686367404d81810c8618dc0e285e71b1e08f40198d9b1b56065c33b402d804632a40a38d5f029a00f40968011005a00fe0ea8c3e805b13640048b411686025c0c086430bd600b46c7866d1b3a00be12585e6805b100c5a08b430389008e0118d47028a00b46af803f187e00bc6d0801116822d0c0218da708960f142f38401072609342104043812204b426c80091b460edc34387fa804700b46af803f187e008c048802f1b4201a4008812d09b2002408289a102a6190c32083130bd63b7c3fd8071075a0fac4a782c31b4d00b60178da1025a004409f8d47005a002427384e91b52369c4ab862d1d2e06ac25684af1c3a369201fc02f03aa3682017c01109b200240178091012630fc6af8aa909ce369c6d48dab1b46004c145402f802200bc6d38aa9025a13640048c3f09d2357c0c0826b0c8500be1b28469005e347c01f8043187e044c01b40439a8e004426c8009077a1fec302861b1342056c6af403f85a600be017845b1b4500be00884690fa204b401f867f005e368a01fc12d002213640048e310c360e7c0c08d47027e357a017c353075e00bc26c80091682283c1d383a3140236a428d84111b4a139c6d68d5f0302090c32082231dbe1a6c0388d9d07d6089c5c98d9a802300245a08b430022097c1d680dd1b42010c13e812d007e0fac1fd8ca9005e012c61f8aa9006e369c6d18d1f08b60224038860f1d5e0e7c6a3814507f1022612f8009075a09f4096803f07d6010c1fd8ca901ba3684017804b187e368c5548da7002200dc68f845b0112024c5a78d5f0cfe04fc71880fa80971fec048869e807f36ac211804b195209f409680dd1b42097c1d680091b460d4c0748da7155230fc3fd86490bfe088c7478a8d1b5a15ec6ce822b044e363c01f8d9a80b311d41b0404b84fa2d045a1803d029a10142f3404381ba368412f83ad0022369402580a7006e30fc6d5829101b200f4021805919510a4606e8da10022012c01b8c3f0052369412f83ad001204b41488ca90ff602441f6869e8523012c053801101060a5a025cd1f1b4a012c0748da680b3363c28182ba809703746d08009155230fc6d184090f76368c025846300b236a2146c15f1abd0a26014804b0012025c24d8f270bfe084c319816b1b3e0c6c0b28ab31a8d016612f8da3081203746d08aa9187e00a46d58067075a01642ff8e8f1086146c28f816b1b3e057c6af83ab0d263672074c46900221bc202ccc3f0012016206ec25f00220f143788da6801b3a3c55e83a3001a03a201bc0a7006e037213ec011050d09ae2f58f271b55097e12f8011033e369a12fc01109450906120872f0e61090629986628403004c6d540118482044c008844704d61c24466401180220f8c12f8da7155230fc0048439048236840088dab1b460d4c1568d8f084608042238b43003a020c30e8a97081909ae00484d70e5636a212fc011048211a453388e108990906008825f078e112c2118b610481097e008841e848336ac71385290a3e03ce0098a248023368c0088da7087200240798d5f048236841d78353105a096e6d4816b103509060798d5f0022369c21c800907ee36941ab824103aa30fc1db8073905a01ca083c3b7020d09061fb8da501e6357c0088da70872347c031845b06ae00244168a011b5219fc718816501f70e7c6a340f38022)))) (q (q (ReplayFast.packedGroup 6 0xebc22d8673001a188a007cd1f07d6368c0078ca9004230fc2f68da708b6004467580431b4a002447586350d06018c50040218086369400480210292369a010c00b1abe0f144d3400f9a3e0fac0218da51b4610240058d5f002233ac0048b4116861e040a5800f1b3a075461f8025013200846d383c509d22df420e4021876e116c02a800d0bfd003e3c0814b008200ba005c00f1b42010c6d2801119d6008465483ed17a23b7c0058da28043008c0078da300421d4c589402180420044675800f1b4200c40218da5001200b40cd8ec30bd60154500802b187d002e01080431b4a002c2058067009e3c24016c0230126025c6548753187d008e0078da10016369c01c8023005a24aa01cc0431b4a003c6d0800b002233ac21d835500120eb44168da28047115c6d14021804630fc0108da30057002c008845700e6118c06a8da68047003c6d08b0b001e36840058da3001200446758031010e01542ff80431b4a102c3ba81b70a36347c0158d9d0d26147c6d54021810e003c6d08021187e008c585892a80470044675800f1b4200c40218da50016102c00483ad00aa17fc747868d1b4500860218da5001e36841aa800b002233ac0048021075a0f2c6d186691b4d00860108d1f002233ac08980211a3e00e413080228073008468f802b1b3a003c6d0800b008636940088ceb001200e46d68da3007e02146d3875319520fb46d58bd10f8a282a01fc01119d604b409a8889195100e60218da50016102c0088ceb03ae058426c8d47025e085a015c2570047059c6cf40218116010c6d2800f1b420d540088ceb0062002c0338009013e237c2fa8021187e01fc654802b007e367412980231b3607ec11d80390ed500fe0c981f31b1e065c6cd8237043500ae0088ceb013e010c6d2840b00120eb40448da28047002c0218da504ae367c03884d909b610941e58da6804338c43028130801f003c0ea82cc801f003c6a381610016004467580091a3e075461f8025012e01542ff81b71b45003e00580431b4a004467584af115a00fa005c0431b4a002c2048da28017012c6d38091001636b40308d9f0096369c6d480431b4a019c0088ceb001e30fc012809700420364300860504ae098476f861b1b3a00ac0b28ca91a8e08dc0978101106e3682007c00b1b5a01846cf804b1b4e36a40218da5002233ac04d8023001e095c6ce81f302ca363c6a380a1025e07546d58da10a060d5449183750c5e18a204dc04b1b4e0044675800916822d0c049809b1952367401a857b049636ac0f981d504c6363c28c8b491b42108c281827108761c2a007cda9001636b40308d9f0096369c0088ceb001e04bc15e400f808636940338f091dbe18cc31f802b19523b2433a80090cf203a426c8d9d03ae0f1c6d5800f1b4100ae0088ceb001204d43bc80e902fe088c6ce832d0d35002e0308d9f0096369c0218da500ce004467580090ac209940058ca90056024c09a80cd01b2368c027835717961fbc11a863f01d2367206cc04901b103360258da70123018c6d1400b801636845a08b43019a0eb441b80910f0103360308d9f04ca012c6d380431b4a019c0088ceb019a30fc0248025012e03667328020819b002c6d08b41168620dc3c083c701230c5416785e68017002c011c04f1b45002e0258da7005a012c6d380611b3e002c049809b195236746d5800f0ce23a3c5058da2801f010c6d28355002233ac21d803106ea0dc428183eb019a363a005c0431b4a019c1328023187e0d540088ceb087600c40048ec91e121fbc31386751da218fc1b883eb07da32a401a8759099e04b411180e90ce636740058ad3001e366a011c049077a025c732802280c305ac6d440538c960eac32f404b9b52010c6d28da308120d5c02584e500a618b40088ceb001205a468f809f01c9014e10580431b4a107c1f5821f07b1012e1e283ad008636946d1840900ce00446758da1079630fc6d5816502d2351c68f812f0511011638484d68087036465480911abe0044675813500a636840188043001201141f58061187e2c4c02540d987f6036206ac0d51a3d03660488d5f008a010a051c4e90796028a048c0531b420044675800902b6347c04f815f1b52368c18e8be708c618d4341868d076236aa044cbe708c618d4341868c80a7010c1e281108087010c65483fb028a265c6d0801119d6014c6a380a1008632a46d3800900fa04b433980890c45014e0218ca907f6014c096814680a7010c65483fb028e010c65480531b520fec6d381411abe0f8c26d801119d600241a883591b42368c21d83af08ae124a029c4bb1ce9010e6d3801119d600240218c3f0122368c1db87fb00a6351c099810101b203ec6d0405380860f3c02981651b51010e6d3801119d600240838da11b5610ec71384550085014e61f80911b4a369c0088ceb187e00940048053027e107c1d680550bfe3a3c12c8da71b42283c6d1413f802233ac012800907d60fec1fb8ca91b420ef402581350266357c0ac8d4680a713646d3801119d630fc012800900a6181430f82591b420ef421d8201092d044e05082d682230fdc02289a71abd03660088ceb026602842ff8213022102261098111095a0f9203fc01119d6024c00488df05aa18b426c8edf17a20fac1f68da1078e107a030c3fb022632a430786110c4e3abc30d807f00c2) (q (ReplayFast.packedGroup 6 0x20c20c805500c2018c00080bd10a9000620c841b009e01543c880530aa6008c49c807d005e00e42758083008600b40008bf512d205ea000c05300aa008c20d802f0072154c20c893900fa00b4275804f00c601840b980cf007e06f4000403f8832106c02780550f22008c2458553127201f402185b11782144451285a1074238d401f8be8805b106420d804f0f2200e401784eb00c2020c0218553005a06c44a783bf077205ec07b8d2c805b106402780070a8600fa011c419009e015403180610106010c20d8039005e036c3638023005a129c67089c9036a05cc0b082b7019e06145108080805b012c45d810302c2338c2578cce8047013c04186c701b6106402a806300c2019c0218039005e2fd4602817302e2102c06780db0d8e2fec1ee84190aa616c42b980231672016c3508081043a2ff45fc802d17ee097411386a304e901562a98419153e013c041841b00aa1b1c3cc806a80ab010c2a98419153e00e402a802f186e151c029804f083616c449c84eb00fa31945f58071076231740de8c01026a1f72038c6fd0f2624540b9806d11c638d43fc405580a6154c20c8a9f009e106c01780551af60ee44a94055883200e420d8083009e014c2a98a9f00aa00bc07e80710f2605cc471884b0aa616c459c808c80e30efc1dc84eb1bda06f4682406b81b6129c68640558dfa1cf43808721077e1f62029c55308322a7c02982b1009e150c040803f1979014e20d80b10086014c0178c3b0832013c03083230aa616c40318173019e015460387071c6a00fc5f74055987602d409780c902c230ba029c419009e01840418043007200bc02980b501fa03246c482b102c2018c6a180bd1099014e20d80b1005e014c672804f0106106c01c84190e0e13ac4b487691aee24541d98d7e80a71064027806100aa010c19182b100c605cc06785530b62093459c83370d420c34031804900ce15cc040821d00d61ffc4bc89611172083431883d700a636e2035c04900ce01ac4f6882b07a201b43188053196501ae07783d50de6204a031c7d70f720f543ce40558086154c20c8a9f009e020c20d8039005e315c6b68ddd00c20b8430680fd1bc633f44a78055014e14642888861156d018606f873c80ab1c1c65b84eb129e375409d83ed122900060008006809f106c0cc404b8e42264c243892e808b020c11f404388362b2c568403f8fba20cc03689808073106c2728553007202c47138a5f0bee07c472d403988320f942a9816b011e059401c8823010616c42a1821b126a15c401f857f0afa2f7418b85a9060100fe2a9816b02d215c44b2857e807313942a98823010610641f2802f0b6214042b9832d05ca09fc5318a4d016206a446381c9038615840d38b3902ca05ac0b4857100be086c0f3851b17822d6c4e9859d0072390c05980b5007e07e41518484807f12444648001002615146b38d711b0635f440b864515b6066a01ccb3119ba1e640da886701a602fa017c55308322a7c01c815d005d00e62a985b112ce179a017c03f0aa6106c0178acb00720d142bf8b630ae100e601781c30072106c0208083062d010607080b0807300bc2d889a51c7e00e201fc41b01c200bc2a982a70686208c3d580b104360c5c01cc1590ebd00d627b8516805f00bc2a9851302ba056c0c1402f8aa6297200ac02f0aaa005401a85d902420c242f385971c8100d60208039002a00bc2ec8555007e00d400780ed1c7e0cac3af4039808200bc01a80150bb2155401f800f083200e421780448083005401785d90aaa00fc01a800f00d61b8401cc555082e18f476a8406806b00d47778436806b00bc00a81b904360b8c00a81c90f7e10dc0948038802b00542d888f1166a0e3c2d385a90b3613e409e812905dd005600a80350082049c78986ac808305ac09384c2806b00542ec8555007e01ac25d803500d6167c01cc16b060100d62aa85d9007e1a1403540158aaa00d401c8014807f16d45ae40398bb20bd425d85e70b6a01aa00ac419005e046401a8555007e12e410d81a30bb2105c1fd83f70be2178c57085c3043606940d18019002a06842b880390afd00fe2ec84c100d616545ae40398bb2131c2f884b902be05ac0b485e3060a0c0c2d680d714ae00e401f84690b9e029402084dd0f461eb40e587bc808313743c7403f9c4e07dc0cf810b0f4100e62c384a1030a0b1c0fb80ab036a1ae201ac5550bb200d42f382f305e20bd4262842f086a00fc203841700720e6201fc02f0aaa00d43d785d90bce0bd417882f300f600e600a80ae806b165435640319222281c0bb87dc805f00bc18385550bb2179c18385970be100be01783070d8500be041806a805b1b1c1ca402b9692061a011c5b10581008601e80a90286035a00bc5a70a1a114a008c31500f20554127400f803a005c0e7400d8ea20912005c4a506962f5a004c00b1abe056c6d18d1f0042002422d8da70016357c2f680110145002600680431b4a368c004862d04162dac0078da9095e351c00580dc8013347c0088ceb001223aa010cd1f1b46010c6d2801119d6002401182cd00422802011cd1f1b46118c12d400f80160a32006c01119d6347c04f80431b4a368c204800b1abe00241f5800f1b420fb4654800d162602240af8da8804319fc71888ea801b0044675809f008636942048009006a1d64716812d1b4e) (ReplayFast.packedGroup 6 0x16e02180c4801f010c007801383da07ac525400f85ee003c00580550b6216bc0098179169609ec51285411039004e053805b0086004c530405b85ee010c2d780c1144901465c5840314f5010e00580550b5e16cc0218bc3076e0332021c5b3001601542d783c10772129c5df404180a2025c020400f801601542d885b30b6a088c02d800f03e618f4021405b8446016c04540298052009c596408b8116002c02a808d106e010e0218097812e2f6c52a409787620ee4528408d95162a0c1dc8a2e811707b40fb858f0b2614ac00585b10b5e02745cc405b8116088c04b80cf001601542d885930b1e16bc2d9808d17620efc1dd8a55177e07b4250852b02f2106402d40cf812e2f0a066c4a717ad025e0058055012e0ee41d9808d1771025e04b80c594c2029e0fb8b98812f002c02a83b5076201a42d885930b1e178c2d785b30b6a02345288b2d176a07b42508ee309d214ac5a38aab02ae2c3429081350ea9023600585b308a2086a045c00b00aa16c42c9858f0b5e022c04683b9012e07b4295809d82f2004c512857b1695025e52282291479023659b822916d9022e597822916c900663e7804480170eb42d785b30b6a036405381eb03e207dc005808d0032036c0458a99153a2a545198027012e03dc02b80cf0bfe0adc74a81d3154d006605381f703d6006406c800b011a29042c9858f0b5e038c52a401981b2029c0fb800b011a07ac2c9858f0b5e006457f80e31621024e29080f280330364053800b0bc603dc07e801902a20584547401981b2029c005810301ee025c0fb808d03e207ac1d685af0b6616d43db809315b22aec25280270dd217fc10980190152050c12a8a6b082a2b3c28182bb07c62b5200ccabf012e04b42f185b30b6a0de40a98ab50032027408782e7042a2b0c11b82188127178c2d985b502c206ba046c5e30b6617842da8b1b14c2034c07e8add03a20584046400b83ee16bc3a280df018a2c6c530800b019a04b404940cd8016136432a40a781b216bc5cc80e501ba292c58385e30b6617842da80cd01fa058403e808d814e0232072c5af1732164c2c781ed00122e34071c5210a5603ca06fc5af01bb004c3a240d981b2163c2cb815d087903660f5858f0b2e056c758400b8b5e16cc00540d58bc617842da8a6116362f5c07e80f703a2045c56e40cd819a2b22069c0f703ee2982067c5af0b6616d456e808b151d033652580f7160d032632e82a2818b2cdc0f88b988183290452a852314c902fe459838b039206e4625812281730a1414f87030f9e02d408281a909e6289429687570ab21fca05bc0c5123a123c51240b3808a1f040168e5313c100b6016804e8163058c05b40af86ca3bea056c047144902ae02380e111dd00d61bf8034814b12f40dd81de810f0a0c1804005810e0012051c0871d45028604383da813f021c319409b810e09d2048c48100023b3a047c09b13ea0244498808f14e6265204dc01311221722049c4150171024607089f50e1a1c8c23d89be811f023c0418882811f1c8c57a89be811b0de406d408b80261b1a044c7371399004605a8010810f011c07086b0810b007c3df866e810324345018ea90fb501fe0c4819480fb2a8c55285e6808f004c2e682810e2e011c04186df0faa004c0e6407b8106018a023c7d508d2004c59585c906ca16ec2dc8455016a3adc041804710e500fe6978c6301ee35e2006c0b502f201ec041800d017a030401f8013010e020403f807d17c612641c38c0f02c2022203fc0b500f6020c00680c1002601fc04289db0f3e280a044c1d5036902165128531139a01ec042879f13f102165128531007e05e403e8b25085e071a040c01301022eb4512408180f602d4041800d017a030403f8013010203d4071803f010e276c0428a030112295c73f89f08113280c51289db0b7a28542778083001a0d9426f850908be0a6a042c03f02f22c945f18499031e16742d58431070e224c044890c8103021c0408085031627e2044c1dd11460b42042c9cd0f3e01ea040c179007e021c512807b0a62276c2de818b140611dc040808513e20e044cb862b1199021650189db14ae27c4040c477099238142ea84b1089101fe03d8083001a030401f80bd016a03fc07880fd0026021c5128179010202140448c171a5207bc03f408982f22894044805d0792049452b81dd09ae0aac69985211a4502260bc83c514ae135c1558c18810b05e4512816f010a05840a786610112163452b8169055631542b782b905b9022602e83c9024a295c0ee816905562d7a042c16f04e202140b0814f0cc2133a043c78d0f9102165128c530572310c2908c6681032c945f183871c12004c0ee8a250ade0754312407f9a421484698407d82f2076401f407b84821cd439680738a7a2892038c0c11c4501ae056845480cf13f40f1406390ee2272030c01d0255016e1d6853680ab03844a980130405014e2a982a8809f21bc37d80e11109012e0d68232808b011400988d91181011607088ce80872984020cbc307662ee201fc0130fbd00e619a8ea8805f02f4615402d817a1f02011c725093a1d12000c41b0aa610640008023005a000420c802f0aa609fc16c8a9f069a05ac25f402d8002154c20c8023005a16c42688045153e1ab2016c0410002106411c85530cc9008e2178a428003038420d80b1009e))) (q (q (ReplayFast.packedGroup 6 0x10545398021044a135c3a283810062064400a845519c611a426f802c802b020c012841514e600840188381072200ac2c580150e8a00f40358469044a020c26f80b28043020c0128415072229cc3a28015070200ac2ec8a570a7601340638031032200842cd85c31806228401384170081009e1c08a57085e009c5368469006602a423084c70ae2088420b856309a635146b98d6512320bac72b804480670e040418e930382017420b85690ac6356c6c6803f0a062862013c42f0a1500860418025082a0e042ec804d032229cc018842f14ae005429d8391004e234c20b8021006e142c01940378006078473c8a230ac613ec12381eb1add00ce4ce8a250ad2158c5e38d810126358a010c0030106176429d8021007a32642c2820702d61f82013c083004a10542ec804d14e600c420b8a730106010a012ca73082a009c20b8024804f020c16c804d0bb2135c1128b96804b000c53984150e8a00541c0802b010600942ec8a57085e03442a680b501960184332801f006e26442b6803b0ac605d42a483631b8d009620a8a73002a0e0401584d7044a009401380770066114c5e6859d0b4e077402480670ad1012629384428067105453984d7044a020c0158025004e032c0a6873b01d61662013ca73044a135c01580830702101c2c5852f033a0b6c60185690ac602d450c8e01004e00ca012c3810d6e01e40128598802b000c0158e99082a29cc00a808f0106176c1c0802b009a04641c8858b00d2105c0188745009201445f086030101014640c82cb10150126479871511f9005653980830bb60134536801509320464018804380821f9c0278063107e1e6c3b8404194e629b424c838114ae02d4234842f0086010448683350101010e40c87f510be1d6a020ca7308fe2f844808e77096d00ee05a8a2911b60114455877f0fe100de001888f104228544fc89010f361f245148a7111a100ae53980470ab228640238a73005602d42ae803712ea020c450403781060a8c45040338192018a015c55d14e6105402385590aaa17941c08a5708a6109c2ce85a70b56286401585611cbe158a015c225011e12d451581050dee081471b88b0804b101c1e58ed28027187447b400f8a720152006c1e10b8609a2005c36b08360152004c0af11a5001e1b68054800b2824001c003000a07d400780030796001c0058009008e16bc2d985b50e8a1b1c1a580ff03162c6a005cbd70013011c0028003001207bc0054009800a000c2c9858f13de001c2d885af00820032003c047000a000c00381ef0012002e5a88bd70b26163c2d78bbf0a56004a004c0030796003a003c0030bc616bc2d985b50012001c06d818703160d2a003c5e10016178c00482510b5e16cc003876c801316bc02387450b6216cc01580250066002454c850302d900260018469001e16bc2d985b500de00dc00484eb069500ce0018469001e178c2d985e10b6a07440378037163603e456e402b83aa000a012c00308d2003c2d985b5155601bc01b8b0d01f22b3a003c00b15322a841158006801f009402380050006002c2f185af0b6616d40fa8b4900561b1c01981ef0dae003a012c047000a000c2f185af0b6616d40fa8ee300be2d2401d800f0d8e0564765400f8bc2002c2f182510b6216bc0e88a9915422aac003850304562082004c0050006163c2cb816b03b5001600185930b1e16bc00283cb17322e545c6800f001214ac29080bb1449003e001800517320f1c5c583cb172a16c42d785b30b6a07a4593850301121cdc3a289a315ea223a002c003000a07545c54005973201541d88b8c8007165c0078003000a163c30c400f82d6000a002c00f001617840f08e5a8007003c2d885af0b6601440018055000a2ea41c984190b0e2efc1dc82ae800b2174001c00f0b5e16cc487800f0082010c0078417075a016c0288049001616c42d985b517aa2dfc5d38bbf0132095c207809f0bfe0f345eb81150006015c0028b51004a118c37682b9151d010e1d6805102ce05740218ad917aa2c5c5df80f70c7606dc2ff405b801e010400785af0b66243c5ca4051801e16bc2d98043121e296a021c00f008316bc2d9834b08361e62019c5b30b6a036a014c0470e89009e2988072801f009c511800e804f009c2d885930b1e16bc292839c801f003c0204027801e009c005810c804f009c007800b03c207f2013c00f00a2298459b8027175600a42748bc3008600ca014c029001e2f645d58a61166e009c0058b8304ae02645eb8bc3076e103c05040518052003c2b58425075a002c5308b83166e2eac5ec8bdf0132009c12b84130141010600581fc805329840078bab00a200a4019c00b1706095c04c8bc300820284208856b17bd00a60148a51006628f2028c00f166e2eac5e1815f00872984013800b1706095c2d885e30b66178458d804308122f3c1ff835907ee2a2c1cd81b303a1010e530800b1706026405080a3076e0352007c00f03ce163c2c9852b0b5e011c512856916962d52009c5211449003e0078a4b17322e34009851b0a3a15ac5ce401397162e340058b73013216c42f185b30bc216d40098b5906b22e440df87b700f9004e0058b7301322e2c1fb805115d62e42007c56d00162dcc5258b9d17321ddc2ff8e8f14162e32005c01300b6003c00585b10b26163c2d7852b0af605e2009c0430025) (ReplayFast.packedGroup 6 0x20c026800500d6001c03e8019018629e403f4007800a01f400c80610186037a002c01b000a191c003803b05320192003c005000e02dc02e401b800a040c00d8021126a001c2b9802784ee02ea00dc5f9003600a43c187cf00ed006e02381ad00a1001e00382d9000900660818004800f0014233808c800b001c00c807b0036009c0038019016628a400280788037001c0138019014201ec04c80d9014d006603e8019004e01f400d80d500d621fc044401b804e01ac016808b0106001c002801b008e013402580508037020c013807d006612dc0d48415003500ce040804d0f322dea00dce6d003500b603e8007004e00ca00cc02700e60064016403380d600cc044887f01a900ce049800500a209b4036822f040a0a3c56083191a720c0477c804c804f00cc01b809300fa022c01c805100ba2b0418c804501120c241478026808b024c01c805100ba09b4173822d0352020c02680ff011e011a01cc0030112020c054804c806f020c01b80c900ba020c01b803300a20834026803901260304701403980de017201bc5f9011100ce003808c8037013c033817700b1001e03e8083000e013200ccb050051001e01b8083000e027c05580330059001e03e80d5000e17e400c801b0116155c1b2836f008e14644b580888037006c20b81068033020c00380390bf2011402480010031012602380e300310116041800700720d940d48b35008e0dbc0d688010832025a01cc05109b200841b28039035206b459a80468073009414e4007808a0124003836500a2020c02f804d007201aa003c0490002011c1b78007008a020c35d80750002011c151841901a101d620b80a480bf020c02780a3012e3c7c736804703522cd2024c0450106026c02f80d90139011603e8003010601340228075009229e4057407581060134514808300e901160018083009a011403a8a28808b0114000804701c7106c0034039818600e206fc34b1c4901c6038800c8013002451440c5820a0f3c07640b986ca03ea056c7e5005102a62a88028811f083436c80b908de02b2004c0b50011021670c805c80672bd401440098066002201fc105098e00f2019c0b5008603cc229846906ca0fd41f78135079e028c32d803e8013138c2708008801b0f8c076400980861ec2001c003000b0a3c0048005008e024c035805d060e00cc10286f7001a09da019c00501260214035400d805205cc006400981aa002421c800300650026002806b001201f2019c07d011a0174002806b01260a3c01980ad0db20814042cbf1063203141994075820201f2038c0a907c61a62037c4f30159012603780c300ed00de0388028804f0bec17c810501c6081443e40218232001602e8083009a00843238093004e038c040842d020a383c04580050632099a002c3091502009c0718037008e081402e84f1000a01d2013c5db061201242ae8026809300dc0248047051e0bfc02e820509e201d6578808a8093008418480490316054a024c02100ea039c024808f01be0212010c10d0bb60c24013810b0042022c03f8081021e023c0b5815f05fa08f40a9410f806e011c213804300fa11ac775410d804201fc02e808b07aa3814040410b81c600a403f80f1010211dc26e410984ee152a01bc309006d041e00380468207063416c8329041e177c1a440ff809a01440d680fe82030134061806a81ff0174028822d011103f616c820f08ce15a45cf40bd809a02f403540fb8fb2017207cc1a9158a017207bc0c7011103d605a80f38086113a02dc0ad00b6011a078c07f0992020202bc0010832106c023805701490166027805909c50156239805481df14fc02a408f8982023a076c4c5011d03ae08d808e81d30f7c04740e789aa023a072c129011d038e090808e81bf10d404740dd8bb2023a05bce51016d0246070809080a7038402940db87fa02b206cc02f00510356041804c81a70dac02a40d1814a06b440040cf853a0132066cb2b00b9008e2348e4b0045032e08f808e8193004402640c7902200a2062c173005103060d68935008d00e60bb8038808f011c50c4025808e009205cc047017102de02380b68063011c01840bb808e0472059c0471d1902c60238602815f011c46240a7808e2432052c04710ad028e02387c08143011c3ed409f808e20fa04ec04710d1026e02388048133011c4174097808e2062049c047122102360238a2c8117011c4c04089808e2372040c04713bd01fe0238a0680fb011c4da4079808e236a03bc047117901ce023878480df011c3be406b808e1f72034c0470fcd019e023877080c3011c3d9405f808e1ea202ec0471455016e29a805480af01b402a836b07e901460238832809b011c45040498dde023a021c42f011d010652b808e801b0034199403f897e023a01ecc99011d003618c800c807700ec2ee830f04f209247428c0d052607ec2ec833d11f500ee187803b03e607d41a7815d068d00ee084803b04f201fa01dc5d904460cb419e80b10676079c15b80790476132c07389e9104e09bc0b585990ada15cc1f2809b0816151a017c173005d00de2ed89b680670a3c2ed80a5148d00b6070804711e500463e78a2903520042001c003134900ae00187ae804f000c2f3402591420a1446e4021800629c200ac04714e6020c20a802109ae089400a82d9172e013200ac083004a)) (q (ReplayFast.packedGroup 5 0x3c0068011000e020403f806b00aa2eda003c005008600244e286dd09f213dc00b87670032001a008c00d00a201fc035879b0119003600580eb0016003c00880050012010c01e800d006a17940af8b2080230014004801111ee02d40d482a300990046002800b0086003c00880cb001900460918008801f001400580090716003c43080bf001200141c588610086293c310801d01d20a52007c00b001200140218621002a12a4005800f002200242ac8005071601740218a4f0c42004c00f840709ca0f3c62380e501ae1d9c59e84f509da042200fc009000a002c0218e63149d003e06e8009000a006c18b88628017003c028800b009a007c002800900a60364030400b801e0144046800b0102022c5608319004200ac0164021885a179402e8e0f020a391a00fc42d0012000407880850115003e008800f00a1004600480910009003e005800f0bf20084050400f8af2001400a8009001e036a005c009000a02240058001010203c4029842d10ea01aa005c009126a009a004c01100360014040808b004a00cc03f80310016007c27080510006020c04480090099002e019807f004a01ac00d8005010200bc022800b00a2000c04489cb008600dc020844d016a008c01f8e66806f001400d800b00a2000c044802500d600cc03f80811396010c018802f006e04dc05a8210806f0114008808b004a01ac019807f0036002c02880030112001404089cb00860d9401b8031066604cc174829f01a900de09c80c507e5002e1118025003600cc018806b0022022c022833300162a1a019c02f08360094035801b003e014400180830112031c026401f803e009601b85f9000a00bc008803300fe020c012804d01160a7c05a80b917c500de2fc8005005e00cc03f8083009a126401c8088806701140568080805f00bc019805b008e03bc00d80030076034c01b808c807700440454033802200ea017c05100ba035400880470116034c0f2401f805e0112008c0050102005400f807f00aa004400d806b176e024a00fc01f0106013400d8011000600ca022c01b0125007e0418051003e00a40088005002a011c0d684190b120a8c07780b0803f006c014801100ce027c0348057003d004606a85f90532011c0448025002212cc028403b808e022c06980cc807303d4514403781f2256a019c0f700d500be041802d80d60086014801f82e62f840178062801701ac028808b00da007c00d80930632011c005807f0462081409c810505d6020c0448087019d007e0288047035a035200dc103003605f4211401b803624d400280150129006e0be827701f9006600f80e50019001e0218070800b) (ReplayFast.packedGroup 1 0x1c2020c0148001009a006c0018089000a02f45144005800a002400081ff18390006041801b012600240038001001a00b402840078016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26869 : (runProg 6 (evenMask 217) (s26869,get4 s26869 0) p26869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h79 h84 h91 h99 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5267 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1962 104),Z6742,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3352,(R Z7852 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5395,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6072,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2254,Z6890,Z2254,Z2254⟩,Z3649⟩,⟨⟨Z561,Z5641,Z561,Z561⟩,⟨Z1499,Z6300,Z1499,Z1499⟩,⟨Z2560,Z7142,Z2560,Z2560⟩,(R Z4857 u76 76)⟩,⟨⟨(R Z780 u15 15),(R (R Z5752 u63 63) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1749,Z6524,Z1749,Z1749⟩,⟨(R u57 Z2939 57),(R Z7473 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4979⟩⟩,⟨⟨⟨Z35,Z5301,Z35,Z35⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5866,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),Z6767,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R (R Z5417 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6126,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2289 u107 107),(R Z6939 u99 99),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3868⟩,⟨⟨Z635,(R (R Z5671 u63 63) u127 127),Z635,Z635⟩,⟨(R (R (R Z1578 u15 15) u27 27) u63 63),Z6352,(R (R (R Z1578 u15 15) u27 27) u63 63),(R (R (R Z1578 u15 15) u27 27) u63 63)⟩,⟨Z2623,Z7223,Z2623,Z2623⟩,(R Z4881 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5776,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6572,Z1773,Z1773⟩,⟨(R u121 Z2958 121),(R Z7589 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5351 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z5978,Z1116,Z1116⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6811 u99 99),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3470⟩,⟨⟨Z456,(R Z5552 u107 107),Z456,Z456⟩,⟨(R u91 Z1384 91),Z6184,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2344 u110 110),Z7038,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z4745 u76 76)⟩,⟨⟨Z680,(R Z5698 u117 117),Z680,Z680⟩,⟨Z1643,(R Z6410 u28 28),Z1643,Z1643⟩,⟨Z2680,Z7303,Z2680,Z2680⟩,(R Z4901 u76 76)⟩,⟨⟨(R u84 Z902 84),(R Z5796 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1838,(R Z6644 u99 99),Z1838,Z1838⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7658 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z5040⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5376,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6022 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,(R Z6861 u116 116),Z2206,Z2206⟩,Z3546⟩,⟨⟨(R Z492 u76 76),(R Z5589 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1433,Z6232,Z1433,Z1433⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7078,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4796 u76 76)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5730,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1704 65),Z6460,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z7421 u116 116),Z2825,Z2825⟩,Z4940⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z5821,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6712 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z3204 126),(R Z7763 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5281 u107 107) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1025,Z5854,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6748,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359⟩,⟨⟨(R u7 Z306 7),Z5403,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),Z6092,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,(R Z6894 u99 99),Z2258,Z2258⟩,Z3725⟩,⟨⟨Z606,(R Z5648 u117 117),Z606,Z606⟩,⟨(R u126 Z1536 126),(R Z6312 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7155 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4861 u76 76)⟩,⟨⟨(R u79 Z787 79),(R Z5758 u107 107),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1754,(R Z6536 u28 28),Z1754,Z1754⟩,⟨(R u57 Z2946 57),(R Z7486 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4992⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5307 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6773,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3420⟩,⟨⟨(R u65 Z418 65),(R Z5517 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z6136,Z1331,Z1331⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6961 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z644,(R Z5678 u107 107),Z644,Z644⟩,⟨(R u91 (R u79 Z1585 79) 91),(R Z6364 u28 28),(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7253 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4887 u76 76)⟩,⟨⟨Z864,Z5781,Z864,Z864⟩,⟨Z1790,Z6592,Z1790,Z1790⟩,⟨(R u121 Z2962 121),(R Z7594 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5356,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,Z5988,Z1124,Z1124⟩,⟨Z2171,Z6823,Z2171,Z2171⟩,Z3489⟩,⟨⟨Z472,(R Z5562 u117 117),Z472,Z472⟩,⟨(R u91 Z1389 91),(R Z6194 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2402,(R Z7046 u99 99),Z2402,Z2402⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨Z690,(R Z5702 u117 117),Z690,Z690⟩,⟨(R Z1655 u128 128),Z6420,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2735,Z7337,Z2735,Z2735⟩,Z4924⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,(R Z6652 u99 99),Z1859,Z1859⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7693 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,Z5045⟩⟩,⟨⟨⟨Z247,Z5380,Z247,Z247⟩,⟨Z1184,Z6032,Z1184,Z1184⟩,⟨Z2242,(R Z6866 u99 99),Z2242,Z2242⟩,Z3608⟩,⟨⟨(R Z517 u27 27),(R (R Z5607 u63 63) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1459,Z6248,Z1459,Z1459⟩,⟨(R u104 Z2498 104),(R Z7088 u99 99),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R (R Z4825 u63 63) u76 76) u127 127)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5738,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1723,Z6472,Z1723,Z1723⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7442 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4946⟩,⟨⟨(R u84 Z999 84),Z5829,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6724 u99 99),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3317,(R Z7767 u28 28),Z3317,Z3317⟩,(R (R Z5207 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5288 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5858 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨(R u7 Z335 7),(R (R Z5407 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6104,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2262,Z6900,Z2262,Z2262⟩,Z3752⟩,⟨⟨(R Z621 u15 15),(R (R Z5652 u63 63) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1544 126),(R Z6322 u99 99),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2607 u116 116),(R Z7168 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4866 u76 76)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5764 u117 117),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1758,(R Z6546 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2950 121),Z7508,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5311 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5956,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),(R Z6783 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨(R u65 Z428 65),Z5522,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z6164 u116 116),Z1339,Z1339⟩,⟨Z2313,Z6988,Z2313,Z2313⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z654,(R (R Z5686 u63 63) u127 127),Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6376 u99 99),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2667,(R Z7274 u99 99),Z2667,Z2667⟩,(R Z4892 u76 76)⟩,⟨⟨(R Z885 u20 20),Z5786,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,(R Z6602 u99 99),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5364 u107 107),Z141,Z141⟩,⟨Z1128,Z5998,Z1128,Z1128⟩,⟨Z2186,(R Z6842 u28 28),Z2186,Z2186⟩,Z3501⟩,⟨⟨Z484,Z5575,Z484,Z484⟩,⟨(R u91 Z1393 91),Z6204,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2426 u15 15) u63 63),(R Z7058 u28 28),(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z701 u110 110),(R (R Z5706 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1659,Z6434,Z1659,Z1659⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7358 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4930⟩,⟨⟨Z917,(R (R Z5807 u107 107) u117 117),Z917,Z917⟩,⟨Z1873,(R Z6668 u116 116),Z1873,Z1873⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7739 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z5049⟩⟩,⟨⟨⟨Z269,(R Z5384 u107 107),Z269,Z269⟩,⟨(R Z1203 u20 20),Z6044,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2246,Z6878,Z2246,Z2246⟩,Z3632⟩,⟨⟨Z547,(R (R Z5616 u63 63) u127 127),Z547,Z547⟩,⟨Z1475,Z6264,Z1475,Z1475⟩,⟨(R u57 Z2512 57),(R Z7111 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨Z769,Z5744,Z769,Z769⟩,⟨Z1734,Z6492,Z1734,Z1734⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z7457,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4950⟩,⟨⟨(R u84 Z1007 84),Z5835,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6731,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3321,(R (R Z7801 u99 99) u116 116),Z3321,Z3321⟩,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5862 u63 63) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u104 Z2070 104),Z6761,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R Z5413 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z6114,Z1288,Z1288⟩,⟨Z2279,(R Z6925 u99 99),Z2279,Z2279⟩,Z3823⟩,⟨⟨(R u79 Z628 79),(R Z5663 u107 107),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1553,Z6340,Z1553,Z1553⟩,⟨(R Z2612 u116 116),(R Z7192 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u1 Z823 1),Z5769,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R (R Z6562 u28 28) u116 116),Z1762,Z1762⟩,⟨(R u121 Z2954 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z5006⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5336 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z5968,Z1107,Z1107⟩,⟨Z2136,Z6789,Z2136,Z2136⟩,Z3443⟩,⟨⟨Z446,Z5540,Z446,Z446⟩,⟨(R u91 Z1375 91),Z6176,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2332,(R Z7000 u28 28),Z2332,Z2332⟩,(R Z4739 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5694 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1634,(R Z6396 u116 116),Z1634,Z1634⟩,⟨Z2672,(R Z7288 u116 116),Z2672,Z2672⟩,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z894 84),(R (R Z5792 u107 107) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,(R Z6622 u116 116),Z1828,Z1828⟩,⟨(R u57 Z3020 57),(R Z7641 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z5034⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5372 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),Z6008,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z6847 u28 28),Z2196,Z2196⟩,Z3519⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6218,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2454,(R Z7066 u116 116),Z2454,Z2454⟩,(R Z4792 u76 76)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5715,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1692 65),Z6446,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2815 126),(R Z7393 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4934⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1893,(R Z6702 u116 116),Z1893,Z1893⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5388 u107 107),Z293,Z293⟩,⟨(R u84 Z1219 84),Z6060,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2250,Z6886,Z2250,Z2250⟩,Z3642⟩,⟨⟨Z553,Z5630,Z553,Z553⟩,⟨Z1495,(R Z6288 u116 116),Z1495,Z1495⟩,⟨(R u121 Z2542 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4843 u76 76)⟩,⟨⟨Z775,(R Z5748 u117 117),Z775,Z775⟩,⟨Z1741,Z6504,Z1741,Z1741⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7467,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4971⟩,⟨⟨(R u84 Z1017 84),Z5841,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1953 104),Z6737,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3326,(R (R Z7830 u99 99) u116 116),Z3326,Z3326⟩,Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5268 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5850,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6744,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3353⟩,⟨⟨(R Z298 u69 69),(R (R Z5396 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1235,(R Z6074 u99 99),Z1235,Z1235⟩,⟨Z2255,(R Z6891 u28 28),Z2255,Z2255⟩,Z3651⟩,⟨⟨Z564,Z5645,Z564,Z564⟩,⟨(R u126 Z1530 126),Z6304,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2576,(R Z7143 u116 116),Z2576,Z2576⟩,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z782 u15 15),(R Z5754 u107 107),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1750,(R Z6526 u116 116),Z1750,Z1750⟩,⟨(R u57 Z2940 57),Z7475,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4985⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5302 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5867 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6768,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,Z3412⟩,⟨⟨(R u1 Z398 1),Z5509,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6130 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6942,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z4245⟩,⟨⟨(R u79 Z637 79),(R Z5673 u107 107),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1579 u15 15) u27 27) u63 63),Z6356,(R (R (R Z1579 u15 15) u27 27) u63 63),(R (R (R Z1579 u15 15) u27 27) u63 63)⟩,⟨Z2632,Z7224,Z2632,Z2632⟩,(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z854 65),Z5777,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z6576 u99 99),Z1787,Z1787⟩,⟨(R u121 Z2959 121),(R (R Z7590 u28 28) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z5014⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5980,Z1118,Z1118⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6814,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨Z459,(R (R Z5555 u107 107) u117 117),Z459,Z459⟩,⟨(R u91 Z1385 91),Z6186,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2345 u110 110),Z7042,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z4746 u76 76)⟩,⟨⟨Z683,Z5699,Z683,Z683⟩,⟨Z1644,(R Z6412 u28 28),Z1644,Z1644⟩,⟨Z2683,(R Z7305 u116 116),Z2683,Z2683⟩,(R (R (R Z4902 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z5797 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1839 u40 40) u164 164),(R (R Z6646 u99 99) u116 116),(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7663,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5377,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6024 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6862,Z2207,Z2207⟩,Z3547⟩,⟨⟨Z493,Z5596,Z493,Z493⟩,⟨(R u84 Z1435 84),Z6236,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7079,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4797 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5731 u63 63) u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1706 u99 99),Z6464,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2826,Z7422,Z2826,Z2826⟩,Z4941⟩,⟨⟨(R u91 Z958 91),(R (R Z5822 u63 63) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6713,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3206 126),(R (R Z7764 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5283 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,Z5855,Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z6749,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨(R u7 Z312 7),(R Z5404 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1270 121),(R Z6094 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6897,Z2259,Z2259⟩,Z3727⟩,⟨⟨Z609,(R (R (R Z5649 u63 63) u117 117) u127 127),Z609,Z609⟩,⟨(R u126 Z1539 126),Z6316,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7156 u99 99) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4862 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z5759 u107 107),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1755,(R Z6538 u28 28),Z1755,Z1755⟩,⟨(R u57 Z2947 57),Z7487,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5308 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6775,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R u65 Z421 65),Z5519,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z6138,Z1336,Z1336⟩,⟨(R Z2294 u76 76),Z6967,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6368,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7255 u28 28) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨Z869,(R (R Z5782 u63 63) u127 127),Z869,Z869⟩,⟨Z1791,(R Z6594 u116 116),Z1791,Z1791⟩,⟨(R u121 Z2963 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5361,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R Z5990 u28 28),Z1125,Z1125⟩,⟨Z2177,Z6826,Z2177,Z2177⟩,Z3491⟩,⟨⟨Z473,Z5564,Z473,Z473⟩,⟨(R u91 Z1390 91),(R Z6196 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,Z7049,Z2412,Z2412⟩,(R Z4774 u76 76)⟩,⟨⟨Z692,(R Z5703 u117 117),Z692,Z692⟩,⟨(R Z1656 u128 128),(R Z6422 u99 99),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7349,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4925⟩,⟨⟨Z909,(R (R Z5803 u107 107) u117 117),Z909,Z909⟩,⟨(R u104 Z1862 104),Z6660,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7703 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,(R (R Z5381 u63 63) u127 127),Z265,Z265⟩,⟨Z1196,Z6034,Z1196,Z1196⟩,⟨Z2243,(R (R Z6867 u99 99) u116 116),Z2243,Z2243⟩,Z3609⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5608 u107 107),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1461,Z6252,Z1461,Z1461⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7097 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4826 u76 76)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5739 u117 117),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1724,Z6484,Z1724,Z1724⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z7449 u28 28),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4947⟩,⟨⟨(R u84 Z1001 84),(R (R Z5831 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨Z3318,(R (R Z7768 u28 28) u116 116),Z3318,Z3318⟩,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5290,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z6757 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378⟩,⟨⟨(R u7 Z336 7),Z5409,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6108,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2264,Z6913,Z2264,Z2264⟩,Z3754⟩,⟨⟨(R Z623 u15 15),Z5658,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 Z1545 126),(R Z6324 u99 99),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2608 u116 116),(R Z7170 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨Z811,Z5766,Z811,Z811⟩,⟨Z1759,(R Z6548 u28 28),Z1759,Z1759⟩,⟨(R u121 Z2951 121),Z7518,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z5000⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5312 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5958,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨Z436,Z5525,Z436,Z436⟩,⟨Z1340,Z6168,Z1340,Z1340⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6990 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4734 u76 76)⟩,⟨⟨Z657,Z5691,Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6380,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,(R Z7275 u99 99),Z2668,Z2668⟩,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z5787 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z6604 u99 99),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7630 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5367,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),Z6000,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u110 110),(R Z6844 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3503⟩,⟨⟨Z485,(R (R Z5576 u63 63) u127 127),Z485,Z485⟩,⟨(R u91 Z1421 91),(R Z6208 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2427 u15 15) u63 63),Z7059,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,(R Z4787 u76 76)⟩,⟨⟨(R Z702 u110 110),(R (R Z5707 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1663 1),Z6440,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2809 126),(R (R Z7360 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4931⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z5809 u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1876,Z6672,Z1876,Z1876⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7745 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5385 u107 107),Z270,Z270⟩,⟨(R Z1205 u20 20),Z6048,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2247,(R Z6879 u116 116),Z2247,Z2247⟩,Z3633⟩,⟨⟨Z548,(R Z5623 u107 107),Z548,Z548⟩,⟨Z1478,(R Z6268 u99 99),Z1478,Z1478⟩,⟨(R u57 Z2518 57),Z7124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4839 u76 76)⟩,⟨⟨Z770,Z5745,Z770,Z770⟩,⟨Z1735,(R Z6494 u28 28),Z1735,Z1735⟩,⟨Z2878,Z7460,Z2878,Z2878⟩,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6732,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3322,(R Z7813 u116 116),Z3322,Z3322⟩,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5297 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5863 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u104 Z2073 104),(R Z6762 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3385⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1296,Z6116,Z1296,Z1296⟩,⟨Z2280,Z6928,Z2280,Z2280⟩,Z3824⟩,⟨⟨(R u79 Z629 79),Z5664,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1555,(R Z6342 u116 116),Z1555,Z1555⟩,⟨Z2613,Z7198,Z2613,Z2613⟩,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨(R u65 Z843 65),Z5772,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R (R Z6564 u28 28) u116 116),Z1763,Z1763⟩,⟨(R u121 Z2955 121),(R Z7568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5338,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5972,Z1108,Z1108⟩,⟨Z2151,(R Z6791 u116 116),Z2151,Z2151⟩,Z3445⟩,⟨⟨Z450,Z5544,Z450,Z450⟩,⟨(R u91 Z1377 91),Z6178,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2336,(R Z7007 u116 116),Z2336,Z2336⟩,(R Z4740 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5695,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1637,Z6400,Z1637,Z1637⟩,⟨Z2674,(R Z7297 u28 28),Z2674,Z2674⟩,(R (R Z4898 u76 76) u117 117)⟩,⟨⟨Z897,(R Z5793 u107 107),Z897,Z897⟩,⟨Z1832,Z6628,Z1832,Z1832⟩,⟨(R u57 Z3021 57),(R Z7648 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5373 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),Z6014,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R Z6856 u99 99),Z2198,Z2198⟩,Z3521⟩,⟨⟨(R Z489 u76 76),Z5584,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1427 91),Z6224,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2461,(R Z7072 u28 28),Z2461,Z2461⟩,(R Z4793 u76 76)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5716 u63 63) u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1694 65),Z6448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),Z7410,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4935⟩,⟨⟨(R Z943 u27 27),(R Z5814 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1894,(R Z6704 u116 116),Z1894,Z1894⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7753 u28 28) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z5054⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u84 Z1221 84),(R Z6062 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2251,Z6887,Z2251,Z2251⟩,Z3644⟩,⟨⟨Z555,(R (R Z5631 u63 63) u127 127),Z555,Z555⟩,⟨Z1496,Z6292,Z1496,Z1496⟩,⟨(R u121 Z2547 121),(R Z7133 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4844 u76 76)⟩,⟨⟨Z777,(R (R (R Z5749 u63 63) u117 117) u127 127),Z777,Z777⟩,⟨Z1743,(R Z6508 u99 99),Z1743,Z1743⟩,⟨(R u104 Z2914 104),(R Z7468 u99 99),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4975 u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z5842 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1954 104),(R Z6738 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3327,(R Z7831 u99 99),Z3327,Z3327⟩,(R (R Z5257 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5275,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5851 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u104 Z1966 104),Z6745,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3355⟩,⟨⟨(R u7 Z302 7),Z5401,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),(R Z6076 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6892,Z2256,Z2256⟩,Z3661⟩,⟨⟨Z599,(R (R Z5646 u63 63) u127 127),Z599,Z599⟩,⟨(R u126 Z1533 126),Z6308,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7152 u99 99),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R Z783 u15 15),(R Z5755 u107 107),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1752,(R Z6528 u116 116),Z1752,Z1752⟩,⟨(R u57 Z2941 57),Z7483,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4989⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5305,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5868 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u104 (R (R Z2081 u72 72) u103 103) 104),(R Z6769 u28 28),(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 (R (R Z2081 u72 72) u103 103) 104)⟩,Z3413⟩,⟨⟨(R u1 Z405 1),Z5510,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1322,(R Z6132 u28 28),Z1322,Z1322⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6944 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z4437⟩,⟨⟨(R u79 Z638 79),(R Z5674 u107 107),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 Z1580 91),Z6360,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7241 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4883 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5778 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6580,Z1788,Z1788⟩,⟨(R u121 Z2960 121),(R Z7591 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5015⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5353,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z5982,Z1121,Z1121⟩,⟨Z2164,Z6817,Z2164,Z2164⟩,Z3472⟩,⟨⟨Z462,(R Z5557 u107 107),Z462,Z462⟩,⟨(R u91 Z1387 91),Z6188,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2346 u110 110),(R Z7043 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z4748 u76 76)⟩,⟨⟨Z684,Z5700,Z684,Z684⟩,⟨Z1646,Z6416,Z1646,Z1646⟩,⟨(R Z2688 u20 20),Z7306,(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z904 84),(R (R Z5798 u107 107) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1855 104),(R (R Z6648 u99 99) u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3071,(R Z7672 u99 99),Z3071,Z3071⟩,Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5378 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z6026,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u171 171),(R Z6863 u99 99),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3550⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5597 u63 63) u127 127),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u84 Z1438 84),Z6240,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2485 104),(R Z7080 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R (R (R Z4798 u63 63) u76 76) u127 127)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5734 u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1712,(R Z6466 u99 99),Z1712,Z1712⟩,⟨Z2828,Z7433,Z2828,Z2828⟩,(R Z4943 u107 107)⟩,⟨⟨(R u84 Z997 84),Z5826,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6715,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3208 126),(R Z7765 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z5204 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R (R Z5856 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6753,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨(R u7 Z316 7),Z5405,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),Z6100,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2260,Z6898,Z2260,Z2260⟩,Z3729⟩,⟨⟨Z618,Z5650,Z618,Z618⟩,⟨(R u126 Z1541 126),Z6318,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2596,Z7159,Z2596,Z2596⟩,(R Z4863 u76 76)⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1756,(R (R Z6542 u28 28) u99 99),Z1756,Z1756⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7488 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4994⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5872 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2095 57),Z6776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R (R Z5520 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z6160,Z1337,Z1337⟩,⟨Z2295,Z6978,Z2295,Z2295⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z652,Z5680,Z652,Z652⟩,⟨Z1606,Z6370,Z1606,Z1606⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7265 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4889 u76 76)⟩,⟨⟨Z882,(R Z5784 u117 117),Z882,Z882⟩,⟨Z1818,(R Z6596 u116 116),Z1818,Z1818⟩,⟨(R u121 Z2964 121),(R Z7596 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5362 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R Z5992 u28 28),Z1126,Z1126⟩,⟨(R Z2183 u110 110),(R Z6832 u99 99),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3498⟩,⟨⟨Z476,(R (R Z5565 u63 63) u127 127),Z476,Z476⟩,⟨(R u91 Z1391 91),Z6200,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2423 u15 15),(R Z7051 u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z695,(R (R (R Z5704 u63 63) u117 117) u127 127),Z695,Z695⟩,⟨(R Z1657 u128 128),(R Z6424 u99 99),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7351 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4926⟩,⟨⟨Z910,(R Z5805 u107 107),Z910,Z910⟩,⟨(R (R Z1868 u99 99) u116 116),Z6664,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7728 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R Z5047 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5382 u107 107),Z267,Z267⟩,⟨Z1197,Z6036,Z1197,Z1197⟩,⟨Z2244,(R Z6868 u99 99),Z2244,Z2244⟩,Z3610⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5609,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6256 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z7103,Z2507,Z2507⟩,(R Z4828 u76 76)⟩,⟨⟨(R u79 Z754 79),Z5741,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1726,(R Z6486 u116 116),Z1726,Z1726⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z7451 u28 28) u116 116),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4948 u117 117)⟩,⟨⟨(R u84 Z1002 84),(R Z5833 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z6727,Z1931,Z1931⟩,⟨Z3319,(R Z7797 u99 99),Z3319,Z3319⟩,Z5223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5291 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,Z5860,Z1049,Z1049⟩,⟨(R u104 Z2067 104),Z6758,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3380⟩,⟨⟨(R u7 Z337 7),Z5410,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z6110,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,(R Z6922 u28 28),Z2267,Z2267⟩,Z3756⟩,⟨⟨(R Z625 u15 15),Z5661,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1546 126),Z6328,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u116 116),(R Z7181 u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5767 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R Z6554 u28 28),Z1760,Z1760⟩,⟨(R u121 Z2952 121),(R Z7527 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5331 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5960,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6786 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨Z440,Z5530,Z440,Z440⟩,⟨(R u91 Z1372 91),Z6170,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6997 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4735 u76 76)⟩,⟨⟨Z663,(R (R Z5692 u63 63) u127 127),Z663,Z663⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6392,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2669,Z7280,Z2669,Z2669⟩,(R Z4895 u76 76)⟩,⟨⟨(R u84 Z891 84),(R (R Z5788 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1826,Z6614,Z1826,Z1826⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7631,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5369 u117 117),Z163,Z163⟩,⟨(R u7 Z1135 7),(R Z6002 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u110 110),(R Z6845 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3505⟩,⟨⟨Z486,Z5578,Z486,Z486⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6210,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u79 Z2431 79),(R Z7061 u99 99),(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R Z4789 u76 76)⟩,⟨⟨(R Z703 u110 110),(R Z5708 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),(R Z6442 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2812 126),Z7366,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4932⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z6690,Z1879,Z1879⟩,⟨(R Z3120 u128 128),(R (R Z7746 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z290,(R (R Z5386 u107 107) u117 117),Z290,Z290⟩,⟨Z1206,Z6052,Z1206,Z1206⟩,⟨Z2248,Z6884,Z2248,Z2248⟩,Z3635⟩,⟨⟨Z550,(R (R (R Z5624 u63 63) u107 107) u127 127),Z550,Z550⟩,⟨Z1481,Z6272,Z1481,Z1481⟩,⟨(R u121 Z2535 121),(R Z7126 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z771,(R (R Z5746 u63 63) u127 127),Z771,Z771⟩,⟨Z1736,(R Z6496 u28 28),Z1736,Z1736⟩,⟨Z2885,(R Z7461 u99 99),Z2885,Z2885⟩,Z4967⟩,⟨⟨(R u84 Z1010 84),(R (R Z5837 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6733,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3323,(R Z7827 u99 99),Z3323,Z3323⟩,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5864 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6764,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,Z3386⟩,⟨⟨Z387,Z5415,Z387,Z387⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6118,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,(R Z6936 u28 28),Z2282,Z2282⟩,Z3854⟩,⟨⟨Z631,Z5665,Z631,Z631⟩,⟨(R (R Z1574 u15 15) u27 27),(R Z6344 u116 116),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨Z2619,(R Z7200 u116 116),Z2619,Z2619⟩,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5773 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z6566 u28 28),Z1764,Z1764⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z5010⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,Z5974,Z1112,Z1112⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6807,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨Z452,Z5549,Z452,Z452⟩,⟨(R u91 Z1378 91),Z6180,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2339,(R Z7025 u116 116),Z2339,Z2339⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5696,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z6404,Z1638,Z1638⟩,⟨Z2677,Z7298,Z2677,Z2677⟩,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z899,(R Z5794 u107 107),Z899,Z899⟩,⟨Z1833,(R Z6632 u99 99),Z1833,Z1833⟩,⟨(R u57 Z3032 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z5037⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5374,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),Z6016,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,Z6857,Z2200,Z2200⟩,Z3524⟩,⟨⟨(R Z490 u76 76),(R (R Z5586 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6226 u116 116),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7073,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4794 u76 76)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5723 u107 107),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1695 65),Z6452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),Z7411,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1897,Z6708,Z1897,Z1897⟩,⟨(R u126 Z3197 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5391,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1223,(R Z6064 u28 28),Z1223,Z1223⟩,⟨Z2252,Z6888,Z2252,Z2252⟩,Z3645⟩,⟨⟨Z557,Z5636,Z557,Z557⟩,⟨Z1497,Z6296,Z1497,Z1497⟩,⟨(R u121 Z2548 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4847 u76 76)⟩,⟨⟨Z778,Z5750,Z778,Z778⟩,⟨Z1744,Z6512,Z1744,Z1744⟩,⟨(R u104 Z2920 104),(R Z7470 u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4977⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5846 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1956,Z6739,Z1956,Z1956⟩,⟨Z3328,(R Z7849 u116 116),Z3328,Z3328⟩,(R Z5264 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5276 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1024,(R (R Z5852 u63 63) u127 127),Z1024,Z1024⟩,⟨(R Z1975 u110 110),(R Z6746 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3357⟩,⟨⟨(R u7 Z305 7),(R (R Z5402 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6080,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2257,Z6893,Z2257,Z2257⟩,Z3663⟩,⟨⟨Z605,(R Z5647 u117 117),Z605,Z605⟩,⟨(R u126 Z1535 126),(R Z6310 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7154 u99 99),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4860 u76 76)⟩,⟨⟨Z784,(R Z5756 u107 107),Z784,Z784⟩,⟨Z1753,Z6532,Z1753,Z1753⟩,⟨(R u57 Z2945 57),(R Z7484 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5306 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z5869 u117 117),Z1079,Z1079⟩,⟨Z2083,(R Z6772 u99 99),Z2083,Z2083⟩,Z3415⟩,⟨⟨(R u65 Z415 65),Z5513,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,Z6134,Z1325,Z1325⟩,⟨(R (R Z2292 u76 76) u107 107),Z6955,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z4457⟩,⟨⟨(R u79 Z641 79),(R Z5675 u107 107),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1582 79),(R Z6362 u28 28),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2661 u116 116),Z7244,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4884 u76 76)⟩,⟨⟨Z859,Z5780,Z859,Z859⟩,⟨Z1789,Z6586,Z1789,Z1789⟩,⟨(R u121 Z2961 121),(R Z7593 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5018⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5354 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,Z5984,Z1123,Z1123⟩,⟨Z2166,Z6818,Z2166,Z2166⟩,Z3488⟩,⟨⟨Z465,(R (R (R Z5558 u63 63) u107 107) u127 127),Z465,Z465⟩,⟨(R u91 Z1388 91),Z6192,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z7044,Z2401,Z2401⟩,(R Z4749 u76 76)⟩,⟨⟨Z689,(R (R Z5701 u63 63) u127 127),Z689,Z689⟩,⟨(R Z1654 u128 128),Z6418,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,(R Z7322 u28 28),Z2731,Z2731⟩,Z4921⟩,⟨⟨(R u84 Z905 84),(R Z5800 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1857 104),(R Z6650 u99 99),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7687 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5379,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z6028,Z1182,Z1182⟩,⟨(R Z2212 u171 171),(R Z6865 u99 99),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3606⟩,⟨⟨(R Z515 u15 15),Z5606,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,Z6244,Z1447,Z1447⟩,⟨(R u104 Z2489 104),(R Z7085 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z4824 u76 76)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5737 u63 63) u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1718,(R Z6468 u99 99),Z1718,Z1718⟩,⟨(R Z2850 u63 63),Z7440,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4945⟩,⟨⟨(R u84 Z998 84),(R (R Z5827 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6716,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R Z7766 u28 28) u116 116),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5286,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5857 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z6754 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5406,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6102,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2261,(R Z6899 u116 116),Z2261,Z2261⟩,Z3750⟩,⟨⟨(R Z620 u15 15),(R (R Z5651 u63 63) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1542 126),Z6320,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2605,(R Z7161 u116 116),Z2605,Z2605⟩,(R Z4865 u76 76)⟩,⟨⟨Z800,Z5761,Z800,Z800⟩,⟨Z1757,(R (R Z6544 u28 28) u99 99),Z1757,Z1757⟩,⟨(R u121 Z2949 121),(R Z7491 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4995⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5954,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),(R Z6777 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),Z5521,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z6162 u116 116),Z1338,Z1338⟩,⟨Z2310,(R Z6980 u116 116),Z2310,Z2310⟩,(R (R (R Z4617 u63 63) u107 107) u127 127)⟩,⟨⟨Z653,Z5685,Z653,Z653⟩,⟨Z1614,(R Z6374 u99 99),Z1614,Z1614⟩,⟨(R Z2665 u99 99),Z7271,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4891 u76 76)⟩,⟨⟨Z884,(R (R (R Z5785 u63 63) u117 117) u127 127),Z884,Z884⟩,⟨Z1820,Z6600,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7615 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5363,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,Z5996,Z1127,Z1127⟩,⟨(R Z2185 u110 110),Z6833,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3500⟩,⟨⟨Z483,Z5570,Z483,Z483⟩,⟨(R u91 Z1392 91),Z6202,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2425 u15 15) u63 63),Z7053,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,(R Z4782 u76 76)⟩,⟨⟨(R Z700 u110 110),Z5705,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1658 u128 128),Z6428,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7355 u28 28) u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4927⟩,⟨⟨Z915,(R (R (R Z5806 u63 63) u107 107) u127 127),Z915,Z915⟩,⟨Z1871,(R Z6666 u116 116),Z1871,Z1871⟩,⟨Z3107,(R Z7737 u28 28),Z3107,Z3107⟩,Z5048⟩⟩,⟨⟨⟨Z268,(R Z5383 u107 107),Z268,Z268⟩,⟨Z1198,Z6040,Z1198,Z1198⟩,⟨Z2245,Z6871,Z2245,Z2245⟩,Z3613⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5615,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6260,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),(R Z7108 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z758,(R (R Z5742 u63 63) u127 127),Z758,Z758⟩,⟨Z1729,(R Z6488 u116 116),Z1729,Z1729⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7452 u28 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4949⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6729 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3320,(R Z7799 u99 99),Z3320,Z3320⟩,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5294 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R (R Z5861 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u104 Z2068 104),Z6760,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R (R Z5411 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z6112,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2268,Z6923,Z2268,Z2268⟩,Z3795⟩,⟨⟨(R u79 Z626 79),(R (R Z5662 u63 63) u127 127),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1547,Z6334,Z1547,Z1547⟩,⟨Z2611,Z7184,Z2611,Z2611⟩,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u1 Z817 1),Z5768,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z6560 u28 28),Z1761,Z1761⟩,⟨(R u121 Z2953 121),(R Z7528 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z5002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5334,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5964,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨Z443,(R Z5538 u117 117),Z443,Z443⟩,⟨(R u91 Z1373 91),Z6172,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6999 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4737 u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5693,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1633,(R Z6394 u116 116),Z1633,Z1633⟩,⟨Z2671,Z7287,Z2671,Z2671⟩,(R Z4896 u76 76)⟩,⟨⟨(R u84 Z892 84),(R Z5789 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,Z6620,Z1827,Z1827⟩,⟨Z3018,Z7639,Z3018,Z3018⟩,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5371,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R Z6004 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R (R Z6846 u28 28) u116 116),Z2194,Z2194⟩,Z3506⟩,⟨⟨(R Z487 u76 76),(R (R Z5580 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1424 91),Z6212,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z7064,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,(R (R Z4790 u76 76) u107 107)⟩,⟨⟨(R Z704 u110 110),Z5712,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1672 1),(R Z6444 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),Z7392,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4933 u117 117)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z5812 u107 107) u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1885,(R Z6694 u116 116),Z1885,Z1885⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7751 u28 28) u99 99),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5387 u107 107),Z291,Z291⟩,⟨(R Z1207 u20 20),Z6056,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2249,Z6885,Z2249,Z2249⟩,Z3641⟩,⟨⟨Z551,(R Z5628 u117 117),Z551,Z551⟩,⟨Z1487,Z6284,Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z7128 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4842 u76 76)⟩,⟨⟨Z774,(R Z5747 u117 117),Z774,Z774⟩,⟨Z1740,Z6500,Z1740,Z1740⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7466 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4968⟩,⟨⟨(R u84 Z1013 84),(R Z5839 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1951 104),Z6736,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3325,(R (R Z7828 u99 99) u116 116),Z3325,Z3325⟩,(R (R Z5246 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5299 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6765,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,Z3388⟩,⟨⟨(R u1 Z389 1),(R (R Z5416 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6124,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2285,Z6937,Z2285,Z2285⟩,Z3866⟩,⟨⟨Z632,Z5670,Z632,Z632⟩,⟨(R (R Z1577 u15 15) u63 63),Z6348,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2620,(R Z7217 u28 28),Z2620,Z2620⟩,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5774,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,(R Z6568 u28 28),Z1770,Z1770⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5976,Z1114,Z1114⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6808 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨Z453,(R Z5551 u107 107),Z453,Z453⟩,⟨(R u91 Z1379 91),Z6182,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2342 u110 110),Z7031,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z4743 u76 76)⟩,⟨⟨Z679,(R (R Z5697 u63 63) u127 127),Z679,Z679⟩,⟨Z1640,Z6408,Z1640,Z1640⟩,⟨Z2678,(R Z7300 u99 99),Z2678,Z2678⟩,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R Z6638 u99 99),Z1834,Z1834⟩,⟨(R u121 Z3046 121),(R Z7651 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5375,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u7 Z1145 7),Z6020,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2202,Z6859,Z2202,Z2202⟩,Z3545⟩,⟨⟨Z491,Z5588,Z491,Z491⟩,⟨(R u84 Z1431 84),(R Z6228 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7075 u99 99),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1703 65),(R Z6456 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2821 u117 117),(R Z7413 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4939⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,(R Z6710 u116 116),Z1902,Z1902⟩,⟨(R u126 Z3199 126),(R Z7758 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z5196⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5393 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u84 Z1226 84),Z6068,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2253,Z6889,Z2253,Z2253⟩,Z3647⟩,⟨⟨Z559,(R (R Z5637 u63 63) u127 127),Z559,Z559⟩,⟨Z1498,Z6298,Z1498,Z1498⟩,⟨(R Z2556 u117 117),(R Z7138 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z779 u15 15),(R (R Z5751 u63 63) u127 127),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1746,Z6518,Z1746,Z1746⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7472 u99 99) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5848 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1957,(R Z6741 u99 99),Z1957,Z1957⟩,⟨Z3351,(R Z7851 u116 116),Z3351,Z3351⟩,Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26869 ok26869)
