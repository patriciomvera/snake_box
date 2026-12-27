import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 1080963973643943990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 1103503967650562116) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967062686) (lf 909828290536620064) (lf 14967062686) (lf 14967062686))) (node (node (lf 614411) (lf 12482723851) (lf 614411) (lf 614411)) (node (lf 8412526040113556504708) (lf 136352327729216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021443) (lf 7969741112153366380552) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071983720075411622) (lf 8781623053369664536624) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013723795) (lf 9150359765465805717532) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 125358553464916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167988804) (lf 7231817308207136849932) (lf 5167988804) (lf 5167988804)) (lf 64877763379250)) (node (node (lf 972878685320429704) (lf 1080958476085805100) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1482805) (lf 134702523580428) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 7969876226739257507860) (lf 52232775720983) (lf 52232775720983)) (lf 3260681))) (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 15100813471) (lf 1008908577555415098) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405487) (lf 6493884492663606050824) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101304993) (lf 999900283352629284) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828891648401540) (lf 1026932874287022156) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486322024707295297670) (lf 125351037157448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 101164197412872) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960171) (lf 972888582535184458) (lf 16040960171) (lf 16040960171))) (node (node (lf 14295408787) (lf 954848888547246108) (lf 14295408787) (lf 14295408787)) (node (lf 16040468655) (lf 16107044950) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 828753600296828940) (lf 130305886822541) (lf 130305886822541)) (lf 2023543)) (node (node (lf 120409073901723) (lf 1008905279020531764) (lf 120409073901723) (lf 120409073901723)) (node (lf 531458844581576726) (lf 1103500666028621846) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 12691792317210438565960) (lf 7305658333195195957270) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3227925))) (node (node (node (lf 4630683653) (lf 1026906486007955484) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 8412697184591615311930) (lf 3422871587) (lf 3422871587)) (node (lf 4362469408) (lf 5903633718300100444168) (lf 4362469408) (lf 4362469408)) (node (lf 1859747) (lf 999900283486847014) (lf 1859747) (lf 1859747))) (node (node (lf 1433745) (lf 131948912230411) (lf 1433745) (lf 1433745)) (node (lf 101166882259080) (lf 15435874376) (lf 101166882259080) (lf 101166882259080)) (node (lf 98531217821732469624815622) (lf 8191246156226359771144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 7969885260326791331908) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256632915856606773254) (lf 10469687324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702701) (lf 8855473108646722584676) (lf 11879702701) (lf 11879702701)) (node (lf 16107962512) (lf 101164465848332) (lf 16107962512) (lf 16107962512)) (lf 136905775325369)) (node (node (lf 88521223397525) (lf 1116991671688151092) (lf 88521223397525) (lf 88521223397525)) (node (lf 7010591510958326464662) (lf 1103500666968145956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 891795196571336726) (lf 121510733373595) (lf 121510733373595)) (lf 3277089))) (node (node (node (lf 319495) (lf 98961818288139) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 7822338327135587500096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 7010483398720960593928) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 909828291207708714) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456905) (lf 15033171979) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 126457528238156) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 828743704692031500) (lf 57730333745161) (lf 57730333745161)) (lf 62129789796400)) (node (node (lf 14563860617) (lf 100067101294636) (lf 14563860617) (lf 14563860617)) (node (lf 1466419) (lf 1103475376321282056) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1071933684510949388) (lf 48933972254741) (lf 48933972254741)) (lf 17249018049)) (node (node (lf 2080595991) (lf 100061330079798) (lf 2080595991) (lf 2080595991)) (node (lf 12953526453) (lf 1103489672657010736) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 7969849208440028119066) (lf 15101304989) (lf 15101304989)) (lf 3162431)))) (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 9150593966940080570422) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466155454618) (lf 1103503967784779846) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332622901280) (lf 7305766425083811184672) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 81000833945388945089052676) (lf 12885426187) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144907794593103878) (lf 1117004865827602504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 828759097586614280) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 972881985465417790) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 9150395794262824747036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (node (lf 13758980293) (lf 693631315408535564) (lf 13758980293) (lf 13758980293)) (lf 2007219)) (node (node (lf 50031738740763) (lf 9150593961442522431532) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 134699570495500) (lf 99517816152213) (lf 99517816152213)) (node (lf 4353827965996922093590) (lf 891794097059708948) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3195149))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 15100813469) (lf 1116994970222919738) (lf 15100813469) (lf 15100813469)) (node (lf 105015911309487) (lf 7453115184498247565320) (lf 105015911309487) (lf 105015911309487)) (node (lf 9445746397716005191840) (lf 7969885242734605287460) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385041) (lf 116554004594699) (lf 385041) (lf 385041)) (node (lf 12416589991) (lf 704584) (lf 12416589991) (lf 12416589991)) (node (lf 1026937276495052932) (lf 7969849198544423469064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040681643) (lf 122058139566174) (lf 16040681643) (lf 16040681643))) (node (node (lf 10537312389) (lf 1035913683047874588) (lf 10537312389) (lf 10537312389)) (node (lf 12819226791) (lf 9150612001129799385178) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 747674510937079820) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 981886983952629915) (lf 12080185396) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107957911) (lf 1103490770692259866) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 7231916392896497319958) (lf 136904298930389) (lf 136904298930389)) (lf 3211543))) (node (node (node (lf 11074084997) (lf 810742494416699403) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 7305586267904576503816) (lf 141300197744817) (lf 141300197744817)) (node (lf 57181383442500) (lf 855775195645329446) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 95668115996806) (lf 1106006) (lf 95668115996806) (lf 95668115996806)) (node (lf 90067113590792198824411146) (lf 954875276960628812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 126457193447558) (lf 909801898499457032) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 972885278631592004) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 8486529180390187106332) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 131956697071716) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933443) (lf 855760901994168332) (lf 5704933443) (lf 5704933443)) (lf 9445854497302812229816)) (node (node (lf 88521223348365) (lf 9150593965840568942644) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651826838) (lf 1103489671985922086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 828750302701420570) (lf 120410684874907) (lf 120410684874907)) (lf 3227943))) (node (node (node (lf 1368199) (lf 1116991671687872523) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 116561118134336) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 8191075019440519381000) (lf 13624713411) (lf 13624713411)) (node (lf 4353927054535982596166) (lf 891813893100847152) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1450129) (lf 1117018060974129252) (lf 1450129) (lf 1450129)) (node (lf 26391299309580) (lf 1008922871206690900) (lf 26391299309580) (lf 26391299309580)) (node (lf 50032947060803) (lf 7453151215494289850380) (lf 50032947060803) (lf 50032947060803)) (lf 17248952559)) (node (node (lf 14563942549) (lf 9150449846254446313516) (lf 14563942549) (lf 14563942549)) (node (lf 3557187603) (lf 1103489669972656136) (lf 3557187603) (lf 3557187603)) (node (lf 48384216432660) (lf 828750302298767380) (lf 48384216432660) (lf 48384216432660)) (lf 1157561459784024256)) (node (node (lf 6375596055) (lf 7822338321638029361206) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 134701986414640) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 7969885237237047148570) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 10625756967207516225564) (lf 125356540198966) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356244535) (lf 134704670769240) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321437) (lf 7305793446681575456800) (lf 15101321437) (lf 15101321437))) (node (node (lf 112710479126669) (lf 9060401224) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419427) (lf 1008922871206674504) (lf 11745419427) (lf 11745419427)) (node (lf 97926681115941660810297348) (lf 7969786148149640167432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 972885284000301124) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 1026943867054456918) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849541) (lf 7010483400919983849484) (lf 121509793849541) (lf 121509793849541)) (lf 1859795)) (node (node (lf 87421711769747) (lf 9150620983040286703660) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002839869819446395028) (lf 1103489670777962516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 6493947550754970746902) (lf 66526426882133) (lf 66526426882133)) (lf 3162383))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 872488965) (lf 872488965)) (node (lf 12953329809) (lf 8265060181606887161914) (lf 12953329809) (lf 12953329809)) (node (lf 864796144299327646) (lf 5534689829625983565832) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504023779) (lf 828759099599880230) (lf 15504023779) (lf 15504023779))) (node (node (lf 647179) (lf 1117009263874179083) (lf 647179) (lf 647179)) (node (lf 11879620745) (lf 1117015860944044104) (lf 11879620745) (lf 11879620745)) (node (lf 47833655337027) (lf 7305793433487435923464) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857723052202) (lf 7969876249829001691198) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14295408773) (lf 8855355975473992138780) (lf 14295408773) (lf 14295408773)) (node (lf 35737416622125) (lf 136354072559706) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079629) (lf 7453250294686092181516) (lf 16175079629) (lf 16175079629)) (lf 16712130743)) (node (node (lf 18143888236565) (lf 9150503893848021368884) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669479) (lf 1103489671583268896) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007636) (lf 8781442895090918227990) (lf 136354476007636) (lf 136354476007636)) (lf 3326231))) (node (node (node (lf 13221601413) (lf 819754097288069172) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 9150666026733141884986) (lf 15235113123) (lf 15235113123)) (node (lf 141300197695649) (lf 5903651732698609958920) (lf 141300197695649) (lf 141300197695649)) (node (lf 125909316706469) (lf 7969885243834116915238) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288473613) (lf 1117012563415990362) (lf 3288473613) (lf 3288473613)) (node (lf 102815948431523) (lf 116561923440716) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259987013) (lf 1071931485487693832) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 8191327255104513048646) (lf 16175194343) (lf 16175194343))) (node (node (lf 819742003734659206) (lf 126454307012636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766673) (lf 136354877866086) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 7453376395475658784780) (lf 14295916739) (lf 14295916739)) (lf 2105581)) (node (node (lf 990879889489084556) (lf 126455917625396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 136901614297269) (lf 134701315325990) (lf 136901614297269) (lf 136901614297269)) (node (lf 990912328639266970) (lf 7969714100451206758426) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411))) (node (node (node (lf 9740205138888510980100) (lf 954863185621057590) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 119859653066816) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 7305649318299359805448) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 101166881767472) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422724115) (lf 15435874315) (lf 3422724115) (lf 3422724115)) (node (lf 97318390292621) (lf 14227783764) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 8781316788803793485836) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17248952497)) (node (node (lf 12416458889) (lf 1035922479140896812) (lf 12416458889) (lf 12416458889)) (node (lf 12148170915) (lf 1103503963624030216) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 828759098391920660) (lf 119311307415701) (lf 119311307415701)) (lf 3227907)) (node (node (lf 12819112095) (lf 8855355989767643299894) (lf 12819112095) (lf 12819112095)) (node (lf 2039993) (lf 134704671424600) (lf 2039993) (lf 2039993)) (node (lf 53332690001999) (lf 7305658338692754096160) (lf 53332690001999) (lf 53332690001999)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 864793387868880954) (lf 10805829789) (lf 10805829789)) (node (lf 96111964126363120197550110) (lf 5534653800828964536328) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821471) (lf 972865487422292000) (lf 17248821471) (lf 17248821471))) (node (node (lf 112711552835717) (lf 125353386082376) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503581351) (lf 1117009263874179144) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182403) (lf 891813890416492552) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 972886383511928902) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981059645083369476) (lf 9150422815860589019164) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7449600047) (lf 1117018059967332438) (lf 7449600047) (lf 7449600047)) (node (lf 13758931085) (lf 8191075021639542636556) (lf 13758931085) (lf 13758931085)) (lf 2040053)) (node (node (lf 120407060603027) (lf 9150404814656219037748) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 1103478675795738646) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 7305631311597431685142) (lf 53332287332425) (lf 53332287332425)) (lf 3293455))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 7305577260705321746440) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 882806693175001126) (lf 1892579) (lf 1892579))) (node (node (lf 647215) (lf 123151745466379) (lf 647215) (lf 647215)) (node (lf 101166882275492) (lf 1117018059967332424) (lf 101166882275492) (lf 101166882275492)) (node (lf 56630687883331) (lf 882780300735184904) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941709) (lf 8781541996272953114686) (lf 1941709) (lf 1941709))) (node (node (lf 117110136348821) (lf 8855392004271011168284) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446929) (lf 126458870415456) (lf 62126769446929) (lf 62126769446929)) (node (lf 16107962572) (lf 891813890684928012) (lf 16107962572) (lf 16107962572)) (lf 66528373178456)) (node (node (lf 17594132414484) (lf 8855392017465150701620) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015642742935) (lf 1103475378200330276) (lf 105015642742935) (lf 105015642742935)) (node (lf 51683154083866) (lf 7969876227838769135638) (lf 51683154083866) (lf 51683154083866)) (lf 3277083))) (node (node (node (lf 7231862348606289805445) (lf 98965106786356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357404707) (lf 981890277923422272) (lf 55528357404707) (lf 55528357404707)) (node (lf 1153027620231119008) (lf 6125039683181291503624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099004218327990436) (lf 8781623047872106397734) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9731940489) (lf 1080987063388209163) (lf 9731940489) (lf 9731940489)) (node (lf 12550758563) (lf 123158993305676) (lf 12550758563) (lf 12550758563)) (node (lf 57729259986953) (lf 6051198665889813790732) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436235950) (lf 972888577166475338) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10805764233) (lf 9150395803058917769260) (lf 10805764233) (lf 10805764233)) (node (lf 16174817457) (lf 1103464381204840456) (lf 16174817457) (lf 16174817457)) (node (lf 981901281160872082) (lf 7969903243938975268876) (lf 981901281160872082) (lf 981901281160872082)) (lf 1941725)) (node (node (lf 2214846491) (lf 837769591081353270) (lf 2214846491) (lf 2214846491)) (node (lf 1515703) (lf 1103489672254357546) (lf 1515703) (lf 1515703)) (node (lf 14832853197) (lf 7969786158045244817434) (lf 14832853197) (lf 14832853197)) (lf 3211569))) (node (node (node (lf 1187977) (lf 12214255627) (lf 1187977) (lf 1187977)) (node (lf 99517413499013) (lf 9150611986836148224064) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 828753600028393480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 7969885249331675054128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504387) (lf 6272586616372495335436) (lf 14698504387) (lf 14698504387)) (lf 974899)) (node (node (lf 828750302433935496) (lf 112161729380396) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12282388627) (lf 1103469879031496716) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 101165002719252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163)) (node (node (lf 14966579355) (lf 8486457137089800208438) (lf 14966579355) (lf 14966579355)) (node (lf 34088820293658) (lf 134702925938750) (lf 34088820293658) (lf 34088820293658)) (node (lf 15034212570) (lf 765699904562872352) (lf 15034212570) (lf 15034212570)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 12214517814) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 134703328591940) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 972878685319921696) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 105562176667712) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 981896874993221704) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 747672311913824264) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 882809992917844030) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161207443) (lf 810733699665920028) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693858444) (lf 9150621005030519259220) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5167988748) (lf 7305604284502109274124) (lf 5167988748) (lf 5167988748)) (lf 2023669)) (node (node (lf 972878685320413320) (lf 1116987273641639980) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 3557179428) (lf 1103489670241091596) (lf 3557179428) (lf 3557179428)) (node (lf 48934106488855) (lf 882786897804951572) (lf 48934106488855) (lf 48934106488855)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3162487) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 1026922976333332538) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405471) (lf 828739306377019400) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248821465) (lf 101166076461092) (lf 17248821465) (lf 17248821465))) (node (node (lf 918828892453732493) (lf 1080976069815566412) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879637157) (lf 126450683002952) (lf 11879637157) (lf 11879637157)) (node (lf 1026937276964839618) (lf 1071957875511640072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906463915) (lf 111063023288394) (lf 15906463915) (lf 15906463915))) (node (node (lf 99516339626131) (lf 85767678918684) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 16643981398) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 7231871351402665394188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147495)) (node (node (lf 120409073868947) (lf 1026919677798449204) (lf 120409073868947) (lf 120409073868947)) (node (lf 531454995955236886) (lf 134700241584150) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 12691900403601495457864) (lf 747680008495218710) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 9150566947541339553850) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 6124994647185017716744) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 101166210678822) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 136347495612423) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 1117024657037197384) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 891787499989942280) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 891820485338775620) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777031044682629126) (lf 119857237147676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849709) (lf 9150621013826612281444) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 7231979437793722482700) (lf 1728595) (lf 1728595)) (lf 141303956054201)) (node (node (lf 88521223397517) (lf 12080300084) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651925158) (lf 1103503965503078436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 972859989864153110) (lf 122610245066955) (lf 122610245066955)) (lf 3195173))) (node (node (node (lf 581639) (lf 1026919677798285323) (lf 581639) (lf 581639)) (node (lf 10773348927598900822020) (lf 9150503900445091135552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5033730115) (lf 7231844327605877866504) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 7969849217236121141290) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187977) (lf 1035953267681312868) (lf 1187977) (lf 1187977)) (node (lf 24741897609229) (lf 9150666036628746534988) (lf 24741897609229) (lf 24741897609229)) (node (lf 468422744657674308) (lf 7010429357724455305228) (lf 468422744657674308) (lf 468422744657674308)) (lf 7584202800)) (node (node (lf 14564139159) (lf 8264979109117012951084) (lf 14564139159) (lf 14564139159)) (node (lf 3691421747) (lf 1103478674856214536) (lf 3691421747) (lf 3691421747)) (node (lf 48384216547396) (lf 828747003763834900) (lf 48384216547396) (lf 48384216547396)) (lf 17248952545)) (node (node (lf 4228112411) (lf 1008906378532159542) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184565) (lf 1103490772168654896) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832804045) (lf 8191210137324945391642) (lf 14832804045) (lf 14832804045)) (lf 3244351)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (node (lf 104466155389082) (lf 134703462809670) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510329888) (lf 7969849211738563002400) (lf 6510329888) (lf 6510329888))) (node (node (lf 81000834017446539126980612) (lf 112159246352456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912192639614982) (lf 13690830920) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042021381) (lf 7231916385199915925512) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 999903583229689918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 7084369465202851627036) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (node (lf 14832738507) (lf 8781343810401557757964) (lf 14832738507) (lf 14832738507)) (lf 2023651)) (node (node (lf 85231410240267290920763402) (lf 123156845821996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101716973625493) (lf 1103472078591655956) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 972858890352525332) (lf 1777753) (lf 1777753)) (lf 3244301))) (node (node (node (lf 1597603) (lf 112159246352395) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 12482838586) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015911309471) (lf 7969624018563054534664) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 891802893152731172) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 1008922873824018516) (lf 647185) (lf 647185)) (node (lf 11879637129) (lf 1008926169741606984) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 8191210127429340741640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15235375275) (lf 1071978769453793374) (lf 15235375275) (lf 15235375275))) (node (node (lf 12147990677) (lf 1116978477548503068) (lf 12147990677) (lf 12147990677)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 8781397853597086302220) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 981886983818403986) (lf 7822338320538517733428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091751) (lf 134700510019610) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 7305703369191469744150) (lf 15101272277) (lf 15101272277)) (lf 3227927))) (node (node (node (lf 13221568645) (lf 918828887084204043) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 9150611983537613340730) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 7969669054559328321544) (lf 141300197744801) (lf 141300197744801)) (node (lf 57181383442468) (lf 7305793449980110340134) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1187857) (lf 704523) (lf 1187857) (lf 1187857)) (node (lf 10994466657705893576714) (lf 8486457149184428113996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15436669062) (lf 8191327221019652587528) (lf 15436669062) (lf 15436669062)) (node (lf 1648379043718676526) (lf 999906876395864132) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 12282159251) (lf 9150611967044938924060) (lf 12282159251) (lf 12282159251)) (node (lf 12953460909) (lf 136354743648356) (lf 12953460909) (lf 12953460909)) (node (lf 5704933395) (lf 7305793435686459179020) (lf 5704933395) (lf 5704933395)) (lf 1121531563521802424)) (node (node (lf 121506840682637) (lf 123157382692916) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288719541) (lf 1103490771497566246) (lf 106115288719541) (lf 106115288719541)) (node (lf 999920078253867210) (lf 7010483408616565243930) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711))) (node (node (node (lf 1630343) (lf 12080021515) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 1080969471202082880) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 720650714149552136) (lf 14161584323) (lf 14161584323)) (node (lf 4058752127208773959718) (lf 909828291610361904) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 1204243) (lf 15301640203) (lf 1204243) (lf 1204243)) (node (lf 24741830492172) (lf 1026937269984608340) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 7969660049559096819724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 141303419363505)) (node (node (lf 12416360585) (lf 954857684640268332) (lf 12416360585) (lf 12416360585)) (node (lf 3959873587) (lf 1103490769484300296) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 7010483405318030360596) (lf 119311307530437) (lf 119311307530437)) (lf 3162371)) (node (node (lf 6375858207) (lf 918834385313693750) (lf 6375858207) (lf 6375858207)) (node (lf 1581241) (lf 134702926594110) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 7305649331493499338784) (lf 1826911) (lf 1826911)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820304) (lf 126456051843126) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244527) (lf 134705073422430) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321433) (lf 882793494874718240) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552868493) (lf 119855827861576) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282290339) (lf 1026937269984591944) (lf 12282290339) (lf 12282290339)) (node (lf 97926681115943860034904068) (lf 792708308187611144) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 999906881764573252) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801122309) (lf 8264979100320919928860) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449468971) (lf 1117015860944044118) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 7231844329804901122060) (lf 112713566560397) (lf 112713566560397)) (lf 1859763)) (node (node (lf 102815008792731) (lf 126455380754476) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098977826827436180) (lf 1103490770289606676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348809) (lf 828747003898052630) (lf 53332287348809) (lf 53332287348809)) (lf 3211535))) (node (node (node (lf 1409359877) (lf 819740903148535836) (lf 1409359877) (lf 1409359877)) (node (lf 15101075617) (lf 8412634134196832010298) (lf 15101075617) (lf 15101075617)) (node (lf 864796144299262110) (lf 5903624711100845686792) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876195) (lf 7969786164642314584102) (lf 1876195) (lf 1876195))) (node (node (lf 385031) (lf 14227767307) (lf 385031) (lf 385031)) (node (lf 12416491657) (lf 15033172040) (lf 12416491657) (lf 12416491657)) (node (lf 56629748359235) (lf 7453367386077380771848) (lf 56629748359235) (lf 56629748359235)) (node (lf 129757540335786) (lf 882809987549134910) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14295670933) (lf 112160655638556) (lf 14295670933) (lf 14295670933)) (node (lf 62126769446959) (lf 8486529217773582450784) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101173905) (lf 765688909446594572) (lf 15101173905) (lf 15101173905)) (lf 16577781943)) (node (node (lf 18143888236557) (lf 112162266251316) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802102669463) (lf 1103490771094913056) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 999900282413105174) (lf 1794139) (lf 1794139)) (lf 3162395))) (node (node (node (lf 11074183301) (lf 819754091852234763) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197630113) (lf 7305604282303086018568) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497435301) (lf 891803992664358950) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2214731785) (lf 1117012562409111563) (lf 2214731785) (lf 2214731785)) (node (lf 11611234467) (lf 1080976068271849548) (lf 11611234467) (lf 11611234467)) (node (lf 40136939708425) (lf 5534689831825006821388) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 972886378143219782) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805764245) (lf 9150666010240467468316) (lf 10805764245) (lf 10805764245)) (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 7969885229540465754124) (lf 14295916691) (lf 14295916691)) (lf 2105565)) (node (node (lf 990878240020267148) (lf 9150666023434607001652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526455) (lf 1103512761730449446) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 720660609754202138) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179))) (node (node (node (lf 9740205138888510980100) (lf 100061329932299) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 8855446067257749012544) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 7453223270889304653832) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 1071957878195994672) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570207763) (lf 1117024658043895920) (lf 5570207763) (lf 5570207763)) (node (lf 95119232770189) (lf 9150566961834990714964) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 7305586270103599759372) (lf 120410282221763) (lf 120410282221763)) (lf 1153054011731837104)) (node (node (lf 14563942537) (lf 1116987273641525292) (lf 14563942537) (lf 14563942537)) (node (lf 12148170899) (lf 134699302060040) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 891813891221798932) (lf 121510330671253) (lf 121510330671253)) (lf 3252619)) (node (node (lf 14966595743) (lf 9150503894947532996662) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 16443179112) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 747685506053357600) (lf 52232909938767) (lf 52232909938767)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 9150449853951027707962) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732417495893935505438) (lf 5682227753418909384712) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321377) (lf 828753601907441700) (lf 15101321377) (lf 15101321377))) (node (node (lf 112711552966797) (lf 126452897726536) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503646887) (lf 14227767368) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 909828288926007304) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 999907981276201030) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645553156100) (lf 864776895194464284) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11879702699) (lf 15301640278) (lf 11879702699) (lf 11879702699)) (node (lf 14832738445) (lf 720652913172807692) (lf 14832738445) (lf 14832738445)) (lf 2007269)) (node (node (lf 120409073885339) (lf 100067638165556) (lf 120409073885339) (lf 120409073885339)) (node (lf 65424633159703) (lf 134702523662358) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 720658410730946582) (lf 66526963769429) (lf 66526963769429)) (lf 3326223))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 1026922976333447226) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 7969660047360073564168) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 891813892429758502) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 125351037157387) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 15301640264) (lf 96768164659336) (lf 96768164659336)) (node (lf 56630687948871) (lf 8781532959386884407304) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941677) (lf 999903577860980798) (lf 1941677) (lf 1941677))) (node (node (lf 117110136283269) (lf 9150539909450900865052) (lf 117110136283269) (lf 117110136283269)) (node (lf 11215908654132681342992) (lf 9150666047623862812768) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034056848) (lf 909828289194442764) (lf 15034056848) (lf 15034056848)) (lf 8121139304)) (node (node (lf 17594132414476) (lf 9150539922645040398388) (lf 17594132414476) (lf 17594132414476)) (node (lf 135802505322663) (lf 1103478676735262756) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033282596890) (lf 882787997316579350) (lf 50033282596890) (lf 50033282596890)) (lf 3178785))) (node (node (node (lf 1105927) (lf 98960878764043) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 1026926274868215872) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620231053472) (lf 6272613635771236352008) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9003074083391570215076) (lf 999890383721447462) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 8486529206778466173004) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333745221) (lf 6124985642184786214924) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 999917871512141912) (lf 1974385) (lf 1974385))) (node (node (lf 12416458903) (lf 819749695013699628) (lf 12416458903) (lf 12416458903)) (node (lf 16174686353) (lf 1103469878763061256) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 909804097522712588) (lf 1744981) (lf 1744981)) (lf 140753864851676)) (node (node (lf 2214846487) (lf 864791188845625398) (lf 2214846487) (lf 2214846487)) (node (lf 16711622839) (lf 1103490771766001706) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 909828290133966874) (lf 14832853149) (lf 14832853149)) (lf 3244337))) (node (node (node (lf 106507) (lf 864793387331960843) (lf 106507) (lf 106507)) (node (lf 125906229502117) (lf 125357211287616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 7231871349203642138632) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 891809490222497840) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 774704902646890524) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 8486529211176512684116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119860459299010) (lf 6493947545257412608012) (lf 119860459299010) (lf 119860459299010)) (lf 811091)) (node (node (lf 972865490509791368) (lf 8265096202707324796972) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824099) (lf 1103472078054785036) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 7231979442191768993812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 12819095703) (lf 9150539923744552026166) (lf 12819095703) (lf 12819095703)) (node (lf 34088820228122) (lf 1103490773510832196) (lf 34088820228122) (lf 34088820228122)) (node (lf 123160269373598) (lf 7305703374689027883040) (lf 123160269373598) (lf 123160269373598)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 35736342732817) (lf 119858981978166) (lf 35736342732817) (lf 35736342732817)) (node (lf 102816351084699) (lf 1103512763743715396) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 999900283084193824) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42334217805837) (lf 1116998268757737483) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239724199971) (lf 1035940071326974024) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530505183301) (lf 7305676339897124077576) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720617126) (lf 891817192172601406) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013756563) (lf 7527082315773431414812) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 42336164282380) (lf 7453178237092054122508) (lf 42336164282380) (lf 42336164282380)) (lf 2007267)) (node (node (lf 1269787) (lf 11543429164) (lf 1269787) (lf 1269787)) (node (lf 3557179412) (lf 1103490769752735756) (lf 3557179412) (lf 3557179412)) (node (lf 52232641372183) (lf 7969885233938512265236) (lf 52232641372183) (lf 52232641372183)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 1035930175722291258) (lf 10805813393) (lf 10805813393)) (node (lf 106115691372719) (lf 7231754255613330292744) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101272225) (lf 7969849213937586257956) (lf 15101272225) (lf 15101272225))) (node (node (lf 918828892453707908) (lf 13690830859) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416508069) (lf 131948912230472) (lf 12416508069) (lf 12416508069)) (node (lf 954875284410613892) (lf 7231979435594699227144) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040878283) (lf 999917876880851032) (lf 16040878283) (lf 16040878283))) (node (node (lf 117108525670547) (lf 1008892084880998428) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 7305658327697637818380) (lf 5302214727) (lf 5302214727)) (lf 8121147479)) (node (node (lf 837756402579759250) (lf 1035926877187407924) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 531458844581478422) (lf 1103469879971020826) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 12691900407449987498056) (lf 8781397859094644441110) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326229))) (node (node (node (lf 9463472261) (lf 1116978477548142603) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 8412724206189379584058) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 828744803935240200) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139264549) (lf 1071957877524906022) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433735) (lf 136348502523990) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 16107044936) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821735768159698950) (lf 8781541966586139164680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 8781541999571487998020) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044239291965446) (lf 9150593952646429409308) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953460911) (lf 126459138850916) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 7969849200743446724620) (lf 5839167571) (lf 5839167571)) (lf 1153058410315284696)) (node (node (lf 86322065875085) (lf 119858847760436) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925142) (lf 134701181108260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 999881587628425238) (lf 122610245066907) (lf 122610245066907)) (lf 3162407))) (node (node (node (lf 1122439) (lf 1116991671687872519) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 8265096213702441074752) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 7305631303900850290696) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 855777394668585002) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 1080989263955099748) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 136353133035596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 7231790286609372577804) (lf 1663051) (lf 1663051)) (lf 7584153648)) (node (node (lf 10805747849) (lf 8412553061706957799468) (lf 10805747849) (lf 10805747849)) (node (lf 3959857203) (lf 134702523547656) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547348) (lf 7010456383720266088468) (lf 48384216547348) (lf 48384216547348)) (lf 17248952513)) (node (node (lf 6375596059) (lf 1116992771199664182) (lf 6375596059) (lf 6375596059)) (node (lf 1515701) (lf 1103500667773452336) (lf 1515701) (lf 1515701)) (node (lf 14832803997) (lf 855768598575562778) (lf 14832803997) (lf 14832803997)) (lf 3309887)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 8486529194683838267446) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 102816283967642) (lf 1103512763877933126) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332622901280) (lf 8191210140623480274976) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 95117487743109) (lf 116553870278663) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144912193109417990) (lf 116554004594760) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926090784102505085681668) (lf 7305703361494888349704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 104465953521726) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29139004465171) (lf 819740899860201500) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 1117012562409111638) (lf 7449485359) (lf 7449485359)) (node (lf 15906480331) (lf 6493974566855176880140) (lf 15906480331) (lf 15906480331)) (lf 2023635)) (node (node (lf 85232590831888008332066826) (lf 8486529189186280128556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319140) (lf 1103478675661520916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348821) (lf 999880488116797460) (lf 53332287348821) (lf 53332287348821)) (lf 3260685))) (node (node (node (lf 873787397950718084) (lf 116557292929035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938193) (lf 7822338323837052616762) (lf 123705863938193) (lf 123705863938193)) (node (lf 7084410014100092207262) (lf 8190984947447971807240) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 972867686445547556) (lf 6913040483) (lf 6913040483))) (node (node (lf 253963) (lf 1026937272333533268) (lf 253963) (lf 253963)) (node (lf 12416508041) (lf 1026940568519524424) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276964839556) (lf 855758702970912776) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130857723248842) (lf 130854232637544) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14295474325) (lf 10469572636) (lf 14295474325) (lf 14295474325)) (node (lf 16040583343) (lf 126458467762266) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 828755799320117260) (lf 7449731143) (lf 7449731143)) (lf 13798705064517816729654)) (node (node (lf 981886983952621714) (lf 918833285802065972) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015777091735) (lf 1103472079396962336) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 7453277321781414592534) (lf 16711885013) (lf 16711885013)) (lf 3277079))) (node (node (node (lf 10000375941) (lf 1116987274648551468) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 8191029983444245594120) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531914428452) (lf 8191237165519779430438) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 1140957193) (lf 1140957193)) (node (lf 10994520702000933650442) (lf 8855392030659290234956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 126457193447558) (lf 972852293282758664) (lf 126457193447558) (lf 126457193447558)) (node (lf 13503521126143398363182) (lf 7969903275824812474438) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282224791) (lf 125354795368476) (lf 12282224791) (lf 12282224791)) (node (lf 11879686289) (lf 9150666050922397696102) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 8191237151226128269324) (lf 6107619411) (lf 6107619411)) (lf 1153058410180837560)) (node (node (lf 720662262378037388) (lf 9150611980239078457396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416639157) (lf 1103500667102363686) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253867162) (lf 7231844337501482516506) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863))) (node (node (node (lf 1122313) (lf 864791193073483830) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 1116998268757917760) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 8781370829800298774536) (lf 15235326147) (lf 15235326147)) (node (lf 4353927054535982366758) (lf 972878686393663536) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 1543675923) (lf 1117019160485757030) (lf 1543675923) (lf 1543675923)) (node (lf 26391299260428) (lf 1080980466318360660) (lf 26391299260428) (lf 26391299260428)) (node (lf 12175202411205714526218) (lf 8191020978444014092300) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194289)) (node (node (lf 14563844233) (lf 1008900880974020652) (lf 14563844233) (lf 14563844233)) (node (lf 12282405043) (lf 1103492968507588616) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 7969714097152671875092) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 10805829787) (lf 8412634131997808754742) (lf 10805829787) (lf 10805829787)) (node (lf 16711688377) (lf 134703329247300) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 738678306798600224) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 10625756967207516225552) (lf 131953610063926) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244511) (lf 134706147213416) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345490649) (lf 7969885240535582031904) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049477) (lf 123151745351687) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503515811) (lf 1035944469373550664) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289283) (lf 855785093397463048) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 107764488405060) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182836931262867980292) (lf 8412553052910864777244) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228243495) (lf 15033172054) (lf 4228243495) (lf 4228243495)) (node (lf 14832738501) (lf 7305631306099873546252) (lf 14832738501) (lf 14832738501)) (lf 1728691)) (node (node (lf 120407194837147) (lf 9150666019036560490540) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098979476296204436) (lf 1103500665894404116) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769431) (lf 7010456384819777716246) (lf 66526963769431) (lf 66526963769431)) (lf 3244303))) (node (node (node (lf 2483101701) (lf 85766739034123) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 9150503897146556252218) (lf 123708011454609) (lf 123708011454609)) (node (lf 864796144030826654) (lf 828743704423596040) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 8781442903887011250214) (lf 15369789635) (lf 15369789635))) (node (node (lf 385055) (lf 119855827861590) (lf 385055) (lf 385055)) (node (lf 12416589961) (lf 1035953265466703944) (lf 12416589961) (lf 12416589961)) (node (lf 47834058006599) (lf 7969876220142187741192) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974509) (lf 7969885257028256448574) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626117) (lf 8265096193911231774748) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416605713) (lf 9150612004428334268512) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174915729) (lf 7305703363693911605260) (lf 16174915729) (lf 16174915729)) (lf 136356019617974)) (node (node (lf 15944730714125) (lf 954862082821095476) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841239) (lf 1103500666699710496) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 101165136936982) (lf 52232909840411) (lf 52232909840411)) (lf 3195163))) (node (node (node (lf 13221666949) (lf 837768490630152203) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 7453178234893030866952) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260036) (lf 909818391173873702) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 3288473609) (lf 14630469643) (lf 3288473609) (lf 3288473609)) (node (lf 12550774955) (lf 13690912844) (lf 12550774955) (lf 12550774955)) (node (lf 57730333745223) (lf 5682263784414951669772) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 999907975907491910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659209) (lf 131951865233436) (lf 10134659209) (lf 10134659209)) (node (lf 132503030833297) (lf 1103458883646619656) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 891789699013197836) (lf 14698569923) (lf 14698569923)) (lf 2007277)) (node (node (lf 990879889489035404) (lf 131953475846196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953526455) (lf 1103478677137915946) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 6494001596149522546714) (lf 15101305051) (lf 15101305051)) (lf 3244331))) (node (node (node (lf 1188989884648439812) (lf 1026920777309929483) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15369412773) (lf 9150593972437638709312) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 738665112659066888) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 855780693203468336) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812127763) (lf 16107044875) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 119860995244116) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 675616916899020812) (lf 13758980291) (lf 13758980291)) (lf 974947)) (node (node (lf 14564139169) (lf 11543314476) (lf 14564139169) (lf 14564139169)) (node (lf 12550856883) (lf 1103463281961631756) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 972878684514615316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260675)) (node (node (lf 10671579287) (lf 112162400469046) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 1103489673596534846) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 7305676353091263610912) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 102260353335354) (lf 123705863954589) (lf 123705863954589)) (node (lf 11732412989545260630046) (lf 5903588682303826657288) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490593) (lf 891813892295540772) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 774704907479523460) (lf 1105992) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127005875298467) (lf 119852807929928) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 972878683709308936) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 108864000032838) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10537312403) (lf 7822284264148849655836) (lf 10537312403) (lf 10537312403)) (node (lf 11879702695) (lf 15435874390) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 738667311682322444) (lf 15906480269) (lf 15906480269)) (lf 2007253)) (node (node (lf 102815008776339) (lf 9150449850652492824628) (lf 102815008776339) (lf 102815008776339)) (node (lf 279253416822489110) (lf 1103489670912180246) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 66526426865737) (lf 6494001593950499291158) (lf 66526426865737) (lf 66526426865737)) (lf 3178773))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 1116994970223034426) (lf 2885984291) (lf 2885984291)) (node (lf 4362584112) (lf 8191020976244990836744) (lf 4362584112) (lf 4362584112)) (node (lf 15504007331) (lf 909828290939273254) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187975) (lf 126452897726550) (lf 1187975) (lf 1187975)) (node (lf 101166211170440) (lf 1080990361923141704) (lf 101166211170440) (lf 101166211170440)) (node (lf 98530627489893313900199942) (lf 7453376393276635529224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 1071961172301643838) (lf 16175177957) (lf 16175177957))) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 131956428636256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16107798672) (lf 972878683977744396) (lf 16107798672) (lf 16107798672)) (lf 8121139288)) (node (node (lf 15944663597068) (lf 116560312827956) (lf 15944663597068) (lf 15944663597068)) (node (lf 135802505322647) (lf 1103489671851704356) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350219) (lf 7969885235038023893014) (lf 122610379350219) (lf 122610379350219)) (lf 3211553))) (node (node (node (lf 73735) (lf 918833285130780683) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 1116998268757803072) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027619828400288) (lf 6493974564656153624584) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099008066820014244) (lf 828759099868315690) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11879456909) (lf 1117015860944044043) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 9150611993433217990732) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 6272559594774731063308) (lf 48933166948361) (lf 48933166948361)) (lf 62129856913457)) (node (node (lf 14563942551) (lf 819749695953223724) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607889) (lf 1103472077786349576) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972369477) (lf 972854492306014220) (lf 48933972369477) (lf 48933972369477)) (lf 17249018097)) (node (node (lf 4228128799) (lf 918834384642572342) (lf 4228128799) (lf 4228128799)) (node (lf 16711622839) (lf 1103500667370799146) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 999900282681540634) (lf 15101305045) (lf 15101305045)) (lf 3260721))) (node (node (node (lf 221195) (lf 102263641669690) (lf 221195) (lf 221195)) (node (lf 125905692565637) (lf 126456722931776) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181763) (lf 7305658325498614562824) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108016365720846534) (lf 7969903263730184568880) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14161191059) (lf 8486276978811053899804) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 8855464092651374805076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 828747003226963980) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 972878685320429716) (lf 9150539918246993887276) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550824083) (lf 1103475376589717516) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 8191210134026410508308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211529)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (node (lf 32438948806682) (lf 1103492972534120516) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269373598) (lf 792721502327144480) (lf 123160269373598) (lf 123160269373598)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 53328528777233) (lf 8855446061760190873654) (lf 53328528777233) (lf 53328528777233)) (node (lf 104466155454634) (lf 1103500669249847366) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510329944) (lf 101165808025632) (lf 6510329944) (lf 6510329944))) (node (node (lf 80999653353768227677749252) (lf 12886007872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10846928735012479320070) (lf 1080976068271767624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042054213) (lf 7453250292487068925960) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 909831590682116158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 8486313007608072929308) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 9150666041026793046100) (lf 3288719403) (lf 3288719403)) (node (lf 5167939596) (lf 7969687071156861091852) (lf 5167939596) (lf 5167939596)) (lf 2007251)) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557064724) (lf 1103503963892465676) (lf 3557064724) (lf 3557064724)) (node (lf 4353854988144777773126) (lf 8191246162823429537812) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178765))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 1080966172667084858) (lf 12953329821) (lf 12953329821)) (node (lf 106115691372703) (lf 7305541231908302716936) (lf 106115691372703) (lf 106115691372703)) (node (lf 17248821409) (lf 855774096133701668) (lf 17248821409) (lf 17248821409))) (node (node (lf 253969) (lf 116557292945492) (lf 253969) (lf 253969)) (node (lf 11208532105) (lf 136347495612488) (lf 11208532105) (lf 11208532105)) (node (lf 1026932878448541828) (lf 7305766411889671651336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040878251) (lf 118759604682840) (lf 16040878251) (lf 16040878251))) (node (node (lf 117110136283283) (lf 1026906483658915868) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 8855464095949909688410) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 7453232280287582666764) (lf 6375989323) (lf 6375989323)) (lf 8121147447)) (node (node (lf 981871590655615122) (lf 1116991671688036404) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107957927) (lf 1103489671180615706) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987481672) (lf 6494019608349008805910) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162391))) (node (node (node (lf 10000343173) (lf 10469212171) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 9150593969139103825978) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744825) (lf 7231799291609604079624) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 7305766428382346068006) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433759) (lf 136347495612427) (lf 1433759) (lf 1433759)) (node (lf 32438613270563) (lf 16643981384) (lf 32438613270563) (lf 32438613270563)) (node (lf 13356253318) (lf 7969903241739952013320) (lf 13356253318) (lf 13356253318)) (node (lf 15906480301) (lf 8191327254005001420868) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686383) (lf 9150666049822886068324) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 8191210129628363997196) (lf 6107603027) (lf 6107603027)) (lf 1153058410315284664)) (node (node (lf 121506572230797) (lf 8855446060660679245876) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076626847213796245654) (lf 134702523793446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1071939182069088278) (lf 122610245001371) (lf 122610245001371)) (lf 3211559))) (node (node (node (lf 1237127) (lf 1116991672695062580) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 9150539929242110165056) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 7453205256490795139080) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 882806693846089776) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1319057) (lf 1080989262411497483) (lf 1319057) (lf 1319057)) (node (lf 26391299309604) (lf 981901273039814740) (lf 26391299309604) (lf 26391299309604)) (node (lf 50033081294923) (lf 7305577262904345001996) (lf 50033081294923) (lf 50033081294923)) (lf 132507192107185)) (node (node (lf 12416458901) (lf 9150422824656682041388) (lf 12416458901) (lf 12416458901)) (node (lf 3557187619) (lf 1103486371437723656) (lf 3557187619) (lf 3557187619)) (node (lf 46734747664404) (lf 7969687075554907602964) (lf 46734747664404) (lf 46734747664404)) (lf 17248821441)) (node (node (lf 4228112407) (lf 12214403126) (lf 4228112407) (lf 4228112407)) (node (lf 16711622837) (lf 1103503966308384816) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 7305793443383040573466) (lf 14832738461) (lf 14832738461)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 9150611981338590085174) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 134703731245130) (lf 1564735) (lf 1564735)) (node (lf 6510280736) (lf 855771897110446112) (lf 6510280736) (lf 6510280736))) (node (node (lf 95118293082253) (lf 116557292929096) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 981901273039798344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 7453277314084833198088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 891820490707484740) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801122323) (lf 9150404801462079504412) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 14630469718) (lf 3154468903) (lf 3154468903)) (node (lf 13758980237) (lf 828750301761896460) (lf 13758980237) (lf 13758980237)) (lf 2023603)) (node (node (lf 85232590957989897410068490) (lf 9150611975841031946284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296319124) (lf 134702523645972) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603593) (lf 5903651740395191353366) (lf 48934106603593) (lf 48934106603593)) (lf 3326221))) (node (node (node (lf 1089541) (lf 9060401163) (lf 1089541) (lf 1089541)) (node (lf 123708011454621) (lf 918836584336949306) (lf 123708011454621) (lf 123708011454621)) (node (lf 864796144299327662) (lf 630578721601978376) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13060754226330580041762) (lf 828755801064947750) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 385035) (lf 1117009264881107028) (lf 385035) (lf 385035)) (node (lf 12416589989) (lf 14630469704) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 8781505937789120135176) (lf 1630279) (lf 1630279)) (node (lf 130857723248810) (lf 7305793463174249873470) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 12147925125) (lf 7822338307344378200092) (lf 12147925125) (lf 12147925125)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 7305676342096147333132) (lf 7449862223) (lf 7449862223)) (lf 16712130791)) (node (node (lf 1286173) (lf 8855355988668131672116) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 134702523744288) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 7969786155846221561878) (lf 16711950553) (lf 16711950553)) (lf 3293463))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 141300197695665) (lf 675614717875765256) (lf 141300197695665) (lf 141300197695665)) (node (lf 57181383196708) (lf 882796793409601574) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 2214731789) (lf 1026940570868416602) (lf 2214731789) (lf 2214731789)) (node (lf 11745468587) (lf 9150539935839179931724) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 999873891047030792) (lf 48933166964805) (lf 48933166964805)) (node (lf 1648378493358686254) (lf 909835983359918150) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 100615985488019) (lf 9150620974244193681436) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686381) (lf 131956831289446) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 882782499758440460) (lf 14698586323) (lf 14698586323)) (lf 2105589)) (node (node (lf 990879889489084564) (lf 125356405981236) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12416639157) (lf 1103503965637296166) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253801626) (lf 7305631313796454940698) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247))) (node (node (node (lf 1188959098322862084) (lf 100064618414134) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185285) (lf 12885606464) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 7231862342004387381256) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 999900284157935664) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 15436144742) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 1117009263874195540) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500821782538) (lf 666609717644263436) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16175177905)) (node (node (lf 14564139157) (lf 1026915279751938092) (lf 14564139157) (lf 14564139157)) (node (lf 12550840499) (lf 1103500665089097736) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 828753600833699860) (lf 121510599237829) (lf 121510599237829)) (lf 3195139)) (node (node (lf 10805829783) (lf 8486421108292781178934) (lf 10805829783) (lf 10805829783)) (node (lf 16711688377) (lf 134703463465030) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034767) (lf 828753601639006240) (lf 53332690034767) (lf 53332690034767)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 136351656640566) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356211759) (lf 5460866824533992112136) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179297) (lf 891800694129475616) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112710479093893) (lf 123154362794056) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282355879) (lf 1080980466318344264) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311491) (lf 882806691161735176) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 909835988728627270) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981046450943836164) (lf 8855274910680699322396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449468967) (lf 1080989262411497558) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 7969714092754625363980) (lf 15906480325) (lf 15906480325)) (lf 1108019663920054450)) (node (node (lf 102814874558611) (lf 136350985551916) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 134700107366420) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 7010483406417541988374) (lf 66526426882121) (lf 66526426882121)) (lf 3260687))) (node (node (node (lf 4630585349) (lf 918820090991050763) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 9150539925943575281722) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 860289795624386718) (lf 7231790284410349322248) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 855785095410728998) (lf 15369789603) (lf 15369789603))) (node (node (lf 647199) (lf 123154362794070) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 1080989262411497544) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687899719) (lf 8191237149027105013768) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941733) (lf 891817186803892286) (lf 1941733) (lf 1941733))) (node (node (lf 117108525670533) (lf 8486457122796149047324) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 125359358771296) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079569) (lf 882806691430170636) (lf 16175079569) (lf 16175079569)) (lf 2039929)) (node (node (lf 18143888187405) (lf 8265096207105371308084) (lf 18143888187405) (lf 18143888187405)) (node (lf 100617327796375) (lf 134700912672800) (lf 100617327796375) (lf 100617327796375)) (node (lf 51683154083914) (lf 7305793441184017317910) (lf 51683154083914) (lf 51683154083914)) (lf 3244315))) (node (node (node (lf 13221798021) (lf 864790088797028363) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 954868679756546112) (lf 29140078338083) (lf 29140078338083)) (node (lf 1153027620231119024) (lf 7969687068957837836296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008066820260004) (lf 972868785957175334) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 12550791339) (lf 119860458373196) (lf 12550791339) (lf 12550791339)) (node (lf 48933166964745) (lf 5903624713299868942348) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 1071965570348154950) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563860629) (lf 136349911810076) (lf 14563860629) (lf 14563860629)) (node (lf 12953460881) (lf 1103463281693196296) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 8781541968785162420236) (lf 14698569875) (lf 14698569875)) (lf 2007261)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 134702523826218) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 828753601236353050) (lf 14832853205) (lf 14832853205)) (lf 3178801))) (node (node (node (lf 1188989885118226438) (lf 1035927978913873974) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15369281669) (lf 123158187999296) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 6494001586253917896712) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 882802290967740464) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10134659219) (lf 16643981319) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 9150593983432754987092) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698520779) (lf 6125012663782550487052) (lf 14698520779) (lf 14698520779)) (lf 974931)) (node (node (lf 14564139145) (lf 9150503889449974857772) (lf 14564139145) (lf 14564139145)) (node (lf 12282388643) (lf 1103466580496564236) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 999900282278887444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293443)) (node (node (lf 12819095707) (lf 8265096208204882935862) (lf 12819095707) (lf 12819095707)) (node (lf 34088820293674) (lf 1103500668712976446) (lf 34088820293674) (lf 34088820293674)) (node (lf 12913153249393488019486) (lf 7969759139746015428640) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 12953329823) (lf 981886979388538938) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405495) (lf 6124949611188743929864) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305049) (lf 972878685588357156) (lf 15101305049) (lf 15101305049))) (node (node (lf 918820095555379332) (lf 954875280248963148) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127005875364007) (lf 123151745466440) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 999900281473581064) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860028488) (lf 1071965575314260038) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 12147925139) (lf 9150449837458353291292) (lf 12147925139) (lf 12147925139)) (node (lf 12819243183) (lf 1117024657037197398) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 6272640659568023879692) (lf 121509793800333) (lf 121509793800333)) (lf 2007221)) (node (node (lf 120407194820755) (lf 918833285130944564) (lf 120407194820755) (lf 120407194820755)) (node (lf 531458844581576742) (lf 1103490770423824406) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526963769417) (lf 828753600967917590) (lf 66526963769417) (lf 66526963769417)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 981870489734168604) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 12482953274) (lf 2886000675) (lf 2886000675)) (node (lf 4362584096) (lf 666607518621007880) (lf 4362584096) (lf 4362584096)) (node (lf 1859779) (lf 972878685722574886) (lf 1859779) (lf 1859779))) (node (node (lf 1302673) (lf 131950455947350) (lf 1302673) (lf 1302673)) (node (lf 101166882275464) (lf 1117019159478976584) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217785703672605851654) (lf 7969885227341442498568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 7453376426261984362564) (lf 16175177933) (lf 16175177933))) (node (node (lf 1237015) (lf 1116978477548617756) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678096) (lf 136354475212896) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131956429389968) (lf 999900281742016524) (lf 131956429389968) (lf 131956429389968)) (lf 8121024600)) (node (node (lf 17594132365324) (lf 1080962874132316212) (lf 17594132365324) (lf 17594132365324)) (node (lf 135801968320663) (lf 1103490771363348516) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 8191246163922941165590) (lf 122610379350171) (lf 122610379350171)) (lf 3244321))) (node (node (node (lf 188423) (lf 954862082686615563) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 12885491776) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 828750301493461000) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7969786166841337839658) (lf 1892455) (lf 1892455))) (node (node (lf 1187981) (lf 15033491552) (lf 1187981) (lf 1187981)) (node (lf 26941055131685) (lf 9150621000632472748108) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (lf 7584202856)) (node (node (lf 12416376969) (lf 9150404810258172526636) (lf 12416376969) (lf 12416376969)) (node (lf 8855301943827497320592) (lf 1103473177297993736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 46734814781461) (lf 999876090070286348) (lf 46734814781461) (lf 46734814781461)) (lf 17249018081)) (node (node (lf 6375612447) (lf 954863182198407222) (lf 6375612447) (lf 6375612447)) (node (lf 12953526453) (lf 134701583761450) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 7231979445490303877146) (lf 15101305037) (lf 15101305037)) (lf 3309873))) (node (node (node (lf 352267) (lf 1116994971229945914) (lf 352267) (lf 352267)) (node (lf 125906229436549) (lf 9150666030031676768320) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128323) (lf 7453232278088559411208) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720846502) (lf 972874283515314224) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10403111059) (lf 8855211860285916020764) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 9150611997831264501844) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 7010456379322219577356) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 972878684649324680) (lf 116559775957036) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6863008549520194945170) (lf 1103478675124649996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 7305793440084505690132) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 14966841503) (lf 1026920777310191670) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276715) (lf 1103500669115629636) (lf 105015911276715) (lf 105015911276715)) (node (lf 15034212510) (lf 891813892027105312) (lf 15034212510) (lf 15034212510)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p32267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20943b8480b904a202a3d0c8250f411cb6413872c8c5f209c3174819904e3f323b5c8270ed51ffe41387fe8fcf1f9c41048178fce206a40ac7e710291fc63f387f09027204c40f481190262062406c81d10211fae40e880c8f8320743e0476f90521dba3e1c8290fd51dd641487c28e5b208c396462f902e18ba00bc775002d1dc63b880168edf1dbc00b476b8ed6005a037c0d300ba01ba7a9c0611ea53db607a805f1ed93cce2f28f32a02b076480a474d8e321d32786c7191e193c3e38c8f0ea03b038c2a04f0581ce3c1232bc71b0cad0e4638f839087271c7c1c94eef80d23bba150c069054115de38e857682a3019c0a846558e36195232ec71b0cb9196638d86588cb71c6c32d457d8e3a15f22bcc71d0af115d638e85748af71c742bd438f8e3e0e3a1cac71f07290e3638f838c8e8f1c643a3474b8e321d2a3a4c7190e91132e03584caa0371cbc3a24f158e3e3c5280cc46f098d3b7e0348edea02f0cb406447d18fa20b2a7dec6c30eb501be7de806ea02b01f407781b10315404e31f802c9f2b03547ca4f7d8616035c21d833a8fa73df43e94fb783c601841cc8fb6899b01ac26650118c2e07cc2ff500f81ce14f23f2c8130fc9201e3a984568f9b1f9c40347b3904e1eca3bbc0170eee1f32806c0ed0281402e0fc8feca01300a400d84a8a00f03e40165005805612aa7d1cfa305991e5e30186db0a810a26030828881771e5c05d49499292022a801c345019140061a380c88f4720743d14fff887608327fec07f1f313fee1cc8f769ff31fcc3bd4ff781be028a7fac0031fe701740374ff18ef601da7f7c46509e13fb607480c89ef33de405d4f53861e3d4a7f5c0e91ef53f5e3fa8801905220027bdc31b01911fde1aa80c88f2b02ec7bd81428f2302ec3c88795104e20943bd87f71fae12f27f1c0691fc5246e21d891a9fd3184c2fe4fe787323d927f2c3991f313f8e18e80c89fc3032c0644fdf8062022a7eec77f0fa93f6e06a85251f9d3f6606a852b0cca3f3a7ebc00700e13f56301853a8f371e6c05d4fd380ba050a7e8c41104193f3e26c877380ba1dca7e6c79101753d567aa82889f830e647e04fc980ba3f227e5c77f0fb501de02e80769f9300d40374fc781a60c247b24fc580ba3dc2039c05d00e53f0e21d833e9f830c547b2c05d1f02204c3e68287002200147b24f8180ba1e0c3d78f809ef33de41464f69802e02ec7b4876e8fdb20943f64fbf848a0bfa3fec7e70ff925264a480ba8f271e4c05d4fbd9f3a08327ddc05d019a021c0388fb98efe1e2a7dbc0f502813ed62a685ed0b713ece18f8432859301fc1644fb180ba034c0ed820d02821eac3df477790261dda7a6c0bb1e9a01c23ccc79901753c6e1b283848fa31f4478d833a9f5f0f641e1407389be00dc0394fad8d161cea3cfc79f10521df27d5c36507f13ea619782be8f8b03643e24fa786ca0e0a7d2c2cb1f4702ec7b487d29f43209c3e84f9f847e199c14747c9904a1f227cec7bf0eff20943bf4f9b836208327cac0611f293e6602f80bb1ef6051a7cbc7d31efa0cf27cac03300dd1e2641487889e9f3d3c19e4f9390521f4a7bccf790f913e160308f849f2312143274f7583b206cc05d808912931e444138786920f037c28c88fd80a202823e2c04501391de647e890704ba25223b6c7c50f9a1db43bc877b0ff63dd27c7c1fb00ce03227c6c79501751dce05d87910f2a1db43b9877b0fee3dd67ba80729f1702ec25f87951f1320943fb4f878f9a204c3fd4f85847e0a227c1c4650b0a13127c0c06f000605027bfc7891efb20a43ec4f779eee02ea3d5c8250f553dee3d58f79904a1e527bbc7971e2e05023efc7790fbd3dd600384be8f4f209c3d34f7380be00d40698f7180de3dbe05d8f4d9e9a1dea3dcc81d0f713d867b087c49edb07840a04f6b904e1f123dac8290f691fce41387f29ed320a43c94f678f76083a3d6c7ad103a1f2a7b2c14100de3d8e3d38f61904e1dea7afc7bd1ebb20a43cf4f5b87b20f1a7acc0e701913d5e3bc87cc9eab1f3405d87790f313d4e11f82869ea30cec7a7c0bb0fae3d3641387908863013404e442f8862031c2174f4b8d361ce27a4c7230d261ce27a3c10b02f53cf638f8f3c9e8b0cbc21e4f438b2a1cf27a0c0e7046d3cfe2a285649e7b0db41c74f3b8e321d743a347458e321d743a24f398e320f743a54f37848e00b279ac12b0e320dbc1f4838e9e67089409681ce9e63082421f4f2f8e3a0dbc099838e9e5b17643ad435d8e321d121a4c35d06920322795c32505b53ca638d86550eb215d2793c58f1e4b15142b14f23803600a42524f2188de13ea78fc71f07be0e323a6c75f0e993c7619e87c51e37209c3eb47e1904e1f8278cc7f91e2f20743d64f1586de0e32123c24704921c5a263c06b098d3c4e07e85589e2307cc2fd4f0f8ec21d32786c72f0e953c2e014846b08da04f41c487169e1302f406182369e0f1c643a64f058c361502781c0e506bd3c0619086d89dff189c310875a9dfb1864308875a9df71c7c13a865c9def11a477b44c980d6119c2644ef983e6186c2fe4ef78a1213ea77ac5e70eb53bce12582da9de3177c3ad4eef8cf23b7a776c107034d3bae393873c9dd315442a9802c9dcf1cf4772c6f907053b8e19b86e49dc30dac20883f69dbf092c19182a09dbb17b42dbc54d0b6d) (ReplayFast.packedGroup 6 0x3a429f51a380c208ec3b551a18a52119433384c4a33f03d43ca519d8102149c40c519b862a07ac7c6519981a2035c60e5197825e0e528cac0dd05e202828c9c1f7080606928c8c0e5231f07c4064518d83e60322177c31b05de2af612282da956f1a6434a8abc91431a3c349868b156d22662a385b89117226444584871141226624484831131462e19b843c874b42d425e439d873a1be41d251898b6a13aa8c3c679054146163dc878d0111460e0f080f5031536961548da4a113033401890830c3614ec0d79088a06f010481b5181864a03228bfcf2122fb1ae4357479f89ba15843cf8070a2f703b407a8cd48f3f1e7c08b51798ede1df23cac05f0f2945de170823f059145d602b802ca2e718ec8b8c7330e2d1f4e183833b0fa60b228b7c307047a0b7c165516d8a5a198425f4f7f9efe0cf28b5c1f501fe0542216c1f708060c94216516988063caa8b3c0850a0d459620782c3080d458e06e80a0a2c3107c1ba8406a2bf179c04d81d4a2bb41dc22e515b8b5e1d32898c2330bba44c28acc5450b1a15928abc62d0e014556316864aa2a70d2c22e515187da3c3a8a7c12b071d4536136838ca29704cc1f0838ea2931d843ad51478bba1d6a8a2c5dd0ae9450e07c81a4a28311ec2b1513f8e22195289ec325086944ee2a78574a27316a488f51378d6a1d6a89ac0df0a7d44ce23784cca26318a422e907708b144be2a2858f0ac944b63ae875aa25701ec03f912984ba0baa256c6fd0c99128e251801f0959449e06f80a0a24b11a4252512386ba1c2c32b51218e26196a88fc5d70a9e15da88ec54f0af5446e03d807f05d144660cd81d2a22f1d941ac86f2a22b166c39e51138ec61d6a888c7110cae195402b846b0949443e1b68390a21b0b54206510b8bd61732884c5910ac9441e31986aca20b08bc22c51038bb213dc2e551018bb6066c2e650ff8c6e00b287ec07d0102435287dc6ff07f943e63b2835908b943de2b286f70e7943d637a8648a1e704dc2bd50f18c6e18d401650ef8a9e172a876c3eb08a91fde1a187f6845b1c9439e421d845a087406450eb8b161cf21c9c139072543a6096857685d30cdc17450e7822206f2872c5910e79438e16a86aea1c318cc32b50df85aa101a86ec36507f9436e040807b0a0543661ef8394837701f403d82090375435e29b80c8a1ab151c2dd50d380c21fec7c48f5721a33e340068288a19f02042948818a19b17642e850cb80a2027a841c0e72105432623284d9216d431e0f98f58a18b1e9c3c350c3836e021a860c30b0876106285fc03701aa137c03850bd8c721ab285dc30b08761e643f28418a17317840ea50b7897e42d67fc8070a167011404f50b183ea03fc0d250af8d8e148a856c08720ce083a855c43b03ba01ba854c3d902a1429e0f383990281417e35b905e9f2f0b7c11e8f96a14b416c36c50138c82404a851c5b30bf519be33786750e2d42862f2875aa13f11cc23887169f4701fc18883f51f453ede1cc8fb70f5a0a1a84ec521094940ce229875a85ef0bdc819509b8bda083a84cc70b0e8d425e1b6838ca12b1464252509380e242467dc8088a11f1ae43594f678f4e3d9a846c6330ca941ee83d8432a1171bb41af508989fa0222843c6f10dde1d6a842c62d0c994136066904ca107186c11b50818bc61d6a83fc3f506221ecc7d0907f00220b3283fc3f503c6062a83ec397086941ee21a8375081941e621180c8a0ef0c7c0ff8feca0eb07fc80b50738db218e4359507188c212f2837c7e70f9d41b607b8150a0d707ec0339016a0d3083c04490678f121ef2832c5210951418e00a84bca0c30c2433186dd0d99417e31986b2a0bb1e843c5505b8c721a0a82cc6b50d65415e7ce820ea0ab1ecc0c6500d8efe1e843d5900d00e1414e1cb842ca0a3178c2bb504f9aa219946ad504d80623fca825c1431e2e005a824c36507ed411e3bd8f94a08b119c263504388ce1292820c02b094d40fe1b583f89e3b0c2433186dd1e3a0a2281ec1430f4e1e7281dc585028d40e640c8f66a06f158408b5035865a1b62819c51d014140c635d82fc9f2f0c1c7cb82caa05f1ae43ad502d8f4e3db2815c0f503b21e2c3c3878d0f561ecc3e08141031608341cb83f3087210b2814c087204f1e2c812c77f1fe5408e06f809ca043119c2544fdd9fba3fca80fc6bb05fd1f4603f82df047a1f42806c1170b1e050a7f7cf631fe53f7e2ef82368a4311b4235871685f3013c17c852101413f6e06a80331fb33fcc7b18f6c9fa70cb421a4fcd86c60e0a7e3c75d1e0d0f26073853a87830f0438783c89f0f3e1c25f47d1860e1f424a4c07b12913d560308f549ef301847bc4f75819e3dd2785c0551e153f0e0408fda9f770c247ec476d80c61db27b9c1db1ee53e7e1858fc29f0702047f7482980c63e7a413c5271f05209603d8fba9047076c806482180d63fb240fc1db1fa520760ed8fc6903701ec7ef407580ba01d2038c05d00e1062e03e818a850f0184143408b80f6022a165c07f0595063603e818c831f01f40c744c180c6130225fc063097d021e03d808689db020427644bd80c612f2262c0630989130e03184c285170184145428f80c20a3a146c0610519051e02f81468287017c0a1414580be05120a0c05f028113ae04084ea89df0204277408980f60222166c07f059913c604084f08ee3)) (q (ReplayFast.packedGroup 6 0x13847148e151d82354a715c06b1c2e38ac6aa8ec181a600d47e48fb9011530c66188ec109c23b0a618c4dd245d227e035889f1b1a492446bc8ab180e13745fd48ab89a6136426b8ec8913f17ac3ad81670c52416a30cc585116d15ce61888ab113e235c76984d309ae18642b986111d8d498611f8f548c3322ac44f88d70c323b4a92fc25d070d186626984d724c2186492f52619b1a2ffa92fc4d709b2134c3ad92291d913b4e455889f11ae497c30c806b0c22498c6038ed309be498476052658cc648527c2c30f1f09498e46b84e109ba22ac44f925f0c2218640358ec3181649863ad9229817a145c914853c915f165c2c788aea4bf01ac930461980d6497c30c92619da2138476a525f89b2135c30c8edaa4b7079c7f34573804a00642b9905d8bbe129246bc8ab113e235c05e806b00ca417429e925b24be135426d8b6b24c232c292fd25b24be363405e853d24c348a477e525f80d6019492eccc3099e32e292dc0bd0a7a184430c806516de01ac65f875b199a48a42688cb4a4b3006489392538d821d6a82ec89f00d6019482e925324af32fc92accb509a23332929d05d247b01ac032923d1962136c661523d80ca48f2924c06b00ca2dbc5b584cf16d1491e5b784d516d548f626784d519714176455889f11ae145c77e8d8d804a006438e871b0951235e03580651996330426a8cce915b009400c85150ae6129244fc8ab1862019446b861302de327a445c88b113e121445648d79156235c26984df00d6184c76a48d7915630c430988d6989b009400c84a90d86129246bc06b11ae05bc74d48d789b2187c31188d70ae23b2a46bcecb004a006425484a50e363ef2455cc311156235c62688ef00ca41740b78cd19942134464b4c4d91de01ac0b7923c91af22ac46b84d92491235e66880c3116e17fc62648ab99a223bc46d806b00ca235c6c688ab0b3a48ac65f8ec1245f137c7694d8da45e30c46c688d700d605bc91d522f98623634035806502de32626c6c8d7018602f40358d8d1da214ec2f1922f0ae9235e66888ef11b6235c455859d0b62491a46bccd1186223bc46d8d8700d615c424d88d70d32363476952518df20e126c6ccd111de363446d4d87817a14ea618cc311b0d36362cb88b69b0f01940358c391b0e030c6c484e11b0a30f630985fe986330c426c84d71b1636343099224986706cc8134c3180ca30f40338c31186a33449288c3302ea30ec2c1861b116d49460328c3d00ce080c0bd861300ca489461e52338cca238c4764cd18c0623bc9198606997733442688cbaa49f18c432b48e38d261a644714f7580fa3dd2926d0cf0ef5492e40087c6a493135c9128edaa48f030c03585ff1da149161f2813c8d0b1d943ad46818d0a1c2c340524380623dc2920c06b247f48fc27084d71d3948fe74c84d91d4d48f62d88571247748ec26f84d31d3948ee74784d91d2948e600784c4a46f421c15f505d8ae216c2813c031204e02226e7c1b720b9340e6818dcf036a3452681c1b70362340a451c71b0eb61b0c35e88a2a46b13dc35652338b3e164c46252318b8e17f2917c54f0bf548b611d9218a45723bc2d85229804a006435f86bd094d489e23284eaa33f07848cf4c518186008477a81a690cf151c2b1484d909a219c12e88e89837306c60e81b518a1306e0db81b11835470e12e864ea0bb022482e8116a16f005400290b6912f1af432a43d78e620f5c8e14891912e16342cc8890912f225c2c788b6989b01ac0338065199631342c18cc091df0fc4477922500ce01ac0348ea51d3636cc72085830e961cbc45e86651d51489606185fea4470a3c3d681469e5b02f429d8f2d20b702f42a086bf0a7523be1f8905b018617fc2c5922311de227425b9224a0b701ac034872f20b5489630388b6a44701ac74d486d88760e6443651218bb61d6a13dc6c504f644841c6522180d601a490fc6310d05487635486ab0cf943060ee90c0a4370c24869521986123d523b6c76d0511485e23084cf0979485611d9213862e0a22908c01f004a00ac7748578a41f144c906c46909f517162e281aca41716d40c7520983d60c6420e520783c203d40a3520588ee1c5a901c0bd08d2015401652018b8e3c828ffc30f051d47f60818150a3f71284029865aa3f3019c032823302f547de0c385b8a3eb1d9c3ad51f38aa2129a8f8c73123df0f6c3a451ed8dee15928f5c3cf1e7947a624286990c91479e32586f50e7547960f89180a3c71bec2af864ca3c313dc29151df8c6219528eec68d23b718b432451258cae195402b9124a3b31b1c04d82fea3af16ac88f51d598f238e42698e3aa3a71cbc8e151d184da0e528e7c7610b5a1d228e6c5af22a1472e12e82e6a3931cbc3a351c788ca3da28e2c3eb23871d843a351c18b5e1d228dfc23302f946f6119845ca37708cc22c51b98912158a8dbc6bd0eb546d636886f29ac735a46b181b319c146ce35a86b0a3631c9c39d51ad86c60e12274c25d1f4d139e27384e91ed143de2cd90f6a353042c1c250c9806235ae29290c89a230dac8d64cff99fe46a46b581b51a2133fe67f8dcaa35f1c7c3ad51ad830e0fe26f0cde11c1606cc6a251ab806201c47dc881a9acb151c2b24cff9aca06dc67f51a9836206cc6714d17836a345a2c3c6f50df6161a128c24f04a21c5a8d3c52508ca13147eb84f0a34b) (ReplayFast.packedGroup 6 0x1ac06180bd004a006417c855b0b3215842ce8cb1094a224465384510bbe08dc1f788da88a33134032806b16d61d6c2288f090ebe2312448c2f90ab6009400c806b00ca158465884a50bce229c448810b03a922461148890914f009400c909485f3019403580670b16042c061802111e630cc61382f918a6069c0e1817a85f3019403580671892042c4798c33184e162c0768b6b017a00640f081430f521ed417c809f013a1b1c653883b0a36229c45a857d030e483c65e920b0eb6330430e8f10994f0194033858b1e8d0be6032806b00ce312407681e102861ea47ae87b51866309c2c5810b035e045c0c68041007e32c4638920f197a16d4660817b017a0be4032806b16d6030c0e5875b0c3a17ea619c06500d6019c62480ed1866314c0f0903d11d130ce01c806500d6019c62480ed00d231f40618021034e06b40d781170f3a1e843d3878b214e050c65380a70806021c6668c8491e7162c88f88a691d300e40da811691cb1e843db48a3804a00642ee905c90db06dc834456b8ad6019403581670216009400c886d0c3e188c2d585af114614c42528cb1188e423444548a380d6019466180bd0a7a13f447486990d36228c47248e980d601946618b6b11e61a5c7de88e890db21b4032806702f523b601c8887819e373a436c06500d6019c624861b0c4a33042c08cbe8ad7416c05e85410a76019403581671932019c624856b197e05d4632806918fa042c66183f10b62178c1ec83eb110e21b4662866311da30cc471486d80ca01ac64c8067189215ac65f817518ca02f42a083d907d601a463e80c30dda32347e9886d194d221e06280c300d601a403286810dda10d46468ca70876221a61cc5e31867126c89f857a8ad716042c9859711de236a1cdc6650612035c86984c5001e005490c41678ad60e6c035806502ce334464c41678ad6059c0358065186605bc61c4c918c4632443ad4ccd85c20b8c64682af18e132463a880bd0a3a496429e4c47817a14f435e888a98670e6c2b58c3302cd30fe0338065186f311c2688c4e986730cc03284d102de30da619c06502de30fa467c399103922de82b8ff28ad730cc26f88b7119e15ac0358d88919f0e6c4674c3b8c4a416a619c06b073622dc747816702de35fa468c6bd23bd233e035923a916f0e6c035923b02ce0e6c26984d902de360a457c0250032129405e85ab0a7522b63fa880109d915ce11d82868ad705bc0b3439b82ce0e6c30f8d8d2452113a1cdc8df02ce15cc2f5839b017a14ec28488ad0a2a15ac2e585ad0936162c45788cf11a21a6439f48af8bda2322456c3f10b610e6e6c68167017a01a4032839b2452113c313d2370a81113e311875a8737059c01280190ade14542524167817a009400c839b02ce113c3138515094a177429d462780d601943138c9909ba3a3a313c4d7099e325a227c167073601ac0328d75193a3a6445684d31d21059e1cd8025004200640b385df0bc217742528627248a113a313c0210032189c09e83e9115e229c2ce88c48c4f01ac0328627187213746bf462789ae133c61b4167873602f403380650a7614542f185e702ce113c313817b07de3c22227c06b00ca30ec6c284d31b01059e1cd8759017a14ec3a987571e5a314428d85e70bc6145427e857300ce0194010801902ce04f41f483e10c4e113c45b85851896134c6dc48b7916e20ec441882f8412183a313c891115e229a227c06b00ca32fc70a8d531bd2034c619439b80ce189c1cd84d909ae370c2b9844f0c4e0e6c26c84d7192220bc73f4c9180d2395a1cdc62700d601a41cd8e5109c2394a1cdc62700d6019c1cd889f9b7a13846e0439b889e189c035839b104f39e42708e7a87370c2431380d50ae607a42278827113e3d947f3839707363244270858107e21cec4624c9180d6301c75a8c910eb632d69148c30992303140618767086920be295805b03d2161441788bf81aa0c2440c87950ef63fd244fc89f017a14ec034806700b6324426c88ab1cfe395c6e185090a32035418481e91db222fc6ae4c91913e02f429d806b00d2019c02d8e791b7a394461880d503d20c2428485191d9a354c45fd19d006222f63bd8ff2913f01ac27084d7113e22dc3028d8902ce385a44fc5930b2e0fc446d4827a482189e03580650c4e362c2278573117a209c0b3889f00d6019c0328e18904f02f429d806b00d2019c032805b192232fc6258c810a5607a466684d10cca32d42848519198e30ac41380d1243522f62b9806b00ca22fc65f8067189616140348c8116de33342688665196a22f491486810eb61ba43af8ec2917f15cc91e92291c5648f46c6806b00ce01946248cc30eb616043af8763117d38a626a84db1961362e03580651c51113e0358065089e362c714cc391876135461f4d8b889e38a426c84d71b1538a60358d8509c2362270ccc4918ca160430288b6913f01942bf84d5116e181463546279932327426a8ca0889f02f4035806700ca113c9208c99193a2d942679087192e15049148eff0301113e2b9889f089e1d3c06280bd210e150429e82af06be1d7c31384fd05ba38a476188ab09b2135c28c8e191c5a3b046ae4ec38ae6019c0328e2b189633342c288be9c5715cc2bf88c89c5302f429e806b00ce01947148cbf1892330c2c088bf917e1a6c4624e2989fa01ac61885191c56))) (q (q (ReplayFast.packedGroup 6 0x444428488380ca005c06180bd02ce205411b853b113e30ac0d784fd0406220c2ff8cca9107059c01c80ed002e161422688830f521e2404480d10881227e0328b6f104e495240ac0ed018602f403280210032180c30d8ccb03d214ac2c2844d0f6208a440a883b0bea16cc0d38c57036a16d46158cc7107f143c04f468580ca1a1400b8cd100ca1a140348b65017a228c28a883f0c4d0a1601c807b01da076c44880cf0f161e1c3d5877110320a140a0483f907e059c085806700ca227a451c167021602f403380650a7620fc44fc62502fd209e91480bd0a3214ec29e876311461d6a342c017017a01ac26c8685019a034c91d923f1a82381c28c86250a751a160b380331fe6005c26c80bd00d61dec3ff923b247e20fc312853b09fa1424751852508ca13b2226c1e905f316140a1401780d6005c226923b104e005c0b3806b089a2fbc17c8033017a48a4312853b0a8213f428a85191a7203347f9877d0f1202240d786851e11209e00b806b247e113617c801702ce01ac2268c53104e314c61d8d8d05f2059c00b889f00d602f45cf8ba91dfe14ea44fc89f01da035408580c3017a01ac034805b18e2323447984e11ca63b3c1848f950ef61df43d38789214e3adc222908918ca3b52479c0d5018602f4035806900b639444798ecd06123e54222877b0efa1e248448c651da132360128019190b142477b8c7da23e1292638cd5509c2354a632c1e92339227e0358067113d314e0ba82f8989b0b940434c4983d2050261dc2f9002e01ac0ba8c30984f0cdc22048f381aa01ac03480671b7a394475a830924b5113661388f30899309e61d8ba980d632d2226c06b021602f40128019089a05d4618853b094a129c31085770e220abc32b444d889a2ea405e8eff210e15025d4c0c3017a179c7ef4b9f8a3230c2479c06b1b1a302c23ec4df17f50be600b816700d60be46ff88f31bf611f45cf8e1700d62ecc05e84e11c2a15ac29d4b9f80d62ea470b447d80d6019c6cc80ed00d237c4019805b004a006468a807b019a309c5cf878b011213f41578deb1f9208ec3be876f1eba11f408b8e110ab612925cfc06b1a2a03345cf4c2780d6345406680671b3201a46f88033035e340c6138e091867079c7e04c278042030c0d283f300d6464c6fa8c2705c60abc6f54c2780d201ac6f8823f061e03347ee82c891e7059c035806705f2366407680691be2005c06180211f2a0c243bd8fa10f4e429c70488f3035e309c68a8d03232606946fa83f322ed309e0b3801705f201ac47981af00ce366407680691be23e543bd87a7214e1e0c3ef830901aa02f400c809d05ba10fc19d4ba989be146470848f380d6019c6cc80ed00d237c47ca877d1eba1e2406a8033022e156c4798e1109be385a479c06b004a006425284fd0a32022468a48418ab6045a41fc1670216019c032817888a3076c06988b685f30be40ed806700d6077c6df801702ce019408584510e87184c0bd445180ce01ac0698033017a14ec27e8dc109be36dc7f985190efa33cc3c4889085f3005c0b380d30066030c05e806b00420be429d905b0a8213f43a18451107e21042f385d90a2a069c68188f309be2ea43c588911aa92ea60698b9f80664092479c0c5018601ac0338d4b1b6e379c44880ed20561e2c75787ab214d210627e80d3006601ac02d875b210e1ba442084df1fe61dec3be8789112234d46ab8d4b061214248678d50908300cc6aa8e7b11223ee47ca483f821601ac033871b0eae36345cf8bfb170a075407681b71b9e121c4204451817a150482d853b00d61464287851b08a21c7438c8bfb09ba16c4603445181a600cc035805b0eb6421c3748451062e20fc26f8ebf249a3fca41fc31701a601ac02d8ecf1cf6433c8234743817a14ec00b806b02ce01a471d87431a4a146472584df1ca51d0e033806b00d236840768bcb017a14ec27e905b01a600cc0db88911b9e1e2c3c6855b0f5640343e0881f1ca2083c2d888ef0e8617b43ad8f2d0bce20fa228cec509be3b5a17cc01702ce034c019845105f115ae30f8c9088a340943df42f98c06005c069820f018606bc010806b02ce005c17c8d03034e17540db810b08a248a46a584df1aa91146033806b170a01943ad862302f50be60d881af00d6019408580c3017a019c0108019013e177c28c82f9034e15ac5fd84508ad702f400c809f0a1e177c03584dd0ad61c1c60386130b9515ae05e8019013e177c085806700ca1146648817a85f301ac5d48de7192213746f4401780d601940b3806716d6326462480ed0ad60be465f845118ca076c0a187ab0f7e005c30f8c27019e23ca613c61f0c06019403580671892076c5b5820f036e23ce6488c26802f019403580671892059c64c856b08a231940ed80ed02861ebc3ef8f170f5201940358c65017a14ec82d85410db6005c47980390082309c28c8cb091e713f43c4806500d6019c62480ed00d231f402d8891184e1464658850f11e632f46428463116923ce05e8019013a0b74034806b00ca31f41788c8d0612035c19e4891836e224200bc4fd1eba1e24032806b00ce312463280ed00d231f4085805b0032008c0d7915f114e309c28c850f196232f40208463022a020400b8381047631c48468280916b01fc11f876e914f00e4448c0cf01111146035806505f205d465f42f980ca) (ReplayFast.packedGroup 6 0x1ac03480650dda31ac3409232902b0c2418b8c5d0dda31b2259c8151b1a11ec0ba88af09fa145424d84b30072162c076806900ca20b462c8c7f019e21c2416c08300ca016c1428c5d18ce4664184852508ca20ac0f48c690c2648aa415c05b050a00e4041807b01da01940108f77096a0e643c488b518c2022462d81af2326306a142c03900f603b40ed80cf050a224240ac17501da030c034806500b6209c4578c29183a307c27e80810a4a11940ed856b1842035c1848447096a16144008c2d09d61dde30990a28ad722bc28a8d8d0967421c259433d818a0cf430644b18da21a02142c78b0f121eac25a8143017212c4142444f8b8e069a19ec509115d0316045860d0d0a05d40b380ed002e02f4034806500b61ddc41580c5067a076c227853b09fa143c2b58c7b1916309418480d7036e229c3c484b48ad702f429d850f09fa076c076806500b6118402084d10ad602e405584b50f122244617456b817a14ec2878065185e02f429d84fd00d2019402d82851905113e0ba882b067a03b430186130b56113c23080410ad6222c38d8c47073515ae0ed806509fa143c2b580ab0a5621b4616456b80d2019402d856b18ee0a14610456b83b603b4034806501ae21b460f88151859113e0ed806900ca31ec6458cb70612035c2c2852b0f290e6e30f844e818b005c306808b10561ddc342817502ce03b4034806500b603141cd85250ad631ec6318c8b194a0c240ed80d71ff515ae03284d118d613440328c9309a201a40328c8301ae076c076806500b60c247bb839919590e6e032882c818b005c306808b10561ddc342817502ce03b4062806900ca016c011839b18ce31fc6598c8f03b6118402080d7061212d43da87890ede22d411d8c8718e615ac8b482db18aa0fcc0d891828ad70b7417990c31851111e0ed80d70f290e6e00b86850c1a022c415877702ea059c05e8065088e0e6c29d905b0a461d4c3ab85e70bb2178c6288c1b0ad623bc2c2883a8ad716c4306439b82ea019430f86130c4616ac1cd81db03d231a21cdc56b0eb6149435c806900ca311c63d8c63191632dc65c8585073515ae03287550e362da4291888a888f1494076806900ca111c309856b16e22d6c5af8b63102b07a42c280d706121e52223c525017a019429d905b0a36111c44181db113e205406b8c92913f01a40328c930612320a441c06518d5205605e853b09fa119429280c300ca016c3ca84b50b0a200427585b30bf6333a223c0c5018601a403284d1102a31ec6318c8b0eb619940ed80d70612111c83e8f7890a31c74426c7190b6120ae426808100ca20ac287882d99661344664482b817a019429d882b0b5615ac416848316d1213603d8065184a134461744b58f5212d43c94831872e10b225ac4b502851dde045860d0d0a005c0b38065102a12cc3768cbb00d201ac34086ef07e20194076806900b60d3c15783e50cba21346418cb918ea199c2308041047620c43bb9214909b019426888e3109a31ba259c0bd0a7a1504259861f0c46207e363875a902b2dcc2688b688967031405e83eb06bd0cf60328c6309a231aa045c60d0d0a05d400b84d309b2205404588271c25022e40a801709b21834342817500d237cc40a801702ce00cc306868501da022c26c817500b6346c06684b3055e37b2045c8150c1a1a140ba801702ce207c04580cd01aa3432045c8af09fa05d407680bd10a23e543bd87a7089a022c19e8d190db620ce309854081173e543be8789006620cc045485189b237f219ec4d91f2a0c243c187df067a346c419c2dd01da3e543bd87a7214e1df43c484d90066008c04482e1036a374c70791691bf1207e40a801709b2134c306868502ea384a40ac01709b2134c0b3860d017a205430f853b09fa145428d8882902b005c26c84d302ce183405e805b10662054428905b0a82207c413889f0de2300c3ad489f904e39da441c0d31a9e06dc813481f81a600cc7f780bd0a7613f402d84d901da030c226881f096212d414285ff1abd21460ed80d3006603b401280190c06184c2d5889f10a2129427e886d110611346af485183b603b442887ab0f7e083c0db8d4e913f034c4138fef10a3113476548279b1a209a419c0d3002e136426981670066183407680691066184c2d58851110611345e788271c99220e0698fee90a31834309860303b6059c076801700d221446918e4d036e3d9c22648518c1a184c0b3801700d2009400c84a509fa03b46948e5b11224314226483381a600cc2c580ed017a01a429d84fd106621442848d291caa21c64488dcf0a4a11943c387ff10ce13aa428c0691c9d20ce05e853b00d21464727481583b6034c0768f9506121dec3bf87a71ed6207c25b84b521a112ce03d823b09663f242589178896708ec03d80cd1f921dec3d38f6b2346050c25980b5051118360b380650216019c306817a8c3306dc0d88d068c1b183430d8017102a135c26c868510661cfc30c4833802e136426b8eda8c1b005c34288510c1a18662c288328c1b005c4288619102a135c0b3810b00ce01940bd82030c19186646d861911dd214600b881509ae136439f4815902a005c2c188c890670fc4462481582ce042c033806502f601945b7806919021a1400b8167017a205429d905b0a82220c3b2844519521d6c1cc83d507c2089c2f188711066)) (q (ReplayFast.packedGroup 6 0x1af423b4ecb8eba23ca763c71906ea1cc438b4e15865e3852762c54d15dd3b0e24286489d83151c586c54516193afe40987fa895b12b41c14eaf890e158a751c05709512e7e14d8b9e9d231c0c382867c9cff1c3c389867c9cf716146764e778b2e1cf272dc58b0c1d394e2208e5305d9395e32e8657093e43fa72ac40f1e89394e0db83869ca30d6422b49b58b2a26d2727c3751c9b1ccc1e34e4b84aa195a716c5990b1a2aa254fc5910b3a2a7a6e9c7331ba538ae2e487169c3309746474e178eba384270ac2030881384e1ad90009c231cc41ed87469c130a6c7d74dfd8e563eb26fdc25d210937e602780a49beb09747e64c258bb630926f9c475240937c61ba841f08112e7e3998b9e9bdb02141754505810a14126f5c04f013d37a61a782fc9bcf0cbc17e4dd385361a0a6dcc34f1b71373e2448c6f822231ba6e3c72514dd371612a83829b870b0443883029b83155c0d185cc98df31bc2b34d179a2e2cd26dfc545237136f61ba91729b771c542044db984e20bf2646c469191936de5388edd14dd368e1ba842b080d368620381f7034d366e03e807b21cd366645990fd11a936362cb87389b170f6415c4d878e4a1c9c5014cd1841233426c2c7311e71360e2ba857708d2401a6c0c0bf0a8135fe34b864e9aeb178c24e90f29abf16ac3144d5d8b2a3baa6a9cac5169e1a345a44d51864a352e0fb84329a6b042c78d4d238b361cfa68dc0270359346638c875f0eb5345e2c68b189a2b1bfc1c14d0d869e0c0a683c2190191333e0c390dc88ef11dc6674d038d361cea552c5910b3a2a921e2c3c519eb07d407f81a699e7039c2a04cd18bda1822667c4690ca93336928873a837f08240df4ccb8c5a1a243244a8d8b2a167c5464cc984121822663c111037d32e62a28cb8998b1c6489648c5918a0602661c719229133063928f42997f1c944e14cbd890e3c9a65dc11121ed08b62c8822c997304448844cb5822246b2659c1110ac9227600b889c9963127c32dc27d0cb5329e37d8562994b07b40644c9382220e12648c6c90de52cce3498b32991f04441c34c8d84e2196a645c3d50781216600b8858990f09c432b4c838b1605f2447c017111d320610481b898ff16642cd858d154d31ee088856898ef162c2b44c7583da08da639c34d060531c62b28c6f8dfe0e124cdc727133531b6775899a98d716642cd89a698d3033c8564c6783c63e8a632c68b02cd12ce06b84b28117033c0454c63890a4772630c06123353176069820e98630c547db433d8d760cf2474c0ef11d122d603088b4915722ac6184c5b83ca482a62cc5d923c12ade3458ab698af0c7c8c84c558072430a629c0d71f3d31462928f8290530c4c414482580622092614c5db1851313e0fc9230889f07e42274891807222421f7c3ef239d3136344915498970cac8c34c4783fe3f4a621c1f32105310635e90e085ef037c17b482380be208a40dc0cd103530fe1b7840698771adc88345c583f2171261bc12b23d530be1918ef2985b013c1404c2b8cce1db2614c19b0b9d30960cd8c218b9a1c542064c1f80fa01fc86e4c1d864e032260dc12d0af52ea65d4886a983308cc3144bcf8e4a1ce25d4d0db17521b0c4524ba991d644ac35d86b910952e7e1ba83c2957f0fc47834ab584060cbc22e49a38e5e23ce1f887468f231cbc8e243a58f22000400783a491df1c4c34148e38c661adc32b48db8e2a0f1a464c36f0811130623084c0918b41b40c148b785be3df23b6d0b70ed922be11f91fe914f014c09e46198c32345c6e848a38bba15da450c6970d221a6c5a1489f93462a4c088892691172c0c2448ade910f1a2434b8695157d220e55c88a1156920ae018882a8b8b041c2e2487181b242ca436c54f0b99210e38b8521107718f4016482d881a10da415c0cd20510fa61f48746904f1ae431f84f50d5920562f086858ec6494a2b5c1fb086912d612182a0867b0b5417e41678e461cea00cc6672425005e03380170032059c19e84d709b2370a19ec06700ca312c26a8c4e82cf019c03280190d0a005c0b3833d02ea310219ec4d900ce05d46cd4167867a006400b81670216080c2b584d309b212d46c388150c1a209c03380bd00d601a482d85410eb61ba467a8da31b8e1a040db86671085209e03385151b75205626984d900ce209c6dd456b867a02f429d81670032019c032856b183206dc101833d002e042c05e860d20b6150440a8515186d2056032806700d2310c5ac806b0eb61ba462786810cca210a306c5e703a915ae00c801700ca019c4138c36896706dc626433d8032005c0b384b3067912d60338d8d173912ce26c86130c4a019c25984b503be371225ac0671b3512ce26c862500ce366c26c84d300ce12cc6dd8067104e33d2259c0d30066180c0db88b6867b019c0328019002e2d641cd9229187d0a162f1857a818b070c04f408b807221b202dc7c70511006600b81670d0a183404580c5067a05d42598025003212a42d585ad050a205425384fd01da030c032805b104e30a460e80810a4a11942b581db1842035c1848447096a16144008c2d214613aa40ac06900ca209c60f42858032009425384fd0952156c076806900ca00e4142888718b10a160418019004a129c27e80c3017a019402d828518ce15042928465102a20b462e9199105607a42ff8c68905b) (q (ReplayFast.packedGroup 6 0x1ccc34142198d7a1c6c31986550cae095413b82690432179424c875b0e421bac4f2806500d221bc64ec3d9057d279681e927690df216400b8fcd10dd1c8638d86bd222608642f286330caa126432b82770d5e30ec93a80c324fa4a1210cc6bd0c660864483865484331c6c35e8633224a1acc61d83270caa195c13b89e504320efe374875a8433176c88986b3094a119c01282250e423a241ba909d0b622a442fc8ea7043203241ad8079193a0efc0c04e899dbe3a2429d8079057d3a261ad8f7b03263a22390c5db22260f643908e89839a042c5488ea124991c86202909d0e422a4439e929293c7278c74452778bca3ba493b802ca56707b40d652b186f206b2926ca91249a49b2940d28115014abe060853aa55b00b40cb905694db29742c78a6ca5570db48b952a993a21a4c4d452a7896e2c8a952c6d10d5d49d616c903d1dd24954945857124e94a8e6178ed6a5431af432b4d1b9a360b6a449c1ff0811223e447801710ce224a94fc70d200d32c60cc8cb0a53b0c6c19086aea51b4a34620529b86360b6a949d24d25254a6605f853aa52f015c32a52958d7a46d2949cb0b10ce2cc2948d28524494a3e1b7838ea51b1af4319912524494a2e234802ca51303a429d528781da050a942cecd09f549369268ae493ef11d427d49e393ee167c4f15283817e18026ecc531224d37466ec843b1ba1467e2c2919ea50329542088a16a44b18cc35e8c3b0d66091492c4ec5a44a00b2586cec5161a2bca93fc1950b9949f62f2819b24f7153c93cc5ff0b9949de92a812524eb065c084815d039d27963688c3a93c7277c4f1859b13c908660c9842b043249ce0a68200a4e31ccc69e8716a4df0c7433f526d8ad22c2a935c467219149a6548873ca4cf0f1c0818716a4c70664635525b8cae1c4c1c652598d661b4c16d4123824600b24b5c96d0b3625aa864c37106e600b2750d05b0e7934f61bb8d3c8b3325cc4c4859912f939b60fe81809a7b0de401648bf80c222fa64ecd3d1cda3a8471f8e99193a034433290c88323064408e8219039949562f28ee9005a04942bb51138bc2444a928c1d503a608640d6524d958e120c585524982560e52744c9a713f5380e7448e6d0876380a1d2c0630749341e39a871681f703ec07e8716844b089468352458bce42ba910c5db0b9541ee3198c878d76321a633c23f18cd41e604781d09963155c2e64c8d9e8a1cea610c6330d760b543578cb1191a066c2ed8c2108160cb40ff907a991b323435d82d5013609c418050019f421eea658c6330d760b54357871b248a4924646871b05aa18cc35d86b30d5e0d44800870f1962476427a9183207a48847804c8d85aa18cc35d86b3191a13ea210c42120f149261a8819b0bb63084205922520e9491635d91f58bc247d2800c40d080e064c0cd84210192009427d9001089247621a8c08f06a20bfa920c04f01412b9e7ef8af0953b1c1c77e4a8f951e16742c88a9c951f2b9c2cb8a8ea47f1c9c50a523da2d6073a91dce071ce210ec746523383361742918c0c1017e10d25a6c68d169948be7758a04a4570f7c87c5229863e10d28a4d1490e71486e8cd838ca4331c94590521381a601c2905c4892415274e4ca825d13a535fe2438d7ea417121c5444a838912121c5414ec58a8e3b12299c533019148166608b1aa3ff17948d151eb8e221544803483b8c7620ea83ec25d0c9518f631e907ca3c312542bd51dd87a639463b28e50a39f103c70451a384ba0e1c1c1810b0dfa43fc2bd519b84ce09cc01651999bea279a8c8ceeb13cd461e1f590f8a3071d9489e51798e4a1c9c4ff517789da45c63ff8786a2931bd4325513d8d7e3bd2543c489090e2a1a896c2c305cd44ae05d880d0be9183604b860ca21309746265107830a073a87ec5e721f943fe23d864ca1fb1afc6624d159a2a16e2868c59921a143de03580c8a1e71a348aa50d1890e219a862d09f0999430e2448866a16f09d41f28f14a1673d743fa50ad87da43e2851cc6b212b01440e950898e1e1d1a841c40d227a1022370c3370dc13c9e2418f26a0fb0a5434150698d7a493a82ec6bd0cb931ae0e781d301b60282504c01d005612924fcc04b0575272638d863122e126de13b865c936b1c9c39189f8934f28242cc89e4934326844d389c90b3226ea4d0c9a118d626d24d0c9a10b3a26da4fbc9f70b3a278a577c66724312a465488c7f151a2bba57bd03d080d2a465488a9f20b92ba68b5817c95232ba457b859715214176558858f16252bbe57785931531416e393872314253cce2f2812d1e6623f40e95057a07a1022823c7510cad40f61bd837d005940ae06f85409ebf045c7af820e9f4717947d15029854a1d1a813c5950b3e2aa2812c58b0af940363928e769c131ccc7045007898e1a0a800c71b0d863bd27d1c5ad1f45394e19b8e529ff7080c0e74ff58ac21cfa0b3c68f02cd1b8e19b86e29fdf0b941c34fdf8e4a1cea7eec1c1034d3ede24d8fad8d8619527d1c12d0af93e7e2d691509f2b162c3044c1b8bca306a7c1c6370ca93d1e7758a109e8b1c8c3928b1c9e87162c39c4f398e26101a796c59716213c262eb854f0aea447c2348055094d3bce34c91b09db718dc134865695c31c8c5704ed98c6e09ac32b4ed7a0321a02769c3750852101a768c2551bce10f2767d1ad1dd6042c2c585769d9b) (ReplayFast.packedGroup 6 0x1bca9d2c70d0bf217fc94c81f926294e8e8cd83909fa303d43c587870f1a1eac3d987c11eda3f440c553a18b5e17e22ded1250945144628885bd24194e7e00e939d805612a2322c6450e0142a60c190a902f54e6e6e2924ea7330a6c15f4d6785360af2663c085198d186630c8d66a72f17b430353958d8e3bd240bc0310d3e2e9440b8784a38f14948e353938c621cbc3419029249d23be38788eea72333643238ce4a71f17fc9c6c5d50ba14e2e0d9820ea7131ccc14d86830e260f0a72bc6c31cad43fe2a186fb21fe4cfa6c5c29b069e362a9c3c26d24914e163608cc4a64b00a42aa90cd264a172a9c1c2f1063e10340fb80c8a70300b40d190568cb71b14250865aa6ff0b5419e937d86024dee06e809e86d309b417e410d86d204341c2537985e21f127dcc32d0d5d206e7dc881aa6ef26ec24489b0a6eb171c7884241847609041c1537384760a2a9b8c6fd07054dbe3f98808a6db066c6f8536b80ea3fe67fc92e0a6d3143c06f853ca6cf08bc314536585aa45829b1c4dd18054d863c48890a6bf1464251535d8c0614fa9adc0df0a32432a4e6c71b0e321c7c4e6811112954d661199186a6af1d3c3aa86f2a4eb1c6438e8b2324ea2bc268bc7190e3a2a424d0c71f0e321c744d0871b0b32097468b8afea6ab1c6c38e9020a6a71c6c38c871d15fe2c1c34b8a98a6a303740ea534f8bc64c1a9a6c0f9089d379e2088ee1087a0b0c6f3534b811e0c0a850c71d21414d2607d802ca68f09748f35041803a41029a2c5e3093615d2614c4f71851224e0fc88929c6b0c4c18783071c693f2e7e58fc8a6871c742eb875a9ebf03b40ed8f5ea68317542f081a6a56b011495a52bd809e449a952c0550ae938ae715840c9b931b1495e4d6d8c724a92687cd6d1b92343a99fc5e50af5425e1e69096a67b1b4485e5067864e3d626e6c757039d35b60db8d0e9a270c541464c2b8a5a30aa5d2c0cd00e12de61e9829b057116a62f1857c86bb1d7c2d4835c96ef2de45d281b716ed2de60da81b116f1340668081b50362344a680cd01036e37326b3cceb1ace06cc6b64d0f9a1e06c467e4dc9836a37223eec0cf036e224483382168427084c3e087dca67700c4043533981ea050a99bc52510314cd607a818ca6674a0c064425184a20b6a998c43900dd4cbe2d981a69f973f2c19d4d9583ba3652996c0e90a794cae2c185a0a6531c9c39289e0a64f02fc29e51fd83fa47f298ec01b26394c960fc81a4a647015c0168499261933e603f807d19f14c863da87bca63f194498647d3847a0b7c3e9405b861e016a3e8ccdf19b21f4466e531d8052129a98dc307067d4c6628c8870a62f434c25f800f801e00547aa4ebf9d7e1b3296ac6bd222d22d635b92d480b722d402d531589ee4332989c13307294c4619584b4a00b015c8028280a61f089c8c3530d80ae0a02985c75123bd411e1f38275071a1c3c38990470e8d4c26864802d023e0e3a8a4c299086d0e8e34a9148873f0e7c1d181e702854aae2ed8cc4901f1c7c95545f58bea06343da880ea60f1ae466153058caa4964284928ca60718e433f5301843e109c22a52ff89f2172a97ec3d5044e11521e5c3cb212d4bee02b928aa26b143c89a52f980ce415c07f802ca5ef16d46eb52f58cce198c74e52f383da3d62978c1cb0eb54bbe0e281a69e9b01747a652ed8e9a3c1c3ae8540a5d700cc07781b101a6063493b8070a5d307a42c09286a5cf14ac90b41198f523d7408c52e581c601940ff80c8a5c70c8c06452e18a4a119425e52df81de07640c6509389ba13fc84952dd8c0a077c62e52db81fe113a3cfc0330f3d112e225875aa07707a481d52d981c6184c29d52d781be143c04f801f09f54b5631986ae90db175c43652d3882610f2968c63921c54b3e38784089f0f14b411d8f86a59b139435650e98bca43a2965c1871f694b261f58180a58f161472052c58e261c2c1e352c386d610441cf43538d821d941a986f2987f0b5461f52c1a1c60b5479c50e38d76438a259c03909654a9635a92a4a48b026c92252338bb648ca62cc6b918b131560678c549963176c6584ed98d8a3b6289dc5d722754706398875f07ba4702273c08109cd3dde02f8f76a2631d9c89850bb83ba42ea7c3c6671f0e006295fc1db250d3cde0248f369fdf3fbc22052bd84e2493a95dc055094930662d588a2911f16ac60c42198d7a086413a83e524b5086635e8219111e026c1388d0c911f0864298888ea4af22ac92b4ec582960f1a4dbc70d0e1e042224fc6bd093e26da447c219111e1af431986550cae1424912488f8432179c35e8edb0c66195424f8497111e13dc61492330aae3b12447c2190d7a18cc32a849b08f63b6c548888f092e127c2f392ad207a00b408e8197081a074c0e7809123c9086635e871b043209c41a78303011e444c29d52b98c624ade399829b200d4ad606c80a0a52318d424c8654a4fb05cc0ea526396462b1c2c78b0a94db29b453348598cba195c31a84a48433086442c927ca4ab1af425089b690b3179435e86330caa195c24c84a104aa09a4948885924aa00b42b89262a5270a4c129528582ea05cc15e485990b2005c7d3887ca4fb086494652778f6a1df293ac59d249b1644554509d8cee1c5a821c22f21713a260b7816d057d1c8635e924f0c620a6c3908277208521be0ff84328e43))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6605580b90046336c0eb852f19da07f40ff8fe719c53f2e05c802319b61994295828d19da07f40ff8cd30732338a406cf6b0172008c66d880d0cbe3e141468cdd1f96334c1cc8ce303fe33b4293919e9f9707f46768527116f1aa4674480d8156008c66d81d7116e338c4068ced03fa3f0466948b783fe33b4406c527226633a219dc6790995008ea1f802304c3035c06a8cd727f2305a011d43903ae338415682a5182e33bc66c805d288a20343c18ced0fbe008c671830b233a33a41308cd303de335c21d88b7286e33743548cf084c33384156802319c60c2c60b94450f061f7c677880d19da1dfc02e8fd9054a3364a1c87b30f4e09847e58cf119ae07b4a23917b0676113416f8ce71dde3372011d4390f4e3f640eb81fb03ee0be4669917b19ce09840a18cf10046312aa23c1d703de07b40f893f119a633548bd8ce3082e10440a1807d031e17cc7c642f983ae07ec0fb81ff19a645ec17c8ceca8731deca229438a86f0c34a1b544599de50fc06a90bf00ee339426c904519cd3f669ec8fd8a87701d426f84d919ca13246734fd999b23f64a1f53f183de07b4a1d4fd9a84a305c01a839701aa3fcc3bd87a7288633841d78cef19a63f647e593f119a9510e0fd81f7287750ec6695441a7de338a406c1fd03fe07cc6698fcb19ad17de2bf92e70bee20343fc519fa03233a2261c5850985098613081f1233e335aa1cd425182d0986a12826100fa33540f6943919ad098660b8ce3063250e466b81ed03e63354676852f288200d466c82a304c2035466f544183e633b4297831900be075c7b880d5287f50f466f54399f9633ba8cfd42503fe33b429781f719aa01f40eb8c1701a650e48cf4fcba87a3f2aa1dcf6d19a93f2ea1f8cf1182e034c67181d7018e337c185843b1ad60e5c7c087e50fbe43047be833f07e60b7436d8c2f0db2337433c83f519ce1f4466a943b03f233b26b5cc1719c610ec18580d327b2336401a8fcb05be33747778edf19ce197c3548d6b19d150fe60b80d319c650f466f86dd18a61f6c9ec877f1f923362a1ec2a919c150ee06981d709b2161429583a506160a8c66f54378dba0cfa130c07d03ae09847e2519fa33e50dc6735439817e030c1898319061a33746718cdf23ca07ec1548178a86f01f47e28037286b4114672541b80ba0c5c3318e7b9eaa22f640c800511791b2e03580c923020ca418f8cdd19b61b2c66f4023849633741218cd9004650d433c941b1cf6339aa1ac02b099a339c2c2858319da33aca19c1ff187950c633c84cca85f03a466f542b89b202e4054830500d21194a15865f1dbe0a8425a8cdd004e3364183803519be01c43bd87f3097a50b4669858501d241d4676542d83f60542a15c0a91ad6098601a8260a85301a41db87170a42040c7748558a84f118c2765425855a3382a11c3a90cdd508626f9223899a119c6725017a02e33c2147c1e700be0e649118f8d1f321f24008828ea447002c0069222a83f0c1418e831f19b6338c11f8399240f0a3c3d69206a837506ca0ec0e3182d506e33c8ce719de032c01a84d900e21dec7d080e922de337aa0cc60304293d867b08070a82f33a48998ce68887110c623541589b233baa09c1ff271f1aa49c7860084c333841528cd8828b01943e387cb1f261dd478b814502860e6400180f522f6338467182b303ee460466c80c919ba0c7c1308cdea8234f8466c540f802600540a187ad05111fee3fc87fb1e2e3d5c0a18011051150361f981af0349502e0ee830b1031502603f83111f195006a029401280f056c670540582c633827f5c309061e337c7f58cdca803052c0a6940101c642a2a00c14d00ce0e5c6758b7527a2305c0c183af07660ea466d940119ce500e84f84c6a80302ac05c84d70a5a33c4064832719ba08fc9ef8286a7ff33841d78cdaa2eb14848ba53fd8cca33ba73dd0751cf54b9629592e519d94fee0088286a7f305c467053f799be4fd615a8ce0a7e70ebc67053f183da335a9f7c3ab19c14fb680c8ce6a7d701843cd8f550f9a0054278526180fe49829f4c28d1ef23dac00088bca7cf199c2968f890f9212fc00a8018a7cb05dc67053e380ca038c83a46cb8cc63e143e787e70dba198c18486caa7c30acc67053df9ed63fc29eec61b0bfd4f6e03b8c169fcf3f9c669506fa0de0a229ecc2a519c14f5e67093d582be058c60b84d719d54f4e00c8ce6a7a3057c67053cf8cce118429684c484c308f416f82611f560b229e6cf7d042710ec0ee8212a797023c0ea4d6381c60b021b4c6c1069e0da2687cd0f1ac537de21d8df6949f29f4527841114254f265088a7b082229329e3c4b5058149fe069820c9ae3299c48f8111133935a62ed927e99ff33fc6b88d0f1ad135c621d8d0f1ae14f16230916c9687222c5a153c381da3dda9e0c057095546ae06691aaa137013409e4c0d80aa04f23dcc1e11e2e1ee43e08143213606325e9c1f702112f2e5e586630cca30325e5cbd30cc22f2a9dfc14902114ef602893549193068446453038da24c0a9ddc01309794ee620681f7080d4ede11086288b7f07e42df81a8a76b037c28d853aa7671c4c353882ca76312148b353a5a74a3b2a9d7c10503494eb63238a92947327f451c841114d128fe51f8a03082229ba9d2c75d274a184c55f53ab8eba2afa9d4c1b318d14e9e35a929d0da6) (ReplayFast.packedGroup 6 0xbe40308cf10656336c1938cdd047e02d433d93fd051119ee17c806119e20cac66d80ff19aa0cb4671832719ba0fd411f80b522f519be17c806119e20cac66d832719ba0cb467180ff19aa197c932406185f2018466f831b063a337466d866f0f8e19ec32f8f848cf719bc3e382f900c2337c18e8cdb0636337411f93d300521332337c0ff19aa0be40308cdf063e338c18d8cdd07ea0c7466d823f016a3f82030c66f19ce018466d82f900520a64266466f80c2336c33d8c1700ba03fc66a82f90652338c130866f00fa02d429687990fbe1b2c21d8a5a8d970984a1b8cee8cf703fc66a82f900c2336c1948ce3064633741fa8ce327f2335c21d82610fa60a9c66c467184c2199c916941080c300a433d82610cde018407f8cd500fa02d47c68029098e339c9eb93e68cdf0be406080ff19aa02d401080a703ca07640f18ced19ae338c83a93f9065233c460b8cdb0cde339ca0a8c2a8cdf008c3658cee85f30be4673833f8052131a17cc2f919e2008401180c9019619c466d80ff19aa02d4333852d1fe10be601080230192032c17c8ce30ce2336c03080ff19aa01f40818101016a00a45ba931719d219bc19f87730e2e1a9c9d98cdd072e08fc7a987c70f923e4c4008f8d059a062484e433f8cde1b6436d8b75004603fc080810305f2338c98b8ce9004203240658cd5016a03ac1de8c67086e10d41f984390692337c19f87d90f6a316c7e5466f96ea008c07f810102060be4671931719d2197c33792e319cd4c5e35286a918ce1c5a971c02100460324065867119b603fc66a80b50a4a3fc67f893d7262d427631c909c98cf0ef441642f985f21b3c07f8cd503c619c466d807d0206040405a802316ea319c32f866f19ce499466e938f0d5233b4674852b0b6a4faa932c0b5047e0fd47c2917b8f8e3f867c982cc98cf008401180c905f21b3c07f8cd50ce2336c01487731fc2319c6744fe180520be47f084cd19ce1b3c07f8cd500fa02d40f1867119b60184010802301921dcc3cd87cd08ca008c27885b30c013f8617c86cf01fe335403e80b503c619c466d80610052008401180c90ee61e6c3e68ced1fc233a42da909d89e211944094fe199aa319e03086a918ce33723b9c77319da14ac409c4cd19cd1dce01186d90a6e17fa367c02100463f8217cc02100463f8467886cf0ee600a42668ce719c219c466d866700c203fc66a807d016a078c7c6877f1f12057c9ea82f9182d1dce2968529282d1b3e678867119b6018407f80290cf6197c6788cd503c601f405a879910261b3a33dc52d098e339a338d3f3020604040138b75054219c467386738ce619ec38b46718042008c064941d0042008c06480cb16ea040c0808027054219c4678852d0cbe03fc66a807d016a4274a0a8772a13b008401180c91fe30764770c0e719ad02d60138b75060a3b847f88cf122f60a8405a8cd30202040c33840b5a13a339c05a80eb24ca0bee011844d028633b42c182faa4cb0c140108023019233bc84e8ce701523c5c3c0920781c6305c26c8076a2f73b84a1e8cdf0616510284ecee1213a3fc4678509d805250c27f8cee1061a50fa7f5cc5b19d119c6338909c9fb318046764fcb99da3d8ea0985570c013b860108cdb187b008c7f54c318e161ab252dd40719ad25c618b85850cce481a003c7cf1ed61ff43bd84bf000e01d23cbc31305950516011814505f730f4675414581c6051467393f919ae01940118cef09aa03249fa8cdf01ae0bec9f1832b064e338c66d8cdd03ba10ec3328f850f961f243e087db042a1e5c98d42fb99de339c678866119be0194071802301920c1452d92e3054e0a6466e82fb19b20b7c4b84a5b99de339c67886610a5a4fe466b8cdf01ae336c9f093170572076c0af8cd2828b33bc0a293d119a50516263846719ca008c2378c3119d6136c908806501c60324182847327f2335c09f817d05660ad41f583f12722196466f8a5b15722a4c21d8ce30b224f8c0a28cf09863184c96c85fb203a1afc2ec8522828b4fe466b81db055a0acc66d8cd9028a4992406cf57115d0be60388007097d008e0118cdf05f24fd460b402385f2305c67780bf18621504301880d0dba33c4770802319b60c24670802319b6031c1598cd904760a2432f86d89dc34fe466b80d70046336c18481d7017e1f2c3e093e5042a33ac21d8ce119c6057c0ff8cd319da16040a24c318db620360118cdb05f2305c67793e119b208ec19782b927f2335c06b830900c2075c05f817702be33ac669880d0fb6314c67181f703fe3354676807d0b023e340a28fcb0a4e0a246738ce90cbe44ca406c02319b60c243e482890cbe19942658ce685f333bc0118cdb05f2034c66b81ef03da07c46698cd519c60e649f88c310f5e3c5c0028f570f0250ec32f8d12861f1bb42a042f9901a008c66d81d7061e339c33284d9262e0c5467182f91ec601da187d01919d202040118cdb287233b440681d7283633c41878c6180e650d2187c0810046336c03081d7017e1dec3c0877f0f4e1ecc8ce87c118c20c3c1848ce319be07c40fd81f728861bb466b8cd319aa15048bd85b50c06063c7708214901b02fc0558fd919e250e4676852b0a4e339c674880d09be44cc67285090da214f2406cfd919e202aca1c8ced0a56339c4068ff0a873008c66d81d703fa07fc6698fc119c5)) (q (ReplayFast.packedGroup 6 0x3e011802100520184669833f19ce02ec66a800f0a5a14ac2928cf119da33a42e384fb1df2313c66b853306560c841968cdb19be338c0a288cf182d003e05d8cd500c2334c05a80eb0042008c17d8ced051a051c0078cf10eee0324073900b19ae111c66f400f867e339c1d28cdb0cce0bec67681470d9e0a340308cd3016a008400781db218e335a0a3c28d074a336c19f8ce700c2334c05a85fb028e19c46788667051e338c1928cdd1f0a1f3c3fe91a1279e33a477b8ce4828f0a341d28cdb05f633b419f8ce700c2334c07580a704c2337c3e983210636051c6788cdd0f5e199c4064671851a0e9466d806119a602d4075832d064e338c66e81e707323ff22fdc28d074a336c17d8ced017633540308cd3016a03ac2e38ce9010217ec3388cf1065a338c0f38fe48ce302ec66a82fb19da171c67485b3051a0e9466d833f19ce199c8d345fb851a0bec676806119a603ac053826119be1f4c0a387a910021b2a146c3a519b60bec676833f19ce018466980230b0633ac14682610d9e337c30987d306420c6c2fd8cf119ba199c457924b0d950a3619f8ce700c2334c2c18ceb05f633b414681db2022335a146c3a519b60cfc673877319c60a3418f8325065a337c66e8cf100fe08fc577428d8ce20e9466d828d072e1dcc671833f19ce4ff41d28cdb017633540308cd300be02d401392611eaa337411d840322d210b466c82ef05ba10e47a88cde851b0cfc67383a5051a336a3b9c33f19ce018466983a519b60e64146c28d19e21ddc9fe80b5074a3de466d428d851a0e9466d833f19ce02d43338f790ce30bec67680bb19aa0084011808119d2171c999428d85f633b405d8cd500460a340408ce90b8e1802146c3a519b60184669805f016a3e343e4828d19e20c9c7a98cdc851b0cfc67380b50cce0a321d2c2fb19da0e941918cdd00fe02d418e8cdf04c20184669805f0652338c0f3879b0f9a1b2c40c87bb004619c466b843b03ce50642fd46cb8176335419f8ce70b66171c6288ce88ce30e941918cdd00fe02d418e8cdf04c20184669805f0652338c0f3879b0f9a0bec67680bb19aa0cfc67386710b0633ac30b93751e2233a42d98c508ce30e9418e8cdf04c20184669832919c6079c1918cdd00fe19c21d2c2fb19da1b3c05d8cd5067e339c0308cd300be02d40108023218e335c06481db01c6305c1d2858319d6184c2fd85c719d2020440c877b240e33ba1d2c2fb19da02ec66a833f19ce018466980b501d61e541d2808109a633a467285c71ded19c605a80eb0f290bee17d8cdb0ce2098466f831d0d9d19c619f8ce701d60184669867103d2161405a88cb1f3119c617d8cdb00c2334c0f4833f19ce161405a8397287a337c6708261055a0a943388c1719b200d403887850ee63d343fe865f247119c61568cef09b2305a17dc67119be0cfc673881319e2199c36586cf05f51b2e19f8ce700c2334c075831b063e337467183990d9640ea409c67119be018466981e9067e339c2c280b501d60c8436787950eef01fc04088b719b919c613082fb80c2334c0f4833f19ce161405a93fd001f434c00784c4817702ec17d8cf1004219be011818f86423fb205dccdf00c2334c05d8cdb0cde0e646718397031e0614014801b0042008c338806119a6008c0c282fb19e2337c0c7866f072e02ec66d839919c6204c676826103c202d403e805f0eee1e4c3da80eb004610dc35483f31fd5204e0108029003610dc81e8f6308191dde0308cd30176336c337839919c60e5c66f818f05f633c40c2833f19ce00a400d80210046149467486a90ce310dc81e882c8cdf337c0c780bb19b60cfc673806119a60084011866f19c619c497280c901ce305c40e8cd68ce3337c1308a5a8cdf063c05d8cdb00c2334c01080230192038c0738c17119e335a0c7c26105f633c405d8cdb00c2334c0f0833f19ce02d40758023065a0c9c6718cdd07320fd43378a5b031e14ac2d98fd885f702ec66d806119a6078419f8ce7016a199c29686710eee337c13082fb0732204c67147778ce20cfc67380bb19b6199c0308cd303c203ac011831b063e3374671823f283e0fd41cc89710b0620a46768ceb0f8e1ed43bb818e8ce31b3c19f8ce70a5a02ec66d806119a6078403e805f016a1e647ab89b719be19c400c88bd182d26de0308cd30176336c670833f19ce14b40f080b500fa017c3cc8f570cce0abc90a8cd885f70cfc673852d00c2334c0f080b500fa02ec66d86671ef102ee01180bb019609847f18cde8177061417d89b700c2334c0f0807d067e339c05a80bb19e233841568cef182e19847e740bb80fa018466981e1016a017c0c282fb136e02ec78b80eb004e0cac1508397028126de19f8ce700c2008401380230a5a14ac6788ced06560a8406483790212155c94142fb936e0ca4367806119a6078419f8ce701d600840118cef0192481c3bd87a705f526de4db8cee94b70184669807d03c203ac05a8f76936f061419f8ce700c2334c0108023136e0cac36780c901ce481c07480e319ae1dec66f87a71eda0e5c6b549b7936e39fc33e87110211204e18f832519be337413092608fb3509466d47d380c2334c010802320ee03a46718fe30732336a3b9c0b51dbe337403f8f4c8d971eb4457467ba87a336a337c7b70f9208fc17cc399050d0186014866f1026) (q (ReplayFast.packedGroup 6 0x2c66e8ce319ce33bc12584d900ee00843bd902d19a90086201919322d206b42ed93ca8033000400380bd1879002e000830b19c60c1c66e830d19e20c2466d93ef1ddd000600380e70002002c674801927d9002e0348cd3051e149c005401980d2334c003828f0a56039c005c02119d900060c48000800b039c00340018032001466d8001027e337c0348cd3000e032c1478c1700ba3dc40178003006e00d47bb8ce519b20e5c130400180d2334c00380cb01820a3c60b800f00462dd403f808100fa02b4000800b19ba33a466a8ff30496100c8c9877b22d206b43d386bb0b8205049e5844b20a5001600c806919a6001c065828f182e01740308439000a1dec3c081470f82335c0ed927f103201f40de4005800e032c1478c171fe606240008004828f11146704061803201a4669800700c2051c0024189800e01a4669814783b63b82002c13f19be01a4669800701960a3c60b805d10323e347b888bf0ef61f240028077051212dc19f406180d2334c00380cb051e305c03f807d015a337466a88311ec900660348cd3000e032c1478c1719c6079c030943f000e032c1478c1700d2334c67181e700c200640348cd319c6079c1478c1700ba001c065814710321dec0c48ce5047600bc01a8cd904c3090c00380c1017a0a3c60b800f0542197c016928b08ce33a46738fc319dd08ee0348cd319c6079c1478c1700ba001c06581471ee106261478c17006e06220a3cce300d2334c000800d028e33640c4877b1ed60be49ec8cda8313001c065828f1fe6305a0a3c00719c63b841478c1700fa3354000806919a6079c00380cb001e008c21d90ab1f9206bc3bd81a50fc20fcc20d40198032338a0a2c61726e90066003942f028a01f466a800b072e01a466981e7000e0a3c60b800f0046039c66b843b02823ec43d781af0fca00620a2c39700d2334c0f3800701960a3c60b805d10323e343dd87ab00d2334c0f3800701960a3c60b805d001e008c07380e919ae337c7b6843b21763354a06927e80d3003c011815127fe01a467393fd027e337c184828f182e01a4673800f00460544a00800701964f5c3b6413f81d2001a034d405001e008c0a89401072e001c065828f182e2dd407380e919ae060c66f83af075a0ecc1d48cdb19c6431418481dd0cbe4fa2003c147028a339c035800700d2336c184828f182e098402e8023027e33bc064832719ba01fc0c48f8d24c21dfc32f90bf2445062609f814519ce01ac01180c9065a0a3209fc14519ce0c8c11d8ce919e20514673802300d60c5c146918119ba01a466d823f028e001c184800f1f0a1f1c3e78f9310021f9c16686cd07e61b6c29e84fd09de16cc0c4813e862f08ec6748081062e051419fcce70647197c2654317828e001c0348cdb06120a3c60b826100ba39ea146cce3004607ac0ee8ced27ba335a11dc14527d9051e0a28ce7028e33c4294919e828f08ec676800700d2336c1848261051e305c0a3828d19c60514673806b20e908ee003806919b60c24130828f182e051c1468ce3028a339c03580230a5e405a0a3c00f004608ea0a2c00f0046051c05b8145047750040a84147851e305c003826100d2336c18493fd074a33ba0a2c00700d2336c184828f182e09840118cd3028a197c67783a50a5633b49ee8020828b001c0348cdb06120a3c60b826100ba051467886670a5a23c473d414599a6001c0348cdb051e305c130802319de199426c88f11f7633b4010814519ba4f7c7c241459136419a034c069064633741958cf1000e098467786dd27b23e5c66c406980d2008c0644007800e337a00ac5090a79001e677867b000e008c331866519e2339c19090f6800f0a3c60b800700ce01a40358cd3028e336c67384d9028a0c5c43b839919c633841578cd9047600d4038877b0fe63dac00a828919e202e422184c319d90c5e003828f182e01ac67384d900d2336c0338147072e0c5c66c82af19c105161478c17000e01ac67384d900d2336c033814711de05141cb8733078e0abc66c8317a6e600d47b0414599c2001c18b806b00d21a041478c1719ce13640338cd3088633b4295814509850c5e1478c1700d2336c033814719c60c5414640078cde0a3c60b8023062e0cfc66d86811ef6032466e80071f0a3dac3bd8c60867f008c7f143178cf619bc678828f182e008c18b8f7b019233740038f851ed61dec19f8ce70a5a0e9219fc28f182e508419f43a589b21db219fc28f27b50bee1868f8c851f4fdc9f0828f19e201940718023019233643ec8cef0dba0c1413093f919ae198c11d82891e3a1f2416f87db19ba314c1928ce2851f019407180230192098419793f919ae0c9c1968ce308764f843e84019834a0fcc86040159ed61fcc00c801522d90a3666981e71fcd051e1308cdf004601b4003882119ce034c66b8cd3028e160c675817519c1051e669826119be008c03680071042339c26c80ab014e02a47f6806919b61994a0787fb097d051626c87f90ffa3c5c3c2844d000601d2003cc1704c2337c0558321063a0c6c6788cdb19ba198c7c2814519ce13640034145982e034c66b940719a6098466f831d19b60c7c6718399064233c4331831b19ba3e147b5877b0f963c5c0538141000601d426f9434827f06b466a40bb89b245b205ac1df233901867e08cda8043008c2ff813f0e85) (ReplayFast.packedGroup 6 0x436479e914b017a015c0358255004a276439383a30e72289c34591871ca2289411880211cfd09ee09983e11e7a1794635822703aa45ac45740bd88f6095405e427987c23cbc099914b0e1e0fbc86c825506e6414c46f8a4704f2015c510802d0932291434c847b0c9d09e61f08f2f22961c54099837311be436438783ef148e288413c802d1e9a28c412a827f04f629141d4c485017909fe1f08f2f11be04cc86c914b0e2a1c3c1f78a47144209e480b8373267e244c3ac802d1e9a28c44b180a5010a09fc9488a4484ff1a642428d4e84f30ea413f827900ae013c5188a4512c64cfc2428913010a34da829c371229530e63618c3895df1cc4577503b8bca15f2816d2af054129465288697145140a638e8a9118210ede1db8ffd2851341603d80811a09170e2e189f6a02f3ba42bd45078912141a7c5c0630a5a3e2a23ac475079d3ff638b880f8aae203a789c2290bc2073a407c555005911d623a880e99d30f8422a4cbb9f4a2a1a2b6c56d1e25147e28f90ca8fb72cf45a989d519762c221ccc3991efa0c2c67487da9b973c4493b8fca9b2f02fc2ff4d958d76190416986ae9b1f363c0f081db03ce372a6c7cd8f03b2078c6cb4d8f9b2a363a7f8c6130a713fae0388ba5006600027f3c2d5203d2b6e2c08cea880307dc20093ae95972a14565848715b53f96403845d046200827f1c5ed155125b638e908080cb16742cd896c808f019402393489fc3012c2554fdd8d6a1bca7eccead25ea390a7ebc9c30b2226f27e7c42f207a420a061d3af1eca030c2ec8f5721913f2e01980d31fe534be03f807b1a5d3f267aa8fd725c10e4e38a85510aa6466c1c94fc38e1e1c4c33f4fc185a619049494d358b5634d44514fbb881e3cc266bc69919ad3ec6014801f02793e9636b90bc9f0b3e143df4f99800a3a9a7cbc26504de00b27c2c7ab19d53dfe7918c0c837306e45854f79882240fa7bbc315062238ba3d6c18522150fde81f83f719d61eb47c24f71820250b27b6c7fb0ba13d9608281aa9ec70484098802c99db07646764f6183b24baa3e7c0370f9d3d5e27993249a1b1c446864f558a4a489a66ec70519b90c3e074830e911f1d9c4474c3d8ece30f27a8c6112769001e07480069e9b178c8f04f3787ca4e1a124c249263d2e960188ba49e3b15fc9734f1183624b7a778c3d526013b862eb90ee9cf71adc8464dc58d6a4cf267cc07b19f136fe0328f369b730de49334d6b8d6a496268dc72f0cfd344e2d591309a1b155494f4cf18d8a36e2677c46708e215ea06dd3c7057d031606d80c499db033c9c54ceb83c24ce2674c7ab0f924fec8534ce785c24cea672c04b263214644838271094e128c23590e899c707dc8c04ce181a23dfc0434cdf89a24f1246dc70d11b5337638587132189336e2c88f2499b3119c2534cd78e721bd48f44aef8b5a47ba1a9caef06a5335638d91b699a71cbc92782a5243d319e3af874685f31d9c8ae82f898c316ac8744c5b8216441a628c72f0c62493c8149006987b17849b34c2b8b5e0fc43a647218e42234260bc32b057d223e2ee888e89df1c74277421381ae084a5bac23f1dbe101a5a6c057273a0a020dcc11103712d1e03d805d019a490a1e7c3cf261204bc79e4b41810a0bb2577ce5121f22ade07380208d9b1d4c1f386cc950f1acc35683270db1296e3b391ae936f178c2ba497180fe3e92467c6250791094e16c825287eb38bc1fa8e36917f0adc11fc3290541016e11f805a917b0e343878748916f0a8c37948afa56a05e2450c6b91de9226e118880a91071adc32e4877a6e2192a418c0690e224c52416c4870ad120a65638ab30b2a2aa240ed01320b1084e1098c5290271a5c34a8ac6901b2a1c54b84851599202e1ab845c8dd7076c10746e78dd61b9c3ad406b80d649aa3fdc1a5035607e42e547e7804e00ac5048e5709511f6602a9064898b14ac2c284c481571684404880b0fe61efc25e80b70156083a3e9c52b0c0a15fc25e936f0b411f462088a5e8f9f137496e8f9d24251e7e077879e8f97149c8c447af83a201340e7479b80a6013c0e94777a16a4b823b9c081238d1db61f285dd026615dc38a85510aa64e8a3a1c0f9034d1b3e026809e8d9b42241c743d187a23cf2365c763226d001600288a10cee1a643498b408cef228433b8b468cf71ae491a46778c8622845a6467180560b6c19388268cdf00f406781b3230a063230bc3e5249117ee35d82d5060114a635f87631de113be3b1914689871ad4620805721191116360826f1a19110e2a892b687671b4496843ad8da603221d4c49d05090e961b683cf025e0e4219fc26d212d0c8e2ce873e862f1d4422b42fb86ea4ac217cc76722090a3e36086c70a790a360748540828f0dd40a3426186c63714471423b8b2236fa0c4d23d02f1051e880813f912617fa05ec6990c9d02b60ff85fe80ef1aec16a86b280d313dc84740618ea61d448118522805f07b468d928f01f23f72011c7130e160f0a010c32d231d006607c92ee801f035c17d400b8732208c3d68d12800f0c84845400591062adc4438ac28003000400c8cdb000a338c185943e800b006466d943d000a0e5c00c8cdb051e305c0008cdf061a0c1c0058cf119ba339c6778edf285619dc90e8ce8800b006466d806919a60a3c60b80050002001c065800f004604fc66f83070616)))) (q (q (ReplayFast.packedGroup 6 0x4576149826705790e9613983a4901708d4405514b89ea01828a4c4f900ed451e1f591009a270fac6894f918bce3e42898c3f7158d447688b86bf07912a0e368911687ef279c87883f715762a0c00b83eb13520d4c876cdf512e92a0e393935924d11db611990ec87ef0fdc3e88a8313ce28ac4968a5f0eda3cc4559476d94be24b4775858b087e40fc3b681b1235a26a2550caa115252a0e61e919087ef0fdc98790f0905313e435643f7a1e2279c1fb8a8310523baa883c12b220d442e3608de8a20f0f940be43f793ce28ac55d8a9b07ee297a882c09b0bce07421fbcdfd07ed2a0e3b18a8287270e4c2bb51018ece46f2878cac720a7204c8784c3da49a2a6a490c5df20a50be611782f91879204e55d8813158916462c8892093b71b5c06447d1a2021f444ed4a199b0e1cf23e8d1010fa22862880ca2b0822279a87cc1f710d943de0c283fc830f15340c385baa1eb1c742f29136a04b11ec0859024802f04cc00b50f1a6521cea801c341069a032260bc01d05b52ab61908c1688871c442214a838bca318409685ab045218a42e281ce92472a0c556489d86ae400a2c8c92b0b22248a1dbc89d076d405e44e9016983b227460e4ca5913a32927fec89d1ff9203e44e880e88eb227423a4fe5913a3f921c9c89d07253e5e44e8f969ec722747b14fcf913a3f3a55bc89d156d338e44e8ce2879f22741e742f9913a0be21a9c89d06a5384e44e8e12903b227440e476d913a1db2877c89d23191f9e44e87e69077227441d43ad913a0eb2874c89d22e9435e44e92fa831f22740c74021913a0082869c89d2705432644e9270a18f22749c050c1913a43c2801c89d200542fe44e9322a0cf22748334af7913a2bda7acc89d1eb142ee44e92f2a16b227498450a7913a4ab2112c89d0449279644e89e4a13b22749454421913a108284ac89d219114ce44e85329a7b227469e508d913a466a81ec89d2079415e44e90569caf227472b4d83913a360a421c89d1085422e44e91e49ef722747bd5089913a460262bc89d18ad344e44e8d128fef22743fb421d913a0872840c89d21ad41e644e90c6a0eb227483a5077913a41da805c89d20153fb644e8fec869322741a440c9913a0322016c89d00593ba644e8ee8a0cb1c7c294505986de0f948a650538d8e46ba70acfcd235a095408589151c2a457a816ca4321c5404e0888f3e9f23227404d915f25e6074a7a1c71f06da500a79cc185058643726dfc5e7260d353e12e887686031b1c04d83009a9b43d439d43f786d6104439392c3045a0fdc1d04aa18b222a8269bc083039934063898375188e1aba5e7c2d51e7201da558c4a123f615ea52dca9924162ae2493c89d101e4bfc0164903920609744934a458e2e290e44e90129483047c51dc89d243528ce44e8267233618fc7fe4a31811e3f9a517c6bb0eb528a624a89b68353100c0d44123913a04d40914a278ec242241c64a2588c21232511c3e114431d9c8dd4a1f8d72177c52d42178d761aba108c217014e084250ec715114527ae2ea86ca93c3175c88e49d98ec633524b2c25511c5258e2d984fa92bb09d4471491581361b1c1814913814e01c246fc12b251d22be0ef820e913704e499f887d8e2a0e3a304c5ab22890fbe115907887530b64206427980aa4252128c2d5221a102c389837503fe3f4c871406b8a9e3bb2033c717080a094200bc3eb0e3a452c86c806b0e2a1c3c1b9858b0b56005c8cd8dbf00ce237c0bc82030c1d005e03585ad0b56452c38a83eb1e7a414c7a683a904f221f400b827b84f61a5434d8aba84f72d2434c8ac4802f0ea41f590531e7a01ac2d685ab22961c547a6827910fa436413991d104f6005c1f7869715c61214304487f95621a5c59d487d80d60fac79e8f2f06b243e4728821f02e6452415f46098b5a265c8b38956802f005c1f591d100d616b486c827322961c547a6827b0b5621f21d4c3eb23a24364139914b0e2a3d3413d806b0b5a16ac00b83a90c1221f659a8add1632263c4a5916708f615ec2eb92cb1651182603585ad21b2452c38a8f4d04aa0fbc7c88ae48b2b1d6405e43ef80d616b456343a9a1b209cc1f591d122961c547a6827b1e7a0ea4392872713fe27844f5895d276224321d4cf4300d50e8e1f5889a84f300148168359230e05cc15f406b8266452c38a85770bc6306403540bd8d5a1acc193825080d714e4012c3c9230d005e09983e1002e344c2d591f8802f452c38783ef06e61c5409990d907c23cbc13c80170af64cfc14285d70356474413a8273014a00945258a29146a246451e8a4312ce12142f680851a9a000477c8d00804b04cc86c827507c2452c38a80170af6175c2bc858b050a09e47978255004a01ac05e8a23143a1a542f68a270c1209fe1019186817b1a649cb8a3a80d73cbc12a871502660a142bc858b04ea01ac38a85790b162f3c50e4025943e290434c802480d700945e78a3a804b2f3c1d48a2e802f0f8409991d10266436402b83e11e5e452c1b99053004a02f4016801700d502f609990d900ae11ec8a5871507c23cbc7a68499146609ec4b291671229009609990d900ae11ec13c83e11e5e452c38783ef06e61c54829802512ce21fc0168f4d04f628d48b38918804b04cc86c805707c23cbc8a5837320a602f403580250b2a2872035c87d005900961f08f2f0266) (ReplayFast.packedGroup 6 0x1b6435749eda45a27b2938c32705b5496e36c911d94861aba513c6bd24b50f8e1f18a2687c30f843b282b12202117422b8ab7223949ae28a84a2a4d3386c69082e31c5d499e2658478a4cb0f7c7534ce987c2440467485b1233d3ebe3998fae81c3030405f80e1086e33a2553ca91154e3cfc54c4fe3955e3f8c55950c395362aec54590c3155d08fe15f823f08ad08560698214917f22fc22b525d91564972688cb530d2e2d2a405c76710152ca624d85389497049c1c74a0f9296292c5078d11165149861f091010ece47042d788bd0562481a92cc487194f329c32443e98e5e0fa2926c43b1046367210ec21d0f5d31860968c60a49720ec8645243a0b61cea1c9c3930e7141a62d59068a47b16c471f4aed8fee4d2c0644a9795da165c54b4cc981de016a3d6ccc90f5a3202550caeb154147ce20693b90e85318611485e103aa02548af8c610b5647cc81d512d84aa44b27fdc1851ff50c7618e82a0a2bb13342388574a12703348494a4186de29020cec37d0339446639b90529ee30f348ae43f78e6e0fda673c0cd19cd06a60fb81a88adb176c88c446b88d615b27abc5d91ead37de31a8df69a0b01f468243b5876a3dc27a6c5511e9948e635e9304a46b0fc40be477380c61dca3dcc0f50f713f460f18fd0a12700f484945f583ca17d24dbc4830a011f9e00e87e692f7035ca0545f78a5617da4b5c0d72799166635d937e80cb16644b580650b3e25ea00bc3df136e005a639c6c7012631ca72bc4790e1a1a0a728c3e51cae3942916c48713d128b624384851459489e0aa82b6987b30f4911c5970b3a2bc2910c27300aa0e5290dc127211a0e5290cc32f0dc947761f2909523b948566c3873a83130fac1138188a3bb42d40138a3a940f4774503516385ea458a8cfc181233e50b2520c3e514824a3a903c3e50466288c46281fb25914366139812f21b141a63619068a40b0cdc5a051e18466060a8a3c34b228d467e0c180f703013f4e386863d1dd12a7e0fb8fd28b371a2c527417f82fe166c54f4445812a1112506c08d088926d60d091e08b9f06844da85cf0e2a224a4dac1a10ba10e4e37b87270e4626d44f791b9141904e61ac82c1057e12d41958329233d04d609c8392824704d41398267024504d61c68395026a4252091c123212a0e3a8fdca0b1982280a8fcc36904da0d3c76f83e505710ede36183b68c6f11ec12a8636a27f44fc17e4acb89062b2a8ced19d223d47a67e689a88c2f09d430b51dd998228024dbc275262515ee06f935b013e15ec0b789b6a35f037c6f5419d833a4efa875c5d51ed93ca636093b905fa0bfc38488151bd52bae2cb859d15d5398e34c869b1691397e3b186f29caf10bc9159359043e10dc36a911c9bef125c7d64d63869a358a5a7c04f00a60752551c22503a91c86318921f08ce401a347ce631bee397a1d5c2c107560aea32cc6c31cad09ee24c87208213042434d868f154609ec32c849925722b0232cce7b04f5042608486590d262b1232cc1091e522d3a31bc6590cba1c4431a86370eb23d8c2bd4f299546042413d86310886486495b849921d63ca2872ccdb137d2a8e55191af0d362a6a551d1af23ba3d1434d868f21ca2a8a8eec27b1cf618cc399829b243e119c95b51af82122c24084822d1641464e91090b09f1f203c2e54efb84ea425a61cc27704d200b249bd24f1db609dc016414b9dd2052a451c45920ee18a21c8c3910e791c8631884a12325052e7b18c18821309ec084814b0d7a4a4492a8edb1dd24ae47a28f6321d6228a0a5c27b02121cdc10c87210a6230e435e825502963bec49b92a9191e2a6c3498b04926f1cdc2c886930b3a24da77dc27b0e42477261cc8e304f52a360a68a8c8e431ccc468863105361c8424b9006951b08840bc4a098a6e3e3a1c8c6f90e460e0c4e8429d829a10ac1e0417f951a2be20a5cedb079a0db413a8efb0cae0e4431a81272575042613d86bd1db630e439b821907b20094504929124aa3ba47b18d3d005a052c084817f0b160a720bfc17d02fe01e463a429d853a4772504c73714113d0694c8f40a27f37ac17f5069893644fc9a24e578cba125c72b4c3984f61cdc35e83b714130a7454891dc939317b459c43b7a522126c61c86550c6e3d8a1d3c53501910a7639b827b04321af44689069235e015c3188733074e4a44803829d23250e9e02b86310e661c6c50484a5222216c4233921f054e272478583b7074e05fa8d7c27b11a218c424b92b684f747a413d91aea3df177438e8763025a08a42d5903b24a6241c0ea51e984f6469a599c699166547961a7833ca3c3203c2e951dd9e8a1cf28e3c5d50eb546f620f91dca36f469c8d7cabb0d262d128d3c68b0d322b028d0c02b05b5467e3b283170de53b1629d83c91d8946762a785d71eda03e42e8519b8e3a153c38b51938e3a3ba4864518d885210ac0644d83a31a360a093c13b024d46462f191910aee15d424a8f62a323178c2a88ee91ec612742be518f8bfe07e42e8518da54a15da8c4c7590ea61bca4fcc05713f1461634c8b0084f745ec13d5181938633044e5517b85361ccc981517583fe0322539c0f903550f161ba841f078a37c24e3c9c7198226fa535ca73198229aa093c1270059204e4098b489d8b0d5c22a48138d361cdc409437986f23b128b4d205166d2e7e20f83d3173d)) (q (ReplayFast.packedGroup 6 0x2b3c445438d8b2a1c7c1c687150e1e1c4c05e84e5226227b434c868d159e2b7c4c88505129d27b645e9131094610bc9218acf23b6222e6a18adf132202144a743959c520dce1fc8372825f22fc1f18639025e099c4f14373917e1c7c1b98275072a0e3408f87150e1e1c4c1b88cd686e7087c8ad913106e6087c2ca8b0111163d1c5a5488b8b1e167458c4749a3ba203c0148a4a8abb193c32591550dea1bf444587391bc61574244874922ae222c8d889ee8e932b84445872b13e50dce3a4821f0e9a087c2ca8373000a44c44f68255071d2876940859d147127b61b9838d06e20c74406c0790a791d2656888bf0c7e47722cac5ab14390dce10f8d7d143a3c3445f871f2262128c3a4826706e616548ee438f8c9e291c4f6437384aa005c45f80a5085e0dcc6fc880d071e3d94706859d2416193c6a18d7b1bbe1a5c631480d84aa203437d837302162ccc2ce920b0acd2cce4fe8b33148f193c8d88ace8e93005c6be8f0d2262087c50e8639117e0e541c6810b023e1c543878a470e9238342ce920b1ca33b042b34e0d93fa3834599c699166538368d88b0a9bf34a0434c859d1bc746c44fe4749894644c4217874925022b3c7584a1d826628726bec63915a3087c2d791310b56162c568825506e70dcc4068acf0df6193c2b18b338d2e2c1a568c21f0b5e44c42d5858b117e0e541c6810b023e1c543878a470e922b3c93648bf84e6465a18ec2c1063a0af245ec8bd0fa1087e10f83f995a204be1ca838d025e1c543878713117d087e1fc821f1666099c13990b499033f8c303421f87f2087c38f85390c7e00ac3ae8d6b24fe44da599c38d0e1e3cec29c45958c7e00a427c880f16661cd42ca4b33805218e427c880f1eda1d6474f4a199eae42d21fccb3307f209cc1338d7d07f209cc1338a19043e0fe46408b329afb0f8c50c8d6a990338a413982670e3e35ac8ee84f90bd214ec84380c100f2036a599c3f90a722b46139826707c6278c50cc63f2169278e35c908f24e21ab21fcc3f9071a0dc4389870f0e2a0e54097811f043e286495089e315a12b76241848715b92b4600b9281226204bc08f842f1ad622fc84e8b4b159e2a447584acf890a121c56749e3802e4a84898842f1ad638a445f8a471e42427482d8ad11902278c2cf8b332361320675a873909a23ac2568d13115222b4250cc38d0e261c3c38a8395025e22fc29c43f9871a0e54097811f0216162c0b487130e1e0d8438a8a19117e005c940842f014a0fe452385350bf2351c70681b312ad291e38f859509f247722cac5951ed90fe61fc8a471232320450d4cd791061adc84e80bc95a30dcc9e448bf8e3e0f8c35c80bc8e930dcc45f8f4b23da2c021b9c69919ae4964568421f802e10bc0999313071e099c38a870f06e6087c3a4928124363d346748df91eca14d42fc8de31afa351c0da89568e9316b42bb87530e91318e0da8952843f04cc1c783730e264c4c139827504ce005c39b821f0b1644c46318d6b07c60d146c38f4102f1361e03c853a868b4a640a8421f871e1c4c38787150e3e15dc10f8759068a02f2631cd871cc61ce2513c275144d29867328e7505c235222cdd3c90b364a02516ca430da2341a4f4c34f0d82370a45ed3c9149e3944316864918c6121c51689e9082229823afc75f1179287650e838e9d3f1acc7d282da901b192c34b880d0c9927b624289ec9ca3293c34693c89c5335b46e286d1254525b624a914b12d937b65638abb158237f44f34d6b8d6a35ac3564ce98052175c27c8f6c97a7031c05f835e964f069c8414afd8c9e2d2a017c36f080e102416b916b005e0602553c99715ca37b44ab4a4b89f243aa511c1e91bb9287e27a908e917f2bf46b28b269157122458348a38bf2080243ecb2d0bda2c7229acb3f166217b4591445da43a11e2224c6bb06050f866b6913287bf0e6c29c43cb8de614d4196906b17a603221ddd257115638a492e411981da04649434135808e04d425140478bca179c2514017802e011a1a2d22108d20d121d1c3bb057d0d1684a8a4a843f21f42bc40e18bc6148a023c21f07be0f841ca871f071a1c4c38783cb1e2a0594070918706e2011c1a284f50a790d1610f844907be0f841ca871f071a1c4c387816d07963c540b280e1230e1c5405e87510eb211741a288a3074511261ef83e1072a087c1e58f1502ca03848c391470a810f861f0821e87c713d48ee43e187c20ac41ef910120390e8e6c080c887130e2433186651d3d0e2671d86611c89087e1ef821f07963c7c78a837107121d941ac8e51117d0e2610f83df0582436410f83cb1e3e42541ef8357057a0f8c1c4920725050e262d88a1f14464c9c553423f89464274847421f847e1ad43b2922b0746087c1d69116847f099c86c83df0712440415f823f0b622a442248ce90462087c8ee8029154e0c5c7a180db1dbe0cac88e4f4385320322553c329019111261ef8267047e09d49cc8f42847f1d841eb8791047d0e2686c838904664a2a1c4d29f24c20a8c1ef818307122a9c3b38449152249946c088c4a4cb09d47d78f43800a4992553c35725260f7c94f818307121c7c13a92c908b2467c1de87d91e86042c9308a9124ae49940848aa6a53f49841ab85b12527287c29e5261a1b24984945d1dd250714e41878826a4ff13e42f452778d761aa427a937ca45b) (q (ReplayFast.packedGroup 6 0xb2095cee91831030e73688c480cb05440bc402f80ca0dbc8a7802e80cb04bc032802f0246007c79b812b249208a41fc90b922c6028495a80c2825f00bc46f8065005e178479b812b045242e40e7916b02f204bc95a4065805e237c017812307d2019422e44739d7a3ae426c8cae88bb1ad431f845d0d5a45342ae91f888bb007c014802b104e1ad488e92af05b50fa603288270a7109b631686688307198c3308e468187030406d40bd8e1a1c2c23c4065805e030c29480650246119c22e4065805e048c01780c30a5200ac2398c4b00ca35ac136834f05710196061802f00ca132c23884730a521c7c33a83e90ea23cdc05e40658186119c032827511050196017812b003e3cdc38f80c30a5211cc2388017085e453c38780bd0eb231ac3508467113644c42ca8005026a060c78080a103aa05cc7cc8065143a29822cac6d70b6245ac11291068a5311bc09143938ad2478c2b140c3805e030c1c9845d024600ac23689e304da0c3c48a445da48a048c31f83958ce2287a1c9c0c3005e13d4091413581821b62061c0c3005e453c30b87150e260e5409a8392872b00bc0618539229e1c4c79b87150256185c38f83930946011c79986e722d60dc415f8179065608921c9c47902450dc695a927c86d318fc6b542b78c76395a10fc32106bd060e55686d8818700bc8a7870f01863cec924812b1e6e048c00f80290d9a31ac8b581830db2031c27c81ac830700a447784f9054e4acc0bc40c3805e04ac061853b079201e40c140c3805e048c234889b0b6100be061821f148200bc1b7871f213e209c33a84ca805f030c017821f20ca177c78a8255216e3cbc38f86b9205e346431182b721e2398c68842b79d4e30f45a98b4b158e35fc585402f856e087c0618a4100563c54797905906de22fc00b8371018e02fc44989b506d2209c01782a707264eac78686d8872718fc014836f0e3e0e4c3868a2d0a810e4e54886831d4a3f8c29a8f49071d0dc6014836f164e17642aa85ff0b950da6061928f0b160adc0858a41005642dc797836f117e224c4da863f06d21c3423c847b0b621cbc1b8438f90fa2ce21b8c56915362c145788af916022bd425b868d0bda3b521b4c0c31e5e16c479d8d80856f087c45f83e2843f087c0618a4106de1c7c15b846f213e0da43a683711b8a1cd21b9c6930d322bea1b8c0c3043e0adc1b4874d06de1c7c520909f08e21cd4339880d265a0afa1b4c21f056e030c1b7871f1482427c238846f251e416400b816d06d219cc15f8dc500522f4c8418b2726823fc42e543698b5e1cd215bc0c3216e3cbc10f8f15148200a445f82b70ec6456c1b4837307260ac46f684a31e2a09541b8838f09aa136c747438f89460e3c1c68e94871f0e3c5504371a51e042c1b7871f072a46241b8854314590e5638f86ca86e3128c2b283708727030c520802b06de416415b821f0ec60dcc5ba83690e3e0afc8438e130baa00ba1b9cf150da21a041518fdc86d3087c15b871f0c3e1b2a15bc0c3216e3cbc251821f1e2a095482c88bf002e0da48ad82b686d32904014802b06de005c1b4880d07750da630f93270c26249c59342b7a0a625cc4958a8914ba4814561421f8186290485b8f2f0e3e14e410f8f3b0eba1c34385872f094644dc2f484f924cd087e061853914820dbc38f821f06d20ada1b8c371230a2c2a1b8cec907260e3215bcd870186290429c821f216e3cbc251928f021616c41dd82b7152218fc2b285691aca150c23c84f912450da639a909e856f2a5454c8a931bfa277a10fcf1514823cbc00b85b10da2087c2378dc4843f1a041538f4125322312017c02f03e2467a061c21f229a1c4c643821f056e453413680c306d231cc3878f3b0a810da62d7875e856f22fc10f826d0d760da48e8914d0e2a1c3c38993130186477415b874b229a0dc48e8826d02da0c7215bcf0d02da128c15e845d20323bbc35640c3917e087c15b914d06e61c7c29486c70e260f8c5438017043e09b498991d102161c7c15b914d06e622fc36391dd22620e544138713143e030c639842f13b6088430a8595105a0b022cad1dd0e26287c1f18f570bbe0bc4857847b0b29185600b842f23a2248430a8221226209b438f86c726261d24416c1551dfa08023a4c2210e920bc4160474985ba10bc9118d451bc220ac6544615844218540ab820086e7087c13689e906e516567288b0a86e7005c10f826d262647440859131072a128c15b8603229a0dc421788bf23ba1d24539859514e60dcc0859131072a128c2178a0f159e3a0a2cac2dd000a358c18e8e271bca3acc367816502aa010c6a48e0f1b1e4ea21b9c6bb1b861aec389871506e642f42aec46f1cfd0dce9bd834d0d760da40859131072a128c30182dd085e49dc4ed847903ae088477782bd02da488c7588d451c4a3784705804318d10da69be82fc856f087c8e8914d06e222fc1b98a1914e615741b4826d069e22fc8ee8c73229a0dc48e88017085e0f8c41382cf1b8a0eb415082b702ca0554451455d843e09b41b98c730a810e569e48a39143a20b21c6cacf15ba2bfa1b9c21f04da1aec1b9834f1b850dce10f826d1ac614fa10fc21f06e6456c5138373043e14c410f8395071a16548988b4b16021674750438d802e44c410f859509460dcc35a8395117e029421788bd071a09542ae86990d1a) (ReplayFast.packedGroup 6 0x1cec3928ac8845b26ac11689ac87cb24144978ff519990db686f8e5506790d0e017836d010a0f941a145798c7243221f2c1091a9a333423d810b07ca1cec39f87250b1615f42bc85dd0e2a2c547a289411f7638221f2c1091a9a1224573436d810a042465f873a86870db404281091b8e1cea0bfc5b31e410216042817f005e0d0c34a83e50b36191432386871bea1a2c3a582670d2a3cc42088a528e9733044c0468b8d2a23fc35d82671bce245a343c6950c8e1c9c39b87db222a24e2323c6951679191634a8a068b370db434a8a6a87cb1a544e3417f810a05fc4fa8ad91aba2b520bfc3430d160db404288e307ca19140bf868b1bea3f34323859b1b8a1394280459b8e6e2ce44a889931e6247942cd417f86da1c9c39e91ad0b16042c53e8dc509ca05fc53b911f1b6d191604291fa87cb00bc8c04343810a46c48fd4085810a00bc1f286450d2a26bc34a89f112621a1c56685dd247e0d0a343ccb915a519163e883e5805e0f9434a923f0c8a177434383430d2a2852343c69513a9191634a8645161212244aa8cb519b62802322c9b9091243921f2c8e31a9a121488c434386c63b3c2a186451f990216471808506861a64345802f150a35b41fb89dd133e0b546fa897886871a643b1802f11c60f946b68dc50eda0fdc4d482c305aa1394197834287cb1a2c1f2874b23ca1a1c509474b8d32238c1fb43e5805e27421a1c5010c8e3f34173895a810b00bc3a591e5010a0f944d94085a3ca00bc7fb808506851f468d889f48e971d8c3a5834f24861db635a91b48e9738a492147398d6a031c19287488e1f18b483e46879bea264a042d1b112c20214488455d87d60d4a1b6c36d0ab9165635a8a828abb0fac343853a86db15742ca932d06d916562ae88e306b21b348de8ef10e1e223c2d585950c011b361ac8b788abb15741f586870a791a861f582330b56223c40680c2810b09740428d1c8d0f01e41ab82c08abb1ad488b86d11d421d9c1ac86b5222e1b4c29b80c90b160fac3b6855d20ea4eda129c64104a519be2a78ce88cb70fc41fc463b8c7e287a2ccc5511451159e05f8f288abb1d4c7f243ff87fe340223ac7192051115e0ec866e81bb0374869426785aa1664133863b0036007c4f084330e263684886443389f601da1f3c6bb05aa438c9dc89db24590f969a38978869312242428a9a856f0d24210845684f71c6c318865b09320f9415b827a87cb153c86443e3a13a3e3a1eac6df0a021b2496643cf9ec627821e6c29304a50f1e31986b7241a1aca1d2c76707aa46ea1b4d02706d22aca1bcc5e5003604dc928437182da0dc21b6c3d522010da62cb8b14846b08d41d6434393361cea19fc81b20990ade16984fb20bd09ce51f87d1096e293a133c59900a217ea0a6c4f7150d04ee3b391c6826717542e64127809e458a091c6c115d9047e36080c106860c9489f851b05fd018659a894b041229e2017c71f005e01841b7855d079a1ccc14d8e4d1e7a425c07b826721d228ec23a909f056d0186017801707ca15741b68733053639347d783a506f20534219883b065a19fa017c12306d23cd409183e7208e00bc38f855d067e0db4398812702660e9408f8e110e9605b43ec8f7100c1049e09183d10ab9048e2ae83cd005e1c7c1e38127227a048c3748826824f15741b483c7005e419484b827304ce049c39c880f0bfe440a093c3c7005e157484b83cd20ca0cfc1338f3d024e2a4409d85f90a6a16c475243c786d2157484b8273005e1ae452083e30c7e2a1a1cac2d523e50da62ae83cd067e00bc1ca888a825f4a9c56340bd9be6148a030c12f00c100be05e83e5005d09d619686cc805f30dc01741878e62319a05ec3c707ca061c78a827306d209d41b7928f0e3e290408f84f91466128c26580bc86d30f941e78369005d0f3e09d83e5030e0dbc8a68f15251e47cc1618255154d0f1e1f28f2f030f0f9401783c70e62061c1b6871f103a21f4139811f14650f1e40e811f02760f94017833f030e20a477d83a511160954133882d0d6a1a1c3698abd0d410da670b91c10a710a5e1c68a5a830f20741f2802f067e222c1338273030e385c398811f06d20a5c61787470ea2496a1b4c11f0e620db438f83c70786055c79591f1079e290c3a88df30d65061e1f2802f02760cfc4ae8829111609544168267103a0f3c1b484e502162b1c1c68567030d222e1f2887da12e00ba437c4fb1ad520b60028afd168645545a54829826620761f28f3d005d1bee4558ae28acf193437d862d0ace2c0a3afc6af0d6218fc27d463b8b3201342fd413b87ca04ec31d917b005d061e4a68a4d1636061c595439584e6099c1ca8f3c8e930eb43574395823e0e5239cc42b11911c3e7a28109187a1ce21caca43072a00b2366cd4b10de1732350c02d09f22072343ca43105200b233ac5310b6119c62cb8b0e8c2b042439d413b8aba0f9409d81331e7904ee09d855d07ca18ec14d87330e3e18e46dc836d078639340fd81090c2a423484f86710d0e1b2436f461586da0f0c00b910f1e2a3ecc30a4671954a2a5a31dc55d0c2f04246464615a44e0f1a09dc55d02121cfa093c13b024e1ae44b645959e1246722aec3e5005d14a620393b9086912ae14a82ba88f315dc38691ea88bb163c49d43f98b5a3f1a1b9c38d06e61a4c56543e988d21424255412f9be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89e2d985f8837316d42fa414d874a109c21283d310160322011c41f07a628846f881b926da0f5c8de814d07a62e7c8b082d7083e0fcc21c822708b211543a88231191a10e41f983d7083e45846f882d7237a2e7c1e9814d03724db4113845508b21d4401142318212008e36c900b0d5a008c15185350831089e11381b9a37a2e7c8b082d70db20f4c20f81b908aa0c5c403814d22c20b5c3569079046106e61eb91bd005e458416193651be2107c19781b906ae14e42148cf519160a8c471857286af0dd48b082d708a506e60dc837522c20b5c1ab845391263fb21abc10907a63aa20dccb9f06ae185c0dc4429829a0f4c5cf91bd085106e66f882030bd60534017818507ae14d477081b88853176411888be878b10a44ac41b992ae06e44eb43578bd605341e98b9f237a458416b841f08b21d443a982310db21ab2118c7110e16172c1e2414d87a62e7c8de916105864d946f8841f07ae0fcc21c86a30d561aa44c08767189e26441ab823108a610640a6823107a622720a6c32f005e0e5c15588e30ae604240428ead1d1a381c650814d03d648240698cf50fca3e046da457393ae2d2c8e5899688330e5c7458eab1c4238140ee831908321f8c3bf87c90ae6390415588e31d52327c0848677006a484a118cdf107a6458416b841f04610d5e20f92fd1be245840c982d706ae03224c8cdf107a6458416b841f132208c622a8231194926461e982a3113b0a7444e4981a2c20f4c16b8df1083e42ec22c422b845603224bcc1371dd125ce0ff908892c31cec3928aa892bb3b9439d48c992da238a45ecc3b0c661af43ae8e7b274a1bcc2848ef71c2644940d0886c86a70fb41a9413982723c3c0b990ac8f37462c8b282e68e831cbc76546678eba1bca2b6c3f111910f264d4827d9f4e28aa135c27d04d600b2123c0ed1891090e2c58f24833f1af43198e7b11c615b4906846904861d8c29b85bd274e21b4064819f1871090e35e8e7b11c648342b686330b7a0f2429d886d01c6091c12190d701f203fc1528178848f14ec07480e3193a1af473d84690e3618cc471920d0b7a153c2b6886d048e131c258853b01d2038c2eb92af0e6a09a406d87411b05091e38b8247020a435a2b6c6330ada17fc3b193a7210115b673d920d0b8e14442b686e919a915b60638e7b11c6015c23486330d7a1abc82b8c8715790e4603180810a4a3e32024c0490bc21d8c66a868b04522d3a024c95d048a00bc02482db12da030406387530a760864345930d185a006c333879a8093257410c82d712c200bc4ae824504aa1a2c98688bd185a007c024856d12e6179427d8dc5072216c426683ba872300bc548839115320a5c1c98ab892e71a2c16b896107922d3a4b0c95d0bce0e9c10c81930f361a2a4aec9610d7a1c643ae9113227a361c3ae896112da1af438c82d7227a428488886331d8e44944ae49618eba25844b6c24505b60bbc3698fdc92c3385c345804f00a6012400f875d0e320b5c89e856d09f625766e284b50d6a4c3c1f882bf1e76001c618468b848a00bc14046878d161a1a4add10d0e2601da345c6b90d162a74614494f87d6454a4a5ce4b05cd24c60968229217124be61e926291071e9c3f985850a564eec226434995760d24545486f917a0b02337ce3b0a563902279c7251b19127e2ee85ab02963ba424c8574879f027400d804f0cb10e8e12a888282631af476d849f1bee00b2070c6bd1db646f496a83a3043246f407086bd25223b6c1db863310dd03860708130874718cc91c413186b246f429d866f1d8a038c1d140e18a9e1b0c24d8f8313c2306c1e7813109e60382495ccdd09921952493c7310e8e1d448ef924f0c621c6414d921f1b72119c61c466f8a9e175c35b8633233619bc5588d3c920325344e7811116010e5631f9149072910a64be811112010dde1ba90df221a10a41bb83e7069a28c21bbc63f032e290c7cb80950bf509961bb826491b7179409b8279267d09d67278e4d0782236c13a8fc2924735d44f2492186ea437a48bc97504ba26a2482d019208a148a47fcae509122c2a43ec55110f909961328fc081c3408c07048df825e2d42464c5ad1e1923162d68d84917f1ae40a648bd80a60a021e6c375079922ae4ed917c8e931ad43a448a386be3c0c9a8489b85a61f6a1bcc09506f1222e29b87391411016604c8131093a016243ec49509ea499a416c34f1fcd20a60cb840c903b05cc0b6915e9037328419f8d408fb7176c65889268fb30aa433f47d1832e04740e7460d826e18323b6cee914891d2e3a58a231b251d2e0f081e51b651b5e413917d05b200b2345c4f724651a1e2f384f71852173c2ff466798b206b2323c3510841191678d8c5b1f550d0e01783428b3734a43338d5487ef3adc3338e488687485434c864307ee446219ec2d501ba0cf41a143f787ee166c1d992150d32279c87689a88b37469c90a433d8c760cf21fbd2150d32190c1fb433d86fa3e5a06ec2d5067a17ec31d8099207a037457b43e585aa14a21a1c2d525a21b5c2944235844608d2116d041261902164718085045a04247ef8b1a84a70dec129422d91c6021411691791cee2aea116c8e3163602160178343010a2b646608ad4810b0d0c11685dd010a04241f2873f1a9a409466643e582123f7c4d6422d805e0d0c04281091a9a0f941168ccd0222) (ReplayFast.packedGroup 6 0x189c30181291b3e160c0e4866f0c3637bc17c934d1bad0be67c28cec825303d471f80c31c72133c001815518f22e943bd87f31e3a390496d81288393000c07a8e3f018638e426786270c06160c83887f91e2e1fac67585a51bae021407c88a6824307dc71b40c381ea38fc00186270c0619648228e3b00c64d6c690807b024238f429281c905f231e45d280cd13021dec3c0857f0b061f047208d9f0c3607f46f780c319da375c8a180c9231a0c142948e3685f307248228e3b01ea38fc0aa82159322367a0e4d0451c7603d40d9c99b1c7d048607a84690a123bdc95d8f09024230e447141ad805e3ec20b2d35b1a4103d631380f502ca06b471c80550ae2119c81092bb0bbe1b0c48241ad835a189c0b68c7902ca348401880cd0c06189430f86131bde39040ef81c91c7a149c23184ff0366375c1d28215076a0be440143b5887238f40018bc709d616cc3a181f71c6e10ec718908717a50e963df82f98efe41320d9c1b30749072680c80f4835b19643138bc70c3e188c147875a82cb189c32c80030d9e10c43638bc7073503d671d862702da31e43098e4102ae271c6cf400382ca38e40018d21039237bc0e28dd703b2189c0d7860301ea31e406982f881eb000c69081c51bae01340d786270cb22f1c0b68e3f02aa367c07a80a1102a14f207ac0f50c062f1c287851d1c7a3bf472085b50b02149c2fa41658006106469040f785ee0e6a001c1ad1bae05946f7800318f203dc71c86270bc219645e383b51c7e15c4311839b0a2e128c66a853c876b03340d786030cb2411471d84d7174a1df43c087890f82083c96e81dd1c8238dc6719077038338bc6738e30835b05946f7800318f200c406680f71c72189c0d7860319da1efc3de877f0f561e245d2808909fa06b433b8e3e835b189c2b88613257639040ab84671b3e38ec07a844c82cb03dc71c81af0c4e07046eb89af03c2186c3128e411c7e2b6c3d487b5266a16cc2da8ef71c79000e07b8e390006050e8228e3a800703dc71c81551b3e06bc3138603035a05946f786eb0f7a1e243df87ab03b604b432c816d1c7e17842c181430006022427e84a313b214f207bc62701ee06b606789ac81ef189c07b8e3f076a367c0b681af0c0631e43128def035a1baa1dac0f713d90be610781ad80e61efa07bc2f91b3e03dc1da81299bae189c30184dd174a1e043e08ced02a637ba07bc2f91b3e03dc0d7865903ea07046f781291c76133c1de84ff1c7a03240aa8c790f9e39042e381ad05ae3b4c83643bd807a27bc1dac15518f104a60e08def05f2367c07b803d035e189c3018659178e12f427e80890f1a1f0410781df03ba390471b916b076a0ef48c68129218a427c2e2924a897b07046f7803d035e189c30189eb01121e1c3c687ff0f82083c05b81df1c824804a138e3c85f30be42c18e3b0c4e00f40d78603097a02243c687c10dd626b61148dee897b13fc4d642f98c4e162c17c803d035e27c43fc878d097a022471d84fd13d713fc71e8f210c4e19645e389eb0a7927c60d786270c063c5c3e08ceb0dd6375c0e08dee897b1184267803d0c063c7425e92e11c8202dc2968e3d0c3639146f78c6905ba001c71882e10d5238ba4f7cba5019a4242453c02f114d27b60ab8e3e93d303dc017909a93c71fcc3d384bd0026050a4d7c1531b3d24de3678d208c4f189c49b81691bdd24de313816d18f224dc71c89e30cf62aa449b8e3913d211844d749e98c4e05b463c89371c7200dc06980710efa1f0c2c5810b1e7e1232039c77f00e6390a4f1c65913b9277e27589dd89fa14ea49bc9370c4f189c71f8a910cb24eac2a049378c4e19642d889ab0a1224dc2a0875d0e8e1c344ef493782ae367c0b68c79126e277471d49dfa74217fc0fc90cc93bb39044e3ce430b0a1364554493780aa189c5e39021126e271c264863101f61cbc548923c938f00bc6064937823a189c02a902108ce12943618937099926be71d8463135b406471e45a3a6de168a313c6271357196429d499f85ca0cfa4c0c4d71301264e26b858313033fe45d2462789fa189c0b489811bdd189e2cc85e30c4e05542638e3f1c76264c4cdc4d51c85264e6cf8e3f1c7626462c18aa88c4f19645e386269303156c0b6857118f238e433d80d3006e01c43be87c3144a123471d845f098d246e16e82e105ca38bc0248e1a917f38c46f78e3708aa246a44ecf611bad226e0d985b30e86375a405c1b71ece4afa403c1db0fcb05846cf47e398f238ec3e4c4d91c8519ee26f8e428cef1384721444f889e375a32cc0e301d20afa322c1df03ba3904a198e368a6b2e5c3ad44498136316432284f70d8e19ec6ca86b10e221c4c382870b059e4c5429a90e90891074e79c81d284a3066c16a82508c8b06642ab93148c2f1aec1819031012a226a2b9cdf71872196229ac5e72016172a294c1dd103109461288c2487a70f4c21f43579f4e095421e9049065e0b0c1ab43d384061912070c3d30a620382229c5091dee005429c904109464c7490191388853034c81c4427a5020d0c9e44425921e04444fd441f82fa1066028851926b6241c08e812d0946430464343b98b8e13ea1d2c46309fe1f2c8b88088852314ec40a9326849b0a44126852886af1b0417e4317895e0c5c15582b10712388c7218f871d590c5e6518661194108c662283b918f1)) (q (ReplayFast.packedGroup 6 0x38dc17088fb12d626b2108c0570cb22f1c17782110946408428b85091c7608b471e92e10dd200f42a08efd1c810846001821085df145429d85dd094508b65e3875a842341145548e3b007a39040fc85ff23ae18020c5c7b3017631e41588e3101a209540018d6f00722f1c6eb821105ba09c4043878b03161e8437488e90ab6128c28a8a2e8423000c6b787b30fe602ec63c82b11c62034412a803901062f1c10884fd0a2a145c04483bf0317000c6b780391bae03bc3c587a1022a1e343e086590a82180c6768def1e0a05647d3874b0315084601782490562015c0018659101a08b429d86bd04d2127c88884a50b7a119c71e938d1c764b8401e8e411df241d40e688be8177000c6b780390cb201b406689ef174a209427e877b0efa1e0416e87f30f663d743e08fa91c6202ec6eb80ef11d204542ad8381200a08440c786ed043e46940eb8439044608346f74211800635bc0778659116a0bbc18d83f30192075c0c540bb9c620b7402b80031ade44b41088e45116a336471d80bb08be004c42093c0842319643768321043e469465284390c0608446f744bd88d231f4790448f80be000c6b780390cb202247ba8fd1060a45d471b444f82b2367a16dc50900420b1e4678dee8383000c6b781b501de1dec3be87b30f1207040c641e3800635bc6eb81b518f20334019805d01de01f432c8e390f3e38fc80c86250a7e38ec8ea8461104a2e94721877b0efa1fcc3d9876b0f1202ec11c81c11c8a062c35286e907e60b1c9d382db1c5d07060018d6f036a19640f18e372116315c0e043f5800635bc0db80391b3e03b40ed83b507ea1e8408b855b089e13f4448808b0f0e180c2c687ff1c7e16c47da8f551c76407426584578eba4722227cd9f076a076c0018d6f040610c471c84ff0116180c4d544319b3e000c822817d1c764b6496343f5800635bc0db80cf0cb21e2c3df88910dd613f47ea43b583b6000c6b780cf0cb24afc40587a90c061e244ee8890824313f427285090a1e0ed471c8d210f161e343c4807b019e1eac3e083f51bae406409043f5800635bc0778ced08ae3b7467587e4824304840fc85c71fd106b695f8d9e824338ec03180031ade1964720866f03be00f43c99287060a367c0fa80c8804338ec32c8bc7035a048463c92d90a7a14ec72080211a420114050881510e104860d68e3b000635bc32c806d01a607643bd87810fe61f0409081af036e348496b935b1fee171c8ea8e411106367c0fa90b122d6032416a8ed2824319641fa8e39083214fc7218cdf1c8a1bb432282f91c6203240d281208833180c309820f03be39021fac65908d20ee429d8e410c0622ba0ecc0031f9635ba0d6ce3b0406000c6b78dd701de06c40ec81ad18f200cc06983f50f7e1ef43bf87b500e2063414e91d487eb080c71d81ad18f2034c0018d6f1bae07640d886591faa083a0d6cdd70006196496c853b1c82187c0d68d21008a073c04f42c5800635bc0d880ef1c7e0b1481b8c79077b0b2471c43b5800635bc27e850f074b2244690431f8cb203240018d6f0f6e40541d28e311ef60c7c1fa43a5800635bc07781d90f6e06342d9865901920be472281a51c6e0c941d28e3b08de45fc31c84cc874b076403e80630a5a003a17cc321065a38c40d28e36859311a40258c84858b000c6b780d30f3e38e48228ef71c7616cc26b8f60853b16cc77b42158406000c64141c9a03238ea0d2c0d71ffd00862958603000635bc32c8083007207246f7862503da329471f83050afe085405381eb03d238dc6cf83250042315c07f8e2f1c620b8414e8087035e06941f9815918f2135c7f5877b1f421fcc83182c8853b38bc71f80030f161e1c7c48fa11e3a38e42348ef70a12447c45a916f2782386a10ace3f00f6000c32c8215019a034463c8e31031e3dec2fb8e3908d23bdc284911f116a3f8210ac57f0a56018c7c6912b1f1216cc78e8ef71c71072603d852b00c6000c6b7865903be033c0db9039041e0c143df80c90f5607d46cf8585250d06b60018d6f007201ec29580630c0603bc0f281b502aa38fc3128def019e33b463490390f7a0b7418287b5031a40542d983f3058a13ec8d08e2e82ab000c6b780ef0a5615fc2fa85b31dee38e4099cf1d216640da07ac133099a1c3433f40c38cb241d472080031ade2adc6f78ce301ae077c6eb81b10b6a083c9908f10807b15fc2c287e51c7d000e01e8e3b098e00f471d80c301ea000c3138471228a06b20a9ce3f0253136c72140fd806e484a01ec0c31c7203d471f80030c4e180c267803d0ab617742ba80fd0252367c2c1932b10121fcc3d3888325c233ac720844f1c7904a6313803d018603d489d855b1c7238fc26780030c0619640a98cf51bde375c0aa8c79006e034c038877d0f021f0c3e08a2519da13f449b403d800600f4690812913d2367a094c0f51c7e030c71c84cf132100f607a8e3f018638e42678215007a189c06180830bbe04a435c8522807b03d471f80c31c72133c00186590d9e34840e48e3d09fe00f46cf815518f2424c5d289810ef615fc3ff81531c823d546f781fd113500f60e48e3d0a4a196400186cf1a42030c71c84ff007a118407a8e3f099e189c301858320e23f243fa87f90b661f0c78b87eb091e33ac2d28dd7068603e43a1829d0355072632c80030d9e348425780f51c7e) (ReplayFast.packedGroup 6 0x17c0a2c05d1b3e049e0b08c78823303d46f780a32032008207ac0a301ea348428788ce81eb029c051817301ea40648ea40f58006028c0538d6f01ea375c0da817318f238e402089ef104a13f416e81e281eb029c71c80a3000635bc0ae8d9f01da051472090191c7619bc22685850f621ff483880b789a2390a055c44d0b0a1ec43fe9070814f028c80c82da8147000c05b8d21014e011407a80a31c72144c25e40a3823206bc07a846f0156375c0518e4103ca000c6b780ef016e348471f90370f3a1ecc0c685b30a1e13ea08cc0b71a42029c0228659107d03d605b8d21014e011432c883f0146390471f8e3b014e000c6b780ab1bae03bc0d781330779029e0518e410156375c05b8d211c7e139432c8bc718f203d406a80d31c6237bc2879019024e38ec26b80a7035e072c0aa908726b9029e2bf80031ade4d6c0428e390ac2168c78e40a3816e348428780031ade02ac6eb80ef016e348471f865903ce38e408c80a301424ad40d7801f18f240dc3cf84fb0f3a029c2d990548233000c6b781e71c7201040558dd701de01f405b8d211c7e196416e8119003e011402784fb18f2386c2d9805d09ba3d846f790ef060a0b3c717823d05961f543b88461039104660f38e39000635bc0558dd701de02dc6908e3f0cb2027c0d790370f3a04646f781cb042104660018d6f1c7e02ac6eb80ef206e1e8408c81fd0429084635d81af0b86375c0018659178e073c51790ef03e618741678e2f20fe38dc83a92790ebd079e05580b71a42000c32c8bc711fa144486581cf145e07cc30e85fe8383006c1be910d013902ae05b8d2109ca19645e3850f038239040f385c1015606bc4388ff718f203d406a80d31c6237bc35d90331dfe31d2055c1e70b922f1c32c80b71a420704720850f1c7e02ac6b481ed10e24d6c6f78c790f9e38e2055c1e70b82000c88f8bc70cb202dc69081c11c82143c71f84e51ade032405588711fee4d6c6f58c7901ea38e404280d50ac224ec71886bb1a324e148d240ab83ce2f1c32c80b71a420704720850f1c7e13940e18cb11bde077c055821118f2034c07a4211860a011495a802d05ba0b3c11c8d951c5e0b2c80082f8815718140018d6f08be11a42378e391c761584267857f0155079e5e38659016e34840e08e410a1e38fc0018d6f25ae483c79084fb038638e471d845f1bde158426787d28383143c2e381f90772007c05086bb1dfa17f205bce3f000635bc0418039016e37bc06781b7042239040e08dd70b8e3bdc71c856103ce367c7af8603189d079e96d90b9189d070605b8def042239040018d6f036e38fc10a81fd02321e8416241198f7e0c7a05bce3f000635bc05b8c79019a406471d84d7174a04646eb81b50f3e070414e8e38823302dc27281e71c82186c62740b7a032000c1de8e3b1c7e05646cf84cf1c8638ec23080031ade15840318203007201ec32c80ed0b06084c72081f3045a485c26080b7071204648258c1d06ce38bc11e8382845b15843fc87eb0c161682109d2e91e323c72108c4e503ce000c6b78e3f019e077c0db8605041e0b243df8e391f123c740e441e798f2033407ac0f51c79062e0018d6f03de07d444e8dee81eb38fc63c865901ea14ec0018d6f006619645e384fd0a1e142c284850d1a4238e426e807113de1dec0d781b7036a1f843d38def1bae4ba46528c751b3e0c1421c844b216238dc1f981eb083503d671f80031ade31e4019860301ea13f428785090b5214c46908e3909ba15840388ac523561df43c091e10f861fac52b84930b4e0cdc34a86e481eb180c2f58e3f000635bc63c80330cb23fcc3bd87810fe61e9c3f592e91b3e062c71c84dd0ac23c742d38e3b1e4211bc89985b31c8618e4084916b1bae03d46e589db044237ba0c5c0031dee447c0c586b50b7a18cc251418b8cb20052095ce43025631e40c582bc8257180c16e8083000635bc32c804b03ce49a415c831b04220d7c21c82331bde1f7427e812a842314c4095c8e30946410409541e783ce00bc02582dd0562092471882e11c5e1a2c3298e5f0d16194c32c80150d59079e30180031ade19640f382b11c620b8471786a9064e38f406480c3044238dc6f7843b0fba084c27e86db1019079e30182dd0106000c6b7865924d20ae47bd86ed000e4c9c110843909fa1f746f7418b810e041626c81428177041405d8e42820b386c1728e31010649a40018659020a1bbc29881e7057a47bc02588590945041618d82dd06be410c49640bb800635bc01c80871c36391405d8e3103160a3470d8bc7020a079e01788e31205062e0018d6f0072021c70d8e45017638c40c580031ade00e40438e1b1c8a02ec1468e30831700bc70d834f11c6245c4b7410591c6011c84340bb85ca0c3436e8ce0810f000c6b78039017631e41588e31010e391418686dd19c22b1448d892c810f02ec63c82b11c6203440018d6f007219640828787010e022416e82e109fa38bc406853b0d52012419386031c7a03240618221117d041605d8c79056238c4068807b000619643f9818b0422194c138822d0a8214ec37481310a12125c07f8107020a38f46cf83cb00be131c71b8e3b0616079c99b422d830a38c406880031ade00e432c8603045a032465281f503ee37bc22a88bf1b3e38dc1fa843b032a3d7c86a8a58845b180c193832d1c5e))) (q (q (ReplayFast.packedGroup 6 0x348471b830b063238c472280f7061d02a60598c79001205846cf80a9004238f40438e3908c6000c6b781b10b6a1ee478888050f661f2c3dd84fd083226aa05dc03d001102ce0438e390cf601b418280030012080c32c80c902f2008471e81f525ee062a051c0871c72028c63c867b1551028e0518d9f017638c418280871c72000c6b780b301de375c0fa88211c762aa426781048167028c6cf8659018638bc7bb83130165030e0518d9f017638c418280871c7200240018d6f0186391418c8e3703f6208471d80f5026604160b08e3e81eb000c6b781af036e4de469040c3804238f40048527000635bc0c7830f03ea180c6eb81b1037102ee32c830b061a02ce71b906b1c89028e05980211c7a021c71c8463000635bc02080090a4e077c04080ed257e412c3d48801014631e41da8d21018638c418380bb1c5e0ae417980490f89030e02280211c7a0ac470d823d1c5e465427e84ec8177008471e865906160c1c1868e371c5e391406186030a81028e78b878103b1021e0438d9f000635bc00480bb257e1eac3df80a301ea02a437586030cb20ed469085190a7503d600480871b3e02ec0018d6f01da008471e852703be080c0408bc70f2a111c06780d31c62348463c80450a32241c20f82f7069e0f7a05dc5850285021e04380bb18f2041472140bb8286058471f899b010f021c71f80bb1bae03d40fa8127004238f400480031ade196402e803301a601c43bd80b5060a032207ac009000635bc6cf80f518f200cc06980710ef6220c0a140f58176080c0108e3d07ea348428c8431155102ee0438e3f0012008471e80031ade03bc2da8f611e2231e43db87ab02c2367c2268142810f028c00481df000635bc32c8bc70b16181407a8c79010e083c0678d2126b614646728907052202ea043c7bd0f12021c9ad8659178e14640018d6f0012077c051860501ea31e448382910b16339405dd0030571021e10180030b1635bc00480a30c0a05f46908c55025607340fa8087000635bc62a80a31c3602ec259818f1c6104ae095892481eb00cc9098f9d18b9028e0018d6f035e06dc0b240099c82028c0108e3d0012149471d80f51c7e000c6b790451c72158408c81fd0996131c78680292422390c54c810902a10466001820302f903f60a08d2081eb38fc82281291c7100260518e3f001203d40a98e3881eb028c71f81290013002472280f51c6e07740518e3f1c82008471e8081000635bc32c818d18f200cc069921302321df43c0830b1eee1e243e08e31183a03f40fc8d211bae0bc40d8879f120e38e20c6c0091c8a03d471b80a31c82080c0018659036a07240c68f77034a30720e4c0a300c638ec71f80031ade41142638e392422158444641b59c82028c101800301ae38c40c781a583fa05f20c6ce410012391407a8e3703ba008471e8081000635bc32c87930f3220643c487df0f7603f46908045031a06bc0d8809d1bae0b740fc80c906423df4718418d83ba008471e808110321eec81c81a50c060c3c71840fd83ba000c6b781b718aa069410682dd1c6210e4003400981ea38dc0ee80211c7a02040018d6f0d920c640048e3901fa348401c80cf036e063408c90451c76018c2328f8b219e0c5c3dd81a51c61046602e8118831b002471c80a31c7e054e822899b1c7504667b7921281fb002471c8e410cb22f1c4838519051e3bf429d400981ea38dc18c81dd014638fc0108e3d0102000c6b7847b0ac203f463c811900be00246cf81411a42054c0c684fd10e240ec446418d804238f423180031ade010424687e90fde1ffc3d184eb022e16cc0d781b119ea375a0a9c0a302a5050627f88ec8233028c71f8129023104869b087928233008471e8081014638fc07a8e3703ba0c6407e8c79000635bc2b0847b1c82046406780d71a4238c402282f71c860ac47a88e1b0cba15f49d64119804238f404081dd063203f463c8463000635bc2b080411f1a1e4c86787a10fda3e4c3dd848d09fa13fc690804510e24ad40d782dd034a40dc7188011232a1e5c71740fd80ba13740698f6f01f903d6720865901ea41d472240f581ea39040ff86592112028c83b8e3100421b2471f8e391c86136c36e91b3158903d672081ff0cb2422471780a31c7e008471e90451c76119472184d520ea41dc7228e35071238c48b686dd1d7d021e0438e42816f314c4bd87d6814703d472080a31c76046405b8e388233390430986590a7613f407a80211c7a028c71d8525000635bc28c8d21019e06dc08c81610242367a08cc7c918f103d672080031ade196407a811918f200cc06980710efa1e24309853b09fa14641d241198cb203d40b08d9f004238f40518e3b0a4a000c6b786130a7613f428c8d21019e063207ac0211c7a028c71d84650a4a046425f861301ea034c06b8e31061e0c5a07ac0211c7a028c71d852508ca38e430980f50f7a1ea43be80031ade010403180810cb201c463c88070f260c140b08d9f01da0504064917503f238dc6eb84171f3506360db8121891e0fd208cc0211c7a028c71d84650a4a1fd430980f59002008471e86590a7613f411384ea8147000c32c80a2814f463c2fc40a38c2614ec2a084c7099617e42ec8cef08ae16c2010d0190232348407a8def000635bc0db80a71c720104051802109fa048463c91d513dd0466287811882ab) (ReplayFast.packedGroup 6 0x2322059c76301561af4319865513b214dc2f0851f0c3e4bb42ee84a50c42238c12a92950e361cd4785817d111600bc05980bb14da33fc4ab40bb9fae343c7e685910b2e2432059c6191c06247c775890a815702ac31986bd0caa13bc2de40ab8dda30ea054c42308b5021e2ec84f7010e173c051c2d7074d02561c48fd8810f1afc27b88310d62068436983a680eb2a0459f820912ad01ce4ed92d080e31724776405f8bce026c0e98300807b00ac00f82808067025417f402187da1e4409c4009896a0cac45b4003801237bc0108003010d00860388e3900be19ec63c4003800635bc02f8c79006601d40108e3d0a4e01cc01e84c7005201c471c8463001237bc3bd87ff09d61f2c2d98dd703da069c1148fe280e700f4263801f00e238e40108e3d0cb22f1c27e84ff01d63482038d0450079017e0048def02e600f482280091bde113c02f80031ade38fc71c8561004238f42318041001237bc32c8e4325da136c0398d2109fe12343f487ef0f4e1e8c97488e91c82375c0f98c4300e23c1435f8765056e16fc291407390e200bc2d48a99021239ec1a1889e80bf000c6b78e3f1c7215840108e3d08c601040048def0cb206bc0ac82291b3e14ec07684fd022e1e943f88e4309b6123201ec0091bde00f40ac8e3b18f21f240018d6f0066017c0108e3d26d638ea02fc0091bde00f40f78e3b00e638fc2bf8e410bfe38ec0398e3f0afe017c7204073801237bc0ae803c80bf002430d8dee807b38ec0048def1b3e017c01e858302e638fa01ec05f007a008471e8e3b00e64b840048def02e606ca039c0211c7a119429288ac80bf367c71d80211c7a000c6b78c790066017c3f1807325c1017e6cf8e3b0b0a160c7208e3f001240446f7403d800635bc6cf80ed004238f471d8525001237bc27e803d1c7213fc690805f23aa02ac043ce4103e64f72039c7f90ffa3c5c3c28913250d017e0018d6f01da008471e8525001237bc0228871018a05cc0d78dd71c7e07842678583206e278c3ce403d9b3e13f471d80091bde196401e8d2100e239040f4805e80e3186c29d405f801237bc02f8c7902e638fc2c180031ade008471e92870f621ff44cd92e080bf008471e805f132638fa02fc009058d00f66cf84fd004238f471d8525001237bc0018d6f178e4d6c0e181cb1bae078401e8e3100be31e401980d500e238fc31292370a7101c626b858300e2278c3bd405f82e6339415c403da6b6072c02882f7210e3bfc29c40098166028c0438e390012077c0108e3d000635bc054803d1a42033c27f889101ea1e2c3c385ed0f5602d495f8144807b02cc05180870012077c0108e3d000635bc02f8e3b00e60e4405d87ab0079017e02f855b018602ca05dc0a3000635bc0438e39008200240ef80211c7a01cc1c88f890efe02ea054c05f0ab602cc05180211c7a021c71c8463000635bc02080090a4e077c0698d21018638ec039839101523e243bf880109d6120c05dc07125c202ec63c40c38cb22f1c06140d388c613fc448917109d5030e263801f01a603ac28d80c281d7034c29d853d2226027a069c51d051e449a061c39b0eb615043ae85b08153028c0108e3d0012149c0ef808100c601cc3c9405f800635bc0438e39008200240108e3d00be375c07781b10b6a02a408b405f8166021c71c800903be008471e80031ade2f1c02f860301ea348406180d301ae31e4718804501ed030e02f80b30186367c0b080ea81eb13fc04540eb8166187c30180a3000635bc0438e390082008471e80090a4e077c2f5808118f201742148f8d035e1dfc67a80710b9647542aa84c6818702cc02f861f0c46180c05180031ade021c71c8041004238f4004852703be020432c8bc701da3d7c0a08795035e34842c28e3b098e007c04f881f0139017e32c805f0a8100f68ea8161007a06b2039c0b3010e38e40108e3d0012149c0018d6f01a631e40b08d9f1c8603b426880aa80bf021c71c80211c7a000c6b78bc700e607d494c8d9f01da0504690851b00be035c8438e3080bf000c6b780ed00be13f405180211c7a021c71c84630012149c0ef80810f2a1e4c2c288011c7613ac26385ed1e9a2be2039c0a3010e38e40108e3d0012149c0ef8081018603d4075810501fa31e402e80731f1903f607e8d210db602cc05180211c7a002429381df010221c40b087c5074e367c16e834100be3d3c718410581ae08141038e3106b22992075c0c3010e03d449a80eb01ae082c7188359123903ae04380b302aa028c0108e3d1c72118c0018d6f0082002429381df010219647c687930f42200408b80eb034e16cc4ef40fd8166028c0438e39004238f4004852703be02040018d6f019e13fc0aa812081eb38e40108e3d000635bc32c89e100d6069c142801b01d6027c07e40c3810e008400180c3267e1c4487a87510dd21ab2061c0b30cb214ec87e85b08167008471e80871c7200240018d6f1c7e02cc6eb8119018604a455440c383ea17ac0108bc70afe45ac71d84c7099611c48b98dbd23260bea059c0ef036216d481b80a991ca3c42051c0871c7200242f580211c7a000c6b78659060a028c0598c79017638ec26384cb08e203240548e3f02324844786856103ea375c2e985b5151e2bca054c0b318f2028c32c80bb1c76131c00f83050192008471e8bc702c202a46eb83f503ee)) (q (ReplayFast.packedGroup 6 0x2122099c02f11120034084886b0e761c8c4788b9f01bd02c6058802f10d622248de80df983e2202058c88901be02c2082c00d1112165492140dfa5aa41ec4718e7b0b2a4c44264890711e204140fc40b1801a22241a18abb10ea1c9c05886930d6a2a0c47840b18e760032027c10912b9006603d807f05d5003600688d500fa02042dd854d11950036028800d03de22240dd88e1070200645d4804e801b00344234051805e21aa027c5d51a3100660ff81ef110a0034422807d00f606f40dd810b11ba475c45890e703d9003647c81ef18560fc405888d50032003405885f9009e01f403d88cb0bda34fc6ee81c503862ba2027c07d010207ea00cc5ad01623662006c0b1001a1c643988375009e014406f80191be6062a00cc08100f60794027800d032e100c0178ba900320b5c44481950e3202040e381c30eb6331409983db1d0e380421d8e6a832f01f4040820d01be1c6400683750e6237cc02880b1009e062e35585591d8d037e006819500fa020403d801b032e0f746ed80af19f90146006804f05b20dd4398871900a22794014876c80a3037c0288fa281bf00342f28019009e0b5c5514019801a02c406f83db00fa020403d8ddb1a76064c00c40df801a013c16c83750e6202c438c8df30d563b1c07d89790ab1013e006819501620f6c1ba840d032e1cc438c808100f601fc7308d2d1be6013c06f809709f5037e03f871906ea1cc40408e611be6062c016404f80fe0204730807b1a5a013c05740b1805e00340ca8687111202c486d884a81632ea4955807b00fe02c2006c1f307b6082c0f9800d00fa020403d8d3b1bb607141e880de841707cc398800d032a020403d807f0416103c10883db1a7639840e18c2f1c020f0c21d824f253639aa108c07d01020832105c07d0102082c106c3dd1bb5082e040807f041635441ed8e60841702041ee8e8683e72204444807d1ef221e206fc87b183e215a058c2e911e90036006807d00fe0fec440400d8162003406f81c511122204208887907a207ca06fc2291112220420888788163065405886ab0d5230bc68d8c2f22660412058c1950161003606f86a9001902c63559135015e1d749d38c16801b037c3518195185e01f403d800d25360c6c074801d06be1d04478820b015f143c893400d801a199c89a400d801a02c4057807d00f633dc6858d0919f64184331906e81bf33e428780df0a750656106819504290836108820d21fa0a347f3422980f601fc1ee8d2c83cb0f6c69d4195841a08441148195010201ec03f84f7089234c41939067031e0b4c0648d9703c908a627b8d04842b235403e808100fe16ec87d88808427290c03b421181360836040807b0a062292105ccf71a16198c68441ef83de473447c42078d760b5432341ff91a601f404085bb0a9a231a0f7c1ff03de081c46980811dba231a103c8d522a216b403e808121aa3b7445441ff83de01f404088cd03f722e42a685ba83df23e401787610e3207ec0f78cc3224217640ff8837107a3c9c41a41ff8bb6175c41c41fb8ec22ea466193430bb207ec6cd88b283f7217c42e88611e4e216a082c8f100f601fc08281fb1a3e349435486611a55041647881f900f601fc69986a9020907ee03d86630cca355c3548d2e83f3020403d904f1a4d07d631988970d6a25b49128069033e16f487c843683e7307c43541ef805e2ea20f6c02f10d107a602488b483cf0b5435d8bcf12b62a7c35841cb8e22154c2a78551039610cc1bc802c83cb176c30b8b4f0fb5078e34c832283c32ad437241d99f7e0c0a0e5c02b0d76190416981ca83a71ba429c41cb89f61aca0e4ce691d0a10ec6ff41bf971e1d6a0dcc54f0c0106d60608540836713342649210836325440888b04835b1a243468ac48357154c2a8826b11c5069e55d859f034d06a601789d4834f3cb455d41a59f5606c478d418d832e18ec52186b915ee2a7c357400f83be14bc00741538d76054a091c2550245062e32083cc81531c8c05441818d3613ca0becee920a105ce804823e82cb126c13d41559576041e4f3815902aa0dd438d91c10e6238441ed87511db618cc4718e7b1d8e02ec7fe90e908d6040c7f185f91b72041c6bb8db3054e0a8c6ee8c9f1fb639ba0accac7021225820aac8e304aa09f20a9cec3090a18ac1ea4145a31a24820a1c5ad203505062a2914082730f6c49341338ea6228a095c25d1ca504a61a8875907dd049e26684c90c6a225a090c6991a990466397875d0e8e1af44688cd308ce3142082c59b1ac103f65b980f79816134c60140eb9fde06fa069c5df103d030e01183428013384400440bba52e195a059c5dd1abd02ae212899881531ca459140678a62130c03389d90ec602ac35e86f30a6e0eb411a80a90c661774643928c80cf02ac35e87630a6e18cc32a88e3274e4a544ec85e10baa177430f86210a3e483405982b300ce0fc405d817b1116030c2048375125e18644888eeb12ad030e31988e3190e489205dc38b1efd019e35e86330caa3c8c88883c70e3633d40d5807700ce0f6439a802f1efe48d2059c0ab0d7a18cc32a89d90bba3c8c88885d5078e1d8c90686210c3e178429b93a711c64a5438d92ed016633d40d581a900ee019c39a83c1054e0602059c7630d7a02ac29b89d90c6619542ea83c70c22188437983ad11c602cc939842b04e2) (q (ReplayFast.packedGroup 6 0x46a40d940b981022cc48a885ad161e32f457a40ad81022cc41f880ad16561a5c3468b2f08ae2cb2056c08116622c3c1f88047014a2cbc3488b2d239215b4318875115ea050432a40a5961e0fc432d8f3b15ea1c2c2a29141112d02060238081021248ba040c73f008f162c3388b3107e21d34023407f84d2127a023cb250b262c3a01cc01315ea00e4502807f15de1d74023407f82422cc201cc39700720d0c598403980262bd401c8047965e15b46658b2c8073004c32d8af48027004c023825500722abc243802f138a09744c3834f07e24eac6158d630582162c29d881d18f6250a023c04700732cc401c8ad704762c3a023c013005e385c4e28fcd140900e601c8b250686042469140398a62004e009802f1389004e5978aaf090e1a5c327825504ba261c01c801302a62b5a01ccc6f1285004e34b92191229004600882e305ca2f52008cbb905c22eea007c011008e003c0ef81b7019e3f2c3c087c1041e180c3be8789112213f496e882b007201bc5a38331087a020403f8603002500467e5877d0f12077c0db80cf0f021f041078891105600e40378011008e003c30184fd25ba3d743bd87a700ba17c429392bf136e046c052801300ba06dc41581df007201bc7e5877b0efa3d743c48891019e1e043e0820f0022149c4db811b014a011c007860309fa01fe9448e7280274a2405c4011801a003c0ef81b7019e3f2c3c087c1041e1df43c4889125ba1e0c40887751eba1dec7b5882b007201bc3bf807f022a046c009801101da03cc07891b90dc6098c056843d06623f1429585f101860e841ce872b0511030e7b58287018502b60ef806f0dc63dac7d0805d21560b9ca04852b0be202b42088f530187030c06f873d0d3e19b206fc6f50e461a7c33540c38d3a18bc39f872d0e0102b618882cc80ff077c0db80cf1f961e043e0807f008e003c3be878911224b747ae87c30ef61f84415803900de0174052843d0102030c05682e306223e9c7e6841c815b472c17382570159030e28080b5062a02e46d281630552396205cce8102c636c2056c0ad0026043c24840ad801a02b408b40a5801a033c0db803905ca0cc40528383016a043c1b38501015b11fc3b54047801a077c0db80cf1f961e043e0820f0efa1e244488f5d0ef620ac01c806f00ba011c17283311f8a02d42f880a50a02122423d8e7b1635029608b811b01e20e0a023c1df036e20ac01c806f08720b74023807f000e39c426c84df1cd241147334047807206dc0ef806f105610f421c82dd000e011a040c1df036e033c7e587810f82083c3bd87a7007201bc95f88230be2105c5a340478102077c0db80cf1f961e043e0820f0c061df43c4889109fa4b743bd87a7007201bc3bf8203008e029429585f10a4e4afc05680b917ca39e46d78e7d1e4217248b59423226502e60b18dad1b560f8429c40a5881e1e9c02e8b472812105c347824702c6369a040c00d03be06dc0678fcb0f021f04107877b0f6600e403790151e22104c2f78fc4808f06dc7e587810f824b74067877b00ba011c18a8c33016a02040b186a91cf902063548dac808f077c0db80cf1f961e043e0820f25ba1dec3d3882b05ba00e403780470a5617c495f8081014a0e5c7778dd522d63672023c1df036e033c7e587810f82083c301877d0f12224496e877b0ffe1e9c41582dd007201bc1018b47082e091c0528081015a011c7198daf075e45aa023c6a7058613f43548163173236b417384ff08ca09546d484f10b6614e40e99137254215bc02385e8815b36440b18dd0814b02b4052833b1ba902b67198daf04960ebc62540a5814a058c92640a5849630bc6258679080a0ebc1d88b992189020673c81631b55003e00681df036e3f2c01c806f0efe0174297800f014a2d1a03fc1df036e033c7e587810f82083c415803900de01fc1988081014b0c6421e40819f960cc405c877b0ffe033c01c80811ce610f418a831100063974354833b1cd639a43bb84650bda13c2040c33105ba00bc21e83150622000c17382a311c6245c55d407f801a077c0db80cf1f961e043e0820f00723f142f88aa880fb17647de407b9dee2342028cc930dfe32ca00cc10b00bd0036006807b00a2006483d884e80a3014400688790e4e1cec34a88ea8033006488d805190f2003403e88f118ca23ac130805080fb23d406f83b3109e01446fa826111d501ee30a872511950066444800d00fa01fc00c80c311024374028401991d6006447a80a51112003496a907b11c601ec0848e7b0b2a3bdc264890711e24c440fc407b911241ec47192d5010201ec03f80ad257a34cc3548d5a815b2224006907b0e6e03840824019801a02b430a86db0e761a6c88c800d015a18541a1873b0d3600bc00c80b184c2055200cc01910c502b6028800d0e4a1c9c4398c1f001a1c8c4788889173e2202052c00d111204cc1a180b1014a239c38d86b70276236466088c0814b0034052816711e102960068133068602c405288bb03024462052c889031600bc38d80a50d6e04ea052c8e304ee09a43188dc9014a2ea42eb8655252242fc86381a3084649ea052c00d11c609a413b880f0c62372439b8ba90caa2a442d880a50bb2125c2b98dc1015a431a052c08100f6449491980a51ab1062e09980df805e01f403f80df10a621541b583fc8033238c12a82710032) (ReplayFast.packedGroup 6 0x1d5c3aa8905203220842658dc5264d045601c84af022a136426981071805045608a811b96e6046615a8bf2822b00e426a84d1095e020c3ab871b0e0a1c0c38c871d0e3e041c5b48bbd17fe0aac2d8816d0c4a1a0c5e48b9103aa2ec433281b70ef1041e074831b0e361c14381874f0e3a1d5425187e70a124a6c356818f0dda001c18784210446116415490a4820b020c01c87570e361c1438e8755020a128c4828107023213643f38115009605ca08acb6105c62d72082c08300721d5c3aa8105022a241408384d1023104563828755022a041c80c86b282332f141718bde822b00e426784d305ba1d5c38d87190e3a0a5c042811505c62f041b88b5c822b1d5c5ee837116c1041e5df82e317b504165de82e317b102ee28484a281632f4c382870301d2063c937835e80bf109c5f54051859e4a7480f4039817630ac0588039118a02ea01cc0b1005e01440828abb00be041c44a89cb15562be41cb803901760f6c14d8f0d0006162c12088671aca0a2c2458481021e02e43e341078162014402f80bb07b63c342c58c80820b00e408280b1005e26941cb8106820b02c409c80ba80a302c405d83db01760144058813900a2190c058802f072e00e40aa89a480a300e456081050176049c786858b022a014457c4115817602c40828115024e0a6c786858b1c221d4c6868a5f153604443d64115820a00bc05d91510b1600e43c889a500a22a52082c039023602ec38c81050ec21e448908928820b2aec05880bb005e00e4560892d05363c342ed8d0d04ea055c0ae8161028e07549cc82bd05ea0452058c0bb00be1e4452f802f017602c4562874100bd02c64d489e706c60e0c02f89a9016224b408c81051576279c70a891682331b6c29c410593ce0d8c02f811b273502c64f383630176324c2b68a9a80bf2b0401cc0b1020a297c096803906ea0db40968121157602ec12a8c4d023100e6096802f1352048455d80b1017628ac1b28e17158a3134665838504aa11ec085813100be00e41a44131805e26a405d892d19262a6c57785ad0ea615f2096c9e7005e26a41b1810514be1cac0908abb0162046c0968ac5189a332c8ab91ad04aa11ec2af85430216379c54d8a2b267e0a14133412d805e26a408d8fcd04aa47946f38a2a820b02ec8a8858b0ec2048408d8719025a041449691212142430a082c121157602c40968a8b002e26a405d91510b16046c66187611b9e2a6c1a983ed0bba2b140d68105156504b600b89a9017636fc9a7892d153604448d683d713cd048683d80b18242190c01780b11351048655d80bb024e25d40908e172331049e01789a8824306b4387411b805e26a408d86b71575046e08d897523321d44090411b8d8e02ec3ac9385023614e2090ce110175046e61580ba8233385c5624115922e0f22078c08f028902ee05d8abb158e05641a140bd825a2a8a051c409080e064c05140bb958e013c01789e711c609548f4409586f60ea203ec59d01e1012629080bc80134e943ae871b009201f43ae8009012a0abc3a3870b112e012413b86bd02420d6c76d80bb022a15bc89288bd136a0eb205dc009012a385c1ac811a812b002435e80951db60d1c70b811905420fc415e40958eba0ac415a9099254101263ae81190996012400483f111e61c2c95082b11d36385c35e81191db60fc418e800900ce04641c784cb0129012635e8edb00120d1c70b811905421d740908049250a00241ac8e170d7a1d7402482af026a1d1c1a3835b20f6019c38d80bb03ea4b3c8908c74817700241ac8e170d7a1d740908049055e04d43a3870d05623b6c1a3811905420d6c83d873700ce1c6c32186db024e04cc05d816904e63bd411b819d026104d60f8922882671c6c97883ce824f002483d804906b2019c00381e91e81048689182af1e0d012600483591c2e0124217907b000e22f2079c56914d101261f88048817712bc05d404987f2049c0988048817702ec003847301e60e3c09940bb9fc60482024c0090d7a1d743a3870b017641ec033802f1db6385c44b92a105620fe4093909d00923dfc1a281788093012482f41339956136475d41278eba1d1c38588971e4600241a3875d0e8e1c2c95082b1074e052410080f902f100263ae80670012038c29d88f30e16225c28a8cd48013002482288d1024d002635e875d27260fc43ae82bf00120b02090cd471956205c75d411ba0f6045e217819f244904566e083e282131b1431982d5224a417a082c1e10c1d03ce0c183f6809f042439f8c3d005e042430a87251386013c4c280f316361cfc2c5836918c2479c12a808504ca4642079c6150e4604243928b1d0e7e162c0b281ab228a0da2027c1090c2a1c949a38b1b009e238a078c59f15f1013e12a804e816f1b84533409585461bb404a400d801a02da070c00d2785037e0068fc4818700347b440b9801a1dba056c00d0f2502960068818810300347b94015826a1b6400a8cba808f47243a8924e8073072c99f4013955e011c0408b31015a004c59580a518562cbc01c86b70c6639ec29c8509150d00e61f891d31b9229c477189868027020459880390ada004c57a4039818600e405c8a70807302045988a0523822c94023801300722bd423d8fa301bd030e596808116620fc401789c5008e0d8c0098af50b5a030c58740df905e250a061c4b71d32))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c27e80fc820b163c93a40fd933e2f0a05ac09d00161c6438e80b51522002c04e80b50e321c7407bc5b117e102d638d871d0a62128c01c8bed09be2fca04ecb71013a2d6405a8b6f0b0249d205ac7190e3a16c405a80ef8282002a05ac00b0e361c742988039094604845b9409d96ca1d5c3a787190e3a058c0ad8b6f0c522a42036c71d0e36128c3ab875500d9020638d87190e3a273457f406da77a241201ac71b0e321c7c04e8a788017020401a800b000e1c6c38287190eaa00e400282bb00da13f407a80ef0a1214643568679020e02d492340f589b6137c5b740ef96d213845ff406d806a002c00387190e360aec002803901021c1438e875509460eec33c806c810300d4005800700720aec04081210e361c640028679028d02ee38d8719000a19e4382875501764da435640bb8eae1d5448240b5800e136419f8be305ca2efa040c71b0e3a128c28c84fd006a034400580070e320b0415d8005053200e40b79045020e16c4301853303ae02040458b5b09b22eca040cb9309b22d5a008c00700222dfc5bd82df16f901be19586d8806b002c01a8b73178a304405a80f4806b00d40378b7301a2002c0038be9178a2edc1608c1502c60c342978081174500d601a8b730016001c1d58039000e1c6c38e8be9178a0aec05d80f70946146427e899f171102ee33c8c4b00561332037c7190e3a304c01dc6130b6100d65b980bb0076002c00382c102ea001c5f48bf9006a162c3ab874f0e321c743aa871f08b62edc0ee843b02de01bc29a81af0e7e35c2068c7190e3a18942d840bb80162f1201dc0bb001600e40778c110072001c38d871d01ea2d8c5b38b6b0616018c2678b690946142428c84fd16da2d54292803b01a20b944a481dd03d62d6c7828b7081eb00e4003871b0e3a137426b8bfb17c6128c28c84fd133e2e12077cb5d177e135c5e040d580721c7403e89a081772dcc60880b58072411409a409d84ba2672005c7050e061d5404e800b00ae4d5405d82a50d062a1a005c03901fa027401c80b500162dcc09a81330e0a1c0c15280d50cfe132a06ac03702c62e8c052c00717d22f4418480d500ba0f640ba83eb18663fcc5db8bf90ef6076c62380a51826149c80c8c0e801702d404e8039000e1c6c38c84df000a136c07782a50cbe2dbc5af816316b20f64744817507d62d5c5ad80ed0016076c5b3832d01ea360421a40f580821c6c38f8603098e406422f803d16da016c07a8b6105e62d5205ac09d16d2300c07783eb016903be38d87050e061c6400282a50cfd02d601c813517fe0a940b18b9d000e2f845e48309007204d45ff805d01aa0f64744817518662e445d88bf51f96311c3bd8c01203202d45fe40bb8e361c741f4409d813a2d945f6805717e64d545f780af89b200e204ecb6517e6017e26f8038808703dc01c40078eae1c6c3aa871f013a0c8405780ef098e001c41086ed264e241402182bd05ea00f2021c05f000e00e405d80ef013a41145b484db16de1d5c3aa86ed06422084993890501d202bc5af84c708be132c32f82af02de0fac0b18b5d16ae087c5ac804305e203b402d8b60800f0274077901906421d5c3aa80070dda203448282f120e503be05780bb013a1c6c38287030e321a0c3768004815f017c05740bb80be046a04ec05f013a02be15582a916c9027604e84cb013a02bc01c871b0e3202ec0028bcb069e2d4434c898c8177046402f87050eaa1ab45b9805f20322dac01c871b0e3a02ec08a409d828e3a42036d0190d59017e3828703020a132c07787d9020a1d5c3aa8145120a4ef480c809d248a1c7c1a590030e120bc49dc84c700521c7400f813d069e0a34036871b0e322a34217805e81df00e407784df020a1d5480c8757028a24149de84c700521c1c04e924520061c2417893b90ff60bd4096871d003e1c7c09e845f0996197c3a7867917a214d45d58cc917bd03be082875520321d5c0a28905277a131c0148707013a4914801870905e24ee43fd82f5025a1c7400f871f027a117c265865f02922f645c88ba70cf203bc02d8bc8813b04143aa8757028a241426380830e361c7c01e809c829304140a3c75520321c143564145a65a04140a0d0191b8a132a093cbed0a322e02082c0af00721c6c38e80f7094613f40828519067e2e22082c71b0e3a128c27e80af0072136428c833f170903de03680b1824203da057c0390e361c14381871d0e3e0b74057803d05623a8c1519007099a03f2057c2dd020a02bc09384c7208a132c00f809d16aa2da401c87190e3a2dcc26d8b6f0b62376405883eb16c9027609384c7003e132c82280e900721c6438e812d026a04cc2d886130c4a050426f8b89182602745db41418e3a1c6401c8135026616c4312861301d22e0c5d88c01013b02746ec81df035e4cc4058413589c24d8a099cbff0263137c608412d806e00d45de4127815e00e4083890701fb03f4090c11508fa2daa08ac4d109b22da2083cb89170a13645aa40af85560ad400381071702011405741078e061c14341871b0e321d545f980050dda1ab2003c2b5055603a438287030eaa131c80c84cb005619fc19086ed000e0c3c510907308424a6a082c10501060b7408a812700721c6c38287030e321c74090810717f6137c26d8b6b180e0aac2d88683000a14c41b94127822a020c60581218636) (ReplayFast.packedGroup 6 0x54e0038b0a8293001c51a4147800e259a0a2c007146d0506003895e827f001c48f413d800e246209dc00712ad04d600389588267001c4844131800e24fa096c007121d04a6003893a824f1a3401c4035806a00e2083c007132d036600389d6818f32c40094051922a31cc1a78540809f153c0094007809e01440038c3d11c6095477380c6800f013c00340c7809e041c0178c6c816318e406080c705ae22aa03bc06d00ee27dc03b82d5016101f603e80d88243178c80b411b8c763e5a08cc5cb0025045e4368012822b0ccc9694107805e3f5a082c483007103f62c7803881f744bc01c40f78d7e1d9403d40f58ece08bc4a740ef83360b54128840b02521082024c09b05aa17ec7f383770c7609bc1a0903d07c900667d38f1b04aa0062000c001009103b60008a2e81b300042bc40d580021a12069c00123e9034600088a08177000436540b780021b9a05ac0010ce502c60008e2a814b00049ca40a18002444a04ec00101f5022e0009182810b0004929408180023bd203fc001108501f6000917280f700043ad406d80021c5a034c9d706ca295202dd02b1209014602d83b700a214e402d806900fe01a413b805a80d3238c02d40618bb2004a028c05b1cf6238c028803900b6019c030807d1d41018602d907b00b6018431988e31f6e045c000805b0e6e238c73d80510c661af476d929124aa3ba481e8d0680c3016c1db805b004b019c012405184d209c413b86b71b8a1b447148477213a3b5c45b805100f5001e00380391de6078c4fe405b8686001e01c806900b6001c03091ef0e4e00e46818eeb0b2e2c5a034d00d13fd018601c8aeb1e8d017644781fd0b560fac8df405b834e3baa028c7530d6e40f46e081a30002431c09f889302763f3a022c7511255010e363833d21c6014436c40418d2200e201ec485007100ee00c8f1a806f121c01c40358b26183a008c2090c15003600080d28017190401382d906f602540348da0800f0e5c1a191b1000e204c2989168800f0e5c1a1808504aa00bc7e689ce80030004005871b0e3a0034003804b0946209c254400780220004005871b0e0a1c0c38c8007006a0012003c011001600e400380010e0a1c0c60184cf1816132c01ac2ad0cfd001e000800b0e361c143818719000e003460880050cfe0ab45f8400d80020032003c0350002002c003874f0eaa1bcc0718832806b004400080070eaa1d3c379800b0eae05dc0b886292039004600080070eaa1d3c379800b01c61c6c38287030e322fcc002867d0cfe02ec29e400180821c6438e8b0b0076002c0088755000e000418183eb07b20ab406c82fd05ba05ac0af817700b600e402087570e361d3c38c871d0e0e04145da8be517422f341cc8bf720ea10b431485cd1b9a01845868eae80230acc0054001801600ec0bb803900821c6c38c871d000200444c7897d090e041401e8bfe8023016c005803b02d61d5c00087c5039e0fac1ec804501b202840bb803900821b2438c871d002200d401b80d5020a14c49a980b7160d00de0038be500860b7c2168bdc802300e45e08037178a49d4298858f26a50006005803b02d605dc02d803900821d5c38c871d03aa0174008800100da2eb45bd8bc1036e117493a406d801600ec0b5805b0eae0754020808102ee017401c87190e3a1c7c12e83d907d626ec484899d16ee10b408280428003001c5c58b8d05ca000202ec0390e321c7438f897d078a2e542c7898280b700ec0b8800a8087001c5fb8be508762ed2020c71b0072010434d8699236e1b445a440418072010401d800b02ee3042020c59724e900f638d871d26bd00ee5f9803b0e3200e438e803d17de135407b403d80761c6401c871d00da2fb426d80f680771c6c3aa87570016038c01d853d09fa00e430187050e061d3c38c8bf3000a00f45f6812700964d545f7868309aa0cac5f880c902da03440eb81bf01162eba01ec71900761c6c5f980050cbe002c071853d0072001c3ab874f0eaa1c7c26884db17de2fc433c816d00060ae40df81610082131c4828b9b08be00f417980ed00b62f5a01dc71b0e321c74298803917e6128c5f686d106e500360039356801703bc0068043001614c401d400d9a2e0032021c00d0b1600e40218b6901ea2dca021c00d00161c6c38c871d094614c4548400d801a02745b7400d80ba003404e904517fd003601c800b001a14c44288130801b003402e80430eae1c1c80c8613014d017602e803b80721c6c38e84a30076235a02ec05d016200e204ec71d0077003438c803a80bb13f4003871b0e3a1c7c02e8be30a322e1419f82dd05ca2d345df405d801614c438e803909b22134608400d80161c6c38c871d013a00e4006805d11ae128c2988a91180e136423a40438e361c742518043007101760068039013a4114021c135026500de68b8bc0801b1c7438d800d0e32002c33a84a2801b02d40ba80fd00720274005800d09be21445db871d0e361c6401c8531071a180c26f84d3006e001c3a787550de6302c0b18ba308a206bc04282a50149003638c871d0b62010c006852f0a4e30145fe86d1226500360ba8bb1008614dc0038be100ba1b6c0838c05001a2fd419680c903ee2e9c80c8bfd0b6a372c0b78b90820f001c3a78755192103f604e8c13000e2f9c01c871b0e3a136426f8c0918024ef423384a3170e)) (q (ReplayFast.packedGroup 6 0x386019810681af00cc08380d701c2103c04540e181c237d4068875101ae103c045815481c309747e681ad091212b206bc25d1f9a0554009825d1f9a151c1ba808b087e10f425683870706080c06b833109161204085810f0ac21be41b38143081a061444c90d503be149c3b980e1018616240e741438586100c69b912881170dd400981af0812101c0c282c30116001c12e84ad23962264244848b09020cd486a91290a4e45dc044408b811608640b2408b86ea0cdc8c5840f080e0b0c8e580070c66252a040c5e702860204045807a810300cc0908153020e02043b48219000e097401b84ac82870614009815304762262009c19b002501ee0b9814b20560742009c20b00f6053c04a814300261c541068409081a00b4192821c8027082c0a18095002618743d787d10059053e0a7817385ae103420587131f71053e1058143012a053c3d790a7207a00b420680c71b2e25ca0a7c20b01ce032487781f11b76004a0a5c21b0455050e10782150445048e0b781b32212065208fc5e50336013c111809511b608544f240f1830a3ed40cd40018bce026c36382d1220a2d3c2028001214d023e0008f96806700cc35d82d5221a102c1b0836f081e081c0948ed102cd00ce019819305aa01cc0479003203d00ce16a803301e2003486f92c108160d843698193024604a2019cc2102ca001416a811f0d761b7c37286c9065e00cc8164133805e036402a8007228e497c08340b382ca059c0f0918a80bb00dc0034055a39a015402e802f00d501fe01b8f2480d70364088813a80ab01540a9405d829a042c82185e101ea034c28e92b503110156447810b183201740dc404b809605cc397835d00fe14e46c0805500d64cbc01380f90b5a05f2035c04b02e61cbc1ae807f1b0201ac22985ff023101fe025814302e5015602581730e5e0d7424e85390b5a1d12025c07f016604cc00d849d0096015499385ab201e42a2099c13302e61264059814f01d2038c0a582690955053e03f8133093614f2099c007045201fc0b240b380fe150429c849d0a122ca400381e5045205cc82281c71fa608b40598d97023102ce9cb81c680ff05cc0a79045034e0a6402a804b00fe04cc29b8763019230642d58221016647f40bd40b3844202ca099c14f0942001c24e801f032205cc94c853b0bfe2834017847b033e013c08c84e502661404077414f829e05cc123800703220902123c643263a410484e8dc48233080408c414f82e614246e2407f82e6110c123807f092a34f414d8733208a4adc340883b0daa0e9c0a78f5a80ff0a6c39990450e4223bc98e807e848f0a6c82281a6832305cc2f28191003e127409b8445048e258c714819b2145091e6e28172834f1a0437689f8832305cc0d38299052a06442348dc4832307f4253802d0a3206441d341a7a08a12c40b9419f92c63712099c4ad034e04d48b3813282e7067c123817316520012123c19f048e07f411e4247833e08f4120c13b08f6126c83d816322ce041a0cfc65b033e05cc5948d52847f48c42a0419f8db605cc29c849b045201045a24197809e08042bb4173985607dc11e804100ce126c0cf80670082128423d849f1db2241c0b9893122ce065a11ec1f7024e001a11dc1590bda056a0d5c02f035600f432441ab834e353c0d54239a3b607da01cc4e3007108de2698038846b135401c423389a200e2117c4b7007108b62c9803884531a5c01c40138b9a004a111c5d10025087e27b801283430684009421589f2004a108c5c10025066e0cd8012841f1554009420d8aae004a105c5db002508062eb8012817b179405e41c38496070a0ffc63f10f907f6004821883cf030439c41c3852609320e0c153196a05520dec8870dc904c62d59190824300bc06c40f1801a30fa077c1a704ba06aa006c0ef085600343fb8fe6801b003416a812101de03c48d7826681df0b5400681210aba48c4416813f01de079c09884fa827f37ac1334131a462007c2a884691836027a090cd6d03ee00e406e825520f643cc003410980160264289802d024203e40e0400d85aa1b046f4800d05aa04246b681f7000e18b412a81f30c9904a61c180d8823f0df4414400d85aa00348ec86f10149021e2078375081a10f40c2813f03b606f2006c2d5001a33c4003400d8072021c00982d5001a15746b681f7081e1a3431686430c92121c57c800721a229a4798812881ab05640b38f310275003600686c10142035408f9080801b0d3c3b1800d05aa159a008c1c3002204c20ccc199002507ee00c80d881d708240754007800e2d2a034c00700d102ae00380aa83f3001c1e24075800e01d20fbc00716a107d600388de83e7001c47f41ef800e274a0f6c00726ed04be003812e83d3001c37d41e5800e21fa0f1c00714a10786003928083b7001c6b841d7800e269a0e9c00710c9073e00388c28397001c47b41c7800e2c7a0e2c0071479070e0038b12837f001c4e041bb800e286a0dbc00714e906ce0038a7e835b001c4f941ab800e25da0d3c0071361068e0038a62833f001c571419d800e25120cbc00712a50656003899c8317001c4cc4183800e26ea0c0c00713f505d6003897c82e7001c4ca4171800e26220b7c00712d105b60038b3a82cf001c5404165800e2d4a0b1c00715c9057e0038a5482b7001c5914159800e2cfa0aac007142d) (q (ReplayFast.packedGroup 6 0xe635c8012806301ec0b381e102be048401183d28057042c81f8ffb087d005e015801702a6056c792858d02b100ae0a9802f01b2019c0038017005631bc78d8fa70276042c12a825d020e3c4c79c910a8057019c00b815f18de001409d40178056005c0b7803114d1005e015802f032a11ec01c80170376010c7d34039805e00ac53481db14de456401c81b68057054c090802b006341ec02e402b805e00c40154053800e013612e81068063041c03d847b0062010e12a825d20ba001a018c069070500ae0158153009a11ec083802f00860364018813a809b00e40a94043805e272c0ce81711c32323c003825520b900ae0a9800b005e0364021804d005645640e2404d805e036478d802f00d5010e005802f01b2010c0358f1a8087292401cc06700b900c608880ea805b3e9c0158386803f08bc0208038802b08a4653400f84aa09740a1400387ba47044628e110ea21d740018ca1001e3a7411b8e950a7213f428c8509003e0a34738802d1c4600c4328801480631424751846d002b0054356402d805a350200fc3dd000632840078e9d046e3a544628139003e359a016c2e51035007e80480571076374a007ce110eba1d4c3a891c10019000e708875d0ea61d446c2858b238223141ee83d71b0217fc001800d19323a6c29c805f1d1e142474b85270a3234e4066803109fa33cc1468dff1cd2077c06f800f067e0cc4079400d80b614e2001d1c11c221d7429c84fd07ba36042ff8d85046602bc64b8c9f0a3214246118c9b001a000c58e801f0b0a3d5462287cd02ae05743c78c351122317a001c6610cca328c0378002803f272458e400d8a72142464d8c9f0e6218e432f84650a56018c257853909fa3604341867d05060a7c0c78f590a82322462f80cb09da077c4018801015a3e2418584c504623252005c00b001a00cc16a8bcf2582437c205837d003e00b405f811b0d820d3c89f402da5820eb43fb80731fcd007e16a903101ba17ec1aa80b7003e0842005c03300860dd4886800b0bf6013407c8053005901360058fe70bf60abc0058fe705aa010c76985fb05620dd4026817901ca0f9c15192c4809b002c2fd804306ea443401980ff04de00b2005c04305aa248435d80330106027c0058f3d009a0264046813f227e0cbc043404d8066010c005809f06ea4434490802d01fe0134049918c809b21c40628178805b0dd488682d51da6368c35d8a43042648b4038807c80170dd488682d51da61aec07c8395009a00b4521800b245a1ccc03b409f87b2010e0198043005e03640e0813a803f027c00f896280e70b54203837d081601cc5e7404385aa1aec058871306fa1acc068840b008602ac039c0bf011a4cbc10a903c80870b5438982170bf63f9c1518f01069a010c38982d50d761acc03980c10341034616a80b10e26085c35d86b3246210041ff9035022e02ac2fd8fe70546010c060c17f11dd02ae055813e81630b5435d83e521be4ee40609229065a44fc7f386b1015713d408440a3a35a0e040354061870202ac0968181014606b407b80610a8e075c2b240a3828209fc663406b80d6054a050ce83046e3a1204bc00723b616540fb408b807a476a040c4e9000d01ee00286b7002500ae09e81110289008e2f080230056056463f8606805717940a940238bc208ec1054013802600140aa802f04c2036200bc2190009004e017801302a6001407082190046025420780d90116059a009c005002609548704013805e005c06985e5000a07f403d8185002608ec68a89cb01e206fa00bc00503fa038406c816702ca3f340aa8375014100160708007000a00ac04b8013005e005c0408159026e43fc11d81370bca16e40c287af04f2080c7ca903a8103028c0034017805e0384003801701021934048c25d0241020637e8090802f025c0a9802f0102005c00381ed0912035c0d14097805e005c00286b501c2001c04b823b012a056c207854d0b72061420483610121025e04080e1000e047c06c825d03e612b204ac1652316059a015c00500561ad404085388123036412e81288057005c0028013005608ec04890a10ed2371427285b702b5024601780b0805700bc0488255000e07dc002808100660a0404a8185033600ac62686b502da3ed40e34091810200bc04886b5002600ac04b80b1802e001c06c810f02cd00ae013802b0c8205ca04bc00701c2036477491fe8123005c0178097029e024204bc0050102005c00380e10ed2428404b40918066005c01781f701c2001c3ac80b11dd2048c04880bda3462752058c02f0066001c0fb862d010202c40f781e90c9902c600b81f7000e0384443870f0122065204bc1f7012e3134051c25d01b1025e4ea81e91bf5024619b81bc810300140408005002e03443b48097003a190404a82d9032606347698749012202f204bc005016207fc00b80d10ed2248c4f287110e2a025c05181e7017902c600b800501a21da40588d6d1b8a0b6427a89e5044a183200bc02302aa001c0708df5002e0362040c6b90101001601780d9000e038412e80050d72058c01e84ac82f708a443b400581c2001c00281551bea0482002c375005e0012050c3370f35001605080d301c2001c06c816702ca353c6fa918b000a473c0aa4173805a0b644b186b2829f070c129414b866e08a4372414391c6001a087c0d702a5) (ReplayFast.packedGroup 6 0x140178017239a272c00e805b137900760178017137200dc0028017005e26e44df80198486454200bcf9f0009004e002872f23921c8498540119b0233cc032400f800a1d4c55f400b845a3a62003cb1d15aa022c58d4005800e41ec0024007805e008c0b3800b000a003c0338017000e058c083813b02ca0cdc00e400f800e056c0ac813b045a20ba003c00511c6005c003804f000a003c24c8c1a801f005c003804f001600440cb800f0332031c80881cd248230646cb4011802e0494007cc390009001e002800700ce07f411d800f000a07f40338010800f002c0838165066e001c002801702c60064009813b003b2d0431b916680331adc002400f800a019c0ac813b045a3342005c02d0009001e083815f01b2003c7d3400580ba0074003802300560064114800b02b6058c0ac8165045a00f401780d90c1e01d4002803102bd002e0058025000a006411e8007045200740b1810702ca04ec01e8032804b00fc005c019047a001c1148023001607848bd8164803300e4015801904760094003864902b60564116858680730074029401980560074003801702c600f428084e5003100ae01580170bba02ea018c4ad06ae012a015c0230056002c002803900b900ae017802b009a00c40258fa6809b0174003813502962752018c01d000e051c0a481e3007a470a015c01701b2318400e805d000e005c09d810d0396058c0af8165007a3e9c0308059022a00c412d825f082a013c2738500803b008c015801d02b6056403a8034803b048402685310056007400381650452008c005805d05ba018c09d803102b6153403491f702bd01a60f5800710ee096c2f981cb02be333c209897080c7008c005805d027601840af404d803a005c01780d90046002c027805902bd007601780d9020e001c12e80170262009c00e85ab0b32178c01280230d721904263804d0dae1abc12280bb1c3a0f64059404d802e16ac2cc84c7020e001c098801d0bc61b24298804d1a9e08a47e980bc809b009400381f7047a02a4136402b809a0482012c025000a008c03181e100d2048400b85e51e36059c015815480c707d48bd802300d6009403180170bca1da4076406b802e0094630806280d30094002815e80c70094002803f82be041c0408120804b00bc01181670276009406c803f00c6008c0058fa700c209540f08d8b03e9018e01280230016057a01fc023004a002c02e802f01b204ec0af8007004612bc0ad8165022a018420781e1082a0f649c4803e80c3069421f405d8046059a02ccd35002d0096011802502ce00e6017813b000e00e40b2403f80c607dc44384bb09720162012c025007e001a029c163007a001a01fc1630276041c025803d007d012e0838091000d00fe0038033210a07da019cdc509ca1412012c03f004a00cc0838023012900ce01280230a620352012c033007e001c0128120806700fc2578007045202bc1198033005e06a40f784ac806714c411e840f00a608f401986d11cfd00ce00b823d006612c4113823b0812012c65b82ad1d25014e0118052807f00fc11a80070452008c0b2853100ea183c0ac405990ee096c12f8031021a030a01fc4af0046002c09781f7007e014e20781e107b24e2201fc4af025e07dc00b803f1d1a0b7427e805300b232b411b833f1a924d6c75940598bc605dc0b5847880a70b742f184fd052a0ab41528cad00b20cfc774857b1a9100fe011800b085e18e46e94023802e344c0114019809e080405380188047005c011815902b608b4303823b0065008e29c8595004500b61db8016804b353c0834023804a00b42988017004a00cc0ad81f7045e089c11d8023099a0fac74d40338bc6013c10f80a7006500b6012802d002e008c26683b7007e365c2a0403f847a005c019823b03ea3b52019c21f003100b600b90690265009600b8025005a0534350402d8a7200960128007047a07dc316855d0355008e011863f002e15449338017093208f400b8499000e11ec11c4023802e15442348609004613d40fb802f0a723b34003862d047a025c325803d01dd008e27a855d228e14e200cc04f0231005e090801702760e040114017807e00cc0af803f003200fc01686db002e03d429c403f807e25947d3807b02bd00fe029802d02f6001a016c02d07d6005a016c061007e01740908255005901860b280170aba017409091bd26b2028c030405d802e4c3c0b2403f802e05949ac801702ca3104003802f007e060c2ae817504ba2a442d88e1e807f05946208007006e01745488f25007d01760b29359002d00fe0b280171882001c01b855d261e00bc1ac856903f20e4c2b18ca7007e097412c86f70dfe15242a5823d03a602e415c86cd0f520a0c1cf818a80af3e9c7e6805680b738b400ac037002900c619c82050881005e00b8031027500e606c812b020d00c6017802382a6056c06c892f2025005e018807b02be005c7d38c3701b1005e01c801702a6058c0118107001e0482011c0230016057c01780d900d23e9c78d82550216016c19780ed20621da416190f71e25016e005815f005e036478d810b02ce008c220820303aa020c83d8507000d00e601780d9009a18cc01c86b91c963e9a026c05b000e01347d3803880b700bc0fd80398072057a02bc1dd070e0b9c17681130622033c044841d0fc21e1a021c0411d39)))) (q (q (ReplayFast.packedGroup 5 0x115c0024067830e0012032cf3b0009018e7e3800480c3005c9e4405d802e28e202dcd8500090166976800480af005c9184055802e15aa029c74d0009013e7868004809b16bc002404b8e620012024c72f000901163ae80048087005c537403f802e29a201ec01706bd00ee3a380048067005c53d4031802e29f2016c5ad000900ae00c893880430fc4002401d800a1ad4662400f800a003c3ae8009166e007409389a316710076002800f0cb600140078009166e2be401b802f13961d7470b8a0b1bea262c04283f124d63a52007c02f167a003c00e81af13962be4010802b08f6041483d898b002e2cf453b83372316309c1d1805680572be458a80fd1e490086002801715f200744e58b3d166e00dc114864f04aa09744c583f11d2a128c01d8049149100764e58947003a00640888c7101fa2c5200ec01d1395003e00285ad162a15b41f88b39001e08bc021400f801e13248ae401d800a2cf458a85ad0ada0fc459c822f0082007474e80451e0d00760028b3d00822c5411787290b5a003c59b91db0c5a442423d8669131615d42be86c90aa236547b14019802e2bc400c801d15f1007e11781271d390076116882f14d100666158004802f00141f6802d002e007c101803c802f00148a8802d0b16006400e80211e4a11ec0828037002e2cda010c02d162a016c58d401d800a00648a880210b162d2403f8b2080330014010802b003a45442c5801908f600c463d89548063001401980190992454400f8169005a00c401f8b39162a01041178d888063001400f82031cb6454200cc00522a200742c58031020a31ec00c401f803e013401b810508f6012c00bc017005600bc018890122b22c6a018c005005600748a8858b006224cc8098ad4809b001400f847b0ec2454c00b804d12fe013c73d8b00809f00cc00b8b0500821c3c00e404d8042013a00fc01f002e01340108b08809f005c584401f802e01345788005009a005c01991510b16007c582404d809a0066015894100320012026c005003a45442c58c7a8097012c0168021009a11ec0188538809b0014016801715f200fc63b915080970014016801715f200fc8a8858b009500860108004809703ec2b48037162100fe02a802b003a005c57c8111128d00f6002801722a2162c3078af8807330d46b980af1af100ae987802b005a14e2015cdbf0009007600e802f002e00ac4de401d805e005c00e810513790076017801d136500ce3c88004803b00bc00b89bd005611ec00e802f139e00c600291c50e163eb2016d1cd000900ae00291510b1600bc79289c2803b001400e80219c2e0082012c00508ae008e2658e9c803b) (ReplayFast.packedGroup 4 0x1c0528c7b128100362c5802d15e200545904005801600b4005858b000a284403f89fc800b00c400c822f001a00cc00780051602049c6fa897f006a082449e80251612313412a80510a71001600c822f0002001401180411aa500160198031001e45640888019045e0004002894d0076082c00e403b844e01842658e9a8067002c2c5802f139e00b44de807f13850066000800b0b162d140168b0500fe2c72006c0430016162c019802d00fe00fa002c00b0b1601fa000c03100d214e400c8069006206d4002800d00020d342a040018136012401d87530ea2002c017891523b2076401e915f000204741bf808e807b05a47c8400d80d200c40da802b1b02012401d87530ea2003402e80c9005e038c073886f02f100ae074803c803301a4005858b005e015c00c8b4900b600aa00cc05900ae002c2c580190066183c104894c80b700dc4aa8c7b13a90066005858b002a006449e40598062003a02bc02d0015014e74a8e8f015e325a027c0a1192900c6026800b80b6015c027803100ae010c117805300ae010c02784cb0016003a02bc06300ae0162031c04f0996018c03581c91c0608d491d406b81d20162031c05300c633ca030c5ed001d0176024863c802f017401b8060800b005c11f400380060012004c0090009011e023800480d3)) (q (ReplayFast.packedGroup 3 0x16005804d1b0206d400680051fda0afa006c001001a0ca402a400d801600040ab804d000a0044000800b001a01240168005004e006c014810102064be405a806d0c6240240298017009d00360058001009a00340a88027036a0a82006c00b009a3602002c00102c2002a000c00f00020024018800d009218c40028012801b003403c8001006200242a0400d8002003c1388009006206d4006400f8002003c0238edb063a0024018901c801f000401880090d8614e2006c02b01b5001614c82a70a7236042b9809d1eb205e2000c0330032000400580051636049c0068045005a001e5788a03006e002c2c58df5130a) (q (ReplayFast.packedGroup 2 0xb40078001024e007c00389c28003003c0028001001605840ab8069099600e4016802f13a22c140d88037001a014a007c0050002002c0b0815700d2132c01c802d001200bc58d8b45120208bc0068e9d1932017c029400d8002002c0ab815d22d607340028161005a01a4004802f273e128c18e915f1859) (ReplayFast.packedGroup 0 0x8400080670002012c032901d00060006002806900120114005802f0996)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32267 : (runProg 6 (evenMask 217) (s32267,get4 s32267 0) p32267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,(R Z5478 u107 107),Z754,Z754⟩,⟨Z1485,Z6618,Z1485,Z1485⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z7447 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4419 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z915,(R (R Z5652 u63 63) u127 127),Z915,Z915⟩,⟨Z1720,Z6814,Z1720,Z1720⟩,⟨(R Z2662 u116 116),Z7729,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4935,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),(R (R Z5778 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6924,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u76 Z597 76),(R Z5282 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1288,(R Z6062 u28 28),Z1288,Z1288⟩,⟨Z2196,Z7148,Z2196,Z2196⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z791 76),(R Z5525 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1581,Z6720,Z1581,Z1581⟩,⟨(R u104 Z2495 104),(R Z7528 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R Z296 u69 69),Z4530,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z969,(R (R Z5674 u100 100) u107 107),Z969,Z969⟩,⟨Z1758,(R (R Z6846 u28 28) u116 116),Z1758,Z1758⟩,⟨(R u117 Z2749 117),(R Z7755 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4992 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1165 71),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,(R Z6961 u28 28),Z1969,Z1969⟩,Z3018⟩,⟨⟨Z641,(R Z5356 u100 100),Z641,Z641⟩,⟨(R (R Z1364 u28 28) u155 155),Z6218,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2264 u12 12),Z7220,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4098,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),Z5560,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6749,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7594 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4611 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5701 u63 63) u100 100) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1789,Z6866,Z1789,Z1789⟩,⟨(R u126 Z2813 126),Z7799,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1209 84),Z5854,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z6999 u28 28) u116 116),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,Z3107⟩,⟨⟨Z679,(R Z5388 u107 107),Z679,Z679⟩,⟨Z1388,Z6386,Z1388,Z1388⟩,⟨Z2330,(R Z7276 u116 116),Z2330,Z2330⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4279 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),Z5598,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),Z6784,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R Z7646 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4671 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R (R Z5746 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1838,(R Z6891 u28 28),Z1838,Z1838⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z581 76),(R (R Z5221 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨Z2151,(R Z7036 u116 116),Z2151,Z2151⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z5445 u100 100) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u76 Z1432 76),Z6502,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2390 126),Z7366,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z774,Z5492,Z774,Z774⟩,⟨(R (R Z1496 u94 94) u125 125),Z6642,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7454,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z269,(R (R Z4467 u63 63) u127 127),Z269,Z269⟩,⟨(R Z940 u20 20),(R Z5661 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1729,(R Z6829 u28 28),Z1729,Z1729⟩,⟨Z2667,(R Z7737 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z436,Z4950,Z436,Z436⟩,⟨(R u7 Z1135 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1951 104),(R Z6930 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2953 121)⟩,⟨⟨Z615,Z5296,Z615,Z615⟩,⟨Z1322,(R Z6094 u116 116),Z1322,Z1322⟩,⟨(R Z2213 u171 171),(R Z7156 u116 116),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z797 76),(R Z5530 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1590,Z6725,Z1590,Z1590⟩,⟨Z2503,Z7548,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z305 7),(R Z4555 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1001 84),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1762 u100 100),Z6852,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2761 117),(R (R Z7766 u28 28) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4997 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1172 71),Z5826,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z6969 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z649 u69 69),(R (R (R Z5362 u63 63) u100 100) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1370,Z6266,Z1370,Z1370⟩,⟨Z2280,Z7240,Z2280,Z2280⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R Z5571 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1641,Z6757,Z1641,Z1641⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7603 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1044,(R Z5708 u107 107),Z1044,Z1044⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6872 u116 116),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2825,(R Z7813 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z520 76),Z5042,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1217,(R (R Z5861 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u57 Z2091 57),(R Z7007 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3120⟩,⟨⟨Z689,Z5401,Z689,Z689⟩,⟨Z1392,Z6418,Z1392,Z1392⟩,⟨Z2339,(R Z7297 u28 28),Z2339,Z2339⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4307,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z5616 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),Z6790,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u179 179),(R Z7690 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4686,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5754 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z6895,Z1876,Z1876⟩,(R u104 Z2912 104)⟩,⟨⟨(R u76 Z585 76),Z5245,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u57 Z1245 57),Z5998,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z723 7),Z5454,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u76 Z1436 76),(R Z6526 u116 116),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2396,Z7379,Z2396,Z2396⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z781 u12 12),(R (R Z5498 u63 63) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1554,(R Z6694 u116 116),Z1554,Z1554⟩,⟨(R u104 Z2482 104),Z7461,(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨Z288,(R (R Z4478 u100 100) u107 107),Z288,Z288⟩,⟨(R u84 Z944 84),(R Z5665 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1736,Z6835,Z1736,Z1736⟩,⟨Z2672,(R Z7744 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z459,(R (R Z4965 u63 63) u127 127),Z459,Z459⟩,⟨(R u7 Z1143 7),(R Z5796 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1955,Z6937,Z1955,Z1955⟩,(R u121 Z2961 121)⟩,⟨⟨Z626,Z5305,Z626,Z626⟩,⟨Z1338,Z6138,Z1338,Z1338⟩,⟨Z2245,Z7177,Z2245,Z2245⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z801 76),Z5535,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1602 u127 127),Z6731,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2535 121),(R Z7578 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4583,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1008 84),(R Z5691 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1767,Z6856,Z1767,Z1767⟩,⟨(R (R u117 Z2769 117) u125 125),Z7772,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u76 Z481 76),Z5009,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1184,(R (R Z5837 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u104 Z2070 104),Z6976,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z3048 121)⟩,⟨⟨Z653,Z5371,Z653,Z653⟩,⟨Z1376,Z6318,Z1376,Z1376⟩,⟨(R (R Z2289 u100 100) u107 107),Z7247,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4254,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z5584,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1651,Z6764,Z1651,Z1651⟩,⟨Z2596,Z7614,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z337 7),Z4642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1054,(R (R Z5716 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1821,(R Z6883 u116 116),Z1821,Z1821⟩,⟨(R u117 Z2852 117),Z7827,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5050 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1222,(R (R Z5868 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z7016,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z702 u94 94),(R (R Z5411 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1424,(R Z6442 u116 116),Z1424,Z1424⟩,⟨(R Z2346 u125 125),Z7303,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4330,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z903 84),(R (R Z5631 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),Z6799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R (R Z7695 u28 28) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4707 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1105,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1105,Z1105⟩,⟨(R Z1897 u53 53),Z6900,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u104 Z2924 104)⟩,⟨⟨(R u76 Z589 76),(R Z5253 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1270 121),Z6018,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z7118 u28 28),Z2177,Z2177⟩,Z3321⟩,⟨⟨(R u71 Z739 71),Z5461,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6554 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2406,Z7416,Z2406,Z2406⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z5509 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1574,Z6714,Z1574,Z1574⟩,⟨(R u104 Z2488 104),(R Z7484 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨Z292,(R Z4490 u100 100),Z292,Z292⟩,⟨(R u84 Z950 84),(R Z5670 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1746,(R Z6841 u28 28),Z1746,Z1746⟩,⟨Z2680,(R Z7750 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z464 u12 12),Z4977,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5805 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1963 104),Z6943,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z632,Z5325,Z632,Z632⟩,⟨Z1358,Z6190,Z1358,Z1358⟩,⟨Z2253,Z7195,Z2253,Z2253⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,(R (R Z5550 u63 63) u127 127),Z811,Z811⟩,⟨Z1606,Z6741,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7589 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4595 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5696 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1779,(R Z6861 u116 116),Z1779,Z1779⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7781,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z485,Z5018,Z485,Z485⟩,⟨Z1202,(R (R Z5846 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6994 u28 28),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5379,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1384,Z6354,Z1384,Z1384⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7268,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3446⟩⟩,⟨⟨⟨Z87,(R Z4266 u100 100),Z87,Z87⟩,⟨Z871,(R Z5590 u100 100),Z871,Z871⟩,⟨(R Z1655 u94 94),Z6780,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2610 u116 116),Z7629,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4663,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u117 Z1067 117),(R (R Z5737 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1828,Z6887,Z1828,Z1828⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7838 u116 116),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z577 76),Z5206,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1226 84),Z5962,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u107 107),Z7023,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z707 7),(R Z5419 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6462,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2382 126),Z7349,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4367 u63 63) u127 127),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z907,Z5641,Z907,Z907⟩,⟨Z1706,(R Z6808 u28 28),Z1706,Z1706⟩,⟨Z2658,Z7714,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4731 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,(R (R Z5773 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u117 Z1914 117),Z6920,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z593 76),(R (R Z5267 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u121 Z1277 121),Z6042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,(R (R Z7135 u28 28) u116 116),Z2186,Z2186⟩,Z3326⟩,⟨⟨(R u71 Z746 71),Z5468,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6594 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z7432 u116 116),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R (R (R Z5480 u63 63) u107 107) u127 127),Z758,Z758⟩,⟨Z1487,(R Z6622 u116 116),Z1487,Z1487⟩,⟨Z2454,(R Z7449 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z247,(R Z4434 u107 107),Z247,Z247⟩,⟨Z917,(R Z5655 u100 100),Z917,Z917⟩,⟨Z1723,(R Z6816 u116 116),Z1723,Z1723⟩,⟨(R Z2663 u116 116),(R Z7733 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4940 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u94 94),Z5781,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6925,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z598 76),(R Z5283 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6070,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2198,(R Z7150 u116 116),Z2198,Z2198⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z794,(R Z5526 u100 100),Z794,Z794⟩,⟨Z1582,(R Z6721 u28 28),Z1582,Z1582⟩,⟨(R u104 Z2497 104),(R (R Z7529 u28 28) u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨(R Z297 u69 69),Z4542,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z997 84),(R (R Z5675 u100 100) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1759 u100 100),(R Z6847 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2755 117),(R (R Z7757 u28 28) u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z472,(R (R Z4993 u100 100) u107 107),Z472,Z472⟩,⟨(R u71 Z1167 71),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6963,Z1975,Z1975⟩,(R u57 Z3020 57)⟩,⟨⟨Z644,(R Z5357 u100 100),Z644,Z644⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6226 u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2266 u12 12),(R Z7225 u116 116),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z5564,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,Z6751,Z1637,Z1637⟩,⟨Z2560,(R (R Z7595 u28 28) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),(R Z4613 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,(R Z5705 u100 100),Z1023,Z1023⟩,⟨Z1790,(R Z6867 u116 116),Z1790,Z1790⟩,⟨(R u126 Z2815 126),(R Z7801 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5035 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1212,Z5855,Z1212,Z1212⟩,⟨Z2083,Z7001,Z2083,Z2083⟩,Z3116⟩,⟨⟨Z680,(R (R (R Z5389 u63 63) u107 107) u127 127),Z680,Z680⟩,⟨Z1389,Z6390,Z1389,Z1389⟩,⟨Z2332,(R Z7288 u116 116),Z2332,Z2332⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4291,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z888 u20 20),Z5606,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1666 1),Z6785,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z7656,Z2620,Z2620⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4674,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1082,Z5750,Z1082,Z1082⟩,⟨(R (R Z1839 u40 40) u164 164),Z6892,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z582 76),Z5228,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1239 57),Z5986,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7058 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z719 7),(R Z5447 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1433,Z6506,Z1433,Z1433⟩,⟨(R u126 Z2391 126),Z7367,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,(R (R Z5493 u63 63) u127 127),Z778,Z778⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6646 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7457,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z270,(R Z4470 u100 100),Z270,Z270⟩,⟨(R Z941 u20 20),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1732,Z6831,Z1732,Z1732⟩,⟨Z2668,(R Z7738 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z440,Z4953,Z440,Z440⟩,⟨(R u7 Z1137 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1952 104),Z6931,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2955 121)⟩,⟨⟨Z620,(R (R Z5297 u63 63) u127 127),Z620,Z620⟩,⟨Z1328,Z6114,Z1328,Z1328⟩,⟨Z2242,(R Z7168 u116 116),Z2242,Z2242⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,(R (R (R Z5531 u63 63) u100 100) u127 127),Z798,Z798⟩,⟨Z1591,Z6727,Z1591,Z1591⟩,⟨Z2507,(R Z7550 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z4562,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),(R Z5680 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,Z6853,Z1763,Z1763⟩,⟨(R u117 Z2764 117),(R Z7767 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z478 76),(R Z5000 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1174 71),(R (R Z5827 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6970,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z650 u69 69),Z5363,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1372,(R Z6286 u116 116),Z1372,Z1372⟩,⟨(R u76 Z2281 76),Z7241,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z5575,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1642,Z6760,Z1642,Z1642⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7605,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,(R (R (R Z4619 u63 63) u107 107) u127 127),Z334,Z334⟩,⟨(R Z1046 u53 53),Z5712,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6878,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2847 u53 53) u63 63),(R Z7815 u116 116),(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨(R u76 Z522 76),Z5045,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1219 84),(R (R Z5862 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2093 57),Z7009,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3121 u116 116)⟩,⟨⟨Z693,(R (R Z5402 u63 63) u127 127),Z693,Z693⟩,⟨Z1421,Z6422,Z1421,Z1421⟩,⟨(R Z2342 u125 125),Z7298,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4311 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R Z5622 u107 107),Z897,Z897⟩,⟨(R u65 Z1694 65),(R Z6791 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2636 u179 179),(R Z7691 u28 28),(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨Z387,(R (R Z4691 u63 63) u127 127),Z387,Z387⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5755 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z6897,Z1893,Z1893⟩,Z2913⟩,⟨⟨(R u76 Z586 76),(R Z5248 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z7073,Z2164,Z2164⟩,Z3317⟩,⟨⟨(R u7 Z725 7),(R Z5455 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6534 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2401,Z7404,Z2401,Z2401⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,(R (R Z5502 u63 63) u127 127),Z782,Z782⟩,⟨Z1555,(R Z6702 u116 116),Z1555,Z1555⟩,⟨(R u104 Z2485 104),(R Z7466 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨Z289,(R Z4482 u100 100),Z289,Z289⟩,⟨(R u84 Z945 84),(R Z5666 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1738,(R Z6837 u116 116),Z1738,Z1738⟩,⟨Z2674,(R Z7745 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z460,Z4972,Z460,Z460⟩,⟨(R u7 Z1145 7),(R Z5800 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z6938,Z1957,Z1957⟩,(R u121 Z2962 121)⟩,⟨⟨Z628,(R (R Z5306 u63 63) u127 127),Z628,Z628⟩,⟨(R Z1339 u94 94),Z6142,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2247,(R Z7178 u28 28),Z2247,Z2247⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z803 76),Z5536,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1603 u127 127),Z6733,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7584,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4587 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1768,Z6857,Z1768,Z1768⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7774 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5011 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1191,Z5838,Z1191,Z1191⟩,⟨(R u104 Z2071 104),(R Z6980 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z3059 121)⟩,⟨⟨Z654,(R (R Z5372 u63 63) u127 127),Z654,Z654⟩,⟨Z1377,Z6322,Z1377,Z1377⟩,⟨Z2295,(R Z7254 u28 28),Z2295,Z2295⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4255,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R (R Z5585 u63 63) u127 127),Z859,Z859⟩,⟨Z1652,Z6772,Z1652,Z1652⟩,⟨Z2605,(R Z7616 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z339 7),Z4643,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1056 117),(R Z5722 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1822,Z6884,Z1822,Z1822⟩,⟨(R u117 Z2855 117),(R Z7828 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z573 76),Z5054,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1223,(R (R Z5872 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z7018,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z703 u94 94),Z5415,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u84 Z1425 84),Z6446,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2347 u125 125),(R Z7305 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4335 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),Z5635,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),Z6800,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z7696 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z396 1),Z4722,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1108,Z5766,Z1108,Z1108⟩,⟨Z1902,Z6910,Z1902,Z1902⟩,(R Z2926 u116 116)⟩,⟨⟨(R u76 Z590 76),(R Z5256 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1271 121),(R Z6022 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,(R Z7130 u28 28),Z2180,Z2180⟩,Z3322⟩,⟨⟨(R u71 Z740 71),Z5462,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1447,(R (R Z6562 u28 28) u116 116),Z1447,Z1447⟩,⟨Z2412,(R Z7421 u116 116),Z2412,Z2412⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z5519,Z787,Z787⟩,⟨(R Z1577 u63 63),Z6715,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u104 Z2489 104),(R Z7491 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z293,(R Z4494 u100 100),Z293,Z293⟩,⟨(R u84 Z952 84),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1755,(R Z6842 u28 28),Z1755,Z1755⟩,⟨Z2683,(R Z7751 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R Z466 u12 12),(R Z4979 u100 100),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u71 Z1158 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1965 104),(R Z6944 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z635,(R (R Z5326 u63 63) u127 127),Z635,Z635⟩,⟨Z1361,(R Z6194 u28 28),Z1361,Z1361⟩,⟨Z2254,(R Z7200 u116 116),Z2254,Z2254⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R Z5553 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z6744,Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z7590 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4599 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5697 u63 63) u100 100) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1782,Z6862,Z1782,Z1782⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7794 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z486,Z5019,Z486,Z486⟩,⟨(R Z1203 u20 20),Z5850,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z6995 u28 28),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5380,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1385,Z6358,Z1385,Z1385⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7270 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3469⟩⟩,⟨⟨⟨Z88,(R Z4267 u100 100),Z88,Z88⟩,⟨Z873,(R Z5592 u100 100),Z873,Z873⟩,⟨(R Z1656 u94 94),Z6781,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2611,(R Z7630 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z362 71),Z4666,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),Z5738,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1832,Z6888,Z1832,Z1832⟩,⟨Z2878,(R Z7849 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z578 76),(R Z5210 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 Z1227 84),Z5970,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,(R Z7025 u116 116),Z2136,Z2136⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u7 Z710 7),(R Z5431 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1429 84),Z6466,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2384 126),(R Z7356 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4371,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z908,(R (R Z5642 u63 63) u127 127),Z908,Z908⟩,⟨Z1712,Z6810,Z1712,Z1712⟩,⟨Z2659,(R Z7716 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),(R Z4925 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),Z5774,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6921,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z594 76),Z5270,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1279 121),Z6046,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z7137,Z2187,Z2187⟩,Z3351⟩,⟨⟨(R u71 Z748 71),Z5471,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6602,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2449 u103 103) u107 107),Z7437,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z772,(R (R Z5487 u63 63) u127 127),Z772,Z772⟩,⟨Z1490,Z6626,Z1490,Z1490⟩,⟨Z2461,(R Z7450 u28 28),Z2461,Z2461⟩⟩,⟨⟨Z267,Z4463,Z267,Z267⟩,⟨Z928,(R Z5658 u100 100),Z928,Z928⟩,⟨Z1724,Z6822,Z1724,Z1724⟩,⟨(R Z2664 u116 116),(R Z7734 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4941,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R (R Z5782 u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6926,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2951 121)⟩,⟨⟨Z599,(R (R (R Z5284 u63 63) u107 107) u127 127),Z599,Z599⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6074,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,Z7154,Z2207,Z2207⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R Z5527 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1584,Z6723,Z1584,Z1584⟩,⟨(R u104 Z2498 104),Z7535,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4551 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z998 84),(R (R Z5677 u100 100) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1760 u100 100),Z6848,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2757 117),(R Z7763 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z473,(R Z4995 u100 100),Z473,Z473⟩,⟨(R u71 Z1169 71),(R (R Z5822 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6964,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z646 u69 69),(R Z5358 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1366 u28 28) u155 155),Z6234,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R Z2267 u12 12),Z7226,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z5566,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,(R Z6754 u28 28),Z1638,Z1638⟩,⟨Z2564,(R Z7596 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z328 71),(R Z4614 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1025,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1025,Z1025⟩,⟨Z1791,Z6868,Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z7802,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z518 u12 12),Z5040,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1213 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),Z7005,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3118 u116 116)⟩,⟨⟨Z683,(R (R Z5396 u63 63) u127 127),Z683,Z683⟩,⟨Z1390,(R Z6394 u116 116),Z1390,Z1390⟩,⟨Z2334,(R Z7290 u116 116),Z2334,Z2334⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4305,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),Z5610,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),Z6786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z7658 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z368 71),Z4682,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,(R (R Z5752 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1871,Z6893,Z1871,Z1871⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z583 76),Z5229,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1242 57),(R Z5990 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7059,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z720 7),(R Z5452 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6518,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2393 126),(R Z7368 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),Z5494,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6650,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7458,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩⟩,⟨⟨Z285,(R Z4473 u100 100),Z285,Z285⟩,⟨(R Z942 u20 20),(R (R Z5663 u100 100) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1734,Z6832,Z1734,Z1734⟩,⟨Z2669,(R (R Z7739 u28 28) u116 116),Z2669,Z2669⟩⟩,⟨⟨Z446,(R Z4957 u107 107),Z446,Z446⟩,⟨(R u7 Z1139 7),(R Z5794 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1953 104),Z6935,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2956 121)⟩,⟨⟨Z621,Z5298,Z621,Z621⟩,⟨(R Z1336 u94 94),Z6126,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2243,(R Z7170 u116 116),Z2243,Z2243⟩,Z3376⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z799,Z5532,Z799,Z799⟩,⟨Z1600,Z6728,Z1600,Z1600⟩,⟨(R u57 Z2509 57),(R Z7562 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4566,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1004 84),(R Z5681 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1764 u100 100),(R Z6854 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7768 u28 28) u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1175 71),(R (R Z5831 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z6972 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3043 u63 63)⟩,⟨⟨(R Z651 u69 69),(R Z5364 u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1373,Z6294,Z1373,Z1373⟩,⟨(R u76 Z2284 76),Z7242,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R (R Z5576 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,Z6761,Z1649,Z1649⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7609,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z335 7),Z4623,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u53 53),Z5714,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6879 u116 116),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2848 u53 53),Z7819,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5046 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1220 84),Z5866,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z7013,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3123 u116 116)⟩,⟨⟨(R Z699 u94 94),Z5406,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u84 Z1422 84),Z6434,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2344 u125 125),Z7299,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨(R u84 Z901 84),(R Z5623 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z6792,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u179 179),(R Z7693 u28 28),(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨(R u1 Z389 1),Z4702,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5758 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1894 u53 53),Z6898,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u76 Z587 76),(R Z5251 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1265 121),Z6006,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,Z7078,Z2171,Z2171⟩,Z3318⟩,⟨⟨(R u71 Z733 71),Z5458,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1438 84),(R Z6538 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2402,(R Z7409 u116 116),Z2402,Z2402⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),(R (R Z5507 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1556,(R Z6710 u116 116),Z1556,Z1556⟩,⟨Z2486,Z7470,Z2486,Z2486⟩⟩,⟨⟨Z290,(R Z4485 u100 100),Z290,Z290⟩,⟨(R u84 Z947 84),(R Z5667 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1743,(R Z6839 u28 28),Z1743,Z1743⟩,⟨Z2677,(R (R Z7746 u28 28) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R Z461 u12 12),Z4973,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1146 7),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1961 104),Z6939,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2963 121)⟩,⟨⟨Z629,Z5310,Z629,Z629⟩,⟨(R Z1340 u94 94),Z6154,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2248,Z7179,Z2248,Z2248⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4075 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z804,Z5540,Z804,Z804⟩,⟨(R Z1604 u127 127),(R Z6738 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),Z7587,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4590 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),(R Z5693 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1770,Z6859,Z1770,Z1770⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7778,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z483,Z5014,Z483,Z483⟩,⟨Z1196,Z5841,Z1196,Z1196⟩,⟨(R u104 Z2072 104),Z6985,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z657,(R Z5373 u107 107),Z657,Z657⟩,⟨Z1379,Z6334,Z1379,Z1379⟩,⟨Z2310,(R (R Z7255 u28 28) u116 116),Z2310,Z2310⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4259,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R (R Z5586 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1653 u94 94),Z6773,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2607 u116 116),(R Z7621 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4647 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u117 Z1058 117),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1826,Z6885,Z1826,Z1826⟩,⟨Z2858,(R Z7830 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5055 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1224,Z5954,Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z7020 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z704 u94 94),(R (R Z5416 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u76 Z1426 76),Z6450,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),Z7321,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4347,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z905 84),Z5636,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),(R Z6804 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z7703 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4727 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,(R (R Z5767 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R Z6915 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u121 Z1274 121),Z6030,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,(R Z7133 u28 28),Z2183,Z2183⟩,Z3323⟩,⟨⟨(R u71 Z742 71),(R (R Z5463 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1461,Z6570,Z1461,Z1461⟩,⟨Z2423,Z7427,Z2423,Z2423⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,(R (R Z5523 u100 100) u107 107),Z788,Z788⟩,⟨(R Z1579 u63 63),Z6716,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2490,(R Z7524 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z958,(R (R Z5672 u100 100) u107 107),Z958,Z958⟩,⟨Z1756,(R Z6844 u28 28),Z1756,Z1756⟩,⟨(R Z2689 u20 20),(R (R Z7752 u28 28) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u76 Z467 76),Z4981,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1161 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1966 104),(R Z6957 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z637,Z5350,Z637,Z637⟩,⟨(R (R Z1362 u28 28) u155 155),Z6202,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2256,Z7216,Z2256,Z2256⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),(R Z5557 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6745,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),(R Z7591 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4602 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5699 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1787,Z6863,Z1787,Z1787⟩,⟨(R u126 Z2809 126),(R Z7796 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z491,(R (R Z5020 u63 63) u127 127),Z491,Z491⟩,⟨(R Z1205 u20 20),(R (R Z5851 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6997 u28 28),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5381 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1386,Z6370,Z1386,Z1386⟩,⟨Z2323,Z7274,Z2323,Z2323⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4271,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z5596 u100 100),Z882,Z882⟩,⟨(R Z1658 u94 94),Z6782,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2612 u116 116),(R Z7633 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4667,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,Z5741,Z1076,Z1076⟩,⟨Z1833,Z6889,Z1833,Z1833⟩,Z2885⟩,⟨⟨(R u76 Z579 76),(R Z5213 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1228,Z5974,Z1228,Z1228⟩,⟨Z2138,(R Z7032 u116 116),Z2138,Z2138⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z713 7),(R Z5443 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1430 76),Z6478,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),(R Z7359 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4374 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,(R (R Z5646 u63 63) u127 127),Z909,Z909⟩,⟨Z1713,Z6811,Z1713,Z1713⟩,⟨(R Z2660 u116 116),Z7719,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4932,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),Z5776,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1924,(R Z6922 u28 28),Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z595 76),Z5275,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z1280 121),Z6054,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z7142,Z2188,Z2188⟩,Z3352⟩,⟨⟨(R u71 Z749 71),(R (R Z5472 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6606,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7442 u116 116),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,Z5491,Z773,Z773⟩,⟨(R (R Z1495 u94 94) u125 125),Z6638,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z7451 u28 28) u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,(R (R Z4466 u63 63) u127 127),Z268,Z268⟩,⟨(R Z938 u20 20),(R Z5660 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1726,Z6823,Z1726,Z1726⟩,⟨Z2665,(R Z7735 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z4947,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5786,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6928,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2952 121)⟩,⟨⟨Z609,(R (R Z5291 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6090,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2210 u171 171),Z7155,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z796 76),(R Z5529 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1585,Z6724,Z1585,Z1585⟩,⟨(R u104 Z2500 104),(R Z7537 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4554 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z999 84),(R (R Z5678 u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1761 u100 100),Z6849,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2758 117),(R (R Z7764 u28 28) u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z476,(R Z4996 u100 100),Z476,Z476⟩,⟨(R u71 Z1171 71),Z5825,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6965,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z647 u69 69),(R Z5361 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1369,Z6262,Z1369,Z1369⟩,⟨(R Z2268 u12 12),Z7227,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4119 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),Z5570,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1639,Z6756,Z1639,Z1639⟩,⟨Z2576,Z7598,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z330 71),(R Z4615 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1028,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1028,Z1028⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6870,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u126 Z2818 126),Z7812,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z519,(R (R Z5041 u63 63) u127 127),Z519,Z519⟩,⟨(R u84 Z1215 84),Z5860,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2089 57),Z7006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3119 u116 116)⟩,⟨⟨Z687,Z5400,Z687,Z687⟩,⟨Z1391,(R Z6410 u28 28),Z1391,Z1391⟩,⟨Z2336,(R Z7292 u116 116),Z2336,Z2336⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4306,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),Z5615,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),Z6787,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7689 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4683,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5753 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1873,Z6894,Z1873,Z1873⟩,Z2908⟩,⟨⟨(R u76 Z584 76),Z5233,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1244 57),Z5994,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7064,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1435 84),Z6522,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2394 126),Z7370,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),Z5497,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,(R Z6666 u116 116),Z1553,Z1553⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7459 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z287,(R Z4474 u100 100),Z287,Z287⟩,⟨Z943,(R Z5664 u100 100),Z943,Z943⟩,⟨Z1735,Z6833,Z1735,Z1735⟩,⟨Z2671,(R Z7741 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z450,Z4964,Z450,Z450⟩,⟨(R u7 Z1141 7),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1954 104),(R Z6936 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2957 121)⟩,⟨⟨Z625,Z5301,Z625,Z625⟩,⟨(R Z1337 u94 94),(R Z6130 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2244,Z7173,Z2244,Z2244⟩,Z3380⟩⟩,⟨⟨⟨Z35,(R Z3939 u107 107),Z35,Z35⟩,⟨Z800,(R Z5533 u107 107),Z800,Z800⟩,⟨(R Z1601 u127 127),(R Z6729 u116 116),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2530 u53 53),(R Z7568 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u7 Z309 7),Z4582,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1007 84),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1765,Z6855,Z1765,Z1765⟩,⟨(R (R u117 Z2767 117) u125 125),Z7769,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u76 Z480 76),Z5002,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1182,(R (R Z5836 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6975,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z652,Z5370,Z652,Z652⟩,⟨Z1375,(R Z6310 u28 28),Z1375,Z1375⟩,⟨(R u76 Z2287 76),Z7244,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4251 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R (R Z5580 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1650,(R Z6762 u116 116),Z1650,Z1650⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7610 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z336 7),Z4626,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1053 117),Z5715,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1820,(R Z6881 u116 116),Z1820,Z1820⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7821 u116 116),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z531,Z5049,Z531,Z531⟩,⟨(R u84 Z1221 84),(R (R Z5867 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2115 121),(R Z7014 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z701 u94 94),(R (R Z5407 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u76 Z1423 76),Z6438,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2345 u125 125),Z7300,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4322 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z902 84),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z6798,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z7694 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4706 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,(R Z5759 u107 107),Z1103,Z1103⟩,⟨(R Z1895 u53 53),(R Z6899 u116 116),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u104 Z2920 104)⟩,⟨⟨(R u76 Z588 76),(R Z5252 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1268 121),Z6014,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,(R Z7097 u28 28),Z2173,Z2173⟩,Z3319⟩,⟨⟨(R u71 Z736 71),Z5459,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u76 Z1439 76),(R Z6542 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2403,(R Z7413 u28 28),Z2403,Z2403⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z784 u12 12),(R (R Z5508 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1558,Z6713,Z1558,Z1558⟩,⟨Z2487,(R Z7472 u116 116),Z2487,Z2487⟩⟩,⟨⟨Z291,(R Z4486 u100 100),Z291,Z291⟩,⟨(R u84 Z948 84),(R Z5669 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1744,(R Z6840 u28 28),Z1744,Z1744⟩,⟨Z2678,(R Z7748 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R Z462 u12 12),Z4976,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5804 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1962 104),Z6942,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z631,(R (R Z5312 u63 63) u127 127),Z631,Z631⟩,⟨Z1341,(R Z6162 u116 116),Z1341,Z1341⟩,⟨Z2250,Z7193,Z2250,Z2250⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,Z5549,Z808,Z808⟩,⟨(R Z1605 u127 127),Z6740,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7588 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4594 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),(R Z5695 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1773,Z6860,Z1773,Z1773⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7780 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z484,Z5016,Z484,Z484⟩,⟨Z1197,(R (R Z5842 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u104 Z2076 104),(R Z6993 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3071⟩,⟨⟨Z663,Z5375,Z663,Z663⟩,⟨Z1381,(R Z6342 u116 116),Z1381,Z1381⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7265,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4263,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,(R Z5588 u100 100),Z869,Z869⟩,⟨(R Z1654 u94 94),Z6775,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2608 u116 116),(R Z7628 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u117 Z1064 117),(R (R Z5731 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1827,Z6886,Z1827,Z1827⟩,⟨(R u117 Z2864 117),(R Z7832 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5056 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1225 84),Z5958,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z7021,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z705,(R (R Z5417 u63 63) u127 127),Z705,Z705⟩,⟨Z1427,(R Z6454 u28 28),Z1427,Z1427⟩,⟨(R u126 Z2380 126),(R Z7322 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4350,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z906 84),(R (R Z5637 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),Z6807,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z7710 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4729 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1118,Z5772,Z1118,Z1118⟩,⟨(R u117 Z1905 117),Z6919,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z592 76),Z5266,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u121 Z1276 121),Z6038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,(R Z7134 u28 28),Z2185,Z2185⟩,Z3325⟩,⟨⟨(R u71 Z745 71),Z5466,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6586,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2426 u63 63),Z7430,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R Z5524 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1580,Z6718,Z1580,Z1580⟩,⟨(R u104 Z2491 104),(R Z7527 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R Z295 u69 69),Z4514,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z961,(R (R Z5673 u100 100) u107 107),Z961,Z961⟩,⟨Z1757,(R Z6845 u28 28),Z1757,Z1757⟩,⟨(R Z2692 u20 20),(R Z7753 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u76 Z469 76),Z4989,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1163 71),(R Z5814 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,Z6959,Z1968,Z1968⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z638,(R Z5352 u100 100),Z638,Z638⟩,⟨(R (R Z1363 u28 28) u155 155),Z6206,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2259,(R Z7217 u28 28),Z2259,Z2259⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6746 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7593 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4610 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5700 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1788,Z6865,Z1788,Z1788⟩,⟨(R u126 Z2812 126),Z7797,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z493,(R Z5027 u107 107),Z493,Z493⟩,⟨(R Z1207 u20 20),(R (R Z5852 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6998 u28 28),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5387 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1387,Z6374,Z1387,Z1387⟩,⟨Z2325,Z7275,Z2325,Z2325⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4275,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,(R (R (R Z5597 u63 63) u100 100) u127 127),Z884,Z884⟩,⟨Z1659,(R Z6783 u28 28),Z1659,Z1659⟩,⟨Z2613,Z7639,Z2613,Z2613⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4670 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1077,Z5745,Z1077,Z1077⟩,⟨Z1834,Z6890,Z1834,Z1834⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z580 76),Z5220,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1232,Z5978,Z1232,Z1232⟩,⟨Z2145,(R Z7034 u116 116),Z2145,Z2145⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z714 7),(R Z5444 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1431 84),(R Z6486 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2388 126),Z7362,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4414,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z910,Z5650,Z910,Z910⟩,⟨Z1717,Z6812,Z1717,Z1717⟩,⟨(R Z2661 u116 116),(R Z7728 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4934,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),Z5777,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,Z6923,Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z596 76),(R (R Z5276 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1282,Z6058,Z1282,Z1282⟩,⟨Z2194,Z7145,Z2194,Z2194⟩,Z3353⟩,⟨⟨(R u71 Z751 71),(R Z5475 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1484,Z6614,Z1484,Z1484⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z7446 u28 28),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32267 ok32267)
