import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 88521223397525) (lf 16643440684) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 8781280757807751200776) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 720658410730946582) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9740205138888510980100) (lf 810733698323546123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2886000675) (lf 136354475016246) (lf 2886000675) (lf 2886000675)) (node (lf 125358554259650) (lf 7231916385199915925512) (lf 125358554259650) (lf 125358554259650)) (node (lf 61029808136231) (lf 7674593220167616217120) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 1026926274868150283) (lf 5435957257) (lf 5435957257)) (node (lf 90068884532267569981440010) (lf 136354743484492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173196812426) (lf 6493929530858903093260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192058031) (lf 7453340380972290916390) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86871553228934) (lf 136354475335776) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550824099) (lf 134700241584150) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 891789699013197836) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 107764488405060) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 136355548889132) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 7231799291609604079624) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961569) (lf 7453340372176197894166) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42334217707533) (lf 105562444922924) (lf 42334217707533) (lf 42334217707533)) (node (lf 55528894275589) (lf 1117024661466382394) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687948871) (lf 7305766411889671651336) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 882793494874718240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 16643588103) (lf 1543675923) (lf 1543675923)) (node (lf 26391299260428) (lf 136354072313942) (lf 26391299260428) (lf 26391299260428)) (node (lf 6375989323) (lf 6272613637970259607564) (lf 6375989323) (lf 6375989323)) (node (lf 62129789796432) (lf 7010555475006696325162) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14564139157) (lf 1080992560946429963) (lf 14564139157) (lf 14564139157)) (node (lf 9002857884217955877012) (lf 134701315325990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 7969687075554907602964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 130854232637544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 1117009267900710964) (lf 12819095703) (lf 12819095703)) (node (lf 869299194036617376) (lf 7231844327605877866504) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772459235) (lf 7453205266386399789082) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 864790088797028363) (lf 385041) (lf 385041)) (node (lf 88859811120685952352403462) (lf 1117024661869035584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7674755336560062316552) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407546245291) (lf 7969759141945038684196) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1220629) (lf 116557292945492) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 1117024664016519264) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 7231871351402665394188) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 7674755355251759988778) (lf 679987) (lf 679987))) (node (node (lf 32437673615379) (lf 8486313007608072929308) (lf 32437673615379) (lf 32437673615379)) (node (lf 2039993) (lf 1103490773510832196) (lf 2039993) (lf 2039993)) (node (lf 12691792317210438565960) (lf 7453277320681902964756) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 7969930296323065118788) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (node (lf 12953329823) (lf 136351924568118) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 7231871349203642138632) (lf 15235375299) (lf 15235375299)) (node (lf 57181383196708) (lf 101165405372442) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1433739) (lf 123151745204235) (lf 1433739) (lf 1433739)) (node (lf 96768164659336) (lf 1035951066443415624) (lf 96768164659336) (lf 96768164659336)) (node (lf 50033081294923) (lf 6051198665889813790732) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 909817290991157284) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147990677) (lf 126450683002891) (lf 12147990677) (lf 12147990677)) (node (lf 16174686383) (lf 1103463281961631756) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898670224) (lf 792710507210866700) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 891809490222497840) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 136349911531548) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 5460866824533992112136) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120960977617050) (lf 891794096388620308) (lf 120960977617050) (lf 120960977617050)) (node (lf 3244315) (lf 1071965570348073030) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548869) (lf 3260715) (lf 548869) (lf 548869)) (node (lf 103914386186389) (lf 16643588140) (lf 103914386186389) (lf 103914386186389)) (node (lf 96111964126363120197550110) (lf 7231790284410349322248) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 7453223278585886048278) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1122437) (lf 85770967285788) (lf 1122437) (lf 1122437)) (node (lf 15235063971) (lf 136355146186806) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 792708307516522504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 7453250305681208459296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 136352327270411) (lf 9731940489) (lf 9731940489)) (node (lf 837765199679471754) (lf 1053958868151484500) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 675616916899020812) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 891803991993270310) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563860629) (lf 1053967664244621323) (lf 14563860629) (lf 14563860629)) (node (lf 29140480991253) (lf 1103489671583268896) (lf 29140480991253) (lf 29140480991253)) (node (lf 48384216547396) (lf 8781559983183671934988) (lf 48384216547396) (lf 48384216547396)) (node (lf 16510730430) (lf 108863999950918) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 6375612447) (lf 1116998272784269364) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 7969669054559328321544) (lf 4362469408) (lf 4362469408)) (node (lf 123709823844512) (lf 891795195900248086) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 80999653353768227677749252) (lf 116557561364524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369281699) (lf 136352327368768) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 7453367386077380771848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 7674755349754201849888) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5570224147) (lf 116557292929100) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 136354743484502) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 7305631306099873546252) (lf 7449862223) (lf 7449862223)) (node (lf 62129386946608) (lf 792726999885283370) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14564139145) (lf 136355549110384) (lf 14564139145) (lf 14564139145)) (node (lf 65424633159703) (lf 1103496269324222506) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 7305631310497920057364) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7453376422963449479230) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777233) (lf 8265123228703135580212) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 720650714149552136) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7453223280784909303834) (lf 15504007363) (lf 15504007363))) (node (node (lf 647179) (lf 1026919677798285323) (lf 647179) (lf 647179)) (node (lf 11879637157) (lf 16643620936) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 8781559980984648679432) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 7453277329477995986980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 1026937272333533268) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 1117021365884239974) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 7010528436916257636364) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 8781559999676346351658) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 85767007682588) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820293674) (lf 134703328510020) (lf 34088820293674) (lf 34088820293674)) (node (lf 136904298930389) (lf 972878684514615316) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 107759119614020) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 12953329821) (lf 125351037042742) (lf 12953329821) (lf 12953329821)) (node (lf 46734412128323) (lf 7969741112153366380552) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820260036) (lf 891797395594592282) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695879) (lf 16643440651) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 1053968763756265544) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 828743704692031500) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 7453250308979743342630) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295670933) (lf 1008926169741606923) (lf 14295670933) (lf 14295670933)) (node (lf 16174686353) (lf 1103475376589717516) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 936849886958714892) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 909823888732012592) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 8486529180390187106332) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 6051162634893771505672) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 909808494898135060) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 972888577166475338) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 286731) (lf 286731)) (node (lf 103914654638221) (lf 136353669611564) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405471) (lf 7969660047360073564168) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 6494019608349008805910) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 221195) (lf 1035913683047514123) (lf 221195) (lf 221195)) (node (lf 12013887651) (lf 136351924715578) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 891813890416492552) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 891813892027105312) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715081) (lf 119855827861576) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695749628042) (lf 1117015867118059604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336164282380) (lf 828747003226963980) (lf 42336164282380) (lf 42336164282380)) (node (lf 16040911055) (lf 909818390502785062) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416376969) (lf 136354743484427) (lf 12416376969) (lf 12416376969)) (node (lf 3557064724) (lf 1103478676735262756) (lf 3557064724) (lf 3557064724)) (node (lf 119311307530437) (lf 7231799298206673846292) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 111063023288394) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 4228112407) (lf 981883680853688372) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 5903651732698609958920) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 936831192845123606) (lf 1859683) (lf 1859683))) (node (node (lf 86321394720901) (lf 126453166161964) (lf 86321394720901) (lf 86321394720901)) (node (lf 15369281669) (lf 1117012567240949824) (lf 15369281669) (lf 15369281669)) (node (lf 126457193447558) (lf 882780300735184904) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 936836690403262496) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 125353386082380) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 1117015867520712794) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 828752500785184780) (lf 13893198023) (lf 13893198023)) (node (lf 132507057660081) (lf 7305766430581369323562) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972878684649324680) (lf 85766739165212) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526453) (lf 1103500667773452336) (lf 12953526453) (lf 12953526453)) (node (lf 47834326425623) (lf 6493992585651732906004) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 909831585313407038) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3227993) (lf 4630814725) (lf 4630814725)) (node (lf 10625756950164884652048) (lf 8855446060660679245876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 7231862342004387381256) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 7453250302382673575962) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647215) (lf 136351521865735) (lf 647215) (lf 647215)) (node (lf 11879637129) (lf 1053958868151468104) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745221) (lf 972852292611670024) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071986469458493610) (lf 909828290805055524) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981059645083369476) (lf 136353669611527) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 62125695688749) (lf 1103464381204840456) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298487312) (lf 7674611223571009454092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 936849889374634032) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 864776895194464284) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559987) (lf 1103500669249847366) (lf 105016045559987) (lf 105016045559987)) (node (lf 136354476007636) (lf 7453367392674450538516) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 7969903275824812474438) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 123708011454621) (lf 16643620918) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336097181701) (lf 6494019600652427411464) (lf 42336097181701) (lf 42336097181701)) (node (lf 1099008066820014244) (lf 909811794104107034) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7600842271574581133446) (lf 1035930175722176523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32438613270563) (lf 136355548889160) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291233317385788735498) (lf 7453151215494289850380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143398363182) (lf 882806693175001126) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136283269) (lf 136354072715354) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 1103490769752735756) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 7453340366678639755276) (lf 5839151171) (lf 5839151171)) (node (lf 136905708437688) (lf 8781623053369664536624) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236557) (lf 1117019161894895644) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559221) (lf 828739306377019400) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 936830093333495828) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 118754235891800) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 8117414157133615939732) (lf 136354475016236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 6051207670890045292552) (lf 12819325103) (lf 12819325103)) (node (lf 53332622835744) (lf 792716004769005590) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1269899) (lf 136349911965724) (lf 1269899) (lf 1269899)) (node (lf 29140078338083) (lf 1117015865373229114) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687899719) (lf 101164197330952) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 7305766425083811184672) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027071633) (lf 125351037042699) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 1117019165652992084) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 7453178237092054122508) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 972868785957175334) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416458901) (lf 1080990361923141643) (lf 12416458901) (lf 12416458901)) (node (lf 103916265447589) (lf 134701181108260) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 7010456383720266088468) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 1071971072872398928) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 10805829783) (lf 136351522062388) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 7453178234893030866952) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024067) (lf 828750302701420570) (lf 6913024067) (lf 6913024067))) (node (node (lf 85771571798154) (lf 16644104236) (lf 85771571798154) (lf 85771571798154)) (node (lf 56628540137507) (lf 8634103152771341254720) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964805) (lf 7969885227341442498568) (lf 48933166964805) (lf 48933166964805)) (node (lf 60480320978986) (lf 7010528450110397169700) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14161207443) (lf 131948912148491) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 1117024663613866074) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7674584201973245181964) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 7969876238833885413418) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 32437673631771) (lf 136349911187484) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 134704134553680) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348821) (lf 6494019607249497178132) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326221) (lf 7969885260326791331908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 10625756967207516209168) (lf 1117018063993864244) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624729795) (lf 8781388844198808289288) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7453277323980437848090) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302673) (lf 9328754742) (lf 1302673) (lf 1302673)) (node (lf 12416491657) (lf 128649974693960) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 1071931485487693832) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726117) (lf 7453367401470543560740) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516339626131) (lf 119852807929867) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 1103489669972656136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131956429430990) (lf 828759097855049740) (lf 131956429430990) (lf 131956429430990)) (node (lf 2040053) (lf 7305793455477668479024) (lf 2040053) (lf 2040053))) (node (node (lf 120409073885339) (lf 136349911416860) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 134704133898320) (lf 103916399583387) (lf 103916399583387)) (node (lf 51683154083866) (lf 882786897804951572) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293463) (lf 936857581124190278) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 9060401163) (lf 1630343) (lf 1630343)) (node (lf 8265006124671624773776) (lf 16643702838) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681079912863791333380) (lf 7453250292487068925960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 7453223284083444187168) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 136351925231674) (lf 3288473613) (lf 3288473613)) (node (lf 58827831861283) (lf 136354072313932) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 666609717644263436) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 972878685722574886) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256777031044682629126) (lf 1053965465221333003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691405331) (lf 1103478675661520916) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 882782499758440460) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 104465953521726) (lf 2007261) (lf 2007261))) (node (node (lf 17594132414484) (lf 136351521865772) (lf 17594132414484) (lf 17594132414484)) (node (lf 1564735) (lf 7453115184498247565320) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 6125039690877872898070) (lf 53332690034767) (lf 53332690034767)) (lf 3211559))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 88521223397517) (lf 136351924568108) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 5682263782215928414216) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756520478) (lf 8781370837496880168982) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 1188989884648439812) (lf 85765531074571) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11208532131) (lf 1053967664244621366) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 7305703361494888349704) (lf 116561454579844) (lf 116561454579844)) (node (lf 65427854647335) (lf 747685505382268960) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288604689) (lf 1035933474257109003) (lf 3288604689) (lf 3288604689)) (node (lf 102816082649251) (lf 136354877718604) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478159274122) (lf 828744804203675660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 882796792738512934) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805764245) (lf 136354475016203) (lf 10805764245) (lf 10805764245)) (node (lf 12550824083) (lf 1103469879971020826) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 7674755338759085572108) (lf 48933972369429) (lf 48933972369429)) (node (lf 134156258083004) (lf 909835988728627270) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 2214846491) (lf 136351521882164) (lf 2214846491) (lf 2214846491)) (node (lf 4362584112) (lf 7305586267904576503816) (lf 4362584112) (lf 4362584112)) (node (lf 123709890896033) (lf 7453376400973216923670) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42333143932933) (lf 4832198667) (lf 42333143932933) (lf 42333143932933)) (node (lf 10773132750418740527108) (lf 1008911876090298432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98530627489893313900199942) (lf 7453340364479616499720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 7453376406470775062560) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 16644104264) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1035951066443415638) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 828750301761896460) (lf 7449731147) (lf 7449731147)) (node (lf 62129789796400) (lf 7231916403891613597738) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12416458889) (lf 136355146186763) (lf 12416458889) (lf 12416458889)) (node (lf 9002857885867424645268) (lf 1103512761730449446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 828750302298767380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 7305793463174249873470) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 1008905279020646452) (lf 1318945) (lf 1318945)) (node (lf 869298094524989600) (lf 7305631303900850290696) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789635) (lf 7969714100451206758426) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 98960878764043) (lf 647185) (lf 647185)) (node (lf 15503515811) (lf 116553870311496) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 7969903241739952013320) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900137643) (lf 765702102915039268) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 29139004465171) (lf 116554004594699) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 1117019166726733924) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 7305658327697637818380) (lf 62128917192783) (lf 62128917192783)) (node (lf 64877763379250) (lf 7969903260431649685546) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 50031738740763) (lf 8633886960198017777692) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1103492972534120516) (lf 1531963) (lf 1531963)) (node (lf 1549287205854937160) (lf 891813891221798932) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293455) (lf 936856481612562500) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 15100813471) (lf 1008911876090232886) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 7305658325498614562824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681093) (lf 7453340374375221149722) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1695883) (lf 123154631229494) (lf 1695883) (lf 1695883)) (node (lf 101166211170440) (lf 1053965465221333064) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829174317131) (lf 6124985642184786214924) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929871) (lf 909817291662245924) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295474325) (lf 16644104278) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607919) (lf 1103466580496564236) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430928) (lf 855785093665898508) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986798679) (lf 7674755358550294872112) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 1117012564825030684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 5534653800828964536328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120960977551514) (lf 891794097059708948) (lf 120960977551514) (lf 120960977551514)) (node (lf 3277083) (lf 1071965570348154950) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 103914386186381) (lf 16643620908) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893935505438) (lf 7305577260705321746440) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 828753600967917590) (lf 1843297) (lf 1843297))) (node (node (lf 1187977) (lf 954848891969896476) (lf 1187977) (lf 1187977)) (node (lf 11476983971) (lf 136355548889142) (lf 11476983971) (lf 11476983971)) (node (lf 125358554259588) (lf 792708308187611144) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407143526567) (lf 7231916398394055458848) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 136352327884864) (lf 10805715085) (lf 10805715085)) (node (lf 1053937981793255562) (lf 136353669627988) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 5903651734897633214476) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 891803992664358950) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805764233) (lf 1080989262411497483) (lf 10805764233) (lf 10805764233)) (node (lf 3557179428) (lf 1103500666699710496) (lf 3557179428) (lf 3557179428)) (node (lf 48384216547348) (lf 936825694615896076) (lf 48384216547348) (lf 48384216547348)) (node (lf 2015422) (lf 108864000032838) (lf 2015422) (lf 2015422)))) (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 2080595991) (lf 1008905279020531764) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 675614717204676616) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709823778976) (lf 891795196571336726) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 81000833945388945089052676) (lf 9328836652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229436579) (lf 1117009268706017344) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 7674728314962298044424) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960349040712) (lf 7969903254934091546656) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5570256915) (lf 9060401228) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 136354877718614) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7453205258689818394636) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107217) (lf 909828291207708714) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 828750302433935496) (lf 85765531205660) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 531458844581576742) (lf 134701583761450) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 52232775720983) (lf 7453205263087864905748) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 891817186803892286) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293661) (lf 8634058110177997701172) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 6125057697579801018376) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 828753601236353050) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 1035926877187244043) (lf 385031) (lf 385031)) (node (lf 12416508069) (lf 981901273039798344) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 7969930263337716285448) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207851638955) (lf 7969786163542802956324) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801122309) (lf 1026937269984591883) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040583343) (lf 1117024664419172454) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 7231889365801174908940) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 7969930282029413957674) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 1053928081825644572) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088820293658) (lf 134703328591940) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101272277) (lf 101165002719252) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 1071964470836445252) (lf 3227925) (lf 3227925)))) (node (node (node (lf 73735) (lf 3260783) (lf 73735) (lf 73735)) (node (lf 15100813469) (lf 16643588150) (lf 15100813469) (lf 15100813469)) (node (lf 55531042021443) (lf 747672311242735624) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820260004) (lf 7674755346455666966554) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1433759) (lf 16644137014) (lf 1433759) (lf 1433759)) (node (lf 25841543503907) (lf 1080990361923141704) (lf 25841543503907) (lf 25841543503907)) (node (lf 58829979607107) (lf 7010429357724455305228) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503521126143666995246) (lf 828759099599880230) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626117) (lf 1035947767908483083) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 1103478675124649996) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933443) (lf 101164465766412) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 8781560002974881234992) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 8634103132980131954716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559227) (lf 6124949611188743929864) (lf 12953559227) (lf 12953559227)) (node (lf 14832853205) (lf 909808495569223700) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 1071967769371410506) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 548875) (lf 548875)) (node (lf 121506840682637) (lf 16643702828) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 666607517949919240) (lf 12953575611) (lf 12953575611)) (node (lf 53332287299617) (lf 7453250300183650320406) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 352267) (lf 1053928081825431563) (lf 352267) (lf 352267)) (node (lf 15235113123) (lf 1117009268303364154) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 909828288926007304) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 909828290536620064) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 119852807815179) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131685) (lf 8486529211176512684116) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633050636) (lf 7010456379322219577356) (lf 43985633050636) (lf 43985633050636)) (node (lf 16040911023) (lf 909818391173873702) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563860617) (lf 136354743804004) (lf 14563860617) (lf 14563860617)) (node (lf 101716973740197) (lf 1103489671851704356) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 7453160227091591118868) (lf 119311307530389) (lf 119311307530389)) (node (lf 3187075) (lf 972891881070067792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 6375596055) (lf 1008905279020564532) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 6125012661583527231496) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 972859989864153110) (lf 6913040483) (lf 6913040483))) (node (node (lf 702640716170477700) (lf 128649974349835) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 125906229436549) (lf 8634085138372831739968) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457663250566) (lf 8781532959386884407304) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076604459) (lf 828753601907441700) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 125351037075467) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1117018066544001114) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7010501415318493364236) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990160) (lf 7453340383171314171946) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 972878685320429704) (lf 85767007600668) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 136902151184565) (lf 134701986414640) (lf 136902151184565) (lf 136902151184565)) (node (lf 65427317907527) (lf 7453223277486374420500) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244301) (lf 8781560010671462629438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 9463472261) (lf 9463472261)) (node (lf 10625756967207516225564) (lf 1117015864970575924) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13624713411) (lf 7305649318299359805448) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7674611231267590848538) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 136351522545716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508041) (lf 1080980466318344264) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 972852293282758664) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062978719843958954) (lf 936849888569327652) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10537312403) (lf 136353670029396) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605713) (lf 1103472077786349576) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901350691461298454544) (lf 7969759128750899150860) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 101166881767472) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 1116998271173656604) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559979) (lf 134703462809670) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 7674728321559367811092) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 909835983359918150) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 12953329809) (lf 1008922871206674486) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 828755799051681800) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8781559990880253329434) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 1035930178205564986) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 1080980466318344268) (lf 58826892337187) (lf 58826892337187)) (node (lf 120410416439491) (lf 7674512144379207122956) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503516619794991923246) (lf 891813892429758502) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230220957683957892) (lf 1026943867054456843) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 1103496267310956556) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 7305793435686459179020) (lf 6107586627) (lf 6107586627)) (node (lf 1121531563521802424) (lf 891817192172601406) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 1117021360918183964) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 7010393326728413020168) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 972858890352525332) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 1071975465952804952) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211583) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414157133615939724) (lf 136354743484460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 6124994647185017716744) (lf 12819325087) (lf 12819325087)) (node (lf 436900846807679008) (lf 909828289865531414) (lf 436900846807679008) (lf 436900846807679008))) (node (node (lf 1400971) (lf 9328574508) (lf 1400971) (lf 1400971)) (node (lf 55528894275619) (lf 1117018064396517434) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834057990211) (lf 101164197412872) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071983720075411622) (lf 7453340377673756033056) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14027202705) (lf 128651921014856) (lf 14027202705) (lf 14027202705)) (node (lf 26391299309604) (lf 1117021364676280404) (lf 26391299309604) (lf 26391299309604)) (node (lf 6376005711) (lf 7674539165976971395084) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913457) (lf 91266445197350) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563942549) (lf 136354877718535) (lf 14563942549) (lf 14563942549)) (node (lf 9002857885867424759972) (lf 134702523793446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 7231817312605183361044) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 118759604600920) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819112095) (lf 8265096207105371308084) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305118384) (lf 7969687068957837836296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181459523) (lf 7010483408616565243930) (lf 7181459523) (lf 7181459523))) (node (node (lf 85771370446980) (lf 16643358731) (lf 85771370446980) (lf 85771370446980)) (node (lf 10846928735012479320070) (lf 1117018064799170624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 891787499318853640) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320782378) (lf 7231889378995314442276) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12013756563) (lf 16643620871) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 1117018066946654304) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 7969732107153134878732) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506990543024) (lf 882798992432857130) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 50029859676187) (lf 810733699665920028) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581241) (lf 16443179112) (lf 1581241) (lf 1581241)) (node (lf 48934106603593) (lf 828755799856988180) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 891820484667686980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 10805829789) (lf 1117019163505508404) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 6272640657369000624136) (lf 14161600707) (lf 14161600707)) (node (lf 57181383442500) (lf 891813891624452122) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1433745) (lf 116557561364534) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 16643702856) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874249) (lf 5534689831825006821388) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177957) (lf 7453376408669798318116) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 123154362794070) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 1103490769484300296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123159329751184) (lf 7010555458514021908492) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007269) (lf 7453367408067613327408) (lf 2007269) (lf 2007269))) (node (node (lf 102815008776339) (lf 1053928081825824796) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 134704670769240) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033282596890) (lf 7453376399873705295892) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326231) (lf 972886377472131142) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 126452897726475) (lf 1122313) (lf 1122313)) (node (lf 1335331) (lf 136354072313910) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 765686710423339016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 828753601639006240) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 105558217064459) (lf 5435957261) (lf 5435957261)) (node (lf 90067113590792198824411146) (lf 1053965465221333068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 8781316788803793485836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192090799) (lf 101166210596902) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044239291965446) (lf 1080987064931844192) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550840499) (lf 1103489670777962516) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 8781532961585907662860) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 891820490707484740) (lf 2007229) (lf 2007229))) (node (node (lf 17594132414476) (lf 123151745204268) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244535) (lf 7674476113383164837896) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034719) (lf 7305631311597431685142) (lf 53332690034719) (lf 53332690034719)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 121506840682651) (lf 1053947873035026476) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148527) (lf 5903624711100845686792) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 6272631657866327261206) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1188989885118226438) (lf 85771235541020) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11476967587) (lf 136354743484470) (lf 11476967587) (lf 11476967587)) (node (lf 125357547602052) (lf 7453277314084833198088) (lf 125357547602052) (lf 125357547602052)) (node (lf 4353927054535982596166) (lf 828755800662294560) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 5436088337) (lf 1035933476740448320) (lf 5436088337) (lf 5436088337)) (node (lf 129205167055019) (lf 136355146186828) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 7305586270103599759372) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 7453376409769309945894) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659209) (lf 136354475368544) (lf 10134659209) (lf 10134659209)) (node (lf 837768498751226002) (lf 1103489671180615706) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 46734814781461) (lf 7969903243938975268876) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577847487) (lf 936857586492899398) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 2214846487) (lf 1116994974249336884) (lf 2214846487) (lf 2214846487)) (node (lf 4362584096) (lf 7453160220494521352200) (lf 4362584096) (lf 4362584096)) (node (lf 123709622460577) (lf 7674737329858134196246) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42334217674757) (lf 5100634123) (lf 42334217674757) (lf 42334217674757)) (node (lf 10773348923200854310916) (lf 136352327336000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 855758702970912776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 7674737335355692335136) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5570207763) (lf 16643588107) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 1053965465221333078) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 7010483400919983849484) (lf 6375989319) (lf 6375989319)) (node (lf 62129789599792) (lf 7453277332776530870314) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14563942537) (lf 136355146457194) (lf 14563942537) (lf 14563942537)) (node (lf 30239992635415) (lf 1103478677137915946) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 7010483405318030360596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 7453367415764194721854) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293663) (lf 1053941275965440052) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 7453205256490795139080) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 6272631660065350516762) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 98961147199499) (lf 253963) (lf 253963)) (node (lf 15503581351) (lf 123151745384520) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 909801897828368392) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962059) (lf 765702103586127908) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801122323) (lf 981901273039798283) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 1117021365750022244) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 7453232280287582666764) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 909820589526040618) (lf 2023669) (lf 2023669))) (node (node (lf 50031738707987) (lf 1116991674103791644) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1103496271069052996) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549291054346977352) (lf 909828289731313684) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326223) (lf 972885277960503364) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454623) (lf 136352327270454) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 7453232278088559411208) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 882790196339834906) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302663) (lf 126453166161974) (lf 1302663) (lf 1302663)) (node (lf 101166882275464) (lf 136354475016264) (lf 101166882275464) (lf 101166882275464)) (node (lf 50032947060803) (lf 6272559594774731063308) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929839) (lf 936838889426518052) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12147925125) (lf 16643702795) (lf 12147925125) (lf 12147925125)) (node (lf 12953460881) (lf 1103469879031496716) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 891813890684928012) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7969903263730184568880) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 8634085118581622439964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 5682227753418909384712) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 7674755343157132083220) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 7969930299621600002122) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 121506572230797) (lf 1008922871206674476) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732412989545260630046) (lf 7453151213295266594824) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 7010510428015306260502) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1138699) (lf 85770967367708) (lf 1138699) (lf 1138699)) (node (lf 12013854883) (lf 1116998273186922554) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8781442887394336833544) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7305703374689027883040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 9060319304) (lf 11879456909) (lf 11879456909)) (node (lf 1053944579064422538) (lf 1117012568583127124) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 43985633099844) (lf 6125012663782550487052) (lf 43985633099844) (lf 43985633099844)) (node (lf 16040943823) (lf 7674755353052736733222) (lf 16040943823) (lf 16040943823))) (node (node (lf 12416458903) (lf 136354743484423) (lf 12416458903) (lf 12416458903)) (node (lf 3557179412) (lf 134700912672800) (lf 3557179412) (lf 3557179412)) (node (lf 46734747664404) (lf 936825695286984716) (lf 46734747664404) (lf 46734747664404)) (node (lf 1949886) (lf 1071965575314260038) (lf 1949886) (lf 1949886)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 4228112411) (lf 136351522029620) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 675614717875765256) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709555343520) (lf 7674755344256643710998) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000834017446539126980612) (lf 123151745122315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056197) (lf 136352327450688) (lf 12148056197) (lf 12148056197)) (node (lf 113263053914246) (lf 7969876220142187741192) (lf 113263053914246) (lf 113263053914246)) (node (lf 1621353597059760200) (lf 909815091967901728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10134659219) (lf 119852807847947) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 136355146186838) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 7969714092754625363980) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107185) (lf 936849888971980842) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972865490509791368) (lf 837755296490553372) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 531458844581576726) (lf 1103489672657010736) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 48934106488855) (lf 7969714097152671875092) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 7674755366246876266558) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293649) (lf 1117012566435643444) (lf 53330676293649) (lf 53330676293649)) (node (lf 5570650179) (lf 6272631650169745866760) (lf 5570650179) (lf 5570650179)) (node (lf 15772442819) (lf 7453232287984164061210) (lf 15772442819) (lf 15772442819))) (node (node (lf 385055) (lf 1053941275965161483) (lf 385055) (lf 385055)) (node (lf 11208532105) (lf 1026937269984591944) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 936823495592640520) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458690250) (lf 792723700679311396) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10182836931262867980292) (lf 1035944469373550603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450033) (lf 1117024664687607914) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 7305676342096147333132) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 891813893100847152) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 136349911269404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820228122) (lf 1103512763743715396) (lf 34088820228122) (lf 34088820228122)) (node (lf 16711885013) (lf 7453340371076686266388) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 1071964470836527172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 106113677893777) (lf 125351037075510) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412161093) (lf 747672311913824264) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 7969903251635556663322) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695903) (lf 102259682131979) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 136354877718600) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7453277330577507614758) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 136354072313863) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880016) (lf 134702523580428) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5704933395) (lf 101164465848332) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 7969930285327948841008) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 1117018062383251484) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 6272523563778688778248) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 8781559987581718446100) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 972891875701358672) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 6936696433977169445004) (lf 136354072313900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575599) (lf 666607518621007880) (lf 12953575599) (lf 12953575599)) (node (lf 53332622901328) (lf 7010555464011580047382) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 614411) (lf 1080949679992307723) (lf 614411) (lf 614411)) (node (lf 8338730055520019054755) (lf 136351924797498) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 936849886690279432) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 936849888300892192) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 123154362794056) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131661) (lf 8634103163766457532500) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 7231817308207136849932) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8781559997477323096102) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14564139159) (lf 1053968763756265483) (lf 14564139159) (lf 14564139159)) (node (lf 103915996995749) (lf 1103496268921569316) (lf 103915996995749) (lf 103915996995749)) (node (lf 117112149942421) (lf 675621314945531924) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 114361558089808) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 6375858207) (lf 1026919677798481972) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 7010456377123196321800) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 82470352175126) (lf 7181475939) (lf 7181475939))) (node (node (lf 702640716170477700) (lf 128652189450284) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1026919682161262724) (lf 8855446067257749012544) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035941177349128326) (lf 7453376393276635529224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 7453232293481722200100) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 126450682920971) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 1117019166055645274) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 7231862344203410636812) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 7305793452179133595690) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 972878685320413320) (lf 1035913683047645212) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1515701) (lf 134703329247300) (lf 1515701) (lf 1515701)) (node (lf 52232641372183) (lf 828753600833699860) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7453376426261984362564) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 10000343173) (lf 10000343173)) (node (lf 87046201075363972919820304) (lf 8486529193584326639668) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 7453223270889304653832) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 765696605356900378) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1187979) (lf 136351521865739) (lf 1187979) (lf 1187979)) (node (lf 12416589989) (lf 136353669611592) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 8781623031379431981064) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071985919098699946) (lf 101166076461092) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147925139) (lf 136353669611531) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446957) (lf 1103478674856214536) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 765688908775505932) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 7305766433879904206896) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 1008892084880998428) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559963) (lf 1103512763877933126) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 7969876226739257507860) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 8781560015069509140550) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 15100813457) (lf 1053958868151468086) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 7010528434717234380808) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273482279) (lf 6272631663363885400096) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1140957193) (lf 1053944576715079738) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 136353669611596) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 7969660049559096819724) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 909828290939273254) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 134699570495500) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 7453367388276404027404) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521802424) (lf 909831590682116158) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888187405) (lf 1117024659453116444) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 7231754255613330292744) (lf 12685058205) (lf 12685058205)) (node (lf 1008927827197329564) (lf 81370840547348) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227941) (lf 130849266532446) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 1106053) (lf 1106053)) (node (lf 8117414155484147122316) (lf 136354877718572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144299262110) (lf 6493929528659879837704) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332220182560) (lf 936849887629803542) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 1663115) (lf 102263909990444) (lf 1663115) (lf 1663115)) (node (lf 29140078338053) (lf 1117019163908161594) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151012419) (lf 1071957875511640072) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108012517094375590) (lf 7305793446681575456800) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7674638256168252833928) (lf 128649974579211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26391299309580) (lf 1117024663211212884) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449747535) (lf 7969687071156861091852) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 1071947978162028582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416360585) (lf 136354877718539) (lf 12416360585) (lf 12416360585)) (node (lf 9002857885867424759956) (lf 1103489671985922086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 7305604288900155785236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 118759604682840) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 10671579287) (lf 8412670159695316156468) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118368) (lf 693629116385280008) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181459491) (lf 7231844337501482516506) (lf 7181459491) (lf 7181459491))) (node (node (lf 139275) (lf 16644137004) (lf 139275) (lf 139275)) (node (lf 10847144907794593103878) (lf 1117019164310814784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 891787499989942280) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830449360938) (lf 7453250307880231714852) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14161240211) (lf 16644104268) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 1117019166458298464) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434573) (lf 738667311682322444) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 7453376411968333201450) (lf 811091) (lf 811091))) (node (node (lf 32437539397651) (lf 810733699934355484) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711688377) (lf 1103489673596534846) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 7453250299084138692628) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 891820485338775620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910173) (lf 1117021362528796724) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 828753600028393480) (lf 15235342531) (lf 15235342531)) (node (lf 57181383442468) (lf 909828290133966874) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695889) (lf 9328836662) (lf 1695889) (lf 1695889)) (node (lf 828759099600830600) (lf 1008926169741606984) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745161) (lf 5682263784414951669772) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957302051044) (lf 7674755351953225105444) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 117110136283283) (lf 123151745466379) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333678096) (lf 1103496267042521096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131955422773392) (lf 7453277316283856453644) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007253) (lf 7453376415266868084784) (lf 2007253) (lf 2007253))) (node (node (lf 120407194820755) (lf 136349911449628) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 16442523742) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 7674737328758622568468) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 972886378143219782) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188959098322862084) (lf 16644136967) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2617548835) (lf 1053965465221333046) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 828759097586614280) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 7305658338692754096160) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 954868679756480523) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 136354475016268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 6051207673089068548108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 101166210678822) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546408279781031942) (lf 1080987063388209163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 1103500665894404116) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 7453376395475658784780) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 936856486981271620) (lf 1941725) (lf 1941725))) (node (node (lf 15944663597068) (lf 125351036895276) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244527) (lf 7969624018563054534664) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001999) (lf 7453205264187376533526) (lf 53332690001999) (lf 53332690001999)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 86322065875085) (lf 136352327270444) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 828743704423596040) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393488019486) (lf 6493992586751244533782) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 9731907717) (lf 864776894657298443) (lf 9731907717) (lf 9731907717)) (node (lf 12013838499) (lf 136354877718582) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 7674638242969750470664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 4353927054535982596134) (lf 7305676353091263610912) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 5436219409) (lf 1053947873035026443) (lf 5436219409) (lf 5436219409)) (node (lf 129205167022243) (lf 136355548889164) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 7453160222693544607756) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 7969885243834116915238) (lf 16040943847) (lf 16040943847))) (node (node (lf 12416376981) (lf 1035953265466703883) (lf 12416376981) (lf 12416376981)) (node (lf 1482805) (lf 1103472079396962336) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 909804097522712588) (lf 48933972254741) (lf 48933972254741)) (node (lf 2015470) (lf 972886383511928902) (lf 2015470) (lf 2015470)))) (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 4228128799) (lf 8633941016587685855284) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 7674521149379438624776) (lf 35738289045536) (lf 35738289045536)) (node (lf 123709823844560) (lf 7969885235038023893014) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 42334217805837) (lf 116553870049291) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148056227) (lf 1008911876090331200) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 7305793433487435923464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 891800694129475616) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 16644137032) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 136354475016278) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 7231844329804901122060) (lf 7449731143) (lf 7449731143)) (node (lf 508967238012370992) (lf 7969786166841337839658) (lf 508967238012370992) (lf 508967238012370992))) (node (node (lf 14564139169) (lf 136355548889099) (lf 14564139169) (lf 14564139169)) (node (lf 34638307581975) (lf 1103489672254357546) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 7231844334202947633172) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227913) (lf 882809987549134910) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 35736342732817) (lf 136351522144308) (lf 35736342732817) (lf 35736342732817)) (node (lf 4765294659) (lf 7674566185375712411656) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 828752501724708890) (lf 15772475619) (lf 15772475619))) (node (node (lf 385035) (lf 981883680853491723) (lf 385035) (lf 385035)) (node (lf 1035923583015338118) (lf 131948912148552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 909801898499457032) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 7010555471708161441828) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004465157) (lf 1008922871206674443) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819226791) (lf 1117024664284954724) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 828755799320117260) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 909820590197129258) (lf 2007267) (lf 2007267))) (node (node (lf 85231410240267290920763402) (lf 85766739247132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 1103500669115629636) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549291054346960968) (lf 936849887495585812) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178773) (lf 972885278631592004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 116553870278710) (lf 10805813393) (lf 10805813393)) (node (lf 42336097181763) (lf 7674593206973476683784) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307497435301) (lf 7453376403172240179226) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433735) (lf 128652189450294) (lf 1433735) (lf 1433735)) (node (lf 101166882259080) (lf 136354743484488) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979623499) (lf 6493920523659648335884) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897071) (lf 828755801064947750) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295408773) (lf 16644137046) (lf 14295408773) (lf 14295408773)) (node (lf 16174817457) (lf 1103472078054785036) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 909828289194442764) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 909823888060923952) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539944263818) (lf 1117015863359963164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 5903588682303826657288) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410617757850) (lf 7969903248337021779988) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326235) (lf 936859780147445834) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 88521223348365) (lf 1053958868151468076) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 7674512142180183867400) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 7453232285785140805654) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 106507) (lf 1026906483658555403) (lf 106507) (lf 106507)) (node (lf 15235080355) (lf 136351924682810) (lf 15235080355) (lf 15235080355)) (node (lf 43435608825923) (lf 882806691161735176) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805726941383) (lf 7453277327278972731424) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 9060401224) (lf 14026940557) (lf 14026940557)) (node (lf 1053944578863022218) (lf 8634085149367948017748) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 43985633099788) (lf 6272586616372495335436) (lf 43985633099788) (lf 43985633099788)) (node (lf 16040943791) (lf 7969903258232626429990) (lf 16040943791) (lf 16040943791))) (node (node (lf 14563942551) (lf 136354743771236) (lf 14563942551) (lf 14563942551)) (node (lf 29140413874196) (lf 1103475378200330276) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216432660) (lf 972854492306014220) (lf 48384216432660) (lf 48384216432660)) (node (lf 16510730430) (lf 936859785516154954) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 6375596059) (lf 98961818484788) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 8781325793804024987656) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013430876934635680) (lf 909809595080851478) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81000834017453136398098442) (lf 125353654517804) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15369412773) (lf 8265123235300205346880) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 882780300064096264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551800392) (lf 909815092638990368) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10403094675) (lf 119856096297036) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 136355548889174) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 6272631652368769122316) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 101166479114282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972878685320429716) (lf 864776894657429532) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526453) (lf 1103496269726875696) (lf 12953526453) (lf 12953526453)) (node (lf 52232641470535) (lf 6272631656766815633428) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 7969903271426765963326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 4630683653) (lf 4630683653)) (node (lf 10625612834976808796176) (lf 8634085131775761973300) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 3615931174303144902723) (lf 6493992579054663139336) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15772442787) (lf 6494019610548032061466) (lf 15772442787) (lf 15772442787))) (node (node (lf 647199) (lf 1080962874132037643) (lf 647199) (lf 647199)) (node (lf 12416589991) (lf 1035944469373550664) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 936823496263729160) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 792723701350400036) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10182981046450943836164) (lf 1053958868151468043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416622125) (lf 1103458883646619656) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 7453250294686092181516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 909828291610361904) (lf 2023603) (lf 2023603))) (node (node (lf 87421711769747) (lf 1116994972638724124) (lf 87421711769747) (lf 87421711769747)) (node (lf 32438948806682) (lf 1103496271203270726) (lf 32438948806682) (lf 32438948806682)) (node (lf 16711950553) (lf 7305793440084505690132) (lf 16711950553) (lf 16711950553)) (node (lf 3326229) (lf 7674755370644922777670) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 123705863938193) (lf 128649974612022) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 8781397851398063046664) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 909811793433018394) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695919) (lf 981886979388424203) (lf 1695919) (lf 1695919)) (node (lf 58827026571307) (lf 136355146186824) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 7305577262904345001996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143666798638) (lf 855785095410728998) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136348821) (lf 136354072313867) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 1103489670241091596) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 7305766414088694906892) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 972874283515314224) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888236565) (lf 8634112140179386712092) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 6493884492663606050824) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 7969930269934786052116) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 8781623070961850581072) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3326257) (lf 548883) (lf 548883)) (node (lf 8117288054694580748428) (lf 1053965465221333036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575583) (lf 5903633718300100444168) (lf 12953575583) (lf 12953575583)) (node (lf 53332622901280) (lf 7453277321781414592534) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1155211) (lf 136349911056395) (lf 1155211) (lf 1155211)) (node (lf 1351717) (lf 1117012566838296634) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 972878683709308936) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720846534) (lf 101165808025632) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879587985) (lf 125353386082376) (lf 11879587985) (lf 11879587985)) (node (lf 24741897609229) (lf 1117018066141347924) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7305604284502109274124) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 936839988938145830) (lf 1974385) (lf 1974385))) (node (node (lf 10805747849) (lf 1053968765970890854) (lf 10805747849) (lf 10805747849)) (node (lf 99517816152213) (lf 1103500666968145956) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 828747003763834900) (lf 121510599237829) (lf 121510599237829)) (node (lf 3219847) (lf 114361558171728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 10805829787) (lf 1053941275965358132) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 7305604282303086018568) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 6272613645666841002010) (lf 7181492323) (lf 7181492323))) (node (node (lf 79174300680324) (lf 131948911886347) (lf 79174300680324) (lf 79174300680324)) (node (lf 1368103) (lf 1117015865775882304) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 7674737322161552801800) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320979018) (lf 828755800930730020) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 12013723795) (lf 128649974611979) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 1117021365078933594) (lf 7449600047) (lf 7449600047)) (node (lf 1071971074416656582) (lf 7453223273088327909388) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367919390896) (lf 7453367404769078444074) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269787) (lf 1053928081825562652) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 134703463465030) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 7453232284685629177876) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7674737355146901635140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 10625756967207516225552) (lf 8634103146174271488052) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 738665112659066888) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 7010555466210603302938) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1187975) (lf 136351522578484) (lf 1187975) (lf 1187975)) (node (lf 11879620745) (lf 123151745466440) (lf 11879620745) (lf 11879620745)) (node (lf 57730333810761) (lf 74773770780680) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177963) (lf 7453340379872779288612) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295408787) (lf 136353670062164) (lf 14295408787) (lf 14295408787)) (node (lf 62125695672337) (lf 134702523547656) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 765688909446594572) (lf 132506252353681) (lf 132506252353681)) (node (lf 1108019663920054450) (lf 7453340386469849055280) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407060603027) (lf 1026906483658915868) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399648923) (lf 134703731245130) (lf 103916399648923) (lf 103916399648923)) (node (lf 51683154083914) (lf 882786897133862932) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277079) (lf 7969930297422576746566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 15101075617) (lf 136353669611574) (lf 15101075617) (lf 15101075617)) (node (lf 97926090784102505085681668) (lf 7305676339897124077576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391796839) (lf 7305649331493499338784) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 2214731789) (lf 136351924568075) (lf 2214731789) (lf 2214731789)) (node (lf 58827831894059) (lf 16643702860) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 666609716973174796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 936849888703545382) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256632915856606773254) (lf 1035951066443415563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 1103472078591655956) (lf 3691405347) (lf 3691405347)) (node (lf 14295916739) (lf 882782499087351820) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 936853188446388286) (lf 2007277) (lf 2007277))) (node (node (lf 144131132739452940) (lf 1053941275965161516) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 864795044787683484) (lf 7305541231908302716936) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 53332690034775) (lf 7453178242589612261398) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 1138821) (lf 1138821)) (node (lf 8117414157133615890572) (lf 136355146186796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 7010438362724686807048) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 101165136936982) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 105557411594251) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 1117021362931449914) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 7231979435594699227144) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720617126) (lf 7453367399271520305184) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 131950455947336) (lf 1204243) (lf 1204243)) (node (lf 24741830492172) (lf 1035947767908483158) (lf 24741830492172) (lf 24741830492172)) (node (lf 5302214727) (lf 693631315408535564) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 828759099868315690) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563844233) (lf 136354878021734) (lf 14563844233) (lf 14563844233)) (node (lf 9002839869819446395028) (lf 1103490771497566246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 7453178241490100633620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 12348883038) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 12819095707) (lf 8634031088580233429044) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 6125039683181291503624) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504023779) (lf 7305631313796454940698) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 98965375074356) (lf 253969) (lf 253969)) (node (lf 10847144912193109417990) (lf 1117021363334103104) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852103) (lf 8781541966586139164680) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245323) (lf 7674611236765148987428) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7748434236364146507923) (lf 16644137036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 1117021365481586784) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 828753600296828940) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 891806191687614506) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 8412526031313100505116) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 1103500668712976446) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 828759098391920660) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 909834883848290372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 1117024661063729204) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 7010510420318724866056) (lf 14161633475) (lf 14161633475)) (node (lf 55531914428452) (lf 936849887898239002) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1302667) (lf 119856096297014) (lf 1302667) (lf 1302667)) (node (lf 101166882275492) (lf 136354072313928) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 5903624713299868942348) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7969903257133114802212) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 126452897726550) (lf 10537312389) (lf 10537312389)) (node (lf 12953460911) (lf 134699302060040) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898670224) (lf 7969786150348663422988) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007221) (lf 7969885249331675054128) (lf 2007221) (lf 2007221))) (node (node (lf 120409073901723) (lf 1117009266290098204) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 134706147213416) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960977617098) (lf 7969885233938512265236) (lf 120960977617098) (lf 120960977617098)) (node (lf 3195163) (lf 108858631241798) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205138888510980100) (lf 85764859985931) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2885984291) (lf 1080987063388209206) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 7010555456314998652936) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 7453232291282698944544) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 1008911876090232843) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267570048622602) (lf 1080989262411497548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173398212746) (lf 6272568601973985820684) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192058063) (lf 1071957877524906022) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 136354475016199) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 134700107366420) (lf 12148170899) (lf 12148170899)) (node (lf 981901281160872082) (lf 7674737324360576057356) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1941693) (lf 972885284000301124) (lf 1941693) (lf 1941693))) (node (node (lf 17594132365324) (lf 128649974431788) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244511) (lf 630578721601978376) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909938767) (lf 7674566193072293806102) (lf 52232909938767) (lf 52232909938767)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p41081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd481f51a1811e03e418c80490151467e43988770fea1fec40782a5057a4676351835aa20f006c88387fea33704840bb5199806e12228cbc12f007546561b98742a32708e4078519180721222874d0e90601404e04d9012a31f01bc15e47c18f82034a895c06f2255463603783a72169462e08d852d01e146262b79016a30f09f415d518586be03c28c1c36101e11f3643687cca3030e9c841517f905a1e8a8bed09f105d45ee002917980d601f28a6c44b229942d685a80d2a2ef0cb48415175823645c28b9c82f107721dc41d517181360ce407844ff813a13fa8b7c06b01a61eec43a87a30102001c843515180d6454285bc0d3216e05e28a8d1510945140e04e8502a2db01dc19d80f0a2d7133c2a65169810a438412b5163845a02448b149d1884227428b3c00700f945961d39096a2c7049c1d390dca2c30c0400a81c6a2bf1d9c3a1515da1be201a8adc0ff0a3e451a8abc51700d6112c8ab515980d6455e26184a4a2ab03fc292867d228d454e421854ea21301ac021827f22120c028a8c00900fd1f163e280d2a29f01ac0bc514d8d6613c205ac0d901be02d28a5c3fb049d40963089024a293437c423514789921e6e035879aa28b0c4c1ac51438f76034a2d7c5af0e85421e84382bca1870e9c861514181fe425a89fc599090544de0359136a27b437c40844ad88a212b289dc06b010944e62dc8250a26f010c03e513581fa0c9c84b513380d642a287bc06b21ed44c6210835ca25f18442a950c38666425e03590c310be1ffc15d8015000e425a861c06b0f561f6486150b5a16a0afa896c1ed04a1207e436881ea257049c1158093078a0e9c0e39119225342e43f0509d8036034c84e8794a24f217c4054821845a0244410482990e620a241bc823106d208620481c71042449642f87e4a2471ef4069502581a6154c81287baa2430cfc399511fa1c2093a88ec06b01ea02a403f911ba1be1eca88cc12702ed0bee1e282faa22f15bc2fb85d8a22b024c17d511390da2022888c84d10461ee2887c0a9221b202c42f87b6a217025c08690d2a213202c00d910790be1e7a83fc0d320fe01fa882d0b9100d440e3e180d2a2030dcc1c6503d900640f41ac50ff8502433e8679082a1fb21cc3d3807ca1f709c421f50f9877610ea87bc4d5008a020287ac10b215d1f263e488770f4943ce1b983caa1e314bc07850ef869a0b92876c109106141f606c80df20f943ae1b9838aa1d3034c84e8804a1cf21d440150e5883e0d72871c8730ff543863f690df90e61e9a86cc06f21b1437603680d3216e05f286dc805217e0d6a86cc04100f91ec643b87b0a10342041ad50d78f76200c06981c30601435608790d380ba02ca868c09300de0a0486390cf85fa1fe4866c877100942d685a87faa16309c422149c180de431a4dac22303e2034c05587bb10ea1eba418c09700a602ca3d0c9b513820a7c4f447938fee1ffc3c987a10f4620d485847bf8f7e034a3cdc0d30f761efc3c9879b0f4620c4858d0b10101432e4398830a1931fdc863c2810579431622585b50951430e03e800502ed43063d890bf90ee203a85ec09d217714ac07850b3a166034a85cc8730fa942de3ea90b590e61efa859c7c1206a05da40ac7a1102942c600484a4a15f025c107907ca15b21d43e8479780da1e5a855c06d008603f4854c07d214f034c83fd07f0f45429643687e2a07f40fc1ac5093a1261fda851c22b02ed428643a87f6a13f21dc3ef482d90ea20b284ec8770f79426e3f4825083cf02640f34797824e034c3dd87bd0f7e1e4c3cb879b0fd21f7c3ea8251039217dc0bc50998fae21b43fe509782ee01f484ac7d1212721d43d15091849e0534847c7eb211b21dc3e4508581364212845c7a10ffd422631a86b6a10f1ffc06987a10f8542161a1830c83d702640f5508385020aea0f5c13503d54206069880d20ff21d43dd507d80b602ca83dc09903d50a3e37e8788851b0a341478756a0f31da43b8c759077a1dc283bc34d084541d608c8278a0e7159c2c550718eb21dc2837d02f007541b61338163043141ae2b785d8a0cb0fb4832506984961092833c5390e6541961da90638eba0dec0b4839ca0c31da43c4476f8eb21dba82fc2710c5d41761f183e507020c2a1b1c36b06c603c282dc035006e194282cc293068a0c2a82bc3f30f0541561a183088ac70d0418545598ab203742b150538b7641462b38588a09f008401b8482a09b0f8c1f3809b050a0d0c185504b850a0c22824c41307c5408e22c9022a08f027429884590a0541163af83af07e20e6a821d0431996130465c5043a076333c2628cb6a0830d6c81fc7f7207b21d4406481990ea206281dc4d7097e32f281cc079095940de419903590da1f5a819c3ed06f60e6a818c0e301d200ea817c28705121d5a816c0790a6212b23bac76b0ee9215e43a8856a0571d643b48772886f10dc814c11706d9409e2a6882d204b21d44215023813a14c427d50218c461e0a80dc09d08a6406a80fc52d203b01e422884aea03714ac27d50198a5a12b280bc4e70bad40563609013868a0c32808c28b0611403e27386baa01b139c2ed500b8d264002804c13d03c9401e2bb8579007540161aa8728a0070dd41fd83c8a0030a2c1a082c69fff17dc7fec56f0bad3fee5568ab70b7a2a927fcc35506353fde2a3854b15f9) (ReplayFast.packedGroup 6 0x3ff607f90d88fa302140c68ef4842f021410b81911e9d085e04287d11ffa43fa10ac2170f02085287fc1911e5542fe0378807233e20127fec32901260a040c58ffd217e3464720831521af0bf44028877101e1f8a85fc281065206446b38e9301f20c540f890bea19f433c0f881ef19e1433e69581f31b55432616c8d36a17f024c1e283011016217c3db87df000a02a23f1c3290fc53ff67fe81911cb93ff6140832910621f7c09181911c5f06146e24831821220860f688308fff3a4c0f78dc48fc7040c21083588fbf024c11683c5235e071a3e8cee91c9a062c73f842102060f1419487d11de91f5e3088f108fab024c3f787eb10da21dc40487df22c11f4604982d91d6a09fc189903d060114f685f8804891f443c17f4085810a123c7808f571e6638847ba8e630a7a3a6c093822b01221f5408187d08fab0c4c16c8ed68fa30a04193806f00e60bf48688807100a19cc43988770faa1ef40bc80d3094214542598fa88f873b5c16c8f748a7b068c7ba448f891e39647768f251c2e02441e2833305020c0440388730faa1502247c329091e1f443eb8e511c26353c048822d024e0e9c29e8ebd05b23caa29ec0f900de01cc13e831900920aec3ff87f710be21d43e1879f0f6e1f6440680d3003602b40be835b088a126c29e8f3d20323d023ebc32901260a043eb8df71a0e0f141808807100a21cc43b87f50ff6203c70d831501f20a0403782d91c120124863835b054a1a8c71747d7874e0a04049806f06521f5c68c8315219d1f5e1d38281012601bc19483c523711f461948ee91c9a383c6a28093045a0f14093831505fe202c42f87e5038e07c40f98e7f032e36da247c48f0fa2394470983a70a821f5c43687fd06523cac03782d9230e3af23e8c3290fa237dc1d38281012601bc84187fb10e6201c17e83131c920b6472e47d18502024c0378329078a0c04403880510e621dc3fd880f0fa2040c8c08e1b034637f23e8c06f0652420c8d383a703460b646fe8e09084245122a0c22d00de0e9c88c448f9dd23934707822d091e040c73f81a51e1e15047078127078a024c084832906020bfc869827f06a607b475a882105b2469a2a0c12700da201c43987d502f214fe2d58f10896b0b6477a448f9c1e049c036822d1dd20f1404981090652123c0f690d3100e2014405887310ee217c3ea87bd0fca05e406981cd0ade17fc2eb448f9c1e049c036822d078a024c19481c70fc21f8c439886d0faa202488c8301234e09fc15ec2d91d6902162478ffd1e023d5c7318f33194638847ba853f045603fc1408091064e01bc25a82bd1b9a016c07f806f03da083c74d84ad010a02dc0878fad09b63ec2256c127045603fc3d187a710ea21cc3e887ed229e3ffc12840b7812e02da15ec12701fe0a04048832700de010486c87a310ea1e443fb90d700360af428a8445093a3ea403c84ac8a7f08ac07f828101220c9c03790ff1d3614fc0f684b5896a434417e8673100e201443988770f4e1ef4407807d010a034c1ad8045092e150225ac09706263b5c02e80ba895b01bc25684b50f4619cc43a90c8895b01f402284ad1f4914fe093822b012201bc0e487e10fbe21cc43b87a70faa1fec3de87eb00fa02148a782bd01a6094402284950ce614fc8d950ff824e08ac07f828101220c9c87f82fd100e21cc3d390d90332373287fc10b01fe024404b831321ea3b5c6e6805d21b202cc3d181ed10ea1f740e450fd812246c27fec48f21fa3bb47748c651c9a383c1948093078a08b409390ff039a071c0f68ffd1cfe10848b3880510ee206c205516781fe01ac04983290602434c003810f1e1a01f478987a70e3e21cc40891309ffb07b403580930652042c869880710e61f548b38ffd02f1459e07f806b0652459a869c093012e0c0413f90d31d69459e403880510e621dc3ea87bd236a05e287fc0ff00d60f1404983290fc21f8c439886d0f4e20248b38300a1fb0ccc87e91a7074e37dc70b8c251c26024411683c505020c04403880510e621dc3d3881b21fe37f48a0c421081543fe07f819921b2364a87ec33321fa30e472c8df701fe08c484b50fd866601bc04891bb045a0ccc8a08f24891f123c87f91a721fa3bb47748c651c9a35141948093078a03fc01f831505fe202c42f87b7015207c40f98e7f236f06646db50fd874e43f46fb50ff891e43fc2478091045a46dc7768ee918ca383c6a28329078a01ac18a82ff100e21cc3ea9118a36f08b4048806f066646dc6428f251c2e35741e28281024e03d401f8301100e201443988770f321fec3de801b0582034c8e0c445093a19cc28a91bf9eba46f603c84b4a36f0ccc0378091236e46ee1e2828123730c0440388730ff6420a8dbc333045a45068a08e12903b42e440e51b58bfe034a247cf011eae398c7998ca31c4235c4037832701220a0407f822b024e00fc18a82fd21a2201c402880b0ce621cc43b885f0f321e9c3de880f0f6e006c04080d306b602b4233848f0a8315048d9cfa51f52407c7d650ff9c9a396468c8e5100de0ccc047831521fd46c60e691afa2260c028a0d14118f146b637b878ca227444c3f150fd812201bc19983a71c2e30947098d0701fe0f14140803f060243f440351ab82321572892d1250ffd46a63c0843aa34f3bd48d2c3a71c3521064118840a34721d43ee503fa106)) (q (ReplayFast.packedGroup 6 0x406225ac04d00360a940a7863908d6196a256c3c3083e107215ec4b51cfe040c15e8c65095a351418a81f1007e462e0549187a2d21eca256c4ad1de945a686f9178a2b7088c0f7804100f912b6081915b1b6e016c0c38e0f03423c3c8b484ad03da02ea8b4d1692275460608780b6a2ef136c789516b88a2121a256c12704461e8c8d184ad039145a626e8f12a2cf09fc021916385fa45868ae9178a2b701ac0818223064a024c0f78123008245e43d187a50f52468c433908d0fde07240a782510ad245662fc85d6857b12d415e5155809209fc89cc0a9221a0bf215ece7f1dea088c0c8819d0352383c6db8f0f024e07bc15e8103064a0c4c13f804d05fa201c40487cb21721fbc0a7913902f1453e049831304fe1f42407c5ff02f112d6040880f1a8a03e418a83f9229e3ad486a8db703e6011c05487b321be12d48bc8c64a29f03e418a8243012609fc8a6c4250fa1451622b84550ead450e02e80b6a26b08bc433512fa2f2425480c480f9dea44bc63280ff101e46dc75a805d021606347079135228307b405951358082048c11591790f461e94856908d02ee0534898c3710715203e07f832500860c4c13f82fd100e433486f87f5101e01fc152835b0d523c4a897c1a31de9447e3fa8806a23b07cc86b51198232156a853d0a71ff9443e2a3850ca21315a487fc46d0b1143660cc8dbca1af048c3ef50d583323bd281fc06f207d1e5e11787968f7b01ac3de47d1864a1f42843c06f210d42d603790b4936b03dc4da50d181264422863c09522b5431619391548f2701c43c950ab844a42aa3efc32f0fbd0bee04982faa14704048b550838a3644ba836c3292261418e04a914ca0b314a430450558666458a825c521218940f6047911ca07708948cd503380f2462a43bc225229d21d6112913490e714648ac4871865a4342437c4d92075020e035808280ff01ac03f41c78122071a15dc06f057502b604780ac85fb024c17e41c9812207220e6c0910399129603884a48153023c05444ef812a13ba251c071094512a603884a8894f01c425341cb8122072a160c06f05810afe03782be82fb01b40be417980da05e20bdc06d02f505de036817689db025427640ab811e02aa057c08f015d21b62a4850c8603024c18044f1812a13c23ccc8730f31218e439886290a321cc42847f590e61fd23e5c8730f95219e43a91428f2321d43c8486590ea219a41cc8751071208e411887090c3208c430485590462152426c823109920ae411882a90bf217c437485d90be2192429c86d10b9209e43688528fdf21b43f7479590ee1e523f9c877104d1e7e43b87f280371e7c00d479d8f3a006a3ccc79900351e563ca801a8f231e4400d407d81fa01ac03e4409878a08b41978408a05b01bc8bb5019824e01b485150158be641b22a1c2230a8502d602f80b4a0230fb4831500b813641622b1c09b0ac5402604d90548eeb1d643ba50018136412a40dc079203113ee04e84fa8177025c05d466b8eb619aa1cfc75f073d0e863af83a0901701dc80544fd813a13f2280c09d0a010b1e03b82c68623026c188430981360c22185c09b06150c3604d830c900b026c808430f81360c3a2cfc75d0b3d200e04d9014830301d40c040b3812e02ca05cc097017119a63ad86688ce31d6c338466d8eb619b2337c75b0cdd16963ae85a48b431d742d0459d8eba16722d1c75d0b450e763af839c87471d7c1d1439b8ebe0e6a3b9c7590ee51fde04c900883cb02640f241e38132078a0f4c09903d112c603c84b0896701e425947dd8ebe40ca247c45920590bfe03b9000810b0d2c8784081810a02047808f5705fe3a6c7318f33091e328c10b8dcd030e3dd23e8d03d05f9085e081822305020244193806f024607bc02090d90f4621d43c887dd0fee006c10b8542891f06447ba42ff831a3dd210bc1c9218e420c31c8573078e034e3b287428103021410b80d30fa20ca417f80811c9a34647288e41011e0c5414090d6810308b4247806f010231e46a78e8901fe00fc21081f100fb447c03e448f81220ca47748c651cfe35141e280ff03e200fc18a848e85ff12bc0c1832901260bfc6cf8e4d18723464140831505fa1e9e40388730f4e3ff217fc09303060ca411683c505fe0a04180880710e6063487f47fb981a07cc5fc42ff812635146db8315024607cc17f9113038d034e04280d30fa339647768f25012208b41e2833305020c04405885f0fca3d3c0c68e8f0a86061c6e045438122048c0f781c681a7085c04280d31ca23ba463c822d095e3a2421085431b7a061c79547bd8c2613648b447bb8c9a00ea2a1c0ff03de447c86c44af831a3caa069c217010a1f442578081187239040698d9f030e3972040c28101260ca403a822d078a0204180880510ee206c2a1818722823a4a2a1c3c5045a0ca48a08daa895f0ca46328e4d1cfe03fc11683c50842443c6db81871de9034e210822701fe0a0403780930652025c86c87a30f4e21d443987bb10061fb440880d305fa095c12791310626150c0f68e4921aa39aa040c32901260a041e28301100a21dc3de880710e61fec3d38799045a01bc09187df03de311407f804101a6431c00d80810a2a19cc2228493095e3a8a887c1ef0faa093a3e8c0930652085c04287d1050206340c190ff10e6201c18083c51cb943fe3d38c931b8a) (q (ReplayFast.packedGroup 6 0x3d743d1913b09b63da27aec32d00de428443389c10a2a1464339901d1eb93d96196828100de45e43d190a110ce1e444e085150a3211147b547bd9cb23c940c681991c2e3704020809104561ef42178f651ed13dae33991be9ecb042c11d832d012e3d9404187a3214247444e080e71ed53d9608584dd09923d947ae86251ecf14b42ad47bd9ec619d6080832d00de45e43d18f6710cd12b68f48081095a3ba463c806f064e03fc33a8dbd1fd21ef47a04f378a2a4284037918f0ce6128479e91bd203e111479b80450f213fa60c38e131ca208ac048915310ce1e8c89d84db1e8d19d672883f90246010433a8e8903de3ff43d187a523464234736c543029a1e9e1b983c88ceb19d47a0810f1ca203fc048832700de025c11d818d1c2608ac7fe87a310ce1e9c7a485291e891e9e28a834b01e201e479e85251e8919d607f8e5101220c9c03786751d12088c7fe87a322a6219a33ac0ff1ca20244193806f22a60634709822b214d12b633a810f239247a404083f9095a30e48f791b51b3d12b633a810f22ce472425687a70f7b016c8c047a78f4e01748c046759cda47248f480810cea30e473590e51ce119d6736810b225a03cc8e48325010212b411191d3030e068433a90e501e6036406d8fe923e247ec3de4675864a38b47f2812710ea0ea41d28fe70b4f137489d87a3215a428443b89c10b4e19d43a151d3a3d6474a8fdc41f227647e68e887a2a3ef114481c51f588a2120a8f9c039090947ae8f590e581e6036406d832509b61c7c89d87a321ca1eaa896c01b1c8139b68e491e901020fe48b3810323e630e473591ef1b3e016c0c381a11bee39b411284d90c2644ec3d480b30fde44b28f9d167239212b405b805b00ba1e9a8f8c4db09b23fa28e9c2171bc9459e8e48281064a47a400d8c391c82459c0cc818d1c92367c6fb805d00823ff409091d2a3df0a041928ffd0f46428487382bb060247b61ba83ca8f4f459c3d381ef1b6547ae10b8deaa3d3014c08480b6a0830c9c33d871b2082463a8efc179215a1f1a8e4c2bd1c993d9e28d8f66a36716d40be4f6b8cf619f47b591c51eb9426e433909aa2a7146c7a24cc390ce454a25ac587029d12b600d810304460af4140806f064a024c04084b52392036c06c8109021e33040d08cc30c2646cc8818867224e1fa418084ad04ad472604082bd003612d48dac05b016d12d61118281064a12d4084810f181a33040f7812323be472225ac10323c230340f78123096a46d22fcc5fd0bf244a60bc91290391479e1118809219a42943f79123039209448f2c5f91989478602980b69bd3379428d8de8a393036406d8103044601bc1928093083a107c12787e92366219a872c81521ca4742755d1c9083932a63e6879c90e31b4c320864f0569006e15e8281012602041fc801b01fe3aac4388ca8a3b706646b351d9a2f200fc6b351d18502439c8b1c30122bb0f0c20e48719d56006c07f82bd05020c9443881991ace0c5401f916290e33aac00d82bd22ba03fc140806f064a024c0c681a710e20c546788d071b0a048c0208ffd04561e8c43390ad21421e4428a8179138211142d691cf8ce646f46be487185020c9443882fd0ce6201c86f91cea2bb0a041928d671b8a0c547fe915d05f93aae8e8801b057a476c74991671cf2017407f828100de0c9404981871bfa068475580b7021e3aa426c91e122761e8c87391d90601478e751867323794786093822b09b244ec3d190ad2346219c0bc81c90bfe3ab28efc3c32227071c8898300a3bb0f0c0e351dba3a2006c8b38e7900ba03fc15e828100de0c940498dab02463ff402087a30f4a439c8468301239a47660f681b90166219c0878ea90a363ab28e8c01b23a20af28ebd0df00fd475629a901ca3a71e8c3d290e7211a0c0405981ed239947468e8805d233d473e07f8ffd2276473c6f384d9098e379480f8ddaa3a3459c7689167021603fc140806f064a024c0cc818d0f4e36cc70481ed02463ff4020822b01661e8c3c88867004a017c85085151db227042238673237a3b6a8e7c0ff1ffa45e40228dd0a2cf03fc192831322cd1e9e14083250f4e0c4c6d981231ffa01043d187a521ce423418091cda1d605323d3c0ff05020c948b382fd0f4e36ca8e4c34b0f0d471e7f4867d1fa1006e00d80f9238e34ac8e48bf8a397111c25251c981f2068c6b351c7803603cc8d7914305c146ee3778cc8a36314b48de51af80a6453607980b680370af4140809301020fe48d7801b195334ac18a914c80370a040378325012646ec5fc831510e20bf43398807224e42e43db91b103063094115812702f2440c2508515196a46f422284510036012c65451b197f21fec8d88c0ca3770fe48dd82d91ace0c541408093229947161a591c38a6a03c28ddc3f905021094049914f0fa20c5469b51b1808e02a28d7d1af236231140ce8e92a363065c0cc8c92a35f0af48d791b11889436e19290db05f946c66d5812300a604248d88e79228212d28d8c2d91d2512d61408325062621c425a82fca35f0af48d791b1192546e602e91b78216084405951b1981a042c8d88313236b450c62a51b38a3633128d8c12305020c9417e8807217206340d38c25198608ac0bc85ab198912d61408325100e1fd43e5912700de024c02690bf096946be029919f821602da8cdd02d2132) (ReplayFast.packedGroup 6 0x38ba75ac2db1c352086204812b0502208465187df2256048c707cc2503063032410c409025620846b8912b1c1d2086204812b00360b6c75a820f0a7f3dd414087df02463712204c01b02560cb414084090a7e2084896c2db1acd432616d8f74881310240f6812b065a0a04049806f1d6a328c5fc83c5045a025c1808807219a42e489185410a2a3094774c07523253ad6095832d050243b46b883c50602201c85c85411c1f062c6834db7845a08ac710453f994631141e281ef0602303440390b90a8230940c38c92895b08b41118e9a8813006c19f878c8257006c7268ee9095a319429f8d45007e03d4204833d219236dc73f82231c1e3ad489c811b1e1a45dc03f903d0f461ea417691a30fde071c0e58251025644b289cc3311e2a088c07a803f22f21e8c3d287a923461ec43f780a904a20bb41b681c703961cbc0958f0d225b18442eb4e0f885a3bd26dbc01b1c9a3ba42568c650a7e351486480f5007e36dc75a80cd22f21e8c3d291a30f6202a417681c7024e060c7074eb580363ba4256853f1d6a351286ac7310f0536de7268c65219203d401f8db702463ad406690d522f13ad67268eb518c9447e319865ea1cb03d43de50d58f461e948d187b1038e0bb40544eb5a19203d479b8eb505aa3bd2864c1f103e639fc86a8db69e030cc43df4409895a319429f8d4501ea3ba47268f0108124362788c0ef0ab510267268ee9095a319429f8d4501ea00fc00d840922f11f5e2e981cc881307c473f811703e636dc780822d065e03d403580910f46206443390c908120db47888f0d0e5e1f5a788c51b1e21102620f84390812060c8d350c9867e1f5e78a85291e2114fe00d810d012e12b46328e4d1dd214fc73f80fd21924364780833d0fae010c8a18eb48faf03f4111806b012245e43d187a921be42b48d187ef04a21f5c707812710ee07242fb8f108faf01d412080f10a2a1efc1988f15010a1f5c78650e180d6456443350d9a1a61e8c8bc8005000e1f7a869c3c5065e468c87390a7002a0c02864c10d03da07bc6db90bf80b602ca29fc53f1de93c3e08691428a7f3c3c04b84ad18ca3ba4726801b0a7e083c6db8123008242fc3d191790106040478690c90fbe3c0419e823b20663c142648f12a19309fc16a8eb4a17f393409184391dd2468c8538f01067a08ec0c68e0f083a08ac8ee50a7878a08b40e34f0f83da3bd429fc01b1c9a3ba425690bf1e0208ec19e8c6522163ad40218097031a069c7078f0f0456049c29f81011e1a429c81980831e0a1e8c2d690ad02f114fe093822b22f21e8c856853f02f142fe632910b1d6a010c086832f078a434c40390df01063bd4853cf1309ba069c78744ad895a3bd2208c41101e13fa613f82fd223e0a927aec6470da53d6e22384a29e4b1be407844ad85b6006e256801b1e9d3a3e0968180810b090403a80849cdb0cb44e0908b01661eac01e80829b8300dc81c4c8584a202ac43ac7b10fd5006e256801b1e551ede01f81f100f919d600c84a2857b1904369421781520534040c7cb0f65006e2568e5d057a0a041938081062a0bf489387b710121fbc07c809300de12b400d822303e209448818875015e182c28a853b19263e3c08a855a810312b472e84ad1ace006c15e84ad010247a410b8c928b4f43841284217842e043c7c790e51f21085e8da82171b8912b625685a71dda39647928d5d012239b4747822301ee3d74642803f0cea37040c38f5b1c2d3d8e07b87a90fde108c1274f5d9aba3bb41968e591d1e07c407b8f3705b23b2279bc31722a939b67928e591aba068c64286750332370243ac03f01ea44e233ac1f3024600fc07a8281065a45e43d187a521ce423417e8301062e47322d3c4ad01020af419386750206169c7288d1905020c5417e880721be3cdc0818e5105020c9c68c831505fa0b647248049217e39c22d3cf630b4e353c01f81f10446040c1fc807d22f21e8c3d291a3211a39b46de81871c26049c43a9003038d39b60918e6c8b4f0c9c14085a7007e3d722d3c21719e2061c0d08d85064e040c683812710ea0e941d485a71b0d3d9629691f689430a0403791790f4642b485088670f2221dc4e08515088a12848e74f6382063d8c6a78c7903e20b647b280491d793da628580aa9ecb0c9c16c8f471d7a09f418c80a90f661edc3fa90e3102a0a948ce918e9ec7040c1218f691ec63d945fc8c25008e061c6064f698502040c121832700de3d8c7b48f65833a3d927b5c67d1b0d3d9619390cf1eca432402382d91b653da6093809102062fe418a81f123ce0bf27b2c31322aa01346784f638502040c1938f5d17f24324140832706260bf485f8d869ebb040c0f88315227119d615e8327095a19d47288d191c820a0418a80f905fa201c86f81a31e6f30e43dec03f22f119d615e84ad0036353c74481a318f203e41938675031a384a33ac03f22f21e9484687a3215a0244037822b024e44bc0bc8867074a454c7a08f3704fa43640f9838b02990af672682bd1dd112b604091e9095a3bb472c8f25190a1ef474786751ec603f4111832d05020fe47ae91790f464284873902d13820c041ba8765075a02447adc1271eb53d76087803d016d3d6e196828100de45e43d190a110ce1e448e089c08ceb03f41118f5b1c2e061c6e080410446024433a4f5b824e02447b280451eb6)))) (q (q (ReplayFast.packedGroup 6 0x9f48c7849d092d101e79984071ca112860c68e8903de125e0c38dbc880f043404b8333045a45947098075012201bc16a8ebd1e8e09f402191370f464284433918f0a2a19ec7a4833f01e208e47448f450a363d04397836d083e01f48ad81ed20fa36f2107c1c1003631e40e5c2db1e550706095801b0396070410784071a3200fc196828122f21e8c87384ac880f083c72e810d067a0cb421682d51c9244dc20387a304424742203c33d065a024c03791370f460db44338e0f1cdd083e203822f04463ab424b820f080e088419e832d0862128224bc20f080e125c3de453b9e1e3b7224bc22304420cf419691370f4647442188e92841f101c110833d065a10b48e887a3226e45e489d803d008a01041074407880e14ec24b45f98a36219a24bc49707f20d346b38e9308461eda29dc407092e0cf41968431047612868e887a323b1125e140832d092e0c041e1912b1bd20b54140832d092e0bf4250809300de37b43d187a910ce1fbc73c853b1c1217e477044a1865a024c02183171a0e34ac09384a09bdb44dc8bc803f1a6d37a62168db7867a203e11d841c880f101c4078e931b6e38846e24db7821a46d2407ced70f46428419689c10502439c18083c300de024c43391a3215a043419e842d22560db48da8de91b6e048c0e48e211bfa203c75645f984a2049c2fc4de99bd637a433d872f1bd93b5e8bc803d1873043405b420f85aa083c76c8db31dc6114426e913f1dbd101e19e832d086208ec8fc9137080e1ef67878ed0880f44dc11d8431021a025c19e8c39227614540788079041f0b5476d84c91dc507060e5812b00360704731820f1dae1ef420387a28f7b1ef468c4ed78396070400d812b041e34641968281092e12b617e83171c920b5472e420f9cc612b41138e41080e1e8c89b91791c920104885820f1b3d101e19682812142439c8168407060112b673184ad1c82397419682811dae3cdc3d187a92142439c3f7902d22960c0279bd13705aa392276bc10d1b6f07b405c443388661e0a256ce5d1cc60cb48b2818d1bed07060e5812b003607040868117095a35c474d81f1065a3cdc76b82d51ee935d601f84cf0a1601fc3cbd11b015512b6256832d05020f1424b83008a7734dc0f88e7889371e5c6b3444f9a0e44746c941c1839604ac1968281012601bc00d849b02ea14ec11684ad1aea35c401f91790f461e9485090e70f6242344e08301037207040c180ab0f22373431c814f0ad611a4227867d1f6135d611684ad065a0a0487a8dcd0082425c8bc453b803604ac0e5849b065a0a04049806f1b6e125c18083c51ae200fc8bc87a30f4a1ea485088670f6242343f789c10a2a12746e681831d3607c405582510c1614ec7d6855f0e5e3ecc33d8fb0893b468c24e4497865a024c0378807219a437c871912322f244ec4e08515008a00fc24b86731aea40746be4db7803604ac0e5849b1b6e3dd46db817522c60cb41409137212f1e8c85090e7205a27041808765078e0eb2710c32d0502024c0378123008207bc8bc87a30f52468c3c887ef039209442b990e09b6f0cb4140809300de0f1486c830103da201c866910b21be438c891913722f244ec4e08515008a125c3398ed9203a3b6a24ec12303e61e440e480ab029e18e424e857308d2113a3cbd11d1b89126e1968281093638841e290d9060207b440390df226e45e4704803f0f2d126e1968db7212e0e9c7ba81270936458e16a8ed689370cb484b83a70502024c0378043226e1e8c85690a110ce1e440bc89c10a2a111424d8673237a3ea23cbd10b1a0d072e095801b03961e5c2044e738e1a1e1a707c5290a3639cc3978e6a8f2f0cb4140879701b2044c086811717f231140f882231c1e30946498187225630341e181232225383e111833d065a0a0409391130786383a8acc33d1c1f434c6494797865a0a04707879722a730946499139830e44ac60683c3060220248528543031a31123cbcc93065a1e5c5fc8cc9188a07c479b82d518a933263ef81990ff51e5e216833d065a024c89c8c4522a60db466287970a52146c664872f1981454e2169139188a07b40f790bf181944e6115833d04761f7c0f68c390476025c19e851501e2432600e80b29c1f4324707832d05b6454c89c51558c8219a28a9c1f11d25383e16d818b1c1d44e679b82d71da1383e196912d1e6e1f7c707512d83e6065c6e2512b84820cf4869c42d083943268f0912c9d6b1b5c717c6f70da130e61968281012601bc881912722c51f7e11d8431067a0cb4140822b024e1f568ae91128f8743b46b341cb82560cb4140809300de006c0e58113021a045c08d8c39194631145fc84ad19820f140f887d522260c048698251000a43343d791230a7602aa0e5c01b0396102661c82db1cb9072e095832d0502024c037801b08121f0c25687df03960cb479b82d705b63b42707c2d71c111f7e04f832d050207c48678c451d360f141808807217215040c28dfc8f870a0441087c3194644748958e0e8f870cb479b87df0f85208604f832d0502208465187fb078a0c0440390b90a82060c6124821a1921f7e1968281078a0c0440390e303160b6c8d3902c881304ac1968281012601bc2048821095a1f7c0e5cca3188a0f143ea830104a2202486690a5224647940e547df8256006c86482810fbe44ac0918eb505b6) (q (ReplayFast.packedGroup 6 0x36cc6f38091012a367c4a6875d0f161e0c1fc8e238122024c1f783cd11e1388604880951c4638844484e23933237344814dfd8dee1cca4cccde71bfa23c420989989c4317cc2f68e1b929a367c4b54dfd9bce024404983cd07f226663c486f71bfa2662709c8cb1c1f0dcc1e74db39bfa36cc4cc4e09850a0c2a6fec9351bef02540478dda9bdb02540498daa9bd30ebc1d14de78ed226726edc5490a1d3736048808f1b793716048808f07de22446dec24b03f536ce04a80930db61b5c4c389951b5718d435e4d9f8ad2176a6c9c06f106a432c84587bf0022463a6c2c0950a46219a664c097021603c2662c05f016531563d8882e988b112c26487d4984b01b42da904b206e05f2606c1f50151208602280ff09aa01fa3ffc6470d991fee2f8821e8fbf011425e87d5894a1f0e8bf807e8f7b36243408d7c8f770cfc397868f8a5e1c52344c23d026a078a31cc0a910ea09422b9c13b06f6078a03ec421044e01f22a0c231074e05da29fc12f046e08040f142bd8db20af229dc1e303ce04f42ef44af862609fc86d44ad808601fa24fc64f0f75126e344868f0ead117633984b2875317cc3c141c1867a0db20c3c45d08b61d5a095c3f5073502d6049832f078a43a200dc01b0256070407980c1016a061c63c80fd020203d47448f411a9e42bc72883a91d7a0b5479543a99b7a010404b827d07520cf411d90331e7a3d1c227c4c90cfa020c204d093231d0ea613e8f33039612bc70941cb874e150484c82ba830f006c0e580b5838202fc06080f30256006c0c380fd020203d405a8e411cd634641d490af1b3d0ea604b804107520cf4218823b2066474473387a30106132473843a99cc60e246fb818d1cb90e261d38121205a42640bb40b58382061c07a80fd018204ac00d80b51a56476c67883891ae208ec218833d008247443d180831ace361c26e81a71b090e2614083c50602201c85c8541089e063424d40b5838203cc8da80b4841f469c7ba40b58382061c095801b041e040407e80bd017e030407983891b563aa4749804102460cf4140842d1d5e02d40f69113078644ac6fe841d01da0ea43d187c70106053c26a84c90b023a7c751805f23e90ea6140806f215a42843c881791382111424f91e2816b0cf42168eaf016a020c1d487a31bfa09048e840b5812e13542648e9f1d4602d481943a9850201bc0418e6d0f4619cc856879123a205e422280ed093e46f47514389820203041c48dc5067a08ec060843102460a0405f83a903da1f521d4c0f301710e26218833d047647443d1809705aa0e24091804101060ea48198409034e3b7c2638eda894345142414409867a08ec81981a7047610c419e8281083a0f0c18090d1100e438c4e091c7092613747e943a9847610c419e82810a7610741e181a7060243447f28807088a131c8718fcf138219cc258438984760cf46f28db32066010c6ed8083098e069c6f3420f8382061c08080fd02560a0405e80c100de083c74d8dab1d520f1409180410602201c86f90e30f32111404189c1092619cc8d88ea2841f07040c38101017a03040958389041e371409180411eea0a0403783c50602201c86f90e30f32020c4e08445092619cc8d88f82841f06340608101071202f4107812300820ea414080bd018201bc7d8914d004a017c7d284d501061e8c85087911382111c33991b11f51101e10982110f050ea6140806f078a0c0440390df2172438c3cc80830a82270422284930ce646c4711420f9b9a083c6c9438985023eb41e28301100e42e42a08e2d031a3e3a0c3c01b08120704095801b07120ea420384a117f203dc6228c93030e332461244a185b6065c2504407875203cc8da43a9850203041d484070ff62fe407b8c450fbe454a203c2db080e12866b380f71d25101e16d818b1ace44b43ef8e1a875302f405f80c1235e30341d484a11926030405f80bd075231140828cc102460a0488983c3067a01bc216913905aa309462a804d083a03b4662840721721e640bc84450b6a40e465a440781860304079886906da1c5c39791ba8753324c7878c55009a08ec091818d184a0a04037919b22b20ea41d283c3060243f440390e30f32270431c85730e850e261c4812b0382030400d84ad080e324a256c2db1eea0a0406083c50602201c871902d030a4692203c187080d0e26095801b071214fc095828100360e2416d8ca321ae3032203c281194630941e28541220a0c021c4c4070ffe101c64981ed1042062c3e18388880f101c16d84a1981a07bc6224407831a0b6c1c4cca3184a083e1d3919a8383006c0e0820f080e0e24795449d8e061e1a24bc5690bad0e26216833d07f239441a683891b7a061c709822b024e125c6a7803f22f21e8c8d1849d038e0f0c7b1841d04763a2224ec1f103323a2224bcdbd030e384c093822b085a0cf408682d500b63af489b87a30f5242b48d187ef02f245040e381c90786107411d8f451d1217dc1284389808245e43d2908d0f46468c728812305aa3af424b814d07121274709818d22563a241e18542893b01048bc87a32346048c1fc822b0792071a24bc04122f21e8c8568123094207bc7098e89045605e40d38f430b563d12203c1c11e560704095820f0036394479984071a9e00fc8bc87a5211a1ec4116806f01220ccc3d188672142459470982d51d7a) (ReplayFast.packedGroup 6 0x8740b788d7056a0a7c7238d311da23adc0e181c5014a028417682f109c1487649f80970132029c905c1bf1a213c8e14f831a9e3f1d9431b8742851f1db414748dd87f21e22442d079117a221446e80e301aa157c69289a505ea24fc1ba83bb1e3e482c791834d06353c8e39a877f1e45482e17a83bb0e5e0c7c053889907e63c8e21d83f907913c7e78f8d2513493c7e49f8957117a0eec04b8033003e026c17a8f1f1c5a1b6c3988993091211d479183191a9548261f8839a9e3f025c04d872f1e3e0c646a34f1f81363c7a46ec3bb110a41e445e898506ea48244d4836707761cec3bf86d7087623744d25209927e255c04e8033003e026c2a488e3134a0af44c9848908ea3df2471c2f51e59237e0a0858a91bb0fe48e947b784461eda46dc76920e123662a48614917f029c17a8d46910b0eec04e809911d6487447188d911be38ec46d88dd1f5a05042f185e70f0217b43aa8885073a052445f48d9812e0264904888507e6482c904888507e6238c04b809911b6237446c821d11cf05047d648d991c623742fb88db0ad21df446c9071013a026c3a586d3202e239a904c1bf2412238a90ec8eb0776487c8fd8885037e487444d521f8776027404c88df0bd217943a685cf0ee5487604b80991a22029c46c521b84ee110a90cc2770879485e23a865aa42b0dd4717521385ea139c795521188ea1622907c6db0f0548362738ffea41717cc134821aa413445c46e520787f21b7c3c64da38c8e1c1c36a4d258dae34926cbcda31b2e07c467452058bd247f2901c371071947ee1f98097013247ea900c1410439139614f90ea89c31384272909c9d8f0c5c1898d5a9a6734cc18a8ec6a3ff18d432e51fd813a02642f151fb8be209c410d51f98ea60e828f5c4e70d6d38ee04e80990bd638ea8eec63505ea139c35e4e3b8aea1792717c2f5079d346e0538d1a988b147c6224da586ea47aa692c09d013638ba689cd1323ba36940f98d249a27344c71d51f185ae110a8f7c2810f2147ae0df83caa3cf025c04c85f104d6086a8f2c3fb0849478e01780df030136662b4858a9a2736640fa8d12a3bb07bc0f88cea9a5b07cc69651dba1ee42540bb51d980be02da8e9c2f50791474614882930ead45ce28f844b095245cc27851cf8236157a8e6c06f04fa1e428e4c52308961a0425451c7824e42da8e0c0950a42219a8dfc333046a1efa8ddc60f0c2633328d7c1650745469e3068606a34b08fc1ef81e2a33b045c8cdc23b01e1464e29a84b2a2ef0ce4800516784760cf4218841ca2c735b40238dcaa2b718d432f4931a1d203c404c83e6922f245c48684731261245e23a846d122d4566283850519d9454e1aa8422a29b1f0c251514b8a6a1e1a8a0c119021633ca89fc51909861f0c253513986264452896c71d22571acc257511d807e141c055511b8baa13b2886c3150152443488a51138d260b1a882c33d083943f62b49016a1eb040428b90b6896b013c25a46ef8d661bba874c09b068603c2870c0ff22f1436e090812719b943663ca87a4a16f01b485b50d7862a0a0488a50d180ca00ea29ec32506b214f488a50c1864a09fc18982fca15f149c33c84a4a12f43041ad5093847a04d40c04edd8a623b7283ec23f07be0d0c20e502d87be402280ec0a70a253f962ae862a9f67141430a4fb18b9e40aa7d6c5670b72162a7d4c6330e853e96319865c9f070edc1ce43bd877a40aa7b1c16107393d260b483b107393d1e2f787829e8717bc2ce4f3d825e078a79bc4650b113b8e2ba859c9dc31b5c3c14edf821e157a76ec45923793b6e2b385bb0b153b6604780931daf0a7c18f4eaf8e7e197a756c6db0e75122e04a808f0a211206240802509153aa622984829d471dbc3a5866a9d3f1d4c3374e9b8bd615d42cf4e9386f60f9a73cc5750b4539be0478093112139b60ec821c9cd70abc1cf4e2d86ce1cd222ac7510cd619a403284550905388e32086cc9c4309c421e4e1b8bda384a6f3c4650b3937161b7838c9b671dfc3994cc986ce110a4cec6450c8600ea4ccc5750bbd26563a685de930f0eec22049778e0a1c0c078826f12d7155c315494d8e0a03c2137c26f04be03c249ac5cb0c4d240e0b783a091e3058c2cf48cb8d7e1e1a448c35506390f361e689771196025404988f112d624d44a685e30bbe1d243a6878b0f0e1b7c481823f06960f344bb887b011a025404780930e1a03c444886c11a9e043c664862a91230fe41e6889112ed253649a83cd12ee25346f3878b0f0e0fe435f899d0eb22246448878292c305240fe489181220254047850f1c4614e4448862b048607ea4a6c095012626544a68de70f0d253636f86ba92071aec4ca48f1812202542ed856f12c1232e04880950bd217bc70d43cd919626546f38091012a024c47886bb0d7a1b7c39e87890bb60f344b589030bda38b2478c8cb132a36cc6f38091012a024c35d86bd1bda1b7c39f89870f120f3c3ad83cd11e21e0c6e28902919736cc710894d12d6266448188cb11e237143c187491b9a2244709c1d90bc1232e70988cb0f0538b66e688909197024404983cf1b9a0dcc44883f51195384e04880930ebe384a4a6ce211b6638b44488091012a39ac3c1875d1b3e2532735c091012a39ac2ed43cd8122024c1fc83cd082623c2735c09101261d041e78dcd11e20fac4814e2d9c42))) (q (ReplayFast.packedGroup 6 0xa400e8c110be217bc24189530d3e257a4a9c029003a31a40b983b912a6258a634c07900e631a460584d31b9d31a626384b91811304678d892892bf01e40398c111bbe12f46ea494984961872494c879125201e4016801d251231a44af819923763e2466a8fd7099e25247dc4cd580f201d47fa84d309b23edc712859b0b5625024afc1990c5921e6609807519aa37bc26484c71c6624a44af8cd51bde13242638f1910f23dba78cc0771e3137be66a807900ea37bc713ce2709ba38aa7afcf5f09ba3d826f7c92925223c6c6f785ab25570f044b14def80f237bc6ef529ba5663f1243cc52500d208cc2da887922f703fc1938867216e1e8c8bd52938f4645e2948d29119ab01e4039929b1e3637bc66a4df3898a13446534def833218a266ac07900e637ba4afc07900e6257c66a8def981630442628c1499ab257c66a84c9098e37ca66ac0791bbe13746f14c6980f231a466a8ddf09b2377266ac4c7098637ba634c07900e64a4c605495f9252304c03c895f251e03a406b81990c52156a4afc0e901ae01e403a80732556066431485610e5e257c65c8c23188616ac307895a92bf01dc03c869b00ea01cc9568c2918d233542da895ea55b01cc2d484c512b6183c62452ab80f201cc94dcc91192e131464d528980f24aac94484c709863e4a944cf8709b23e128ddc07900e64adc9564fc59f8a3ee426e8fbc9f8b134c94d4bd19f362f442698bc09f3712f426484c71f8d3e2603c807500e6310c65c91bb184616ac4ad4c1380f201cc609886f1f124abc65b4f89898a131c6674c1398264ad49574c1380f201cc8218cd29253304c4948f89256212f42638f9b19323f127cdcc13251224a47c492b1098e3e6c31452bb8502421a7cdc1991f354ae614f8390a56f131c95ac4c909863fb2958c92925623e224e0c32d13814ace07480d7186215724a9c5bb12a54ac603c8fdb09ba3f7a957c079252d4ab68218cd300f201cc82184bf199d4aae03c80731922325c25f8c949f1324a47c452a9997a12e465852a7803a4602952ccb9195a12ec6694f8980f201cc6688cbb098a335a64cc02d003a25262cd84829253304c0398f890342326248bc917125211bc4a44f899f1212f426a80791fbd3e267c48c12a547136c7de4f8980f24a8c0d08f88a547132495185991f914a8e7e492a1805a0074241529f8b4e44da94ecc9b0976323a94dc4d51fb94a269449299a4ca260294bd29709b2136c7ee52979fae13747ec4de189b6378a609cc1300f23782609cc13099237d2949cc11097e303a609c07318254a26932928925254a5625d8caa9967336425d8cb2a52749c430a4dcb8c7e19aa4dac09113691a7e1da81728d371a7c3a5869a9b87370c2648dcaa52301e4947d28f09ba131c7c5528f9f0e13247ce528da51a135425e8f8aa51b3dec2648f80a517004c254408183ea020271fd28b1c7e07cc694528b83ea07bc68b52898b7a258a943c27d24c1471e93285d0986300b400e86db09093016074802d2505263e11591c691a715a42c448b99172234c14f898e98072f9c6028be103e2300a5f3d28717ce07cc618528783ea07bc5f25285853e1982040c0ab0102053a941c6d709f94a0643c90b6a4ff01e40398c910982326a93ec07900e630542608c0a8fab006400387d4a4f701e403a8073185a1304611527980f201cc62484c1188549de1b88f1ea4df0fbc93752758db619a2939c04500fe11e43f987a498ab3154055527180f201cc9388fdf09b632ea938c4c30982335a3efc4470fbd3fd67fa85b90b7e243a7fac9150b76256a66ac07900e633543408cb89fc344f41ad4f1d8fe611da0bec2c1213205f278dc0e901ae156a784cfe11e363c2433c8f1c9fc33fd47ef867b1fc13fd633e86811fe949be2f681d9043149b61a682e0a4d70dc42b3915e8f931f248bc526988260fac21f52678bda1e0a932c769078241c2931c07900ee18fc34e51518f5220cc26191508d971b243658696a4c30c9c84347938f26463a92fc5ed043d497622384b90945496e13e9259866a463a92bc54d23af475c4235255804a00b40198039200e1682929c5352379494632386d4a49f1c243238696a49b114c27d510d865603e43df47e5878a0c543f281c7000a005488647e58fca429489387b505f6001c054524b8baa0732924c235081b0cdc206510d864a4432923c22b024e05f2922c06d0466440a921c4610ead490619682c0a47f14cc362846109f948f6137922aa47706fc7175239837e176291bc0a703fd48d63b4876ea4670fac3c152318e7e0e3a917c473245b18d432d522b8be218aa87dc77f21f548a611d90e8a44f1cf42c2865ea36b1dfc3be821b236a0862912c63f0cd1488e35292218c66196a754c66b0cd20194754521f86fe05741d0521d8dc218dc35b519980424662909c5cb1d35482e02f80ba9ebb027404d8f5c9da3317477884bd1de53ade7738ef50d663bfa723c5cd0ee50286050907911f134c63b6878a8813102403f48858dfa07163b68786814b3cbc6b683151ea502861dd80a11f6202920e1c3bb1f61029605091fb077622f444c8097013224fc0539205241625c2050c3bb013a026c83c88bd110a38ec4b8893f0142484c4d240a1a0f20eec442893f1c7625c445e887d013a025c046801f013600c404c82bd1326487444c83f30be6) (q (ReplayFast.packedGroup 6 0x10945fec3f90f15223634f814100ea01cc0d68439237610e434f80e901ae156c09080e501ae01cc014801d0c16334411985250b6a25043ed826b10c2223430085d303ca30ec0f980b317f930c60398c311a8649fc64a4d438d3e050407480d700ea01cc2ad8d430c4a06c2694c0d7003a02da618c4390992130c07480d700f24a3c7cb8d291a85250611987958b6a05e221ccc31128201e421c879501d2035c7c584db1f0a34a6312855a9863250403c928f08731e544a0869f00f210e46948f5f1a5230c434f89411b8603fc0a0807900ee01a494b8e251c4e13747858fd3064e3ff43d18de11fbd389e07f807900ee01a47838fd1064e3ff43d18de11fb53896016801d1be3406c6f7ce9b0905378611991c09b8701e403a8e269a53069c3ca4d05863202a2618c795128201e40d38fc498470d542144439984610e403c8d051b8630c466accd5099e13547ec4c3181ce035c618836c9a0b01e494d9296984701e40a080e901ae00b400e81a7252e3f142ad8483090a188c2cf875113030b54335495389aa2f023cac9410d3e01e44a98e9113023a343ca8ea700f2136c9538ea48f2b01e403a8dfb024201dc73e804100d200b400e8d29011e03d46118d050f6602ac16a8e77226e09f43d28795211a119c0a78e9d1bbf16042414d0580f234a407a8d04984701e469480f500ea37ec03b8e7d008207b471f8c231d32320e11890c2984700a407281e3078601e48d28e8718460c5c16a8e76984701dc03c8e7d05020cb407a91612229260634f807900ea254c6fd812100ee39f44a080e500523ff419387a321ce42b42a08e99184607b44c08d291c7e46940f18e870786435a4c0c69f1282254c4c08c2380f201d46fd812100ee39f47fe87a5211a01040a7858125423a7426a8ea6982716040a7495392a637744a084db19061a7c07e80411bbe01e403a8e2a92a7320c61189410d3e01e47c2807500f23894112812101fa010460991790b4e1e94305908d029e16044a94c8398461a7c06b8079003a07b40fa8c83016635fa641c69f03da250426d81f500f2320c6c04ddf844a169a6b7c0e701ca0f5420e4d438d3e050403a80730355308e611822500ea01e41148e28984703a406b8c230ab5341602091689847250434f80fd0082308c8b487ec9847182c4a0869f01fa039403c807700ea00a412881ed03ea26046a18e3f1a0a078c61183d507b235bc1c48d4c984703940f6802900f21a7c4a089811c7e07942f481f518464acc6b984d51b01308e03c8b710f0526060f68c82928301e4039869f00ea3244611812113022504621822502f242e43f68ddf1bc232dc6f880f71bdd37c6305807300f201d4611822504a207d46f7d2a717ed3786305807300f201d46118225024205e485c87ed01ae0074082825103da07d40598bf69bbf01cc03c807518461a7c64889811282310c112812102f242e43f68f1b196e04146ee825103da07d46418bf69bbb18449384c8381ae4322605c1f501ee02aa4a0c07900e625040d38cb8928301cc03c802d003a25042c085870906329a4a0c07300f201d42db814101ca00a44a08c0b17ee320c61b81e5040606b2641c07300f205044a08c0b17ee035c00e80b300e601e403a8c23024208ac0bc87d3211a302c5fb81ed029e013462980d72285302e039807900ea308c0908c0b186e08ac8ef8dd49817011c039807900ea308c090807718c6039401481e520f607b40a787c70f9642b43d9854102f2328405f83df0152320c63b49418b6e3a6c4a0498180e601e46058cb7130221bc65c4dd5808e07cc0a74c0f8f961f824c0c9810b96302c6074c8583ea3212607c02d003a120c4944c0b9302182c039807900ea308c34f814101d200b400e8c0b1886089460785cb09064a9c6538bf7009e326448b81f501ee19a412886410fd613f43d88cb50a1202aa607cc0b00e601d40d64081808e03dc0404c0b80e601e403a8c230c4a32ec2d58cb893033c6c039807919220f040398079196e32446058cb9034e310c93886111301302e2de9298981319f419381031b2612a4009801924c124a603c8073181224a46534c09991e32c425b8cce925332dc2668cbc8d3f303c494807900e61a7c94e8c908d3f303c34f807900e630240d08c0a99070c5418b8c8305aa314a64cc0e901ae157436d8916991f130494a4c099252303c604869e984301d40398c21097630b2604cc8f00e612ec0d08c08991f01cc0d08c1498d3318c63084bb18d9169e2d39178981f326426a8c0f191e31a403c8de2991f24a46474dc9863202b26e1c6251e3533569518fb6993301e44948c0f1ef61a7c0d08dce992f1b6c9124c8f80f24a32607c92900f24a3434f8929097a13240d08dd892531a7c07480d7005a007449484830b32303c26184c9191e37c2607c073005a0074241859901d2035c93e8c0f191f172c2ad4c0780ea01cc1148233182d181e41988530c0d24a603c8073180e24a46ee8de1181524a64948c6983421a7a608c2f52005301e34f89639e3600b400e895f8b96120a4a9c3c10ba124a6016801d090601cc34f80790b32370c60348798fb62184303469f81d2035c016801d10f224a434f895312be120c2f7855a92bf01e4039895f1922134c7bd495f898e12e464749538d3e21e403c80731b92325c7c38c99097a3dfa34fc879005a) (ReplayFast.packedGroup 6 0x229a459c08f012622ca623c0910126383a618c02500b639e428049a181b603744c4c30b007213f2459c9a111661b6c76b898892f31b6c3bf8091012a023c4bc8d191a6e0f7c617c91d02220b824bcc10905c124e61a280f0923b02540478d711aba34ac21f84211272227a483c563016e008c029805d06160ce417048fb8c6e1af2476c8b70dba02540478093063e144435e829708ca18c433648cd8aea23160b185a2914f11d445345c99186233446285c9120e1b644bc45c991f61b6446288a50efa02540478df70a22143c47685390c4e172448e8e6f114d25e60478093113e3b5c480494f8a72143a47dc8c511f6229248ec475123924e614f8900919b230c46288a5119a37dc47649378e9e0f82466c8c30efa2334499c2770c51233646288a50b922334499891d0db223ea499c8a5012a023c23a8510919b023c049894f0db2229c76b894a8b93229404a808f0b922334492491d812a023c466891891f7025404788cd123923b6047809312f21b644568ed712e5233e138922a9193076444648c5812a024c35d921d0dbe07141e648a5812a023c04988c90db21b6c49b8939114a1aec90e86bd0dbe0f3439f876d0f120c741fc835511f6474c46248c992663b6445248c5882623b2461c8c5012a023c46188c9119e23362a3850e91931b5c36d88cd1bda23223b8c76b0ee130ae20987889853161c0a84c27a0160fa2610c6410db219aa60ed09500fd3066020807c98130dec1f683e2980f3a3c0da4bf5821e02e23f1c3130fc51f5629983450d921c523c9c7d50f252f9e140924097cb01840b94be39f223e843598f2e96a311d48ad497b99a234b472149758bde167a4b1c11b022e18b24afc6a90d4e2d0a4adc4c319a924ae495904290df24ac667886f19a524ae95b929692532c6423a8b02922f1a8c3548aec90f700fc43d488d8aea1782325c757228a192c01d48898892141427645638516158a43dc0f523151a7e02884cd0cb211e21dcc3b920e1169e02090e089270a0c163443984d20fcc21e44338122049c115909c81d30dc43a140698d02496200ec0750872007403480e9098e132471940e980ea01cc61484c5185901a6034807500e6007421c80e901ae10cc249855b184d124e00e927a886701d426184c91e3638c2215c1f51a0901a600e84390d3e10ac03484c90c4a01d42198493045238d2249c0751c0110ce264862500ea3804264843300ea4a9c684443381fa010430581f50b4d01a6215807500e6007421c8b51092622e49538be517c601d4039801d085610e424986251856301c60b861f0c161a7c07b81f5185a01cc00e807500ee306c21c867d0a4a2d4461880e701ae01a460c827d250e421c60e833508660db43978c2e80d301cc00e807500ee306c21c867d0a4a30c403482d5183a302419392610b661f0485a83770fde095421083ac89274acc610442b80ea01cc00e842b24f6309a215c439003a01d426184c91c610e960238c84803b10ac016801d111a257c21c869f186222341d2842b092621ec0d3927908721a7c618888d074a10ac249887b1bba4a6243dc963034e048403b80731982319c623851f0896089443d81790fb620dc254867d199d21ee03985b51999124e21583a5111a30c40d3869f024210e4074807700e600b400e8963090613f42e5849318ce311c112887b190e0c9c0818ccd0a4a16d4940487b803a10ac016848501d213f432086d9130230c2249c439092624ac2da9270892701e403b85450a8e256c4bd849912ea1bd434d442b874a2234618869f087203a406b887b1252156c0d38bf50926222409085cb17ce245c215875b193222e2215c01d230210aa5f3c22500ee01cc6308c81195e0c9c08185b50a4a42da45cc61f0f052226090807300d2314425d888901a2033c06188b918ae32cc5f38c48996701cc6454c5780e632925f3c0e901ae10845f34c51824203a406b807700e601a46308c411902327c19382250206108445c8be784ae222e305855a911301cc25d8c49097601cc64584bb00ee01cc6368103044a04840398069064e42cc1d38ca487a70f4c800442b885635bc0a0807317ce0854445846d11112fd6953808f00e62fd425d8bfe97cb0244047809301ce01cc01592a717ca2fb41ec830892530e9449448b98fda1fa485c8867092a05e243dc3a5186210e434f892900e634a43978cb300ee01e434d8731078201cc090807700d20b541da8671117231b46588c570d02111c027827d10f6441c92d48b980e612ec45c8c509a5303a406b855c892701cc62084bb18910e961d2888d12c6124c21c84c9097a223461881a71d41124e1d28439099212f434f888d01d2035c2ad80fd005a007430585cb254e120c1128121092642e43f6825103ea35e2249c9411f91124604780951a890e9621c869f111a30c40d384931a52130c26484911b1a132426180771e2e0a5c07e80410749124607e84c909860104090807700d234e478b84911dc934e607e84c31a7244dc3d190ad1282362a1d2d17903ea010409080690f461e94856908d207605341d2838a8923023c248449389861324758449184fa124c89b849121b1124e13e808f01ea44dc3d190ad214247340bc8493019a463a668c1f503de3472446c439111a30c466884390992131c7f84cd18b6a4aaa446c439111a16b49558c309877))))) (q (q (q (ReplayFast.packedGroup 6 0x419c52aca5514b21ade31b87690f0e1b7c35b4a35947228d48a8c7691ed73dac3c3504b9cee412a8a1c05d017544fe1a6873893932724889c29f226136ae23a8dab0a220c5c5a849478bda0fbc4a3510d88be490a833c47521121b7c833850ca20f06dc6de50e18bc21d243c150d98a6603c26bacd750615295e053831e93ef27dc52b8a3721af11d4864c0a70a2107ee4fb8a37014e07ea841c371208541b69018a80a0c714ac3135059a40e1092825c4fd209314ac2998732a0870a5c1c5503d9cee13f239bc52b0a661cda81dc57d03c21782537d20314dd2a0e9018a82a0171d3c40f4ff58a5613f27f8c5390e7534ce699858c9fb711d42c74ee59dca2cea7e8c24b1f8b151430e4f9b8ace48427c4c4590a6213f249bc9370f153dee1b8856f0e853dae36f90889ed302742ce859f08a6465a7b1c6a915dd3d7e2e6859e9e93172c3144f458a7e18a278dc01d12453c6600e891a9e2f05048804f0b86e20e3a783c24308493b962dc8b289db3096c0784ec38e8a1e1a75fc149220130c661886bc9cef118473b4d75867235d2714c2931c513ac62dd8b2c9d4b11943344e99847a04d40f24e8d8e82162a744c1190ac13a1e2fb86169cef114c3344d6f882635ba522c4df148939d631980e89cdf0524723c24b03fd391631986a30cb5390e31980d386e2034a495c769093921be495886e9c6b38c424e4a4b87b61e2a522ca4b149e3ffc5224e33820e330a718c7450f05301e60381b28d0b12643424e2b88e6414a714c2850cd5389e2df85b915b138960a492029c4705242c54e138e7a16226fbc9f502922c726f6c23701e1378614b83909bbb05241c64dd58dbe1cd26e4c6310d79370e0a483909b1b1aa49174d8b8496152c30e4d89849607e26c1c54b0e512c262de8b089aeb0d1439a4d7185160d041884d6f8f1a1e2c3b687d49abb1da43c54d55825e05ca6a5c24b1581350e2df85b915b534e60a4858e9a671d041c64d2f8b7e28b2696c3751a57159c78f4d298202495a3f2c3290fc918e607b8638816b08b405a47d181261f42614c04f185110ae081842a874b03dc1d24d2182024542684cec71a65341e047910c9a0b11bc9114cd180de46fa666c0fd04a1330628d91a69967040489f4c25846630921c4c2310711072e19981ca984f1d4c613495b8a72256a657c1231ba901260248dc8991f13246474c999f363f12643c22f2495321607d8f6899030cf48ce4c0d808e3032633c0fb1ae90bee19782fa985f04148414c0b820641b24c5c51f20c5253e11a9058923b01c482548ed807e40f2245c5ed091523262f588c89113145c44448c387ea3d8a45bc04718150efe1df8e4691670fc47a448a58d463e92451c3492225207e1f59048900b1b6471143d386860f4a37fc6c7201517261a0880489231b5c103849101ba02e405b894b004a1402248c6d7040e13fc27e894b004a02ea103c9a118ae02da063c0c70dae172436c898b118622dc14f8206881b017415a4207811e024c18f88b6818f172446188a5116623b41038091011e02544518d190126353c2b18491018e03bc18683df0f1a025404786ff0a6a361c1e6867d1af9031e10388a3011e025446188a5081a253c063440d811e081c04980951146353c2b186db01223464461877f01b60c2c186828507be34dc1b48c2e818f023c04a8d83018e35f40498d4f1186103469b82850f7b0c2c1a283390e71103603c808f012602546a785630922024468c80c5123a36246c387390cf60ce48b8925b061a08f411f87fd0786341c6b8881f074e1032063c08f012602546a7856309221b6c46180bd0026032406280c7091a319c69b828506160ad41a280570f7a2fe46c9887298cf12342488095011e319c5fc8073123a1ef434d83cc923b1b6c048808f012a34640498d4f0efe02343968803068a0f7c07882371239319e05e80c9018e025404784c31ed61e4a451c8c30b9222cc45288a311d9314627f84fd0aea114c2d1491989fe13f401c845f1c260c3a451c8c3114a02540478c51129e081c2e4808f012635546a888a3004a246427e48a3840e023c0498d510b92355445189198a6614c46a6891917da351c16d8738923302f400184c318ce01fa451c08f0126354436d88c309fa00e42298459056a352c6a68d2f096e246414f88a298cf02f400980c9011e024c3d187ad105a213425190830b6a16a46908cff031e354a62bc023004a0c2c07784fc98a3230c2e485631166315c077834509fa11646284c578ac60c2c01c84fd0a6614c4628c09501261a6c47d83cc92f31df43c3878d0e9a0f7c2f049078d021e4a103c8c30b9222cc452820711da241c087877d021618ac08688b3012a024c36d89791e8a3d0474486111bda25ca4bcc0db0ac60c2c186828512f130c639e85da920f229405b8053017207b405e8003018a024404a808f0126241c7a28e5118f2080c74491790f521fbc12886110a1d122e0ec85e2840f230c2e488b3114a1df461880dd021e13fc27e8039004a114c22f85e1134202ec10385a311da230c05d86db056a122a618c8b3114a1df48ec80b9016e008c012805d186213f4077852b0616122c476494b8efe1df44a3c1d9114f17843aa83e6891722943be809101261b6c24588a71c8a3b0c75f82030c5639d4308897308ea251a453c8a7123211b44a548a7853e) (q (ReplayFast.packedGroup 6 0x2852956d00d222e2bda955cb4d06aa287a953ca7b14f229c454485f7202d298e19c830a93f70fbc2f98a630b46050490789fb1aba41b24fdc3f90826480c4fd4a7f8c8618fc818871494c743843a6929b0ea20fe41f785f3241e28144fdca7f13f6454c53152a3968228648a98ab6a543104c82ed05d07ca0d143c4529d88c600ea847c14f211e094294dc4130f15483e3ad920ea52f2d3446c8b04a52b114c27e52918eb60e043228756a51f2d0457e8ae5221f139c887504b8be6412a946c2cb20e14a262de8616a50309b421f504982c6412293fc1b707c549f63a685910edd49ee0db900c94ab29541c552798aca1672938c69d0d32480629a9038a377410c3375121836e176a825c5cd03bd2c561aa8b149bcf0dc46b7c38f063e027c9004afb86e22ae61c684290282090c10c4a7d8dbe1c92522ce290615289e1aa8a82940b44c414b866c93d71524053850e93cb0d5439249cb8c7e19b2325c76d0c95270e2a48948936f0c641c8493588a61402248c3eb1ade4482016c491005a24d44db89fd005a29124dbc02d0a0227f48a884ff125641620fdd11314f9077e0b185a4805b12442f581df0aea00b42f041df8922077c0fd89a18b9a0ef20fdc4910bd6077c2ba85e1036e23244fe84df2096268451389c3149e092c0fd49a18bd615d42f081b713ca26844f589b7053e44c44e549a195f617ac2ba8ab91342281414f838f0e7e197c2e68de695f736244d0c1410b9a3a6a0efc49115f617ac2ba85e103be268257dc491119227f42f585750bc206dc58289f3157e2cfc8ef8a1e93cb2bec4f291bb142d462e2a2901ca07b14ac81e5059968a36ce50f9113151127f64fe918b1b6527f66d984910eba17ac4fe4db3892241646d989358bde315c49a4db3a0b236cc5268a3914a6492e9068a469b67416428084ff093a1d3c22f803909221d7426f8db30be60fbc3c186db248606dc9258635147a495c2ed8fff0e8249645094db38a0213fc01b85330a5603b40f280391b65496614f91a6a4af29ec8898a14a4972ccc59d8fff165136ce6d99242918b17cc462524387ce0f8c1a1830aa483135c26884c51f6d469e1c791a70cbd416624885750bd617840ef905913431d744d09232a44b050490149a18826268282cd04b20b1481e32282a90cd5412e36d904aa0b3489424888c90aea17ac2f0920720b227744dc829f22b611bc4ec5059a44a137c82c8aa9140e029c288846f1549416624885750bd61784016922509be416450c8afd014e14442378ae4a0b3092c82c9088a44b124446485750bd6178450d8abb13da06dc0168b0123be2cea903c9f9138a28a40db802d1472294c8efc0a71b7946fe2f585750b3a3a6c229806309093da6299878c805b46fc27e8039005a00942e58f68a37f14ac49a51bb814e14440fe91a788ca05042d1519d8b6e167a8a8c6db1ced276e36d87328923124427f892b22a2276a89fc74f0d39276e4ed8aab092213fc299878d07f214cc295913f0845465e2b78b0a980b11bc32d49db8922462c4ed849109fe12743a78501007203bc18584df180a1dfc1f381b71b3e2cda8c5c92b09fd4546248841322a21e328c1c7810be207941f351698ad236ae2b38b2093b7276c6d551518a6613fa4edc4910db6276a6d5c49109be13fc28080ef093a24ac01c874f180a1dfc18583e7036e45446cf8daaa2a3367c5994c058922301286bc5b70b114126134821e9b572be46d58a149d5f09ac9154e359d5e0e2a62bc52b09fd301682484fe94db01942434a5586de0f8251ac1f30a21276e73b90490a0525e61b783e68d6f1d3c3a986968923137c35b87770efa1b6c24889fd163629044ed8b16929716d467b44918d6e1b6c3be877709be27f448c849113e62c145a290d7143d124635b89190efa1ddc4fe8491146a1b6c26f89ed1b56277248cc77d129624642998978946b221426f89b9143a252c17488fa934330143bf809d0f1a24dc2998705134203c24fec7691aba24ac3c384fd247e117c2f083dd0ead12460f686b70db61244063877f0efa137c51a814913fa315c95c8a6c93fb05244fe90890dbe1e1c3b49066946b221436d8e3514aa36ac51a5121882624da71ac8850db638d44fc4c57814e052481d84df12c206dc28781ff0bc2229c111810508be0ba42b18c5709fa23ec18e831f02e614549438ce2a23f077c20d85e121c31d343c5506782923a369018a009c6b1da43c386df2112295258ac429064207d41c84b1386ce10ea541c24b085129d6890873a94df26048384a69852e19aa51fc5dd0ead28f654091131431283e1f781d921c127fe746838e93ef3eb459449ef848610a24f4c6a5245d26f61b4918293671da43c346b7a09626cc4de86b7141e29d48898b148d6f137c35b89dba1121b7c3c3876914ee444c50849c9853e0e2a35bc88509be2c4c35b8b16937b412c4d984df147e28f48a88a40936727fc44289f7137a26cc4ed89b713de27ac23a829f223d26ce26f89ff110a27a483389c9136527a64f486b713d926fe2c1838c937b27fc26f89bd1386419c4df49ff8bda0fbc4a38e35123127de4fb8a690292137c5418a6f2406435c4ff4a6993ee137c0a48a6920ce422436f87870ed245869018a7094d3052453689fd014e1444236920314d127f690189fc94db480c53649f789be27dc26f8885146a) (ReplayFast.packedGroup 6 0x38361a2878c9c071db43c44dff8766236a6fdc37b11870ed44614df98762230a6e2c2af0cd932a6846882e98633a944694afb9a862ae602f821c954f15243924a7f8e9e41c2515c4e7243926fe1aa872281cf4994073497986a60d3c3e0430386720f82103ca691ff1039e0738303137e25e451c8a4114a6297c2a48d2f040d25e618181d907de25e4502c41314fd25e60738303137e0fbc0ec8a2b0bda2a9c55c8a0512f22aa455685490b72081a4bcc3ef0606076451580e7137e2a9c2f68ab9140a2bec2a482070b72284c4bc8a78840f07642f683ef0c3a090c10d88a7040e178a57dca0b12f229c2502ca8b165e16e42b3858908ca281255cca1115562c744bc8a76954f0c0c4df81d90bda0fbc50c8ab716820d5457d8a80937f17b41f7920e92f30dc41aa8ab892db11b4829495188ca234a492cca9029924864df8f1e92370a1453148fb8c6e23ec3a182e912f117ee36d8dca8adb1b6c33843038606039c48a8a39145a29048848a4c8ad72a9c2ed44e3877610e2234c5bf21fd0c0e0738951060611a456f8a7b166e25b44b78a1515f216fc23685450b12163c829861d0c2a14342b5856d029608a427186091862216a234c0e703da246c32585690786162c4698145029611b42348a6b124a24845048aef202e40342fd81c70fc230c63cc82992261246e2b48b05159229c42df837111a63c7c2328b030c7e2812181cafd15ca2cfc48d846d110a0c0a4a8c0e7162229dc5868ad516362544508895515ea0dc42a284e70a1a143c2388467071a0e2c14c83171862048c6548cae9a8708648cf821c982f11b48298b2095c315a48064ab5804600e42414ab380b20b82557c4e718612946273850c94670ac4338491b95022cf448d9277167d28ae3a986452485246e5988569162124565168a530b7e2902466c68124c1192e4668d430c95244664483e0919b2334588490fa0721a6a486c0990062490a466cae50b762c9a325cb0b0b7a2b52073c0e7024b173491a40e7919a232423f847d0be60fbc073837b02de30fc1d082ab0c960074486891b122a24442738fff121d039e46683ef0be6232490780e708ca28ac1f78a2f036e049452e924b149928c604f8512945729245198a4f14a2443c5154a2f8be6058c80a91d9043904965188a2f0ade0492466d04b11992a8e29989b2919b0fbc466837b02de0abc1d048cd8be623340738aa314a52a9e0db900a954729745268a37a49628e24fdc6370dc21ae2331ca49146640345274125946e28c488b900d145d039e46489fb08fe11f41f785f3241e1d6c09287690f06198c91a927d0eae16649488383187e40c432580e71365247e1f183e5013632223a0c09901360f92073c0e724c61c52092c12507de17cc90789fb08ca058c48f874115622afc56082951551247e1f7841304d2087c21f810d23b11d065598aaf154e2ad48878aa2824b27ec23f847d0be604943b488db246a49f42cc9291034e3712325c3ef191200ec226c1d524850c0e9478b30824b0fbc2f98163187e483c4fd847d08fe1194570830319124ac40db81d5007604942cf85650e9a0fbc9078bfd25550c0e78c801d1222243448f829589ce21b2092c29513f616442db83ef0be6483c2ac8ae102c630fc23e850108fe1d6c01580350702192c1f183e1096206dc0e8909305d2158c1818125182e113413380f10a6e1b7c35c873d0c6e4ab459a444d87de087c04f844d063a10841aa8617167217dc597444d942a445c50941258b6e305c78381630be616040f6821f23b203cc21184252556091439e87410d7a1ae41c6838b012a1134291832b024a01340a787c710ce47340368e0c852b27ec2f9816308fe11f46fc8381052a0f7c9584df987de30fc6e2826723b208740ea8f1b007537161f78c3f043e08648ec81d501ae00ea14ac41b08320fe44fd859107de17cc907855915c2058c61f847d0a0211fc232875b005600d41c086452522192c95887610f0a12c40db87830a6e199c498829504ce0adc10f809f25561d041d58a71151629ac2a38512982f4a5c59b85f716592b861f785f302c630fc90789fb08fe11f43ad9299167e4a7c64483e307c207440ea909305d200ec1818ae10b3e3b343a680f10f1e1b7c3888c1695c30fbc2f98163187e4a64644859125422a04570920299130e041c1803a987f026404b821c95c32cfc54092990a0215641f783e307c202640e881d521260ba42b1803b0c960c0c14284b115c2099c07885370dbe305e35c863716792b8620084030ab211940f6821f23b2043408480dd01e61c546448ae1187e3a0a570c3a71b8a37fc6fd8c1709862b8261fce81187e39f46fc8e7f0b6a048404a90f49b8b0e9c6fd86811c0532262108c891b8a385c1d38eeca543107c951529f87de17cc907841f07f24a8a766c267043e04240d64c898842089c766929f19113716290822904a21fa442b928f0c0927ee46489fa94ff0f941f1809b0e9e4a824fdc3ef0be6483c3ad92af0b4605040ad816d13f61da46ae89b32522106453f8dc50ead27ee2f992af256a27ea805d00b25354ad62d18141254e0e32959c41308794a9e3a08371254d4abe1f785f3241e1d3494d875513f6412c95881b7255d4ac60b185f307de08749219015004602da957c74d0aca1e2c1fc92ab157e4ab455852ab88464aac9568b3906aa))) (q (ReplayFast.packedGroup 6 0x2cb2961c45300754b060778308a57f04840bc52bd94ba27e222fc45f09f54ade3a8866ea56b16d44c7431f85ea0c7a958d1b124a61ce2957c57d0bda3b342f084fd03ae40c26d5c6631b562c32956c1d30bc11cde39b84fea44b48940ad83ef03aa04fc0c78218a4f31cec93c8734a557114493f52a786e6474a951c1390ead297651282f514b94a8626084db19214a5e335875307354a3e36986fb061105660ac803aa4ff0df41bf803aa4c70fd423e9262a4fb017c8c0527b941228642df8a10a4f314bc2ad526d985a16d465e4e199c3216d47b0517b80de45ea931c16f243f487c1d0837d007549660b783a284b7073c0a9825b042948962f990070076056c2cf52118be21e0a10ec21f043a096c83d519782c20e8a76cc26b0c5904c609881330ead099e1338ed89d9b17b42ef40b5850202d2741c5470e5110462a28410947b15f42f0441188da16fc7e0440f881e104231dc57b09f91136849821883bf287414f8a5a805718ec7418a3d01ce17c4015878b0e9a23c2015c0e70be20fbc015875507ba28bc2ce402b81ce17c40ef859f00560804314402b8836106407385f107de490c01589310c4d077e0ef80e70be2106c226818107de165413581ad1d9a478410f510984d618ba0efc0e70be2077a741c0e70b9618ea740c451096124c62aa85571261379e3528b4a947b28f431d4b5189ce2bda51ec3ef01ce1d742f88a3c949f28341cd463b8c76293c5a8490d88ea24325a8c37b0eaa386c9478b5124ae15a46f392111415379e4698475252d2d4651c8e811499293e073874f149d1a163708684949f173c3b74a3d8dba1e0a51bca21053e297a4f7cb2d1f362c1249ec35513dd23ee1f7841b03a20f8a464c4190e0a1e2231dc4eb11921da431d86630ed21db43b083ef127a23ec74088d3121b11cc56448fb95ea2c64273900d036e23ea31dc7690c762c347cd8b20919328dc464890d14223a04505490d946e2324331893d0c6a24341c38a3d1d024a8251ec6631616457c53b493d96364844582490d946e232427580e707de24342f88a3d1d0228e449e875f0f063a0c36e81d1123128f63318a4115ea1d7c93d8e82946f13ac4648b0d24fa2c8248cc5f112ee1e1a464c0e70e47173c91a46638ad2465a31dc76915f1185e35186e10e4513ae07385f10916246450741fb8be6167a073c1fb01ce13ac9328b3a89d707ec93280e709d62d122fec6370d7113ae07381fb24ca0fbc2fe80e703f64994594866301ce07ec9328a1b09d62964464874f1666264c2b791170c2e06dc31d466383f649940738a1b09d623245998a5907de198c5944a17a44a2a12331c56f222e185c93f44eb86f6379a0fdca370cc60dec2758a4f03f6285a275d265146e198c1bd8a530eaa13ac2f98a1906de2d4251bca37147a499450f84eb0be6198c3aa8d6e9ef7499452e4df98eaa386a5a8c63524b128f69328a370c6a28f45008a130ece23247bd8a14919323242754a3d946e13ac2f986350cc60dbc3aa9258946f13ac331837b24ca28dc6fc4663a4ca2d4451e8662a0bb0a7c32e4a4983b20f8a521c46524f1198e5a884eb118623245218a490ade4ac40db86629bcf0fbc275816f076a0e726d9d1c3222d35be14f83910716050439f91090b452d4682e9265118628dc5a881b71add2d462e98db31bce0a7c509856f16a136ce39e86351b662cb26f3c5d32262498a6b7d2651186417451b84eb0be60fbc1f382e91bce18d46b7829f14023bb45094de7943e379c5444d6f946e174c27585f324ca35bc8988a009adf0fbc9538d6e946f499451b8a5ca0bb230c82e84eb24ca232492b505d89d649946fcc8c91499283615382ad007526361dd8cc891cf0dec6fc463d8756108c15b926c89d7283493280e707de2cec58b84eb0bfb28140db81d91666445c59444eb81ce49944738a591676286c5a285fd166615a430b8abb132226344c98a8506e244c478f838d053a0a645a181450eda0a3c5a3835522a610a42008403049a18ec0db84eb1b3d18ee1f7905c8c2f2aec1fc8a8522a60dc45a38f1f110a2d0a2fecabb132226341f781d90bda2ca454285b90ace3eb48af81410296051431d863d04321e6412184250c2e10a420084030bfa0d4c3df48e781ce499459d83ef11ce2ccc594837b1f5a445c0a081b7209a0e82473c37b07de07648268b2911ce0e82950ca39252f444c53850f590721eba391d1ff0e460c4c87a526b8dbe1e3a925c6df0d7136ce5a88635222e2cda5a8d15f249528366fd8b51141a499459f8b2714a62a042b3863522bd2d4694b8dfb24ca4a846d992651bf64a5c950863516a20a7c509926b14012d46932929716a244c453852a1948e4a7e69785670b124a6623a8a38a52f37ec932928f9422290414f913114ed49f67cd8af8a4c729e4925d11714f52b1e23a8473158d29ce174831a94771f044298600889b0fbc01a844c941b28ec506911314e5379e14f8de6a2bf0dc48af51cd853e22928e1c1b70431412e2dc8f9a9ebf17cc825927d1ebd467e2a4861ca21f0fe48a9510988ca197a6b7c29f1add3d7e0b18f5e89d713a4275909ca1eb18d435c50158b72414278cc07923853c1e3528fa49ddb0dc42b7915e9d4b0edc46d4e83a4860f9c01a80390afe4742740c47511a539fe23a922c9cfb119493a4e1781da156a073cdfb01cd) (q (ReplayFast.packedGroup 6 0xb3c45e8bf918021acc5f6cbed189a0c646384c019802323418c8c5897f3027404b809b17f23ae463c4cbb8eda191c9c34cb5813a026465a8c3727a249944c993d30efa3d744d28cbb12e238ec9ea8956a7af0f1465053d3813230dc04e93d2a7ab24fc9eb93d4a7a34f44932809717ee027465a89930d4626a469289a527ae329c9ecc509127d4f5e019801f127e12242738e3b12e14f5623a8ca6a7a7178c65d8970a7a3267c1e08c90870b00e401b8384a79f026c04e82bca79b043405953c596be4f145ec5299a53229029d9c4c3099e4eca9e5c2770ba14f263bb873aa78f14cc2ef53b3a7662f4a9e2c4c317a54f0e08080ff175d4f0639f838aa77f20b442753bd810645fe8bf9324a777043c9dcc52b0ab94ede0838358a76b09c431453b3979601949cd53b189a62f2a9d7c75d0eb612029d6c4c7275712045e0455f8c16157a62ac0fb264a141c62a53a98eb61d643af8a59029227b2690c1011a414e9e2838d28a74b09dc4c653a395aa28b49d0c14913b14e7e1318628a73b279c0a48b10a72b155c9ca539b8eb61d748b55399852e43aa97ac7590eba1d7c5238b0b02924bd44f0539786c21c1439a52f58eb216dc3bc875d0c9609ac31447018e024bd29cac2750c5d4e4e77e8e1f074e3de2805c23720154e462098d5ca71f191c38386cea71b04c401d538b8e0e191c3b68698a713104c21d48dd8dbe23729c3c7070d2d47ce01191f2a70b03fc89b538380b602ea342c6a70d0944f689e9136a7031d742f58782a11f172c2d24feb824208948474d118bd217c40f24a3f947e0f9a43acfeb10ea3442099c12f026617829bfc5f30b454df637a87fea6f7026c1a292f49fd707d46884d0d83ea07bc6864fd59ee619f477742bf86660afa78ac67d26ad3c4e364830a9e0b402418592cb100a0ad2483c527120d38f607a807e9c7314b42594dada5e21e2a5c1c627023218a25b2cb651e263f4c3408fea96cb2d9478286791e292d9633e867b1fa92d8e5b28b8303ea2d8a5b2c1f303de2d9268acd1503e607bc6934d159a2a07d471e4d9d9b3a33ba6d0ccf51b4207c46d64d9d9b5207c46ce4d119a4607bc688487583e638e2409c0f703ea22dc43a825884ab09543f78812a6f3049c0bc5377824e07228e8c3f3043537d68e88308997732ec2ea8cb49b2b36546fa85b51bc54dd68e89008a27b44f41ac53738896147c252537181b203b42ae4f498bde3d229b7c52b25294db612193678bde4d9a9b5ca09014e2b229b4c1e326bb00849ae53678b9618ba9b2c0930122343a9b1d09f0fd54d8633293448a7b09fc189853ca6bf339c670914f19c94d7601b8484a6b700e401b838522894d662f782431e9120ae41587b8a6af364c25293558026006484353538db638b2990c6d926414d4629486f28ae342e43cc8571257d4d3e2f485e0a0c7418c2ef534d82d20e8a7f0c0ff1fc201fa9a5c34909254646032919105694d2613483f313194d1e28b854ea68b019415a53438dae38b29a0d27f007605541ce533f855e18fc1cd933d8efe19aa42cc7510bc1180630081c9213e216299dc4f90bbd4ce61f583e5087e08dc97a50f986ce43e214ec29d21d54cde0328d529d730ba418b8eb8a66b175472553338d0219ec7c55331860a039a85dc2370132046485d532f846e078a057c44b0a3e01c404a822b0f8a448c42090cd0f6213b488a81bf015d4cb622480510f3941fe035907ea657010409181ef01fa0724970807ea65308cc2d592bea4bb149492e532781360d0407853258a3e112c25153238246088c0e44293861a0c2414986cc999b183c1148ccca36708cc8d953218c821b3a98fc6f70e694c762fb931b8a92186298cc6f70d9d22362f5888ca62f1d3470d5315852e0b82989c1d907de0f8a478c5f311e14c4636484fca61f06fc88b530d897a3f0a985c5f320ad4c261dd81b2a60f3bcc2da8efaa60b1bdc402442b808e10aa8cbc3f5232d28ce36d8a32809303e40244c0d81ee303251ec5ed14794b2e1f692ca9dc717ac77144e1812a1382859c06d216540fe17b903ea29b089495f4d21899e011403f48779a42130c81a8877002e00148a6498f8122263a981c6f509f94c0676480e6936f26dc21452ff8bd218aa97ec7690f0e0d2c6ae52fb8eda1c4c3c452f9a5f20f0454452f99f622a2297bc06309054bd608c90f0a5e7172c4ba442786aa109a4a6c70312994bc620b841501e124ce2e58932a5670fac95946a18d9e172435052ef813202742f252a599324a92976c3fb08454bae3a6874f027d4ba6321847d0cd11f9607c87e4a5cf19c4335864309054b9636d847f14654b8e0d381a505c54b8684f87a4a5bf1a443ab52dd87e609c43fd52db8342067c172522599124892931c47f24c54b662f98163187d48962f99007244a00ea96bc23720f54b5611d821483ab00ec0ea891ea58709ac7a44f279daa35b418b8f2e9d97159c5234ec987de4842760c31308453af604c809b07cd3ae669b8ec9062a3af26afc6db0cd534266848f211a920c6475c4d53813a4b0a69dcd3b1e4e357c18b8eca9a7734ec18983191aa534ee69d83151d8128f60eb8a3ca5a70ce418652d186720cfc36752cf86720c2270bc0d91c2d4b360328668990b012c642430f850a0c3a965c37b07394b2617a831aa58f08fc83d52c585ea383a5a8cb2116a2) (ReplayFast.packedGroup 6 0xb9a44dc16f113522761f58a0491370fd42f98c3e863f029c18f487d830206aa43dc09d013602641f283e90f021d542f2444f837e342a219c2f5013a025c04d8099014e353c68784e7037e23d217bc97b1b410bce2fb861485e31d4436940a3862e0c546d84027804e038c0199038804f028c10780271d4a242a107cc590141009e05182f31d4a0ed447580e101be028c62c841f083a0bc401882c723c6009c03d809d05c60b941078297055e0d344c988bd0c660c849ec865e85e7028c1788ea5133d0bc60518ea50ce6028c62c8027012e026c47c88eb05e2028445e8c6512160fec17b89a505ea0bcc6a442f7813a026c92842f3807e03d404e809b1e66311479842f1804e028c62c91e311d623e403580e101aa027404b809b0132028445e8c6512160fec37e89a906da0d5472b8f211eaa356c7ab8e1505e20bb428f844b01ea00fc21942ef8c6e1b8417a86b881470bcc01392650146242c17789a905ee26a404d809907f20fa445e874f0f121b7c4f284db124d0bce93280a312160bbc4d488eb01c2037c47c841d07f6113c83b83fb013221f41798e56889f009c93280a3121623ac47c83fb01c2037c20e82ef1352235c227887b10fb0d5445e487b812e026c79091311ab63b1c43d444f92160fec83b42efa4ca235c051890b05de23e447588bd20060bd44d293cf2226264a179c8d7037e25c471d8e2512ad0bbe0139265113622f4051890b013a025c04d889d0f020fbc44c88a11d6a269443e9205127e25c405384e71ace353c6be82cf05aa0bbc1798d451a6e010c22748a1917a038404e8097013600c404c83f907d21d541478eb525de267c16389a512e224fc05384e71afa19f46a2489b804e499445880a3114222f41f788990f02027404b809b01323ad42f1889b13492286475890b01c2037c47c841d07f6235c45088bc91634994051890b11d6235c07080df117a227447c841d07f622868418c60913b009c932809b013a028c04c83e51d6a26941fc890b012e22f443e91e7240a226444dc93f12e2029c2738d7d0992249a43ec98501ce41a444c463d899233520dec8b90e7506e60dc81bd213902be33e8cbe804f2fe401380af0c7a21f407080d506da17ec1648c9290fb104c600463d8142038406f841d01c20354147836c815f009c5fc93cf01c2025c04d8031058e21f4051863d18ca2fa416a88b1015e239447983171136227462f88a091e7314c33e8c4a91cb31dc33e8c5a9163319404d88f311ca24144cb88b105ea0fec63a463d97f20354070802701460db436d887d0136026431e8d0907d21d3c3a98a6e8c7b49945fc8027014631645f482d507f221f4475899f11ae242c3b283710c792fa65fc802710fa038401882c711b6267c62e867d192121f616b82db069a038406a80a306da1b6c33587530e9621f483880e101be107401882c711d6242c47c899f07f63f5243ec09b01320fa41fc88db0846242a051cc6b18f1009e01380a310fa319462c926501c200c416388eb11ae22f484180970136026416f8927035206740d18d3b042a131444c88ab9c7e367243ec0270146319462c80e100620b1c170829724ca0be660d88ea815f2fdc33e8bea8147009c5fc80a31926319417c8c650826242c45088db059602ba17cc63f0136026416682d30cd61dfc1f38a7f0826242a051cbf90c7e009c1fc876d0d2e1a7437e80a305a6236c4d482f7a2a622f2051cbf9004e038406f841f0c7e1db434b86fd0d3a107462c83f90136026405188db18660b2c3bf83e706de02bc455889b0ece18f2057c09701362fb40578be906262fba057c315062e313a051c097013623ac46b89a9117a0d546388bef062e44c2013cbf9279e027404b808d0136026463c802724ca21f447589a51216342461391e311f230dc1fd8c3518ea2fcc6518c7f183e0bdc17a82f901f2147c225822b024e02bc3e0909d09ce429405181c8984f4f3c04b809b01320f94613877f117a372c1658c7317e20c5463e4d0997f2242c47580e1013600c404c899f058e317c47c8c5907d20f9446b87530efe32d6841866a98bf30dc1fd867d18bd30de04d809918ee4f5c61b4c338c7e1dac34e928d1b95009e619802698c3025c04d8d08923f0b643354027a79e269447580e1004e00cc00f809b0062026463c890b117a318416382cd1b9617ec3bf89a9123e0d5447c83fb05ea3c82630cc7911d631844cf8c938c7e1db434e4c619216026c04c8c9318c20fec47c83e907ca32763a9933c99270a5c1578c1ba262235a5fccc1b17f1318604b809b1faa0b646304c6b88260282632c0e101be319260dcc331326038406f809b0132306c4cf89270d5226a4147876d0dfa1a5c34d875305a21cd43bf83e718cb028420e4c619a1222f2613c69b013602641f48c27227d30ce91a81a911b51966670865919d9306e352892697f32fe465a8c1b0cfa49944cf4c1b805e037c0708031058e30cc0c08c1a9867038401882c718d60264619822b013a3194225851f0066007c2da85d50c12216c86584a3097612146304c8d83e2094263cc0a11803026c04c83eb07c92fe665d8bf911b6269404e809b18e6324c60086b3193930065fc88db1802264a62cc09b01320fb47494bf987822fe2626c91d22fa321a5fcccbb132626945fc8c018dfa26a4354892697f3025c04d869b0596)))) (q (q (ReplayFast.packedGroup 6 0x148c65f8cee9fab16d425340e59faa08ec0728cdea453205c5f04fd5902e3f540488cdd046e48a466f4fd597c233ac19b922919be08dc66e8cf70a524f5c0218ce105923f5407f8ce6a7af33dc294833700da088485480ff27ab4f4c6735229a27a33e2072c81719ee14a411f8cdd012208840768be101fa0394914513da7a644f280cd01919b944f69ea8cfb01d631166738be119d6108419480fd19263384021913d06263394145880b05fe0c2c67786730d92311467853d597c203f467593d319ce1c6c60588111926437c89b8ce0a7a70b3c67453d18e360d727eac09104423f548995229a56a4f4467740e581da03640728331066e0cac6728ceb19ce48a412082cf03554f460489133008a4e1e8fb8ceca52701ac19a867b24c3421c687c867000e4a4a160c079004e03c48748347067a33946718ce701260a0416080ff1a1e49829a3c3350a2a1bc2923d3470d26491a9a3c03924a6491e4a58ceea1bb132406880c10646112c86e8673058e124c01a8ce1008601fc3d1882d09464e1c8e2c241030143760608c451fab010c9464e338a92095c20084229bcb045c7744cb38a2e11242774c7985a23794673481785a633a23cfc4d5237a114467642c1804e19f433d8cef238a33ea0bec23100da0e9c0be87bf21ba438c00a82c082fb003c008817c8cb30b0484c924686b71c7471942a581261a4c677807119f203cc06e80d901b603541528be1022a04448eb8cf319be339c28c871f064a0c4c840835b102e21347ea8c1f19e90a9613f82970d2633bc67c867301e6037402184c900fe31143d187a519e2439c63c879f19ce0c4c86082a50d624a5432c4c79823633cc63c85190a3a33bc3498cfa98f3045c66f811b19e603cc06c80430ce6024c5b0934719de32cc63c833119f61a2c34892a3270f252c66d52a3830204dc9514c7980d642ac4338c7919b54d1e08d8cf301ba010c67c84db1d2619cc14b87a30f56428442e934719c61a4c67d8cf909b61c6435591f70cb14d1e13f832d231d4cf66788edd19dd4bbe2da8eb89e4308cc1148cdb19be062c7908be0a57720b440582ff19de19cc25392ad899233e2812c51b2049434e8698ce8a51b33a41658ce098e71ac4188417b80e61fe43fe90cd0f3e40d40bd8179074e001409390db19d233ac04c82d9047e43a467080f119ca0cf46398ce6a4a3342c6704835906620d481a908b02f200548c751d780e6044c078517d844e0ca4433517581260cbc3df418d831a33a28b9c327065a339c8ba8ce4a2cb061c40d513f88b2206a868d14521a13f56112819319b53d761f787fa9eaf130467c4f5599b63cce0c98cf49e6319f467c4f219ba6339c083804300fe1e8c4168c9119f614cc67b8cf1264a16d42d48cdb031e33d2763c11122822f846e980431d253ae60c08cda9d6b149467b4e93820201fa72bc1a319d138fe6738e1585b633a2703c1070e3e154a6f2c6af19f1374e26184bf17c2069467a4989868a14cc36489889b630c4c1ad4da18cf2112c359898b22e620f42da85a92196336c67a90af0992064c5f046eb87b603741e98343209a0db4358870d0e2e1bac67d4d9d81264aea6cbcce520fa33726bec6810a4e432c87184a5003300640344d5b99ea35260d48ce89a8b4dbc6764d3b804e33e2687c67b138220044118d3b0d66343c6784d3b8e3619ec19386ea8ddb1c6c33d83271a6e024c048801119ca33748c783df0686200418688230d621bb269bc32700de421c881928704f60a0442f8ce119ca1bb41e9902d20121ac41ed92429a1f08840678d010a72343c8a08cdf045233da687c53100f21c6c33d832721d233944e0880110461bb43588f889a170b646744d018e3619ec0678221064e33cc3578cef00f214c422c8d0919d634048748ce51382200441186ed0d6213f2684c23519ed212e42f884a9a0333cc3578cef0a6201e41a6871b064e0adc6808cdd044608ac66f8cdb022206341724d018cf6033c67b82330452336c66f81351a02469467289c11002208c3784d0181b6009c1334409800600442044cfd812a145c8b74cd58a2e32fe2478cf0994744ec5f04c7da2ca336a434cc7d19d11abe38e832b0cf2146435788690de11abe38e86790982218c3574c9199ce0cac08384c3120e338c6488c93859633a2648cce719f219e4261871d020e3384021807f0f5621743574c7f99d206440ca8be1098e33d263ecc79031a337a63cc2232126337263bc06919dd31d60c88ce898e709fc18982a321e6445212ac421044e0952638c49d01e131ae6358cad09863f02635c4b7097a332a630c37523a5317e43a8d9698b7124c1734c5381fa093a627cc4f062e0c4c6804c4f99fa0c547034c4b9556274c0a48a28986f0fdc3c14c358bda4ab2619d1591ba5309e6138de50a1233ca613c50b0a0a33c25eac10123ae2f52494c9291685307e28c8613097e154a60dcbdf17a61a045d04bf78eb61d745fb4bf980c605ca5fbc45309112f5628293469747040426c91d70aa52e7e5cf867b0cfa2f525cfcba30cf22e7a2a7d1110a9d2fce02f939a97df4f1426084db16b51bbe19886ee97db005c2514beb84c618b25f4c75707b61b4a537c46f2039281625e8ea0932f04ec0f1497b941a0e7a482c4c3096e32c247ac4cd1fad23ce754848091cb18dc8f548b18bf60b1c17048a186ce) (q (ReplayFast.packedGroup 6 0x339484f883b190e31ce27883c318e51e6e5b0868b102e2f8467d85270ce602443cd4c7996c204e409b8035058e1a2c67d8029005e003c0788f1317c231e408a8cf29e2700bc014800f01e203cc5b08139026e00d4163868b19f6149c339813519ba024415287e70f374ab43cd47e7845e33da152c323054a3c4c67d80350fce1c1c1634f5599e604545f084c922753c4e78987e6854b1f9c1528cfb1e270cac9ea42a58fce0c8c01a82c70e221f9c1918029005e00d400780f11e260c44672832519ce3d54152928c9eab0da438a4f13805e0c8c01487e7006e008401a8b6119123c4c163868b8d164b7a789c03707861f9c191811f006a04e42be813d19b6140c66e8cf1058e19cc3498cef189a33da3f3c323006a338c1968ce5061633dc671832d19ca0cd467d86c919e21ac41998ceb1e260f7c66e83c301a2047c01b85d5190e1f9c42084f1089648046774f1399c60ccc675832d19ca00d48044eb9866a33ec007852f22e538563c286c70ead356e3c3874b0d993526119822919b633060c68cde904708a481248018cf60cd48c7880110464d1a65fc035001e3ae43398cbf0586338a65fcc7510ee09ec018800f066a32fc049809519ca33c419c82850a6233848eb8be1231e42843d19136997f0cd428e887704f6421a63ac23319ed196619a85b50d02196260ec6730d2621cc6774ad7859233824c7c51d066e1efa34fc3271cae337c0818535044a01bc4c78673237a3b74222845119e233dc67691c122b2209434f8cf8931f0c9c081827d231e422c67b851b248a1f6e04a8cbe88bb338c13e8cef00d21ff44009035106e117467b85a90b6a3d5222ec5270d0212a4253801719ee250466d819319ea131467c41cb867e43c20c8c6df091a1a6a004c801214220dc3d184a50012020a0bec093062642020bdc19119b5039663a8cda801f33dc0bd8cf3001e2f8472b8cdf0c22146c43b80e519c601bc110817d19b6090411e8ceb19ba0ccc04887c10fde38520bec17b19e6146c0be8cef01da072c11f8ceb08ba30720e5c00f17c2039467181cb064e38fa0e5ccdd02f633cc28d800f17c221dc4c785ab1ab5003e007817b19e605f467780ed099e4e1a007c17b19e6003c28b8cf102fa05e62478cee801f05ec6798221039633ac120823f19b6436c67b800f19ea16ac0bc87db10c23302007c00f1a922f820e5c17b19e621dc0078be103962b5c66f80e519c601bc11083330f821fbc67b86111c2b095c2108e3e983b0394671817b19e621dc0e58221066646320e5c17d19de03b404a8cf108b240e2007c17b19e621dc0728ce303960244001800f19ba08f411f8cdb19d630742a041cb95ae337c0bd8cf310ee072c0728ce3044245bc67b8333064e184489d87a90fde108c12b4ad782f633cc43b81cb01ca338c1108e57046e08ec5f08cdd19d60244199916e90ef04040828f12839719cc0be8cef01da12ca0bec17b19e605f466d823919be041428c823d19ba024411080e519c601bc1208ceb066633dc30881cb17c2130c3e0885301da18142e985d519e241fc926804519d9072e0be8cdb0326072a3cac4b71eb5072e0bd8cf302fa336c11c8cdf19ee184467a862d097e16a456b417d929605ec67981cb19be041428c80e519c601bc110817d19d608fc66e80911c2a1e543df90cb1eae129a3cac0e519c60c9c673817b19e6072c66f8519020a21dc3ca4e1581ca3cc4671417d82f633cc0e58cdf0a3204140728ce306663cc40be41cb82f633cc28c80e519c6395c11b823b17c2337467b8ceb020216d482a417b82f6339c0e587959c2a2f820bdd3710e2e039467181cb17c233e46858ce104fa0d3416f8e5719be040c193806f044203b406c81a9032233d466d87951022302c675823f19ba33dc04885ab0f7e05ec75a8521231e33bc3ecccf10ce63b723cac0e519c60c9c07690e3231e19cc33e82bf896633ba0e5ccf901ca338c3ca80fd19be08e411b823b19b6337467583a72032072c3ec9035000e422c3d493dd0ce60afa2b0c72f0ac11e5692380e519c608849498cef0cfa13249ab833319d61e5484a913aa527123c678809501ca338c67b9247044203b49498cfb260643dc9c35303812a0394671806f044203b406c87a30f52437c85691a323821fbc668832d064e33ac673823b048208fc9ed872f19be336c66e856121b6175430581cd2006095a923c0ed01b24f5c67d8cf70a4a14846778cf108b23b74981855c8faf0c4428183c30fad48a63be873a81cb4f54072913d820603fc789ccdf1cae2f82072d229044203ac67482d305962f8467c8ce100d64f843d58cf7102a491c6758329238233c40728cdb0472337c21087e327a2339467d828b1e25039667482d3248e33ac1948be127c21eac40a8cf919ee437c03582cb19c248a48d190ad01ca44f467d8cdf046e4f8c86d835912820c4c677880b19c9491e91490ad0442090411f879519b6436c67780e502f233ec92388a2a7c7088411c82370476406466d8cdd21b633ac20083fb02f202440e685ff0f7d1e561108241047e336c86d879519ed48a63d193e124514f4619593d0a7c333e49ea80ed01fe208489d8ced09924f7e8fb8ceea7bb45e4041810109aa13246798ced203e33ba80cc239046e40629edc241047e406680c8cda8c0f16a4303925ca7b3214c41953d78a4e) (ReplayFast.packedGroup 6 0x3672345c81719c51a0e01b8515207119fe15282ff19ca024c83f45af806e12c2180cdc119ee006466d8515046614b46798877023e0a942988cf1012a42ca160d09917cd0aee9e98ce2832303bc1634139874e0aea00cc037058233ec09c883f00320b0467d834919c60d146728281054a0644798918e832300641608cfb0692338c037813519ba0d2c675834519ca0f14140833f19ce44f40c880ef01220a9408f80370ff2438c866909f0f7e0c040e6851f0d6216ba09cc019058233ec1a48ce3068a3394140833f19ce44f41a58ceb01de04d466e8139026e0a945b08673093633bc4c59125231d0b0600c82c119ce0ce419d8ce519c619fc3fc86830ce62702341c67f0ff200641608ce70676338c19c8ce5050231dc00c80ef006e46f233fc13519ba00641608ce7067a33ac19c8ce5078a0cec6718281032203bc152811f006e433484f8301039a1ac435985af8ba6140c67842c18b5e33bc1608ce3003203bc01b82c5237916be1608ce30b5e2f84035813519ba00641a38ceb227a064404882a50a4e440c40a867f0842330233fd13d27a233e22d7c13519ba00641608ce3068e33ac1a08ce5078a33ac72b8cdf084244f429e82cd19c10d7689e8681250e4942160c037058214742938cf3103633ba160d13d032201bc09a8cdd01220a943df801901de00dc81c8cef18fe35f2124c6ed19f1064609a87e719b902d600782c119f10066014802f001e1a2c671801901e2064467d835d19e216bc66f81191bca339c05a8d0119f102d60178029001e006407885af19be45040c88cfb1bca339c38e851d01e602d4675868b19c604d466e8091049234da2d7c35d19e2064467d868b0b5e20bc9c5879a8b5f04d466e822304920d74678819119f600bc014800f003203c4079868b19c601bc04882a5023e00dc01a87c12206429442f8d9d0de6339435887d684930924677835d0fb109260c88cfb005e00a4007801901e203cc3458ce3026a337415286810a4e09221aec19119f600bc014800f003203c4079868b19c604d466e82a50a460d746778681049316bc66f8223049116be0798e572282374c4838be086bb00646e0424998fe4d5a0c8c02f0052003c00c80f101e602d4675868b19c601bc09a8cdd012204e409b82a5023e00dc01a8b610f0a1d5c67b822f032233c429091c10baa1f043e2880d214a210464383c304920c446728d9d0ce61c5420e8717083e0d8c1ae8ce684931ac4323894e83231b1427e40198d16338c0c8801919ca0a0428a813519ba0244152824919de14d467b8cfb045e31e48434249901233cc3458ce30322006467282810a2a01bc09a8cdd01220a9408f824919f614cc67b8cf1045e3d5c3e087bf210e4294865867f0d06321c99283c70b5d092628a813519ba0a94124480983220064672851501ba02d4675868b19c604d466e82a5005e14b40428cef19f6092667b8681045e36720c8c68b19c604d466e813910ee1a546798cfb0a5a14ac6778cf70bce33c434085d504922f8407e8cdf031e33d42d48191163d092667d8e5719be040c673887719e614b416b845d19c1006643485150d16338c037813519ba024415287c122061efc3e290a52116432c420824919f62024298852b19de33cc34080190a2a129443984bf1e662f82404c13519ba024415285150d16338c03787c1214a1f144208249023e00d4678880906220f0c6438cf6901333c428a8091054a01bc3e288410d62201440485d519ed202628a8037004213c4224848519d9092628a811f006a14d42998cef19ee33c42ea8c87089631ca05ac68b19c601bc09a8cdd01220a9408f8035045a092434a8809214a02d428a85350a661f146778cf719e221042ea8c8708960f1442984f0816b202485282490d2a04d466e868b19c604e409b803516c202d4339849b19de262c4358ce4931708b4152811f006e0a041e28d9d1382073428f87f90ba633c486685030d620c02435c707061502d61248695026a337404882a5045a1a2c671806f006e21ac3e288411012429408f803519ee02d467885d5190e0f14672830b0d62253e278844b107d02d666e84fd00de1ac436480b519c921ae67b8525107f494c6774809806e04dc09c8249026a33741168091054a1a2c671806f0d2a1f0467b8b610a4a33bc24d92528d2b00a4017800f01e621dc078852f19e5092609a8cdd045a1a2c67182a5023e00a40178035001e33ec34a80f310ee03c4679852d0a5633bc67b8cf10d02175440485a919ea0924435883f26a2262c429c6b106163392124c87719e633dc2958cf10baa030c852885303921814124818f19bd20268e493d9129d1a5667d8809026a337404882a5045a1a2c671806f105e440c42f8cf70d2a31e633d8cf88d2b0a949a886b10d2920be2938523267920263b688088d2b04d466e822d0d16338c03782a5006a1a52404c67319f604d466e822d0d16338c0378139026e0a9401a8b610eae191c34ac30b19ca0a041e2869506021acc6788d9d0f3700dc28a84fc8d2b0244152811f101243348529123039a149c29185d319de411c678468b827204dc01a8b61058e1a2c677868d8d1a1a543ab468b96c204e409b8035058e1a2c67d8673026a33741528c79102e2f8441787e70f3520be293811f006a21dc679852b19e233dc67c844b0baa13242528da1105e))) (q (ReplayFast.packedGroup 6 0x9f4670417789921e4a061c0e517c205dc061435d804e03945f0800f027a0cfc67980f110ee136c29a853319de0d6e6789157106e1eb40bdcca301cb38fc6858cf902f633ec013807301ca33cc08a800f06b614b40788ce10d1633e438d8323227a395c66f867b04fa463c82090e3062620446728c0b068633aa0bdccf9004e01cc0728cf3022a003c1ad852d01e244f41a68e5719be0d241a2834b19c6339467584211a16338416f935f0a7a40fc1d3817a86b70394679811519f2009c72b8cdf00e6003c677835b06ba33ec29780f106920d141a58ce319ca33ac4e090e310221f8c928435d9a16338440b845c86b7045467c802700e6003c33e867919c633ec1a490f081cb1a2c0728327227a33e472b8cdf044a0d6c677851909823c521adce5719be0894193806f19f21c7c89e87db19aa440c40a8c0b19d633a437682d919f61a7c67043118a660cfc8eb42b78a3212dc8e5417d869a33ec2998cf119ee3d5c225809500e221dc28a82b705060a2c6708ce5064a3c840be91030f7e1c7c89390cb2182128c25286b50b661a1a180cce70e3e44f429a853119f633c41638283051633848958ce485a7136c0358095065614541ad907f22b200f422890308397336c1188c7c831b1904337417781fa3302061ccf719b6009c89e8ce710ee33cc007807b001240cc67784c9018600140e58fd500ee19f46714005899220cc41b90350f5a2504002808280132f8489e8ce701860cfc19d833919f6338c672867b138205dc67784c9001105de5f080fd19be063466d913d19ce0cec671833d19d60e9c19f8cfb0cf60ce467289c121421e8c3fe903510ee33cc05f8177000a020c26a8f6519d9072e00780f310ee33cc013913d19ce072c67d903301e233bc29582c1089633c2160c4c9215d0a960078077264e33943d18865004e03c48b6834919ce33ec38d85230ddd092611491c0827b046c0e54069a186338a00cc13d19de3ad400c8cf680530a0446640198052338c00c8cdb046604f467785b5054a4f4c6738ce9227a0b4c165806917c23384021807f0f5a19fc83f88370ce64a2a034c2d319f213245f040298052337c2548ce7027a33bc1888cfb0d02006466d82a519d201a407e860880d308cc2da8248805312a4673813d19de0c4467d868100d2006466d800f00520d7418083a721a633aa034c13d19de006466d811f06720cf46728ceb074e0b048d94029862233ec2548ce7027a33bc00c8cdb023e0f0c014833d19d60e9c924881d236500a609e8cef062233ec340801919b608cc2da806919ba0a94014835d10ee33cc85d8cf1106a2472188c4a919ce006466d8233027a33bc2da82a5023e0cfc34a90b700d2337401b803501260254672831119e1182616d8be0895344f41aec01919b608cc09e8cef0b6a0a947988248862314cc364831103c2140a124cd9326aa12a2034c24900d233ec00c8cdb012204f467782a5005200bc007833f0d2a0d74078811b19e6146495a8cf686bb01a467d801919b608ac048813d19de01b415285150a6614bc3e28cf119ee33cc41b8608849301a467d801919b608ac048813d19de01b41528ce7227a09243e2883706ba14cc2978cf119ee33cc304c44b0b6a3d5c251435d99ce44f400c8cdb04560a94048806d04921f144308cf7027a33bc00c8cdb0b6a08ac01b86090ba6175427d8cf0849304f475a8cee80d30924671801919b608ac09e8cef054a1a04293806906ba339c89e8683074e1bcc675435d80d204f4677824919c6006466d8339067a33946758281074e196467b4069827a33bc1248ce30d02006466d811f005200bc007806901e621dc89e830101e233cc67383a70a5633ac6748cf719e210b48ae8c4c80d304f467785270492338c00c8cdb0456024403682a52206422c35b8ce706ba01a46878be08d6f006466d824919c633a409e8cef0a4e08ac152809100da440c845868105aa496c6704683827a33bc293801919b608ac15280910492338c34090b4860304f4677801919b6047c014802f001e03cc43b80f119e614ac67b8c2519e1092601a8249060244f467385af86760b1a180c2490b5e006466d822b012204f467782a5060233ec67482d319f22f8433c91468603092401a83008b5f04f467780350a4e33ec180c349058d09260db8019027a09243418cf3036e0c041a385af0032336c1158091027a33bc03682a5005200bc007852f19f203c47aa87a31d6a219a341c1b706020d1c2d786730032336c1158091027a33bc03682a50a321f1441b8cf909823f5467b45af827a006434a8248860333e40db813d19de0064014802f001e09241a483010a2a14640788cf32282046c08a8c4519bd0c0600c813d036e09241a486950ce6006466d822b012204f467782a519d20b4c8a38be084934bac35b86970ea204fa09ec01919b601b41528b610b5e19cc341824919c61a4c67d8cf9027a3374048822b0602440c42f93d319ce1bae38d86f0860316bc1248ce3058a00a4017800f01e621dc078852d19e504f609d813d0d19092600c8cdb18ea00dc017801919b60c041d38ceb054a16bc33986830de6003c674824919ce10b420e903319e621dc0368d9d19ca41f466e8091210e440c13e885f19c21bac81c4249806e480489e86830032336c18083a719d6092467d46f3867a0d0c6738ce5227a) (q (ReplayFast.packedGroup 6 0x44a2067c44d035502d61f7875d075101a61a5919a807b0fcc21f401980323ca418b8ece80330c6418a8ec4802708fc96a4011867e1cbc1b6400fa30200947fa4009820a17e2003cae7122e2bc2002c0070022338c0028ceb06524f52002c01119c64f4c0088ce301ca2f84007800701a200140798ce7023a0cac192800919f633946778cf905fe4374339869119e21f7c3658d44802333a4003832d19ca0ccc675800501ae3ae4679832719ce038466d80e517c2003c66f80d1019a03cc216801119c2010c89b87a90f5a1fbc4268cf909b641f467b8cdd0c2230bc8978e331a510046003832705aa339a007c007000a045c673832519ca0cac67d832719c603440708cdb01ca2f840048cef001e1e8c4a592ba801f001408b8ce7001233bc003832719c63b1c9464009800e0c94672832b19f60c9c4058ce2800f001c0048cf11d6a05e2004c52119ed001e004800f000e338c009801119ce001407980e517c201ac854803d008a010c00c8cec8027024c0488ce519ba0a2c8164007801e038466d800501e603945f0806b0026107c00387a30f5201a43f78cdf044a314c433809103f9001e00280f301ca2f848bc80090006001a034c42f19d1004e00780e119b6004c63a800780d2339c0708cdb000a03cc06e80e517c201ac43387bf215245ec3d190e3000e44ec8c784990ce60afa034c00f19d210b40088013812602446cb401181c2336c002811719be089408d8cf301e603740728be100d6219c85487a3008a44ec67684c327bd003e0708cdb000a03cc0728be119d608c403493d5000a03cc0728be101c2336c675823100d2038466d8ceb046203945f0806b000a03cc00788670f4600446768013007a010c00ccce10506001406d80d701aa03945f08019058e19cc01d8d5308a233c467790c719f1004e0708cdb19d608c40728be100d60014079800f215100460728be1008a004a007cceb01c2336c0018011001e338400987a3214204e46498ce28027001407980e522f22f82007c34d01ca0a5c170800519d6003c66f91410126339417f867301ca2f84009800501e644dc3d1882d10ca307467d86eb19f1003e0728be10122337400180e119b608c400280f30032003c210807d226e07b43d181e310320f0c2054005800a00260708c7519b5001605a8cf302ee033c67780050012338c19380e517c244f40bd8ced008a133c83f8409012a1f620bdc0cf19de11440678cef2072033c677853119e20254258867302f502d60bb80cf19de01e4002800919c60c9c0728be1227a01ac007852d016a33e401380f1068a3394049817d0f7e367486f86731042407c676417d816a033c67780790a5a003c67c802701e20d2c6848cea82f705dc002800919c60c9c0728be1227a01ac93040b58012003c0028cfb016a33ac671832701ca2f8489e80190302072a05ac0cf19de14b40bb80e5016a2f820bbccf7000a00246718327227a03945f080e1039633ac0678cef00f2003c28d85290a4233cc67d8cf1069642f2070c019001e0602067c177019e03820bbc0e517c2001489e800919c60c9c798817719f10386002800919c60c9c0728be1227a03843398cf91d6a05da070c0050012338c0728be119f219f41e690c519ed0026002834d01ca2f84004834919f605ec67980e1192233ba070c009069233ec002817b19e60d1c675834119ca0c8c89e80e517c233e426d817d058a338476e80e082fb024c0358043062609fc03f87a30f56439c40a90c1222a030c1ac83ff0dc6219a0bdc009068233941a48cfb000a44f40728be119f21c6c6498ce1095e030c35886b3102233c486f936f104233b2070c283000a03945f08009068233941a48cfb01de038403b801919e21acc152882119da019401d845108ae33bc36a84c90cf20b14574400980ee003c0048cf3217a33c40be817b19dd05f60048cf300ee003c296817c82f705ec67b417d9a7603c20bdc00919e601dc67c800501ca2f84007802701e214bc67d867906563524863400980ee00141a6800f19f2009c0788009060233bc357817d058d00260728be119f2001489e8019001e05ec67786930a6233ec67b8cf10586060400482d282f719cc0728be109b6001489e86af19f614cc1ad40c3864a36c2004c23319b500166738cf905760014013800f0cf619f467d8cef067e3c62002c00900f203945f08cef099201d466d8cf70a4a00147ea400986ba33ec01380e5001e05ec67180c322e203c46728009067a024c4e08ceb21c64f5c6688cf682f705ec1ae8cfb004e03945f0800f22da0cd467784c904fa33cc2958cf108960b0441b87ad05923384021808284fb21dc13e8ad6866b145419d80270032003c8198531095633cc67b8cf1066a00f465f9030866b02540728be10676009c007903319e6136c38c887700d62d847498bd50f561eb486f8ced10ba21343558c2f0aa6194c66f860d090233d42c8868d031e336c119907f131e0cc46758ce508620f6c20e417b82f60aea13ec0e517c2132402185150032003c03f87a3105a33dc97784a682f70d7467d802701ca2f840078335018645c40788ce50012270485087a302f633bc293817682f703945f0879f02f5030e19a802701ca2f8400780ef0a2a030c0bb8cef206614c46798cf719e21c6426d8cfd100208bc11a828119ba33ac67283df22ee) (ReplayFast.packedGroup 6 0x397c0f983891ea24b3c7968317135626b44d783fb1b6e3dda1c4cdc71ad2089c14392cb02a20e7c1bf932f1cbe07cc3a787551c3a0e1c64341519b8e089c70e92cb02a23d448bb82c91e5a3bdc8b383891eed05466b4808f1c3a4b2c07c8151050a17248009009068a3bdc1918f771f3208c41d38dc71c3a048485985418a523e520a8cd691b8e089c70e828725960e1c796854103e6397c9978021006e05447968dc701f20e1c113854103e6397c14392cb265e04ec1ce8781046e387403685a71f0a30a463f82331f2930a62928f948b4f123c29d4151a1be05442d38c9482a31f2c6b48047024205442c081a51f2630a42418f7c8a830c5407c8dc7008e38740908216844f371c70e8121070e3a541128541191a35a402381f501ee053484887cb0f6602a464882271eee108c1e983151e5932469658ed3073e468418b837d1ea24b3c7964c8d850e43b40d54175850e05d22a0cdc71c3a3a5414392cb070e0e8c1ce87550e9e15046b4817580ba05d40594541844a048402381f501ee42441138c870845089e1138121029a42443e38421215a3d442a082c91ded113610a821f0bda4b1a0bac28702163a546e38109192a01040868f5101e64b2c1c381751c3a1a2472f812303de088c0a690910f9a107c21087a91eee3ff42268ef682eb042c084817503551f2602080fd22f10a1e14391e919190a1e1fa839d06fe0e8c0f692cb1b8e0e1c64a806b00820a1c70e8121029a1f1c3e687a922f2020c2d380bd01ea00747a88d6922ee0b2404b8f2d1dee32445064287a1264b2c8f180751b8e397c0918091008201ac1fa839d06fe0e8c14381ed070e05343e387c901ea03fc6b48f5100ba0b248bb803b1dee3cb4648c44523dd1f266e38387008207b472f81230f920532646cd6907ea0e743a78755074607b49658dc7070e3244646821503163872648cd692596371c1c381ed07ea0e8c1ce87550e9e323470e818b24be07aa646c2d71ea2321e09080f9008e2ee40a687c70f9642b43d980a9062a3cb42e493751dee15047bb4c7f81260c943df4c7d8efa442263cc413007931de3aa85770af228340724c75a732372a639c74d0f0d31ae0df8c1c98b7137c629c7070ffd313e11d8456988b00dc0128172984b001c7ce4c1fa09e2fe260ec3fb23d916fe23685450b7e163c30e81f50a252f9e2398d3890b31e043bf88590cdd2f8612591e497ab08fc22b4333a6ba2b1a197c333065e3b9a5b0cb411a9627d258fc2ff058e0d249904af3a47e177a56bc13723892b1e25385e4941f1df436649c1827607a24ccd2010389059e0ab81670075208611188208d6b191c35a47ab8bd61eaa3cfc1190f3d263e111932a9317041460f4905898224124bdc3f3250125de07f913a92bf17a4831485f806a217a015c65300551f9611687e4929f141465947fd8e8e1ff22b0c11b0ac11e5628c879486230274188401182360042144c28926c1252e01f8e3c927314ac76f49338b52497248ec1ef2645241e36b9318920717ac4cc435d84020d72466c6d922a921de36b937c90e7023c9b241eb847a07aa435c10f198921a62f8897683ab0fbc0ea48658dae4a3a42fc021255d21762f892c290a7105470648418bd2460a41fc5ed141d20d636686d30a6a24e2417cc5b05c920ae030906e904303dc646481d84564de240cc2610881205e1f792ce902b017c2298484901708fc8744809868a1b24704480181f2425c054417b82f631ac26384bf097232aa0bdc17b1002134c2658cb690033edc26c8ca682f705ec7dc47fd8e961d4c1ad47f988a212123f3c56911a63ecc2eb47e38b9a1dba3edc74d25351f661dd92b284db0fcc1b2826d08851f5e2f8905e8f8b05048e147c38be24ed23d5cee326de26623cfc52f00d11e6e2b390fe8f270d2417247738bde24ca379c75d1e8d1bbe232901c84ab040c12a417b82f63f5a376cb830aba189a375c69505fe0f820fcc14903f1158629785608d9703c438686cb0efa356a365c5e30bbe14ec3a6875125361e3c83e86d48d6f029c19046b58e0e172436a46af8c4a4462252c4a5189e33fa355c373071d1a7e16e8695868e0b1a346c39b0e9e1dca345c2c90e691a1e31992168d0747a40d5467f8a921ca22cdc2730b35063636c818c8cb30fac9c44609809611dc41580aa8bf34f0432e425584aa302a2d9cac715a611bc579459b86ca110a29ec16d0b324a72257c22504a10bce2de82f289531db4388878680f301e495544a78bbe07a2252c09f189e381418c8e108947061c81c446186320c5475d445d821602e222bceab0f1511361208347083910b629584fa87ff12f41ff440b8a42446a204c21b00b608621ffc7c32649037e06a80df04f10ea61da85ef02d2167c3aa85770af225ea1d0c12f03c90d76097823703c90d6e0c384b082731df43c081391d3e0e821acc5332499001e003895f168e194c4af8de686830ed48cb433b8a921c8219acd110f050c06230850085a71bdc3c442bf8df63c9215dc3f11bd10a96030805703610a2e7bc8f2f078a398213eca21143215245054077813a01dc1a490d8803300646b08d3d0626355a0e5c77f087505f61f98e2082f731ac2678cb882f312749ca80f082ef0dcc14f92c505ea3b5c0f9838e827311f423f859b243d03961fa890281c316ac1d640d786e2410c61040d1824e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40aa6b0c76d0e0e1e22575d22115d5355e23a8e449a9702ec905805b0b45352605d920b00ba06326a2d2d1021a0db269ec4550bbd251e1f79266921b2b544868ae6907f00742be933b00751b162f487510e96177c36287868d831b043c646c3891620fc361894693af0fbc73649bb93760a7c4eb449f803a127a69dc01d240a321c3c34d378af624943c34d1da7422b5268dc155149f00745274d19803a0a9c506864d1965345e20c8d0f8e1e1e22685c6d7263d262694d874d08261e341f589370bd22622684c6f72685341e38381c49a030f7c0f34159803a05ac0ac4a7f87e229fc1cd46858c6e1a1267fc3b107e2486267ec75b117133ee1f990b099f30ec4965819b256503960b780e50eaa4dfa12ccee101cd094e12c80bf04a533de1bd852699eb1d6c36c878299e71d544ba4cf182de4dfa677c5e91dc133b62f58e7899d7174c27d4ce98eaa168a673c2af184133961fd8ec120052ae68c0821492471b847bd401d957200741e0892299c73cdc4664ce1817e01fa4c4c9890bbd337e1148250962705bc1fa937f0eaa0e7255cc8db1e3529be2f7862691670c1c1f343cb80c62ae20d8c5750fed01ce15d82ad11661d5467180730b9a172c67081b116762c045948a1b15ce27b48c584650b4617ac1dfd30f166506c615d82ad19c601cc2e585cd077e27845098adb15ee06c459343bf99c201cc2e682bb055a22cc67185cb07960efa482c77d0a810f2e3a7836f0f160fe42d9888d07962be44f18a1503622cc21e5c3cb037e279c4ee859b8a8a0bca1dfc0730b9a172c67088b30e9e2b944ec878b0b6622349878ade8363151453740798776166a03ac905199e4c347ec407382d20ec4039820f00f101ce0398075036101e60b482bb11661d542d080650b3e0ec480888f106fe3a6c9798ce10e9e0efc66f803b08fa01e22a0c6cd0da60d146fa40798e9e0fc41d880790ab22634589879f0f0d01e63be83b100f20d9c39987030a8101e61d8920b0e9e0aec14b837f03d2019403c8ce508ca1d4c67380070d3a0b2416691a9238a06c2673cce70cc22b9c4f68b33143615140df8d1a99cf19845804ce593ce2b9459881bf15fa279c232920b1432029c68e8d17097e144a670c77311661d3c1df875502d20aec1d8901119c233942d1937f0bd60abc15680bb15362a3c54889cf152a2a5c501846f0bee029c6bb495b89be3ffa482c95b120a32f2672c169057601942328ce107624044459874f077e280c5478ce31522462c4e74ce387e205a41d885f31a8609a410f8683a1261a0a670c3b1202222cc3a783bf1531337e1be88b28b4b17cc2d2482b8eba04c42ca882a99bb1c6438f8f7099b72d147b18b4c99ab02646f64cd199a235a40838d5899a303e407d8f50998b029c0024cc188a2037481c48f5897623d2425cfc71fba12dc7f646f1811e025468c451d9922212c28e832b0e3a1bc2056c5170a0e153488880ac997f024c04780951a9d32e623a851299671d5c2bec57d0af600ea651ca8b15820fec5504c9387621102648c51d0e3a154a646c11708620db2643c78b0c521e7c3134c2997ca2fe43374c2581b2036c20e878c95ff2d0459785b9163926be24c88aa935b247497087c8935749b466b499780fe252c02080049083210431549258a664c4209fc1e10afa04fa3e6c09122691a262d5881c8b6708fc1ee89968b4f036c0778fe48a831e048d4844304e601a2293c41307d60f821d3c02d12050e567e68f3b0d663efa1c4c2290466380202ac07300aa4e3217dc15304290a1e02c8488845b1b5c39a42278c96309210bc5b315fd05d67d093331df9054607c914e8147028c00241379fde1c6c7b6406f943a28843518a1a809b089c1f88287259605443448e5f070e371c0268035026e0e7c0ba8d6903e6011c091814d0f8e468c0378f5122ee0bec7968241214e3dda037c1f30246011c0a687cb01f2085c18a8f2d0b92400480483451dee3ddc7cc806f045a1504683404d850e4b2c0a886891cbe371c02681ef1d2a08e40c0404d9b8e0a1c96581510d12397c0918387009a0e7c0ba8d69008e05343e391a3030203ac11082412002071c7bb83c51e590bee8bb8f2d214e44147bb404d844e0fc46e38287259605443448e5f02460e1c1ca837d1da601340a687c70f9a468c3d482fb1ad243b464a93851ea24b3c79690a71eee090488242fb9b8e0e1c14392cb02a21a2472f81231da601340a687cb0f660bec6488216844f371c14392cb02a21a2472f8075070e0e8c1ce91e306fe089c7a8910b22ee0b246b48f2d1dee011c0f9828100de0e242228a0c8713048c048892485f703dc07a8e950316325210bc12303e6085a113c39d02a2089c7bb874f0eaa0e8c6e3828725961a2472f8123070e2ee40ba93751ad23cb402381f301f20c5410b42278746371c14392cb02a21a2472f812301220e1c194822d02ea35a402381f301f21f9479685c920023bdc1a2806f1f3205343e391a310ce36140e485271f1e174c8118f8482a3054411381750745089e1c48f5102a2089c70e828725960fc48dc91b721da3b4c1cf8021192a1d3c9978e5f05f6313c7bb42fba70a1e8c87380ff19063bdc2e48f2d04fe0c4c17d438982a2089c14392cb22160e8c1cf83f10e9e36dc3c54151844e0a1c9658dc71ad2054476983a3073e0fc41bf837d265e) (q (ReplayFast.packedGroup 6 0xf1c2e68af1078e172c76985b715ca092c8cf8ac89da715dc4ec4e2f8aea4d3a1c9c3931c5d3b3e5528ae513b220548344dd7a6e218aa63cc62b26e2115a40aca8f154a0fec535480f901e1e3213cc5cb04f115de2bb881507e60f1c2f9875d0f061b74824841318020fcc2f9875d0f0609a463c810d187246d48ec816d03a24dfc6eb874d0e1a1e22761c4310f153ae675c878a98cb31946e04815878e15dc1f985f30eba1e0c36e816307e617cc134821f1d861d343a5937f23e6017c40a91d91872036c01e83091d8f1e1436a4ec38be60fcc13482191d8615d4762c5791cfd3b0e2f983f304d2087c9bf807923b13ae648192c69c3b38745474eb5a0f64742574d2dd26fe49f446745778aee48d42e683c68aef2bc41e38ae907de3ad42f981631d7216dc4788e9b0b4a15dc242805f043e090c5648ae515b64c7456f4ebb8bee186275cc3c715d20fbc75a816315922b9456d919f11b2090c2fb926f15bd3ad60b185f304d6172c10f862f24fa1692755cac915ca2b7c56d920d15dd3a7e2fb88d895d30f1c7af8ae88f1f404c842878e9d271c1c8094ae9951e2a945788a6b15d2282273fd2c70f1538768758cf99c3a28b267bca2d21d62a3a63ec45700261e2a365ce3d04de03c408787fa8cef03b438a43c7878e19dc9c883c70cee1b2c604c3eb082643e23ecc36b129a1e32365c7d918f90a9667c841318020dec67b8c0907624114849865925664b2c152828506720984139815506ba00ec18584f90d9539e61b28dd69cdb036c2ae4e57882638fe1dd817c8fb30f1c33b82770fb119de93286769057043405c467795aa499433b401d803a20aa66ac01d19a932ce00e8cb28afb00742be4c87803a321a63bc01d18ed059e00e8166906b007441a46cb803a1b2a3cfc01d0f3d202e00e880a937b00744de453d803a14f21d4c01d075138f600e923c8273007409c4179803a05e215fc01d057d38ce00e90bc9c5f00748684e21803a4cda09ec01d027901a600e806898e30074638499d803a26726ebc01d230936b600e8dac8e0300743804dcf803a4dea488c01d1221370600e92f09b63007485d4da1803a4d024a6c01d1299365e00e933883ab00740ea4267803a099a6c9c01d2449354e00e8d52881f00742074919803a24626c8c01d24fd35f600e9262926300744984a0d803a2832644c01d191134de00e91709a3b00748744c81803a3202137c01d04dd21a600e886886c700741b140f1803a03c201dc01d007532ee00e9006959b1bdc3c3467795ce19dc3258d9715b519de3918676914f373c6eb85b51b2119de33b8acd114d32e69018a6a959b0f1c4868adb0ace16340a08d1c8cef2b9c33b83c707de479c1358acd22d232e2015c5f107de3b840154cb9959224342f88cbb0b1205042db87fb0c5e027c29c8cb8997724342c64acd803a17c498b911f123119de33b926515a919de93286768ddb2b34369467798fa2b6c1e3867715ce159c3768af1121a3914576858d19764e8a33bc6770be236c268ec3b5259531f62e8864b18f919de33b8db098fb15642408af1159224346c98ae48cef2b9c33b8adb0ddb159c48686ed21ae36da376cadf15e22b244868aef09ce35f491646778cee1bb4453cadb0ace24345168d1d0b191bb66d08ae68cef0f1c1f78677262e076470d848b1a6e229a33bcadb15ce19dc2548d970b6e1bb233bc3c707de370471085670902001c4868bcb0f0616242db8c7d15be19dc5644e219c421db4383878907f22bc45529153141138865738007121a28b43308e1d853e28226e0c3c707de2b9c3af87831b421b7233bc67715dd36861e38da119770dec3af876d0952128c65d4da1800e24349108aec9b2f3e6c56443c7a4ca0f1a31dd34f0c76178a1e3cad51b6200746cb8da1078e48142f48dc10aae15549788dad0f1a1d34382872f269e177c85d89869c231bdc7618ee09c0b00741f985ed240a233c70287830e62155c2aa92f121f5365e6cb8db19b622b9a700c6f7235a1e1c3a6874b0bc241f44834d979b42365c1e38ded1c0138364ca87869c0b007490287490e8a30d448c4e0194122a9457782f5200629aa6fac75f07ea3b826f6c6f70f0e1b148d6874d120e41f49a74de78ed2379a6f4c14920e5379e2e78d3a9ba714ec2f14dc7803a03b49b8923c9b4349946d04c6198c22bba6e0c27725fd36de2f48db69b43368456a4db79a761bb43a6895e9b432b9c6d08db195922b948258ada9b432bc457383c70bd22b244868e4515da1db469d85b71f362b6a6cec01d0eda12a46d64d97a4ca2a3a6c9c5491f8136163a7875306fa0b4c804890698af28b42728a088d43191c3504aeb891e1a82574c3fb22a52b4e7178aee95974c3c56d43c7a4ca2b2456f8a8f15962b9c5698ad5110a15a45748aef078e2bb233bc4e718ae38e48c485a91f690f1e31a84e70d7a422480683c70cee1d0a574c4751cfe48845744ad395aa2b9c23a8acb0dae1bdc3998539159e137c2864acf8dae1bdc6ad4acd88be1d5a565d26515922bac6c28acb15a22b342738ad3159e1db47b54ad3a43a2b4a6c2caf115be2bac57384751b0a336c2738d7d9afa42226c2c475245a2bba6bec7190a192bae9328d0715922b540038ae71afa11d45754d7d88ea391457646b599764e2c81186b488bf1d34739845e9aef16dc46943b7876e) (ReplayFast.packedGroup 6 0x1a361f883b12436173c34682d71f99152e6ff8d2d0ba2192c1d883f11c4e3e4c2a58ae51fee2d022a5ce5f0a9615245644e279f7e389a72fc5d10c960ec457885591f26396e2a28b069a5b0ec42e8864b054a15647c98d2d15ca2cf45938685168134b672d854b151e2b6c56a8aed1a5a29aa72dcb4b15162cbc58e8d2d1541389e8e78e8908852c960f88e5a961f397c0f88d688e23025c086871096133e3477f867d1f412b8e8398b1a95b32bbc7588b1a95a32c2456c8ad10b722b8a584cb091c4e16ec5924b0996122c3a821c54708da4072799cf330b674b2c1d185b32216317a709c19723e11dae64a8ca68cb711cc709865a87731dac1dc4eb98af23ae2820c03703c540fe26f8ecca04b0d243c44f7d88ca144a7bcc5e90c5115ce2b98f7c9cd70ed47354f058ade034a6e3c46519d935f644d8756948718d432d8a430e8529ce14b8a729a3711f46c84cf182da056c4ce49a1934233c2680c0eb1b8d039615780e4996f126479f4c91a40a38f2524c37b1a3521ee43d8a4898cb17a47bc48e788263192083c107192101ce1f8807281cb35f4072489b8e9e32da072c89b01c90a9647382a4991b08fc68049d78bda275a42fc33d19191bc601b885e8b270244378453d8b2614f20dcc091037115c61428f04825304a42b84d979802365a80cc24125451806117860087ff01141ff5013820645f2004c2290011181e29286069f03136c9d94911812a4cb23a0c74112211a163b18684994f3e047c584b71f2d01ce1d78ca700e535f644d8d7c9fbf118c3a6869c9f933f247ef84bd19ad3e9e7d58ca5097a3e9a65bc755196e4d3a717c0ed1c5d1c463888dac8b2b1d5c8a2859525ed401e96982de9ffb0fd492c4fef855a018c1d14cdd82ba28341d14c4f989e1e2a527c3b51b22293a09bccdd026d3f5e13885f125ba04bc8e84f718eda1e1c3c584430e220d9463240cf87e60eec13480ce89c70fe42714a4f9b4200d452742ab86e23dc2072c16f01ca4dfc15982aa9c7b12a40e287131c793f5601b84fc9f2b06cc7ca91c49a370ed41f68d1b25953f361da827719fe301c12093089f7f14bc0e24fb7855a059415d4a35946a40327dac76d119d3ece1fc92a69f3314bc3c34f95836a04b40d94c4d84821e2a396c127189900f620b825d007a1cb43c641db8706106c0ed83e8827f0e0c09f4f8587763b161b382e705ca124c1a483471d8916ce2d9823f1efb3cf41ce416b8db61d6c82b415982d60ab4153815894930fbc6448a4882d70fd409583a302d636420acc3f502b236441ce4f7984ca18aa28ec1070a393dde1bd83ed0fba38241f04af38bd22bca7b8c5691e3d2bce3a58af29edb4e5c16342ab855632ea7b5c3bb0d053d8e2db8c869ebf1dfc6e54f5b86ea48ea65bc5b30f150d061578340994f0abc9a646838be60fcc0b18269043e1a0c10c4c8f898a328231ec63d191e329c2668cb6992b4a8464a84c91f093d5e73f81d308ad367690d83651b393d5614b846513953d4617a85890e7a1ae2579c75115e61e1a7a3d2530f0d3d1699082bd0e1a13ea02ec05d00c2087a133c267043d3cee013866d0ce21d4432186450efa059c2d14f338ace237a798c34520013cb62f890569e530ac4154803a9e3732ec78d4f218336189a78dc16725e53c6670b90749acb38e45fa8d649e2b17a43c14f13804202da76fc3f320913b4e20480b723a13b3e01c83089d8b072c39a429385261b42717cced26d2223270ecac7025e17926fac05f043d34ee3ae85750ead34460df900c99f31dfc39d41718efe1cd20aec17102b925ae0788d1112d5258e4b1855724522e0a63bc77d0e692ace0328ab298af04bc0f44aeb84ea01a20aec15d0075233e2f48d3a89e7177c46784f309ee3fd2574c7130e2203c2569c3bb24352b2e7128a2c930f09dc4c349a1913631da384c271007915de2408462879f1c2438580f0878f1c2492785310ffd0ede2e683b6863f49942bb881518122b9c40a8577078e268457283cf15a61e041f88a2d19f22a3c1b989d914122b2418f8aef15962b7c2ba8aeb15da18cc8d34acb95962a3a569c3cf13b228244d08ae5151e2b9c2bb83c7159237d467c831f15de2a3c36b93811e310f3e5048a8f15ce20542bb83c70eba17cc1f98ee115922bbc53582f506ea0f3c0db91dd1e5126865478ae7102a15dc1e38a6b14120dd457489d915a60fc44d04ad39c5e17bc3ae8ee115a52ba65478577102a0f1c5738ae918ad2bae36b86f70eda191c57588769c0b1d749854df59da62052630c4e70ade06fc2ed4ae98bde0fc4702827102de2ba410c874d1d8920565738f1b1e2a20520bcc5ef0b964bcc3a68178902b2b9c40a89a19c3a28b240ac9a10aee0f1c7678a8f0be637d45048a6b102a31824d0c3c70b96217476f89d915be2a3c0df8f13154905e69cf817884b31d742f9825882f323240bc43a98b960ea212cc3ef04b115de1e3857713423c82717c1b7037e38bc56f4f21878e15dc0398f209e53223456f4f258eda4a6a769c3c700e705a403945779da648d42bb8f2195ce3c6e5358a2d222628222bbc5771e2b41941e345779da648d45528ed3246a15dc7698f151d9d3c665658ade9e2b0f1c76f857713b22a3c56f81bf1e2730745354c87990e1e1a771c3f91a613b7e2f785751d363d149a74ed3878e3b4c2e68aa49da7))) (q (ReplayFast.packedGroup 6 0x2c6a41ac7ff1e0e456c5a4481988da11cc58047ff88de11cc57a47b7917a0bd447c4771920a2b1a113cff7044d1cb604592788e4f38ec33c8cdc8dab17a481d46b581d618f4417469f99e60e7233dc6d710ca1b3233cc0370bd613e4563463d81d603641b641cb89664b040e545bfa2d2162a2bbc70d0f1915ce531856305c912ae57f8b1d168e3f6c58344a3961a47ac57a449b96822c4457e8b3b1aae2cf221ecb0314ae27c221dc4751639103e8ea886e87e3286c3548a20876716fc5a043b189022282152cc03098e22aa039c073054a137426884d719550ebe9528c991be61c9a107c8ab180612f468a8005041e07c46cd42c5984e30cc6e8420f9b4e12f46d44073854a01cc26984cb199d01ce65884d91f8501561078ae3075e083c02a807319f60b5c8cb407380aa01cc0b083af041e01541f883a3073a0b5c1bf8269088247140d7420f841e0152039c0730ba10a961d982a5099a133c66942a5999613547f6422795e22b242a48ae4842f17cc240420f84d2058421e405580e6015209bcfef013a114c09b41cb891e336a0bdcc9b18b904de6c8857280ab0fc43af82a5075e05ec09b92090fba0e8c10787550e9e1d4c1be819700aa26344718ae3033e072c11382170a81089e3be86d90c52089a0e5c17b075e0fc409b83a30ebe48243a982a50e9e065c471820f06fa01540e5821789ea36b20e5c3af026e1d7c9048753054a1d3c3ee837f0eaa15043be8ac70d6904de0bd90ed055e0a9418f83f105ae0ebc90d8ae30c96174421d82af0396001c6c7855909023fb47e3850b096e3f748c98137042d072e1f882d7075e486c571864b0ba210ec04582a7055e0b3402b820f149e156424081cb091e32b20e5c6471fbe12ac1628819039620d2162c40f20121b54034844285770aec33d867d1f190aee77986791dfd02be0578c630cf231ba0bdc3af07e20b14822837d02f60d9c442869e82f70b141d782e71f6e0b1410790451b220df41bf8753075e1f7415d82a506ca0d7c967849b09020b8c1d882c7063e128c7e6855902f6123c34986d48947066c2e88cff0aee4dc403a862b091e1a4c3be87fe893706346a982bc858b0a9468482a7055e3edc1d782a507e2126c17284a31172083c1398261149e00dc2bb81cb058a20bc17f834911bd0b161e782c50ffe13d407845778c9a0d1c34a80f1079e12ac27a86970e9a15da251c7710c79126e1578fb707e2499424d84a304ee0984325820f149e156418f836510de2c3c74080071925128e1d78a7f09370abc932835f05920d941538fb7054a0fc43af85d1279633fc21e848102aa0e5c0c4820f149e0c7c24f841f0936001c2518075091e464c507862a8947127c885855d1c72187c9b8852f09ea3f2441f83a10daa32548bb83c3094631a465e8c2d198e336461e86810e59128e25e8ea71cd21edc6c0449b893e128c3a68d2d00ea123c24d84ab0daa103c8bb4d2d8aba4dc4819852f0d35336e8c986d4995b3e4c7c384b71efd10467fb8b07163a10445a04c9b9de6130c77b4ad1868a0c2253fc3f11935237e36786d1013a127a450c075063d0ece7e38fc109b632b21d8c3b314fd0a9615283f107622284568843b87620fc416b8e13088610ec045839d04c2083c3a788df129a1ce246fc79f0f0d22861d882a511be228264acea11cca35e43db8cb091bf0a941d883f106ce0a9c442863c887b0ec41f888df087902be33d80ae95a30e8c0cb8cc88d1b3acc69f83171dcd0a9634682a507e20ec45718ad115b2486c16b8cda95c70ec41f8902b20e2067c3a78f828d1b0ebc15283f115a21a3467f827711be050456c8ae295a30ebc15283f115a2499464a8cdb874605045714c95854a2b4493285d1055e336c64a4ae395c62cb264dcf95087932561d78f9c99273f1c66992a5099e38e47f648b987620fc490d8c930ba23e5243ac75f18b20dec65947118dba22e21cac875072a12f438848e387e2238a587c35f059203c4255869b0ac221ba251c4a30d39238e08984428947061c81884a291bf0e7456b81aa917f010401f80048c7b0b9434a843a84af03f412b40758c7a01d234fc69f087521d66638c7b0d663362393cc9925511c467f18fd30d663cfa2d9cc950b6504de09b8ff31ede1c747f645b399363e5c2618f8a8ae705741ce454b8bd218ea152c54b054a0fc41d8921b04ee3f3416b92090e9e083c6ce862d0f761e1a152c54b0d1a33fc1f883b1243609dc152857313b22a3c2d98ac9141242140b282f5014e4f346a3457387e233fc20b83b1054a15cc696868d243609dc39384a90eda237c84288e70e22284c0868a9513c222fc57b4711a10a02843b683f1082e15cc2db8567038a1c4409e8875139e27744dc854711c5237e4ef895715ea36b42a3811b021a2c3c74a47278d1a0fc41d8921b1a5a0d3446f8b2b15ee1a9c37085470e4d237e34683f1076209dc90d8cff0b6e34b415284170ae6363446f87bb0c561df4157929691bf0ec46ff856711be43fc4ee48df8ace0ec41f888df0b6537fe58c86a70dc23e826c6cdff1b1a259c6ce4d8d8eda071436f87111cbe159c43a8d8d13d921d643a858a9cbf2c5c54986350d72389e17a8a109bff001c6ff8b0b245e2ca26ffcdff0dc212647d091931f1537fe58c922f168534b62db868d19fe0fc41d8921b04ee27d45978f331639) (q (ReplayFast.packedGroup 6 0x1cf46c2867b0ee20e6a41acb29162e3eb459d473d886e019c0b480550bc2339c20845e18bd2301c2f0874d1b4d1bb618f87ff073d10ee21d8b068cf3197c39e86330b1a2c6221bc06702d2339c62b9383063e12043ff8cd3073d0ede1fd8a84873f001c6bc84371cca07c4750819b032e363c03941cb837e2aba033c3b511b6019a09cc3b71575019e33c83b50396019c09c8333063e12043ff86ed0c9617441cf8297061e3ce45878a4f0e171c2c5a2439f83960ed409c83330ba20c7c240839f0e9e127425988f510951bb61da81cb00ce04e4199831f0ffe120490285e911360e7c14b82a7055a0c3c2be85df1dba20d437644639b2225b4596846314f11bb65a28a9b14362ca45a182f509323cd21dbc3b7150919e60e58067076a04e4199805508220c7c24080071b6e17a43ff843719e635e46ec8da703ea1d3475085df034a189476e8074866715d42f5833319d904e61578e6b07461d543a7875306fe1dfc3c0866f158e114c27e80898a661e1a033c3b5039604e47528c6f0cf202242198481063e019c14b883488c7284c6088a9481132c045a28a9b13da2ccc6308b2880cf0ed41cf87550e9e1d4c1be837f093a358c27f84b308c600ec044806710560b7233cc1cb076a04e4752843300aa346c63783a90dda19e418f487d849617dc944467980aa33743528a9d16920bc64f88b2b166a31845814139839601541da813905e2236c2a0cd1b19fe364430b8c031b360edc23a8e45153a31ac59a43b7968a2a6c6088a1a85e30ed464e4139839601541da83b71a3610cc1d481391b421bb209cc2af027239ac628887c83970ed446d81cb19ce0bc41da85410821198655d8aa9155a2adc8258aaa890b2cac58c85b916791046240831f0c9617442ac84108397339c17883b500aa3ec42a084851b6e2bcc2f4889b073e31e4240831f000e0a9c8a1874d0ffe10dc0e585df1bb235e40fa84f71d4246ac1d8c1a5076112161da82f11f6215046738485063d15066c2867b073d12163ff8481000e33cc6ec8d79086e07d40f98ea11cca098c0f3443793c2277c71589ec85e30ed453f82f10aea19e471d843685e30ed453f84851b0a0ed41788055076e29fc003831f19e612143aa874f0ea60df44e08c8319d2150414b86ed0cc21974237863316051bb65808a9b13da2cec5998a1b014e2632242c75f073e0e7415382ad0efe1e046d68c830dda1d4432684850b4536b63a6874b0b464d746a98da98da61b34387900094ff29fc9e78c511cd5369e2f48c788867269444c88f9117a24fc2198970993b0abc1cf8c9d0745347e7a28453057915063af83a30efe1e042a086cf10fa1c349264c79989e31e2393cacd0e4e347a6d0c31f000e33726ceca1115ea029c4ef45bf8b7e2c3458d8af514562c626cdca61150a280453d91dd1511364653b8b1b142230445494d8f9c720eba6c6c3df1d8d358e1638695204921061f08931108134ee21687329a5b3f549974d1f8e96241a68dc9d315522ab45468ab118c22afa30bc9b913e627c430b89ec9a2b0fec5014d0f96c248da67fcb4d160e2cbc4fa8b3918c22a82679d143105643b405c80bb05c2036c01182c699d3281c4e98aa915622a340df80a71a3d33766018c051a0a18d45a44cdb9bae0792667c41d0f15320e18490091a1d2fc60f3823f0f1513d627a870d0d992b8e6b18d3f1a06320c5f84a0d814636ba45cc3af063d20fe790862a8e4f1b5c9cb90008cf71bdc36b8733054e20fc56687270e9619ec6678906907f0a9c41f84f90cf520fe02a82ad054e34946d087718f023802393cacd085a22e234fd2cf1a1505662f89205147a056401c8025107d16be1fa816104d6238c57142f18d3e0ea40b4877f0136027417892f2886f33b48f9935d090a016450685ae82bb15d433c8e3b00aa1d7c3b686471a760df41bf815d0e4e1dc4506843699a71b5c37b8acd0e96241c3668ccf8dae1bdc6858733259e00e42164ccb80be30f2603cf3d0a7e4dc497f46d58bd21b5441f46c18d820f82396d1ad08361f741bd805511861bdc36b87331e3217443968c06998f0b5468541878c9a1db438381870d2d32c69218cad074132661f38c99074132b6075830b193132ae5778ac909ce2b7a650cb1b14222a4c53b8c111555327e053831c993730d40784c9987c208fc1f3430382360704181836c85870b0c17046a187ea318c02f821c882310443ff8fc086671a841994c95a32638e43994c938b76277a634cc691f4d1cb616b872c98df0abc6af8753073d1e4e39a8793105d31a66348c9f09923e8a634c4d509763282628c47f1a3521f6674839e8e172a6c17a8a1a8d4324d47178c50886f123c3bf86a10e161e042d18d5300b20b9c21b863d10f9300e6018a90987b30f410e4ae38ff630e405b91e915c5318e1bf821d1a8630f605b80d920f530ce3ff8f7e984f07642f6857b09f21792601caa914e2282c6088b04961f2c6c7138a9295c7036c4174a7f855e0632527c58f244e162233dc64d0cf5283e19f836c91eb156c88c808b0369212e4259241141e3f0c25f8fbc9097212c47a8fc109823ee2507c4cb09723f624f7cb11163a152457a498d837e36f240cc6a9165d1ffe3ff8819162d21968ad88648d3f172c34f4905a2d2163234fc1690d3d238e15691ae8b5f0b9c2d782e291731d2c33d486593de) (ReplayFast.packedGroup 6 0x20ac8a182e6921b1b64796490595da2cac58c896d160523d692187810bc9238e0a092f291bb27cc0a48b1a91872c640a489f090eb28440a489b88147001405183191b7121c60df90f28caf001c32b43cb8be605b41e5937e90b318cc352905c8d47297c3518a5a844f089c5a08e5b15e120fe57b84991605195e42c883f10b23e9432b8a0b08de282242cc8592442287232bc29f0cae28e46028a2c8b372cd4581859b165521963b1919490b34a149108a5a907f2bb42378b02906b07bc88b41d7853e1972030c0610569054e01081d702a6350a411c2b5050a21c232ed2310cb91f1629a878c88870fcc1dd84428e8344043e290f283ab1d040ea44a38936128c83d4741860e1d0240cd1f32689117e3a8845e902b12647dc47dd8eba15d45798d7c8f27029c2738d868ee306fc0fe473d8c664172396cd05063d1c9e14f86b68ddb0a7c0538d348dab04542ae466f8ca619ba35acf251ee11a8604c896a8a7b056c29e4571868615c2094c06d0251099e61f82668d1f0414411467ba0823fd233cc7150f1614cc3a68ecc89e747ec2f884f3193519be237831e8cc3172c3e1465b822a49e2328c3852219192627b802c8c7701d40d48ca68c2f0fcc93345f58f0e1a3c91540ad81f602b22f0c15f1be916fe95b8f4283c3078444645af8ace465222fc45f0d99110e13484428a831d44678937e8a7f11fc01d44f59d0224d429b44ab8be63b7a251cf1308e5126e13885f107e63b4a098c131185111ce13885f11fae3ad2234c74d1d71118e2f9920e887f1b6c3ad921088671bdc990427384c209cc1bf43f588260fac36c86412566260421f42bf84c609d415f43ed95ea029c50843b9a642201418480ef24990ed65948b33168a0ea68c48b0087472674659439d806200cc32843978e0e4c821bfd3cf06810df618f83af236201cc18f437b8a5e1e320b2c56708d105560aa816500750d7654c8a930b722a521a0c70f0e1a03c219ac2f50667474c46e86b885e3105497d42af85d20ab626f82bc82bb057457e42a79dca2c5a10ec21d14f21d8c543421d8eca1d9c59541c19426029c57b4187965a2cfc2dc8b1a82df2cec4f6824b157505a608d855a82bb16e457b41598bd24bfc0d386268273279c4ef85b913c104de65d92f280cf214c800404d80ce1db4026837b07da31643af83b51492230c47192cb007219240c38875196104ae10e8ccb15f5013603383b9009a04dc033888502560d04208404d80ce2214095813700ce01340e0815902aa059409c875506fa0e5c2088dcb13961df46a98e1c8273015409b83b500ce4cfc09c41598256070402a8137076a327409cc1391942192c18f847320a6206432d412b809a0ed42f585751c7605640b48ced02563ff48f9935d1c42177a095c04d02d20ed471d8159066601341da8067110a0572026c04d026e019c44281c102561042026c3b502d201341fa88c3134217cc471837f187a28ba026c3b5026e05a40e0816f063e019c4428cff0ab23fdc02641c19a0e019a0b7c43302b104de02a8067110a1d7c683813702de0fd490883410db904de254876d026d05be02a80671a0e346c21983a90256300c231831e8257015403383b5055e372c4e5877f08ca0e8c0a0812a82b3019c157933f18a2272a09bc5e90c762f54698412b920a3282072c1c10f19019e0338dfb1d4a05641578297026e04ac02a80e50c960ecc432813882c316cc18f4159876a465c033413780ce0ed42d7412b80ce0ed409b8d850e4e04aa09bc3b519ce04dc07288db082104de03385f1076a05640b083f5073a0e8c1568c6281cb019c1fa83b51ffa05bc58980e50be60a9c1ce813726ba240c3504067876a236c25182f1076a019c1bd87dd055e0a9c96583ed00aa1d7c1ae904d195a078419a849b0ba212041d9864b1efd126e965837b07da17a441f84ab083224c219ac1b70dba0cd43308141093613d46c4861686bb128c17883b500ce1f7415682a718b21b54396806705e20ed43ee82ad054e316436a84a306f64b2c1f6875f1492055432684f91a3214fc17483b500ce4b2c3ee8297055e05041ae453f87ce36341f044f593ea2c1c6878a2089573ddc1cfc7050f190bc61da88db05e10d761ae84ab1252229441a435d8cf22c044f68a5714350bc617884a30bea1df403383b50fba0a9c1bd92cb07da32c464c830522860abc62c80551492055432684f506ba1bdc39985570f1a106c078435d8bea120437681e50d6a4dc40cf8bea85e30ed403387dd055e128c1d9848106f6015415392cb07da32c48a1875f102a3b84178839f02aa0d7466d44a3876a4044033443796162c6424c8ad487671ffc48642f18902156400387ff1f863fdc4f789f507662c1a033cea505e2019c0b28169086e0ed432585d109460c7c2408c32886f0bc4033843702d205941da805509460c7c0a085410bd220fc2aa863b0a7e3cf411f8f790f1a067c397872b0f2515063ff8d1b120a3642251c2af0db64b9a1cdcb1b160a2cb48258b3e85e30bc421b806702d205540b28141076a192c20882af094615042df839b0ea637122dfc77f10b219bc04c899c8a8311942c78b1b16322c3c4fd8b1c894716fc67f42f1886e0154033816902aa05940a085e1086633fc2a0899d1b8a11942df8ad905e218dc370890509450bc61788a9c886f3a9421b83b500aa)))) (q (q (ReplayFast.packedGroup 6 0x1e0a0ffcdf714bd077e1bf871483772afc54483fb153d04ae10c812b009a296c4619203150d04ae50e812b157a0c141aa8b4b03762d0c97286db240e1b6c974812b157a08644f8899f16063c6c0538aed167a151412581fe837704ac55e8a1d060a0d541a9834f009a296c10c89f113360f340ef85f907160e4439f81410cbe11946768b2b166a0d5c59e8fff106a445c28b84cd0a0a06ec66143578bde423a182c12b157a08644f884290486092c7a48b3c83ff407423281fe84330d5c54e812b157a08645a58a1d06aa0c145a183ef009a296c0ef8f2308460ba41fc8a54887b137c436430586ae2a7418280e704322d2c0958305167a2af450e8355087a4c8436f8aa7160510f6174812b157a08645a58a1d0c821b641034219860a2cf41ab8a9d04b22c6410c8b430eb61b6c4a38b03166a15a421e8b49202e17dc595443d84322d0c219864118b10d463a991ad07b6241a182c7e506a210f459a83f9165615bc1ab8a9d07de267c543837108ce0f8c1f088fb036e11c4182838d028215dc365447196924034581446786a20fe43a7878a887b0fe41ab8a9d1bf24c4a1a8c387160610f45a181df07161cfc1a8865e887b04ac55e85f106ae2a741f7920f1696454c50e41b9837210921c7c5651a210d5e50e804d14b604ac55e90eb19ca2a1a0dcc2430e8104ae58181b90cc204ac5a186db07760d9c7569279022a3b120ffc1ff028233b459a8b2b0bee16f430d412b8cc22cf4095854515d904ae095835188de2bb2095ca1d025640744f841b9809a06e432b8b42837304ac4f88a1d0cc22cf45a58b030a921bbc3308aed150e013452d8371167a12141dd81b9052e0e3c0a08ced0b3506e60958661167a121450e8b4b160615240268a5b13e2029c4cd8f3b031a2d242898e830e42119c238834d06a20d5c37189eb0cb21acc54e8e0f087a0a640dc44858fca2c64095866111862cac24290728cc301343308b4303be2a1c52d837102561dcc461838e8cc3013452d812b13e228743ad8905121a2d243208661246617bc5818d491186029c0028c29070604bc40f46618cc204ac4f8804d143a2c0c0538773166a27c454e81bf14b6258458c490d8cc22cd4543812b13e228744868f5b153924364828b2b0eb648cc2f78b03163225b457649058cc22cd4595856f025627c436c8b491606139c6308a9d22422272330c2771ef2172c482412b825624343308b18921b160448244e38eb62432095ca1d150e013452d837102562d240738a9d09c6474a095c12b160608645a1875b0db24d245a58b3d07e6499c59584851d3e2cd210cca1d009a296c8898a86825728740268a5b150e271c095804d14b6035c543412b8be628740268a5b16062cf41f98a871692039c54e82f51c1e06dc901911302822d0c231812b04322d2c2db8243233d271e8898b42855b0ba415685da8fcb013452d440f881e01ca376d39311d50afe026817382e60afc313877d0e760b54815445d939a052453b42bf8c4e17c4316824308ba271451c82bf246e27e215fca3914de2904516846d0c4e17a452685690be2271446b862d057e3dec2738a3488bb29bc31385f10c5a1bb43f28beb08ba05244ee846d13b11f966f081728ddb05cc31385e90be229bc3768b0d13c605246f046ed94de05cc31385f10c5a090c36f8de104ee2fac625845d029215a44ee8899057e2374273900d0852109435d87e50a21117613a895712990b168988a671b86271a0b9c6270bd21df453786df02e63a8c610856d25ce19ac6e591d5058905ce91a86270be218b4376845d14de12042f481730a6a408c0178beb13791bb69148626858b0164318886f15922b7c8f58aee82e7212c2b68a2d15ce2b244ec8a0907661bb2017c01f005e226449f88d712ae05cc0a482c48f8333ac0e442eb8f6a148404a80f7181a1f04127829905d625e418d4c838892142420590f501551a8e3518a58941b290494c90508147028c5064c7f81263c0263cc5d50c0131be0f88d6c98d73e442838d6c98c721d44fc4c5980ba357a578d26515e1315e36d841306ce4d4c7569207272e342c1858d9695b7499456d4c518ca60c7a261c4c3132d275e80d862682bb057457a430fa2ee1cd2186c8bf22f10c268d691511ed213f2095c5f31d3607ec2d28579025508b6073830c80bb0c242f8822d07de483c620826b00b90c26142830f0dae275c9cb830893af0c3c36b83ef13ae483c3208acf0be63aa24ebc30f009a0a146208061081a00944eb86fb8df62b3a621d25323621cca187c0e7061d1bee36b86c91a7508b6142830922ee0c3c37d822c958f2b1c25d84d518853106142804d056920d641a8eba932b26544674c3f813e143a61ec29f187929a6534831a987b01345114c338a16409c15b4c0781b6036420e4c0381f231fa356c4c90d592fb628b850521452f8e41c888897ab42b441685b50a4a2fb44a04b13a65e4d3a56cc07322ca0eba563ce9d09923102557d10d1fe929fe65681e52485293e06d8f1087271d7c1c94a49861e401a517cef30a4a3bea071c0e3006646f4013809b133e259c4938cb70f6f1edc4d249ef97c626924e0c9df086e2c3c1f68d4c93432a945558aa912da2ab24c6c2e913f511f62f785cb1e3632ec23e859c836306c41d092f292d73b74258845b0bbd24d651c8a9114164b145824929a1da) (q (ReplayFast.packedGroup 6 0x182c41087ed21be42e44a5812708ce3be2093c59925ee3bec0c484511c163bcc0938940845703440258ef103da07dc1008e4b108a08ac28f86251df63be434487d3213e4ddc2e985d520363bd228fcc5d0c163bdc77e822b007e03d426d87971296141c3d187ad1dea468c42693770ba649341ac85151dfe1c642a940d1900e03440fb819f0be2090c31740d180963bc40b180d100c63bca068c04b1de2061470581ed03ee182c06881971cf612bc3f690b90fd2089403681630002067c3e18ef9011e17c42d6881d1c96082497b848108a6483c77a855d0a3e03bc297886706da3bfc1958eea809707dc02580d181ee2432025c1f700963be43778e0b033e07b43058c5d18ce3bdc3128e7b01a212ba377c04b1185034637787ec8097012c70587b501a2392c0fb860b09a6252c3d487ef1042060c73d47b58096382c11e8e8e81a3061462e404b81a216b477981f7009607b4305890501561ed43f784af121b09ac73d49058a16142477b913f1de9034602581ed121a20cc3da8905190a02ac7798ef70a123bd481185d3124a392c11580d0924b3e24811852d03ee00045cd820919de1572486c1ed03ee182c81a87ef103a12bc72582011cf524164998efa8f2f252c07a87969187062477c484f800242fa422c1831c15201e0cb8e7a8e8304143088bd50fd212ba32bc0010a1642fc69f41f78cae07da377d0df21ee3bf20fbc1f72056192c77c465783ee471a304cefd0b6a132456d406380c647d20fbc1410b02182477b86571df21bbc70587210e82317440381630366275412188350b82213c41390ad0f5220744a581f6906b16ac77d48078c123bdc32b868f8d1e3be23f2cd210f5a21345f686608e83182477b86571df21c840cb8e7b0c2640ac57246ef8cae3be43048ef70dde1c8626b8efc8ddf195c77c86091dee1bbc7798efb0c1a058c2478ef51df6240c56e8e9926691bbe32b8ef90c123bdc25f861b15b51b8e30d894b0f52209c34785c08d67184c73d468f8c1a3bea32bc5991de2182477b85810d1e3bcc0cf848f18ba3bd426780451a42141422486568d1f166477886091dee160400084b7088e058c0cf90bf18ba34fc0228d210a16195e78e87a48c1300043048ef11ece3bcc77d8657033e3b4456d85b50312382a32bcefb1de63be425c85a915b5186e2d48efa8b874efc2e1460980023d9c2cc855b0a5e3bf4815869b057604aa2a7c4c722fe252a205c4c51df90f7e78782e286a732041724311867e14cc77442fd81f6153c0554113899a3bf2088c18f1c15042e28d8efa8213142c30441079dfe0c4477a40cda126382a056c8570c09012643087f104a100367758e7b1dde11044e84009931e392a001c5ad030a382a000c00106a63bdc77d86111cf6044408b82e480033bec0008ef3000634fc0248e7b022200240068ef48013044462e803f00120d4c77b851b0c3634a408b8eeb022231741a98ef70a36186c06e850b02163bc4773845309fa1ac405680cd100d02b618a832500e20bf4860827b1d6638840668c03045e08cc72581351c150126047807106a63bdc28d861b01e608a4024868f0f7e042462e8113015a3baa024c00906a63bdc28d861b020e31740898eeb06520c947778ee70cae211c42290cb10761ec40248ef50896141c992840b09da16d472585d31c160f7c0f5404986a63bdc06d86c9021601247048eb28217142c49284531de1041e11483531dee146c30d80f301ba0424423885b0a9a141c2858ef50d663bc2004c3531dee146c30d80f31dfe041c775811318ba002477a85070a9a042442340099dfe041c775811318ba045c73d80710c360d4c77b80090dc6042c61746e3820e3bac08b8e7b0452044c62e83531dee146c30d80f301ba1b9c6198ef10212216c359c605069f174c92641098c360332004ce7b011e0d4c77b861b00121e8c1a74107811e01c41a98ef70c360cac38e81070d1e211c73d90df02220d3a056c71f1df9000e086810905c9000677d800100063bd422c80ad1a7e043435940ad9df600040018ef508b202b462e81130d673bac19583251dfe2494773410b908e033686f894a815b000c77a80cd06a63bdc28d80ad0f46215c81185d30c0902b630d894a80070d4c77b851b0c36000c423884521be20ec3d880ad1dd60434089834f1a7d02b61a98ef706520c947778ee7015a34fc0858cc11de1042e4448c850ba617540f68c8d1c9502b630d810912ee3172001c61b06a63bdc079854d0a0e34fc08680ad1dd500061a98ef71df6146c30d80011a7e0424086810b1dd602b462e8e7b06a63bdc30d80f300d6211c42190df0012000c03f46578c360d4c0568ef680030d4c77b8efb0a36186c07980dd011e0004705806d0466219c421854d0a16195a000c3531dee3bec28d861b01e6037406d80d5000239ec0888de518ba3bac01f807f0f5a2134056ce071df9003662e803f06a63bdc28d861b274d000604783531dee3bec28d861b01b61acc41c800900d600040068c5d02263bac2478ef50a0e02b42778319062a1ac47598e091dcd1ace30d83531dee03cc421854d0a0e19862478ef48c370d4c77b80dd0c363bf42668657a3ee3bc230dc3531dee3bcc2fcc4c11df9166e0c98e0a8aef3174779848589923bf2238c4d51df9119e26e8efc86a7045408d82e4869f252c62e430596fe) (ReplayFast.packedGroup 6 0x319c62e850b009636d402382fd1df204242c0842d029a01c4779805b091e2b6c77a8889158a17dc77d4071990a1ecc41490cb0f5e142c047807108ce111c15b84790f220a6c452442d809636d4090859a821332143d987cb01f6011c0848017029d0bf664287b30f9603ec2c384b5002e0422068c42d1df21c5c77b804b1b6a011c0688ef50a0e145c39082fc81a3123c2168ef90e2e3bdc07d804b1b6a011c77980d11cf63bdc77985191df212fc38b8efb0c1a2e8c2a98c5d10862f54257c18b1c15034607d86131316034442444678a3212ba216c42d0e2e3bdc07d804b1b6a011c2338ef3091e3bd4283851701561ee442684cb0aa113b63088efa89973bdc77d8611096f069473d44af8a1612dc17e4467885a064c70581a51cf63bdc2fc8ef70e823bea216c7171dee012c6da804718ba10b44a587970f461eb4283884d1dea123c7798efb185e2f540888e7a885b3bdc1158c5c877302fc3578e7a85d70d641dc4127809636d40fa8611024d072670580cd044a012c6da82231de214241d2860b0391088e7058f65260d07260008f67260d0336112804b1b6a048403681f5008e02548a687d3217240d43d8908d0fda22dc0a7814d0a12160477880590906111477d82eb0f3902fe779852b000207240668c5d0ab63bec05f91e11a7d03360e48ef3009636d403d80fd03e61e8c3d487ef044607b40fa8d3f10d63b4477d8bd50199088e29580010ab63bec3058cde83e7012c3e48db483933bcc121804b1b6a392c09181ef044607cc62e804101fa10b43f687eb21be427c03f81c907b23b42216c2431de607cc62e80fd009636d4725822303de14ac000888b04a107ce725852b009600042ad8efb03e634fc0298ab901650f7e22980591be10f662e9901a85db44fc7794135824216d443c8940817f1494295860b013a012c6da8001013e011c1768e7b0c4a08dc66a8ef9064616a41ec80bf046a08cc7778e0b068601a464081351dce3bac18a83df015207b40f183c30316317426389970f46439c416867522290f7e7738ef900961ecc3d790cb21ce24cc778845320364dbc74d86b1264243045368eb287b33be4047852b013a012c00083d901ea03e462e8eeb027a34dc3038ef108a6406c9b78e9b26420a1a1ecc5a90a4a01c43df8a3b2196174c499901b1de10bb6047852500e2012c6da8001045203dc0fa909b04a20c8c3f68e33217208f470585b5257d07ce0258db5008e023c29280710c16048c11781f307423be43128e7b01ee208431c909b0fd60c8c84f81c90a86174c1e182ed085a3b3c77343a1809636d409185250b5218042e9901b1de2095e4998ca9096907de9a791bd0e9a1a620c4c00101363bec0258db50f3e14bc73d880b020608a472581ef0baa09449b1891c830b16a42da859b1df1060e75682d71abd016e02d806388a22664740405b9dee3bc4031805b0306042c77e8ef718ba34843d6884d0c16133c8518e070a163bac1ef8d3e83070884778860b1dee012c6da848f1dea14140d28e7b074a34fc91590ec80b7018c778860b1dee060c77d851b00b6069462e405b8002133c690810102ae1eb477a884d013a3b742a98efd00b63e220c1c0631de2182c77b8e7b0306123c2cd8ef11dee3bd42828517012a0414305804b1b6a00040368225074a34fc04b90ed03da12bc84d87eb0fe20c8c41d884d01e2253c2a885350dca3bfa0c1c7e518b9055e690914917d9018e7788ef71df2132c0258db50b0e123c77a85051585016e38c83cf1dfd012e025805b1c16000c77880631df2061462e84d302ad012e000804b03ee42fc69f87a90fde016c705860b030639ec41090931c95016e0018ef100c63be402d84d11df9055e025818880b73bec0318ef90b562b6a01fcbd51df5000e0318ef9009600fc779805b1dee21ac69f81571dea000c62e861b0a9d000e12b803f1de6018c0018ef884af00fc779806303d3102c77c415780c6016c77b845326de406c04e92f7237e055c7948c2080b700fc02d92f70096013462241899296213c69f405b8b023bcc0c48c5d00c63be425f805b0dc634fa0c4cef300c63be425f800380062b6a01fc0631df200fc62e81851c1620d47b28ef7025f1c8456d403f807e3d9477b403f80b634fc01f80631df207dc30584d912961eb4426812f0a0e3bd404e85312046042c5d1871703123bfc38c8efc831314e430580011dfa381c775833f01e23194507412f80c63be426c894b0f5a213407a81f70c16042c2a64063831204bc778859900c504be0fb819f18ba016c69f803f01ea182c2338ef70c4a187c73d8efb0452147c77a8521089214243048e4b0cae095c097862f107904be20f812f1dea012c5cd84ed09de174c0f483a1047e3bbc2108eeb002218f475b83d921a9195e3f6862fa1be4392304c1f11905119e0c4819f18ba119c28b86608a3f123c0c4cef3033e317477d81890c12382a233c04b03ee182c32b8d212292428a025c04b1a7e016e02d8001016d08ae26d8efc809707dc115804b2455049e07a894b0f52034677d87ef19bd012e0938e4b041208ac73d80d118ba03d40258ef103ee17c40f6860b0002119c77c85991df608a47b2848104a23bcc329920f0fda157477e88630a5e0aec356446783da3d9477984c712961ea43f78ccd1df5049e1158e7b01a231740258ef103ee))) (q (ReplayFast.packedGroup 6 0x12c6da80d11a7e123c77980f51dee002c07d81f51cf6069462e817b132e1e8c0c7803f1c1503d6040848f0a560ee2068c00123b1020602580d11a7e0204029810701ea0adc77840f5821207b408384590a6203d47258efb045e012c6da81231df212d43e391a30f8104260688d3f0102014c00080b2820f034469f808100a600040598efb1df23bcc2d48a2f0102012c6da80f51c96048c0f682571de20f7c77b860d0c02174c77e835905761a6c76c8b2281033bec07a8e4b01a234fc77c84df00022e6c62e8081020e03fc07e8ef71dd639ec295848f1de6131c08481ed042608441d090d50abd04262d4804b1b6a21ac77885870b8624ca07acefb01ea3bdc0688d3f09be47a4083cc5d0202020207ac0d11a7e2fd40688d3f1df6137c1018e7b23d2317407e808081a3034473d80f51df5034608384df01a23bea083c48f0096042477883df020d042677c818b1c163bcc0258db51df64ca481b8932820f3bcc77c804b1b6a3bdc0c58e0b1df6183428c8233026903d626f80d1009636d477c80f7045207d4307800b04a20f7c3f68ef1219624cc17640d198ba03d4040cef51df2020477b860d18ba13640258db5008201fc3d48827091e3bcc2d485c48013012c6da8239047a002473d4081800214ac2ad852b1df202740258db518ba010400091790f4620b485693291c16020477889331de63e2481184591dba174c32390931c9607dc4d683cf04c639ea040c52b0096114c80d936f1d36020494188f30c821202040c001277101c677e808118ba01c417140819dfa009c005809f0096000402c80d10d1a0b7c19c808106da09dc73d9359156a298c610810681030ce43988081020f12048f9813681a3002c0688fb100b23bf416b8eeb062a3b9c62086670e6a3bfc38d860b009600049dc85711dde095448689f481a33bf4013860b0016000429780d105ae3bac18a8ee710120d1477a80f10312098c7778e7b04aa1c5c36a40d18a5e027c000868d05be34dc054c72f26e101c6005800d00b71324023cf651de5005602380151df9011e75983191dd6027c346800b0096000419c80470e6202a4171885d00b24b9c240404786724ee41b6804d25ba26ec402827725664b4a00ac04b1b6a011c0068eb31dfe0054775800b013e01c4346855906723acc5cd873100b602a602689bb010330845224071809636d4023800d1d663bfc00a8eeb00162e6c040836100e226c4198805b1dcd02062ac800a80e3002c759804b1b6a011c5cd83611362016c773831f0ca630847f4936f1d6d016e1168c21042e43548f98816802b0c64195871b100100360258db5008e019400a8c5d05ae3bac0068eff06561c6c4008af1062a05c463b8ee7241e3102006c01518ba002c16b8eeb01f2009c0258db5008e0004297805b0f5e02a418a8ee70daa156c404805d068a182c77a80f10312098c006405b905a002c00a8c5d009a0a242978065004e000436a88190ab61b6c154847d090623cc2288ef51de64c9400bc1851df50056013800b009636d4023800100f603d44a588ed0f461e943d4882d234642343f790ef1dd600547258123195e05342c083870512464400b852f027a1cbc50791cf0442107c132824f1cf5005e333804b1b6a048c000805b22ee246c19c83c30d9a38cc11081c6802b3bac032804b1b6a29cc00a8eff00b61fe477982c1088a005c6098a6c80b73bfc990936f1dea016c77984510a5a243c80f405b88960b0200ac0010a5e1cbc19f8a0f239e335420f860b04a639ea005c08105ca020462e8ef70456020462e805b002a01940258db500e2048c72580990242382c005811f01a23bdc07d804700021e5c4a5850721be3bd46a982851df63b9c28d81271cf60c4442f8eff1dde08d463f4081802a012c6da80710242382c0688ef71dfa0b5c775871f15e2064c26b8ef8802b012c6da80710242382c0918e4b047a034477b809f00023acc17180150d1a0c64775833906da107c77e804b1b6a064c0c58ef91cf6135c3098af110261c642838106802b3bf41718eb3009636d403881211c16005477b80fb008e02a43d987f510a20a8c0a281931df2135c0c586b30b8d01c602d8ef7009636d402380711df202042298109050e31744a587a5211a053c2c082e300ca120a143c081091e0a1a15bc4531bde408a143cef700e23be40408109009636d40238ef3050e053c3e788551df616a430685c0850f3bcc0388ef90c363bdc038808100b6114c2c0868f1dfa0a1c15b87190e3e3bfc775853309fa0b5c61042b79dee3bcc28c80711df2020408480fb0aa6211c42885c4821312fc055c48f1de502060388ef91dee03ec0258db5008e3bd428380ab0f661f2c0a7872100b6012c6da80471dee3be477a85070102317402c858101f602ac3dc884d0a2e15342dc8c5523ea3bca040c4d90f2d01c677b80fb009636d4023807118ba020477a9187223902060388c5d1dee03ec025809f091e3bcc0bd84c30f4642b40408e7b1df6250408840819dee049c77d40718b6e016c2328ef701f6012c6da8059034a39ec0c98e0b00e23bcc0408ef508a604240238ddf1fd504262768ef6810303ec0238507015602043d990b9229a16c42c44071834a39ec0c98e0b044a3bdc0258db51df6123c3088ef50a0e0e9202dcef71de2044c77b8ef1190a1ebc41c87b30f96) (q (ReplayFast.packedGroup 6 0x3d43c58787093a2bac0b9801f0066025c04e85cb090600ba00ac26304ea189431180f50aaa17ec068878b0f0e321c68e87bb012e005207ec7ab207a34f207dc6df04de26943db86b8802b009c00a40f58e96357a068c0d11a1503ae07584dd098e3eaa075cc8f1949034698286410db64f3c6108669061223cc37983d326421be43978c8126cd033636b830f2641032e15d817481830a146ba40bf987a2a12055c3671992110467c8171082e0d2c3c2811518e1020e10d8409230102063c384a300e31d34279406385e218fc36c8397200219aa02dcbfd22a5014e018801f0569013e01c80250569012e9328b10808f09bc01fc787002f0d2c3c54015803222f2005d33316110026817866a8003002c0048ef1000211c462e400b809636d40008c5d0082020c01f8ef5001600247788449009636d40008c5d00821e943f980808017005c77b800b002a40e401280091de200fc77a8509008d005e01f8ef500123bc4224800118ba0404267850518a249ca00ac0091de2000462e800b007e3bd42968ef71df6133c690815715b61e8c2fb8be28013018c0054001801239ec0008ef7002a3be40c58e0b106a04ba00ac009096d00060048e7b034a002c7b280091cf612bc000804b1b6a3be47788587007e3bd4224804f1dfa13448768d3f0a1211dc41290ad26523bea000c00b001239ec000826b1ecd002e0048e7b0016062c7798c5d090a012c6da8041002a00fc77a93bd1de5005677980150c363be200ac0091cf6063c005cef3001239ec705800b002a16b40d28ef8802b002c705803f1dea3bcc00a9325001239ec0d281e8802b012c6da8121106640d4084400b9c163bcc01f8ef5009636d462e8041002a15dc0059324802b4c1c705400b906620dc81a87ad19c24afa004c009001634fc00a80d11de10056004800b1a7e3bec77b8611007e3bd429082290a0a055c62e8113020a153442487ef10620942006c0532301002600a8009009636d40068ef1009e00fc77a8efb0a4208a404a8c5d01fa44ca00ac015007e3bd48f48d3f0326072200ac03f1dea00347788efb009636d477c80151c96424c05f4015824607bc2ea84b5181e2472004c00d1de23bec01f8ef5009636d40008323002a002462e80171de614b440d84b30066116c078805b1df202fc92a87750b0e08f472585e70baa2c3202dc00918ba005400b8ef31036009401f8ef503260724023d1811a7d00260068ef108e2003403d832300963bc477d82430002011c779852d103600cc07880090355011e0258db5009e030403f87a3064600fc77a8521000212343ef8bd50ce6382c0238eeb0012016c297872f03be0c7a02dc2bb1df9002601f8ef5047a4cd40044015801a3bc400a8c5d08e22b6a00ac0151c16011c7758323001a3bc40258db500b6048c7258099047a40cc7798adb097202aa02dc0151c16011c77582d71d66032c060800d1de23bec114803f1dea012c6da800100b63b9c197833104fe3bbc77f8911010a15843f78099012e182c686825080b7005470580471dd60c8c0068ef11df6012c6da809b00b63bfc19b8eef048240cc779807104ae02ae0c98ef880e3012c6da81ed03ea43b469f405b807e3bd477d8521009636d409e8561047a182c72581ef18f1011e0008329064a0cac7778ee71dfe026c0424015807e3bd40258db5229a005462e80cd1a7e016c7758325008e3b9c16f805d21d9016e0298c38808f00fc77a800106520c941958eef1dce3bfc0c4852f0abd005681a87a903e5003677d804b1b6a00347058047229a40d43d480150f92317200ac00d1c163bec023803f1dea033400a40478b6a011a006c00d00e2317402d8efc80e3011c0c98ef908160036075800d1df201c4725809901ea08f4055803f1dea3bec2908229009636d4000806b008203f403f87a30f5220b441c82490fde0c8c12880f10a5e14b477f8ef308964c949b985f70dd213c207ac22315b501c60068ef91df600fc77a804b1b6a048c2ea898f123a31743f090b90326382c4a08046801b03ac77d82290c1e003412880f7002b49f469f400d8fd61ec493e8243009616dc6da8efb01d6183c0d78d3f181a01c410a8099047a00340258db5181a03ac7598015085604f4775407180e22752075c04b1b6a07b40fa886b1a7d02fe0258243035d00360068efc815b302c809880c8017012c6da81f5001502066288478807f123c01f8d3f010239ec0258db503ea02fc00540ab8326317201fc0811cf600fc778804b1b6a000407a8ef7020a03ac07685151df602ac114861104a207b40f790ed0166392c62e80211a4202b40f240eb810239ec07a8ef7020a00fc77880011df6146c1148611015609440f690ed016631740128d2109f602b63d185d3015902ae055803f1de21fb486f8d2118ba432c77d81850f29020604080eb0a561aba075c03f1de2020404e80011dee03ec62e806b020234843d191a3020e0444779853108b23bf40c78e0b01d603c466a822104763bec72591db1dde146c3e68337065e101477f86c9039a174c28140eb813a020477b80fb02223bcc298818f1c1600fc7788c5d1a42437c0758ef718ba0404035800106a63bbc11882e5021634dc8ba8ee6822302040888081020e00fc77880fb18ba34843d190ad0213250477d4107809636d4090811081f70694040403f8102) (ReplayFast.packedGroup 6 0x1dac571936b13b102be00091aa810309ac997407184ee020497f8071038a1e34473841502360454089407180e24bfc04089890bd2044406c80af1a0e02cc2a540af8222036c97f8115015e044e1dd882e822302bc04088e7130d02be97f80810bd21cbc08d8fe480e34bfc05787090f161e3419f811b00e102be1f992ff1ef20204902841711ce1054365811b022100a601480af025500a666b8cbd191633645ff8c7b18da0e24292808f005103765028ea6810326242f480ef01ba03b408992ff0a5614bc0408dd2822712a407680ef131217a41388dd30a5614cc313878d085e10c40d2882e8223068467d41099d4e3a8425e8c4881fb248c52f40d1936e391a05fc0bf140102162aa854b016608fc3c6872b0f06481404283f6816719ec29d40858aae15541b38dc1130d00566b98d7b0d023502005cf031f961a047dd4001801600042f486db002a177a005c6db1cee002a02cc6710cd2190c79440158aea1152005c0010bd200540688ff50c55000e4f989e309ce2772000c059010a172c36d874b0cd22ad4059800107760684232866b052e3aa42e785b7002a03443ad804d130235d439a873b037a1b7c93e8dab0006002c7648ab9110a06dc095893501fa18dc8f58589161903f67bd80fba1d62a7a005c74f01f61e141f481b713e6278c4ee8ae113bd000e6d580131a722c3458d80fd15e9000636d80850e9619ac000800305921a2c1a48691105d000e042800105ca1db436d80850e9619ac787800301a201642e58669209e02cc24185cf00022ad42b98dab08a211943a785b7002a1e343dd862b24561e0453f85891381000e02c85cb0db602143a58669209e02cc2418451156a173c0008015238a06ac44293970f0a0b1c095800b0005021636d80850cd201642e580b3090600cc8278ab50cd604241c980590db6021433481090f16172c059848308aa1b6c3ad8757070a0f444c081bc82131d6c02c86db0b9611540428001002a19a4827804d0cd602cc241810917ca06ac3c58ad70ead042636d875b1d924d6a042c0590002034436d875b0c7e02140848ec91d5e3cb48c087870e0a1eec417810b834231f2084c0590b9618fc31885cf0b6e01346d5821d0202004c0748e2314ed04162c58ad48207013451640eb9c4a29aa042ca330042190c02c85cb002a1b6c3ad92f700be02147648f2d1eae0852042c001010a0eec31f8ec4810b017c02c85cb08ca008431f87fd0c8a1d4c31886db0b9e16dc00a80d101d618ac3c08085020235d453f80131a722702075c0590b9e01942e580210002034436d875b0c3e1e0c18086db08aa03ac25383d50f1503ae31f86450ea61b6c07580fb809a0fda075cd7513420fa41fc869520ee0b8202cc6db00b202cc012874b002a18a401085ef000203ac2b692f7035a47143c540eb85620162059d2cd0cd50216012801f00460acc0aa91f90cd5016636d80590cd2005431485ef090611440198ab525ce0a5c4b185f101661e04068862d207a00040269235274a307c6ba81ad036a3a644c08735010a0f9467b80eb03762214095863702020a9417b40eb9a2603ac4f989e313ba139c7d74059802a18a42f885ef0db64b9c000874b0c8618fc332876f18860ebc0268a6b15aa2b2c4ec4001802a1b6c3ad80010cd615b43a9874b00b23d242504001802a0b5c166805705b23ec48f480fb0f0218a496d85cb0326000207ec4e7219e4032009ca2d147229044b68a468003005431485b70db6481c0688d75009a1cec2ab85550e6e1c5c3058001020607b455c80fd110a4e5c04c812b1c7203c433e80131d223d3412a8f72820732fc08281031d0a351c0fa8dba82070cb414081091ab2348c6b58d671a06040c114852116a216d484386731ac904261f68109014e0c5451c81491b7d04265048a0b13f211b469c410593e6278c4ee89b909ce359c79583151e9d03f67978f531ada02948b1832d100103ee36d82d70e76155c90380d11aea47a416c8fb10e6a1cdc00a843f01f603f40d78e9918be3a6408389f313c6277404284e707ca39747958f75078a273a07ec0570db60b5c39d804d05b23ec400a80fb0c5217bc21f91e9059a311460f8d55192e49d462186310256040407e8000820327844e289e31dda273207ec0fd0cfa35945928e9081fb39846378e9681f71b6c16b8cfd0e7503d62ab894c805f117451140158db600bc31280f50e66005412f8868802b00bc36d86250e76005416a82d7009a03d408b873314ea1c8c14b862504c6172c07885350b660b1451640f58db600bc312873b0c4200548fe82d5004e027404b80991f3e3e5c7c88e6118d61754497402f8e46034436d875b01ea1554311903d01fa040401781050f3e0d2c0848ec9110a08644d2863701f5042600a91b90e460344083c027117a22644d2893f0f2625c2082c6db01ea034481e8101005e00541e985550e461cd4640802705aa27ba080c6db0eb6408207ac2bf0e6500be13186db0f02189c2aa8723002a0a5c0178735009a0be44de402f8e461e043138263002a0a5c026802f05f21c02017c0150e46258c3c08627005e1cbc9a582e5031603d401386ec81eb098c4a6402f8f160664131826b086a00541cc87810c4e0c2436d874d0e9e1d2c2ef89750cd22604827873503ca373c1f483f6802b1b6c00a85cf1d450056026801504d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1db4038934f047e115c70d8120807f002c69884a9038a4814014caeb25fd005608b811b25fd002e00580770b9e3de2005c07725fe002c9b885e90016447c026807725fe04bc0388ded0102074c0ee81270e8a0212005c00b00ee4bfc90280f5240a002c03b92ff027a17a47bc896b0112484c09785d3008200543a687850bbe4d3c9dd9093007e0c7c00380290352182c7f2848101e631a47e4823500da378c7b08ea71b0232f40fa8c1880db1494302885b21be0c3460a8135185900fe7f280db0e2a1afc75440158082005444d920500ee4bfc2f48089242604bc038878b007e04dc07880f3022a043c20e903b030201b43ad86d908aa1d5a06eca0113f2284471289b880db01c4026808900ee1e2c97f812f026e010444d85e912d6484c00585390c16174c18f800709023f24036820f07aa03740888c151bb236546f183ff1bd5037635f85dd0eae0c145c681f516e901b61c4806d029d010603b92ff025e010200ac00b00ee4bfc097920510d20054020c74b0d8a04da00ac00b240a022403b8a3d25fe17a47bc896b242604bc2e980150f1606043a680410bbd01f65008d15140d010643493bb0ff61dfc0f6813d0c1600a40d48fe501e623cc754831f000e31a47e4823500da180c6ca89ab1c32010403e80dc80db216c43090df0fe20c341288c48805306ac08a8fe4802b002c902808900ee49bc97f8f79025e01c43c2834b01e21b2c08a810f0ef6042c80c81aa801701c42f4807725fe04bc044802924de3094082878d00e21e1c3a6934f047e022403b802924de10741a38323220a28f4909907d212617a42ef8edd0e9626cc02692ff0c16174c18f8123089a1dfc367812b26de3fd41d9804f001605342528161002a01b407b846101ca3d620b0ce8b08c2349a0a6ca0b1a0a286a091c78d00e21e1c3a6934f047e1074105816123d2048a014c0770f1a01c43c3874d269e41f411f85e90bbe1d2c97f8029083a078c01b814d02c317a43a685df25fe04bc71892830b4d05363bf86cf1fe904160008fe4805326cc0268089242601dc7bc878d00e21e1c3a6934f20fa08fc84985e90bbe3b741fc874f25fe14e42db860b0ba640ec20c83d5108238cc71893bb01e6046c08a814d0ca61b649b78ff5025600e422286eb00520c343d187a510ae1fcc784814f020a056663181579896454c0ff4105917e00140aa88a709aa11ec2b3810482ab07044f0414f82220e246ca8602829b26cc18f800709023f241c4814d10b6437c85c830d13563124616914d182905363028603092a14a47f1412f8bd214ac2978e0c811301dc7bc85cf009a05340a7808900ee4bfc09785e900e238040998f790b96307c5f29371031a374c00383b30d7e2f2c61b414d8bd2053c097807725fe481488f813d0e1e3de40cf814c829f17a4038812f1c021b14044889b00ee3de497f819f0f0e1e343a6934f20fa08fc3678f3d0efe1064181814d834220ba09bc03f0e2a1e1a097c0890bd204cc03b92ff025e1e1c29781270a9504be97f8f790bd21d342ef804d024304847fa412780ee1e2c01f8787047e1a8438a41218b963112044c0771ef24bfc0cf80710bd202243a693170bbe4d3c61a852b041238c409084fd024e309409180010ab9049e03b92ff0bd21d342ef852b186a48143c288691cda19e2091c04d00e21e3420e833d068e013c1704121a5fe14ac03885e91c021afc6128fe482272d7c057cbd3097a2f2a044c78b00e2022411f81d908ad022603b92ff0f0e14bc01f878b00e202042fa86c3180e17a43c3807725fe14bc7f2808180e237b42a54077a40a17a4040807704024d3c2f1874d0112011a03bc5e9010204cc0388077189e1d345894077810201342f48133032e481488f81130e9a177c9a781210c4e2e0c0cc8db108321e34057834100ee1eac5f282dc8243066c04041138102066c46740b38bd2379a040c0810166044c0598081240a1c0c5754113847601340388ded0bd21e1c3a685df269e00b420e80ef005a09ac69640b3809a01c40408ded240a17a43c5878d0e9a1c0c38285df269e09bc0168d2c8103020490285e901661e2c3c6874d0bbe4d3c76e8533046e09d41a081130c4a4dbc36a88b8822735743c6878b0e9a4d3c11b9205068217a42ef80772126189c18f80070226069c9c9411382564be4545868514f1039611985250b6a259451d40b384ea020490285e9016601a43cf85350c4e05640d28160816708ec04080b301de10643c3874d269e17a42ef8edd0102484c135932f01ca069436a862681cb00dc072862523320df2088cc4b03fe401463140e5863e466403a40b38bd21e1c3a685df1dba01c4902880f01e238cc98b895f04f20ec2057c1170bd21e2c3c6874d067e177c2998110810301c40008081022e283c07240818eb6090c03885e90102240c4ca85e30bbe18940db82370e9a1d542bd878b08ae3d1c0ec83d51e2a173c02681a7034a044c55a86670dd60b8a040c0710bd202043c3878d0e9a4d3c83e9321015e02cc6d88159105d044e3b58ad5145a07e44ec40b384d603bc20c8d2c815f09ac11d81a50c4e36c420c80b2810300042998081015e1c52088d20519aa01a4870934e815f09d4131837e810314cc06d803f0e9a4d3c84992fd0e1e3b741a4834b0bd213f494a8037004a02dc0578627010207640ac81a519a2) (q (ReplayFast.packedGroup 6 0x454437b93050c824f3c61089db0246018c6858f290a5604fc4de82410611065e37b89b300021742091d2752036276a060c415073d01760268a41052e000406089df00ba10cc073812281831b6c000804b009a065c5558af501824c1432088f31199030614b8a41142243ac54980c120d20fe48ef838b036e0dbc1f44197910a04ac9a98c570dbe1bdc58785fd16350646164872f019504c675682d705aa16ca056c75b0261003e00780ac8253003c094418f801e42720c4c00f12f1061600788668303003c3cc417d801e42aa0bdcb0514160bd4548402b8056039a0bac1bf055a383a01fca13165e00fc5948c2304860d546108af7052e1adc04290eb07220c844f08b27152a050404f8f5c807f2cbc5098c2304860d5401f829f13c243ac1c88321152a050404f83ef0ff6039c5098b2f02ea2ca40268a47053e2294683812a82eb039c5938af7165e284c042c54913ca308436f8297010905ce0958d0515b505c6495855a82cb2cc45418ab082c30dcc19a4157814e39ba0a7ca4d02562c8454b8dab10c90536558835525da29ea09ad26515bd049615486d90c8223341758da8819301349328a4c818f159c79b9274818b031418b8319174903165c78315172102f61df8b28812b4f1c3c6409380162cea048c6db1c09023e4e5812a811b3404239407186de01c2034d26b0e49012651c89c5014e27e2001c00316a226bc655400f801e0124026812500d1003e048800f011a3734456400f811e024c448808d009a003c04a8135008d025602483c1011a024404a897d11c2049491a90712226012c2db874b1a7239f44b940959b9a02460078883001e0134440814f110e21fc048913106aa225404a8093052e0a7c4478c211abe37244494091801e05f443f4069801e053c048808f110e01a4460408d8e460122034c96111f901260b9814f1212003c44b8091011e07f46e681411306484c4aa896102e1003e00788bb0092053c484808f012622444d3800113223b5c0b84049801e23a40078171001e22ec007809101260584073800f2262444c14b8c211321003e0a78723078240ac2e6800f009205d44a28959122605944964049812202540ab400f809a003c1f787590299003e3ac81ed017a0324062808d0122024c0268769018e2a8c0bd8d5d136648fc0c088731caa301c32880691c6e061400785031ca6174c30880490c090616439809101261afc37b89391a8a394c727861111fe22b41aa897c83031b243c7417b9aba4bf411f841c818f01343ac817b030206143b4804d012202540498e510f1e0d0c0c480c70525062604a8091012639440c29009052217247268e93079a1da43ac8091012a0d6c733867d1ce106160bd8769009a1d640488095012641840c28e511cc61e3c56888030dfe0b4c14284071a8a39247208e590842227c460829f1c5224020c2c17b009a1d640c0c20b041a031c3c1417b9aba023c04a80931a9e41f42c9415792d2367c025414f829e070c0b88387018e05ec1f5815682f705ec0a78091012a1e0c78a85ef12de367c4aa417b8eee1d743bd895502f6225c0a78091012a023c4b08d9f11aa25bc3af8f1482f722ec0c089a302f6013446a8091258a104c47b41819176053c2718991009a235488988e882fb023c049831c82f7053c384834d011e024c18e88ba82e725bc04880950bb615bc4b2414f82e6053c0bd896f012a3ffc4b2417b809a05ec4639391188e23ba0bdc3bd0b9a05d604880951b3e3ffc4a14173829e024404a896912ba15bc2ed4171809a23520b0ce0f11ed053e026907911aa053c0abcc4711ed053e02683eb0fb6053c70d8896829f2354048808f018e4e044b08954829b031c933413d8ac6292209bc17d0016105c25141359b9a2202084c109008d04ce8368046825f2774554824b15f9049e62f800313b227744f385451f1d048e8758a9282430d944bd411790de3a040394111896212cc01c8190821732043c54109a2020052082c5f30c32185412185b7043e169404f8f7c81ef43ac00a40f5a1e607bc88040f3864a09fc89c40e58de20fda06ecac70211036e0058e7e819b1b5c6fe40b38c76212a055c75b0745028e3bf86c081130c647234085a6420ba47fc4081954a0d545044077a7323082038c3ef07c101b6762808b015609844a64063819a3082023d26514a50106383876d1856018a01fc29f162900a65b08429158100569328a988017011c02080b3009a002c69883f91f6a07143898d0709521db44428071240a17a42a587dd047e41f40788457002a40ec1ea80290bbe1d242bd803f021e1c4479480dd02ae028a014c00b0952341c2a58d310eda011c038823f08ae0f5490281c50e2603c400a907d0fba2bcc44d80410166013427e9295147e00e401280290eb6043c1d98b7b175a2dbc15a846118c5011e020800b09521db40389205147a011c937806d0eaa3d5c9a7406d80da002c6488041038a1c4c6838d3109521db4902854b155e08fc3bd86ca80db0104005876d240a12a4023926f147a01c42f48f570bc50106026800b1a621db403885e9026601b402089030bc608fc03b848b08ad01de5fc8be5139501b62f4800b1a0e34c47da876d110a01c40cd92ff0082178c2ef823f0e92115c1ea87108083002c7da819b25fe341c3b680410e921d545574041809a002c6838d311f6a) (ReplayFast.packedGroup 6 0x19c05b8a77150229ec53885f70b12119423a8a85119a405c54440b78ec21da43b6812b014a36ac73a80cb0ed2019c3a580b7161a2c5c57a85f711b22c7402ec05d1abd02de3b480b7026a25b457c40b7819602941b887691b561db409580670ec21d2c2fb80f9160202dc09086f70dae256c366412191b22d1a05bc0b70e8503e63b480a501960dc46d5806701f21da43b6812b02421b6c78f8b051d3e2d32090c74b186103e63b48dab00ce338a065c0a50ed21db40958b311dda18cc31b8b3b167e1da4598804b00ce254446640b78c6618dc5a240a58ed201340238a471482029494f8a58814b1da4052804d14be1db44fc80b714520d54023812b145a1a9c6c140b7809a1da40528a41148e159c3b6812b00ce1d3c671804d13f23dec07e86370d720ba42938a5c814b1da40268a41148e019c3a580a5018e2962052c04d0ed2019c04aca0d148d01d659688dd1f59019e3b4864a80a74a6c83c84131802019c3ed827707d6014c3a7852721f203dc24880ef012a0c2c70489030efa008c973841080cf09a4805805325361d3c293881f10a6079401a830a80a7341c1dd805280af2a6c14f8a2480a7014c36c9207163e09cc02b82e508621e3202bc05304e64c8461082d70cb2019a029c8db02563424358804d083e048402986591ea601d405b82e523d2015c6b682b5188203e413d8f2f014a1f4205bc2970506172420680a51436229451040759ea60b9c16f8ed523d217246b681511e5d014e09088db06ca0d7c21880531daa3b0c05f874d0e9e01d417f82c70a4e008c01a8123016e0a2c7938a0280eb0b8c0c5939280a70484026804f05923c3c6b6805308620d7c1b288db025601d446d8f8b01961c341a08de51f3e097470f85b502a9048e66a92d7265e081404a41219a12236c00341078bde172c4eb8f4281ef0eec07b900b25650406090834081ef0eec73c865881bb104c06e83f480db0eec442806d1c590226044839081cb1d8c2d740e381ee011a06ec2730f1903561f781d48183499455540ab80c601340008003025602ac53b8a23151218dc10e8a790ace41cc8ca802f01ce2982055c6db018202ac23292750e9604b43388297009a018c00092071aea44c40238f7b1452235c52380590ace3c7c1ba8a2501ce076c4e289bd1fe22522060c003009a018c00086db240e012c02e8a4114222c6c5558d5f06e218dc78f87510ea61d2c0b08dab1526039c01688f513be367488340ab8006018c00080dd01aa163c69c80ab01ce038c06090511659038e8288a1281bb0134765858881ab1b6c3a58cb4818318dc8288161152902ae1b889e11a56237204cc3710c6e3c7c0b08569152d01d63e291bc803b04b4078894d0e6a0cf43c44009967e286496480148007000c09180c100c61b6c000804d0eb64ba493c80d500ea15d49c0801d19da11fc072899d001200ea03ac0030db61cec0009279022a1cd438280751abe191445840758002000c36d873b0a7249e408a80d901aa1cd437e86df024604b488c92e92072064403180c10eb64b949038cbb00ea1d5c31886650a823aac56c80dd0b6e0a5c026821d020204bc09f80990ade47ac54480e91ef502665938949155901d6644845680071b6c0918003015601d471d801c80eb000c05586db024604b4974809900c613f40c88107003b4ba40b386450cd2007433540038db60004091812d02d21ccc37e92e90322018c05a800302da056c071899d1abe0074334400380ea1b6c04c800304290266787810d23b219c2001c00100c6048c0c886db025a4ba427e816914ea01d400180990156118c481822d016a082c0f58469035623140c1847f026102ae02680630182064436d92e9024604b427e80750132049c2f585752702179467680e507ee0f5c23f92910155049e36d8001024604b40c8806325d213f481c80750006026475580630db64ba4091812d09fa00040b4882b0e6629d409385b317e20b5c0c191d70ce2191437f81db0a7d026604b809880eb1b6c0008123025a05a439986fd0322018c060810b01be02d407140038db60004091812d01820b6c001810b05aa260416780df0ea24b8c0fd40038db64ba40318191110a310c0008123025a05a4001807519da3aaa001c06303221b6c091812d08fe000c2cb920f05aa357c3228d7506d2476494a8131013338ec04c412d8e0604b2098c99d06d20304000804d02d2276c4de813104b60fda04cc099042a041a001c2d500c61b6c9748e9b0a0206440d688851886357c3a8812b059e07ec4158e99020e000c4ce8b6502fe1c0c4de419182461f8a098c99d03b62532091c76d0ed2018c095874b0db64ba4334866b1886119409181310e6a1ccc16a819082631db43b48761000204ac36f8eab052e01340988539027e065c57b8a511659065e755819705e62cfa0cbc56f0c6e47ac51c80e914e104fe53d91311499048e3a586db25d219ac03180c1009a38ec9c08f2901cb078407240c181821d2c09186db0cd6000416b865b0305048e060876d1f0903063c5841700c6030409188850db604fc1b5873b022a3e1209fc0f1129a04b67cc87328247026444e80a080c71bdc9a98063260a454421986fb08664c14184907d1119018e9e786f7009a4c148a88641032e04fc6108f2900c6342c6638123025a19244de82d7036608ec184413fa60a))) (q (ReplayFast.packedGroup 6 0x49c42588112801b01c4039800d013a206c012819123022d3a0c8c09d103600947b28055032213548c08b74832346045b7418b89ba4ec20c1cbc709aa2f6a04ec00d00aa027493e81138226056e0ad895316b5056e25d84c916b102765ba8b7109922d3a006c2db001a2db2039c09d00e6025e16d8bb880e70274038809700aa01cc5ae8151979e13245ec409d80e2025c02a91e917de01ce5f9882b00aa1d643ae8eaf0ba201ca04bc75b0eba2dcc04b848116dd025e02a84cd16e901c604b80550eb61d7404e815102b612040b9817f00e22d620bfc4d5099a2d720b9c75b0eba120402a875905b605ae3ff8bb482d301543ad875d179e13349d5415b80aa1d6c3ac875d02b64ebc3ff8bc082b70ce4046881b091e40cc71c803926e221dc18541518eb61d643ae848107662f2a04ec055013a132425e93af1795027604e8b5f024f0b6c5dd409d80aa1d6c3ae84bb09820274081c4811789027602a84c50976123404f87790eb61d1c3a2877b0eb21d743af93af16b22e4c5e382d10ba2067c312869d173a2dec10f8b890cfa07d43d040978eb61d7424080eb013902363ad875d0ebe00c404d801f0066025c24382b5011a03ac04e8b6e81d71d743ad8759076502765c98317174d02363ae875b0eee026c3a3809d0da6009c02a88af116a48bc454408197b22d7c02a93c523aa133c5e5407189b62f1202ad26502060c7c0938af100aa2a94504893d141201540938af1010201c414b808d13b2308457780eb151e059c177877f18ea04aa075c055024e2bc4504808119720504038829718422bbc04689d915920fbc93780e70ff632ac04f8511243a11940474071824e2bc404689d900aa2a94875915306362a3c1fc82e900e20e2a046c0eb15de0c7c03b808c81d702341b98055154a049c57886b11bba2b541c68141159203ac57289c30b6e3a6c75540eb811a0dcc6ee8ad5071a0504564800b25e60e3c56f408d951e29ac504808d0efe420c093805515e22a945138ae506e2377456a85cb063e16fc5648465219230840058caa811b049c02a8af1154a28245138ae506e2377456a80810b9617bc0f68ac9014e108c18e83f905d2002c9cf81b107c9015602a8a2d011a27640a880eb15a905460938af114120154516808d13b20c7c535920302821dcc564822715ca27ac80e80d71b8e32aa046c31f00aa28b4046815115dd02360ad8a8f011a1ac4073415b824e2bc41f98055145a282418f815b15de059e1b9838d258a43ac0a081b7052e0bbc0958dcb13961df457d415b80aa28b418f815181ae29aa09fc98d0255023604684e3063d02365778e57151e182c0938af1124e002c56f8a09159232ac046809f05ea0c7428782ef0a3a403a093c31f024e2b7c535804d110a018c0018a2d02562bbc1558ad4824f040c18f81270bda2824907888500c6000c1f7812b15de019c54781318c6e0582093ca6b13b20c7c712800315a9049631b80e482470e04459412180ce2b3207ec0470f4e005207dd10f1ac1031e3ad86d91d91019e3b480b7009a019c5238a3912da28b205bc0b7018e30843b4805d001602dc06386d9000236ac033804d0e8a0a5c466812508ca347c76480dd05d216340ff88751ff2312a063c0c70ed2019c18f83b320a5031e3b4805d001636ac3b6812b0ec229e473a8b28816f1da43b6812b018e019c02680b714b23dec4f48a2c816f1da402e80c70eda04ac03380b725f22a144f48a6a818f0174000800b009a1da43b6812b1b56031c5a68a5f24ee2a2a063c05d00161da43b6812b000201340638a4d01fa3dec4728a38818f017400587690eda04ac05b92f914f628ac53840b780ba002c3b48dab0eda04ac03383711e3e2c14596896d15dd019e02e800b009a1da43b6812b161a29045858a7700ce2c6c052c6371dd9019e033876914ee013406b8a4080cf0174005804d0ed21db43b0812b1b56290453b8e75162d01763b4806700ba29dc5388769014a11b453540a58ed2414453c405d8ed2019c02e804b164e2bf40528f9b1675029602e87690eda04ac0528b270096159c93b8b3f0db21d2c334846501f501763b4876d02561d2c05b80c715ea01743968b168197014c93440c7816e032c033874b018e032c09081230ed21db40958567014a0dc407d84751e3e2c12091c121016e1db43a586f70dae1b3476e87690eda04ac03385d109020c7c1d98fb91a0a20fa090c7690196029405b83710eda04ac033874b02421bdc36b86cd1dba1744240831f07662052090c56702563c7c5a240b78ed210443b4876d02561d3c05b8af5163a15240908b1b0c6e1b8450886b913ca0ba458785270181048606b80a481f7019c82840b7819602dc80a40f980a64aca05bc0b708ca032c0528067119a1da42b383710eda04ac3a58f1f0cda0a5c6f489f3262e03ea065c0a506e202dc3b4876d0256019c3a58b0b15ee03e423284751652032c2c2866d052e27fa07cc76915ee1db409580f9165a048459786e102462a5498b8d3913c1048e7a88a1282431da43b68d3913c204840b98b28824317b43b6876902d602aa07cc76912ce1d2c3a680f9165e1bdc36b86cd09ee342c4de8d39186a278207cc76915ee1d3469c89e1207e21b205bc0a50ed21db409580671b5602dc5858a7906e21624065caf708ca11d459488cd1e3e2cb205bc7691b56) (q (ReplayFast.packedGroup 6 0x4994006400f8d4e0152006c04d149a2be40068b33142a0a7c1c5873f0cde197a006ca1500862a5c0078b39029a00341f9804d149a28540218a97001e2ce40b38077166d010e00680430826014c02283f501cd011671f800c8087003402180e710ba04d457c8c171619010e50a800f16722ac457c800d018e0214598400f800e003436d800f00c64c02007c00f110a04aa007c00d001e2ac40488b0d142a01340318067149a010c53d400f809a293454b8373142a04d453d83fb23a62cdc442806302562164599400d801a01ac00789e3008a29ec1b88ddd161a2ce457c9203026a05042a3835708ca407450a406f8a8e0152035c72300190116026800d0e462932007c885001a0004391804516650036932800d15622cc4007806b13c60134526800d142a0594044814900062c32035cb33001e278c83483f9051e011609a812b1a0a2be2007d265001a003c5588b31167204d46c585bd1641003e93289e2801b04d4932800f166600343548af908de3414916812b1a0e2cda007d265001e2be2021c099166d003e9328a1513c6003438b80a7001e2cc42a483bb01f2156480e8465152e28544668929027a2cdc17a8d50801f49944f1800d142a1dcc586904300a9003600680c924ca2ccc9329256801b499459c800324ca01340318885166e315c0958637029d00160568004800f003c00682d9000d003600391e9000e003c0ce81a900d601543bc877b0eb21d7410f806f00e600340218b8716ce2e5c0fa8c9325e9010e3bd8007001e06740358779043e010c0d4806f00aa1d643ae875f053e0eec52089c514522d8c83e807f008900360068b7716f20c64002406f80aa1d643ae875f1422318c5be85bb142501ae00781a3000d01160068bbf176210845c5400f8eb61d643ae8055090205aa003c75b0eba01ec02a8007001e12045e8400f800e015403d800f0316060a007cf650089001e3ae875b09020114037808100f6001c07587590eba1744038800f0a5214845e68bc31dba1bd47c4400f834e2e2403885550aae00345d6806b0e2e025c5e68bcb004e003c5de834b01e208fc5c2848f178617544d681a116f5025e00687771ba901c60388054810301ec5ee80550eb61d7426a8481179101fe2dd92f480df01ec3ad875d090201545da84d517750116003800d2791005e4fb8b16800f0154003800d05c21d6c3ae804500de2d6400b8b5d14da11445ad84c116bd01be00b804516ba13345af4045802e01140378bc502fe2f62037c017008a05443ad875d000e0034559916a808b3e04003804480871d6c3ac875d27522c5a003c09d002e00340038baf015e010c18982ff1751010e00b809d000e01bc5ec4007813a025c02182ff00fe1d643ad800680ff00345d98b9906262eaa021c097001a005c05493c3013a020420f82ff00de2ecc5cc8bab00860c949db881121be01fc69093c51d022f2a040c09d05fe025c006801701524f0c04e806f17662e645d580c5278a020476e8bdf225a2f5a062c00d013a025c03780a91732005c9e184ad0f46439c062406f8eb61d6403740c5801a1d145d98b991756430408180f30d622f7c1e183490cee333a04bc283013a025a054c0a905962d5a054cb5f0eb21d6c0068b55002e2d7438f8b470ebe28dc5a9409d8152027400b80ff018a1a4c5ec8bdf02262e641658bba82271d6c3ae8103099e12045e5410380861d643af871d14be0cac3ad8fe1053e2d1a062c017013a031207fc09d16bd03169e28054815302740068bb2813b027400b80a8815f2e541658bb881531d6c3ae805502fe136c081409d802e1d6c3ae805502fe0272032c5872201005e0328017001a015417093af02b61d6c3ac80070d2614b402a87470eee1574087848f0d9a158c03983f0811b1d9c5094073801a03145b58b6706262da2032c07316be2f6c032808c80e701cc5ee8b5f0152005c0068bb317322e341738bdf032a0cac294817d170101ce5af80170a5e0154006875b0eba0b840398693114600e48de40a98eb21d7431285d0813b12045ac408d80aa1d6c3ae84d327590196296805523ee062a022c00d05c1005e02280650ebe1d6c00b8bf70eee208a00bc08d008a0b2c3a2874700ca4e6c34e87590256027429780170e2902765cf8c1a808b0154089808d00aa02740548b5f0316060c1658045032a2e040068bb317420c9c07f806b034e45e45c687a3044a06145ee8521091e2f5a054c08d01521d6c3af804f24010276046809d16b102a63ad87470e8a1d6400382cb0d310276165800d175a2e74193805503162f1c03580ff25b6069c5bd8b890f921e8c5e4848f04922f0a046c08d16ae2ed40328bbb27362edc2648054812f1d146b1408d96ae2eec26a8054801b0154046800d013a0cfc09380970a6a47dc0b98b5902fe02a48194097815e049c04e875b0e8e1d143ac869d000e1cbc0b4809d0eb61d6409380070e5e003402a84c1012e2d7204ec00d013a065c3ad87590eee064416d8199192a001c5dd4199832e1d640938b9f0255049e0938190832f1d1c3a280af0d310646006807b8eb61d643ae807a815f003404ec75b0eb21d74168807b89020ecc5ac400d80aa1d6c3ae8481031600343ac807b14221e6c509407b801a1d645054073890201c603d815b015d003602a875b0e8e1d143ae875f001a013c16b8a6d0592) (ReplayFast.packedGroup 6 0x1b602a806d00fa000c00b888502563414505407d816e01b603e80a1110a04ac02a885900da005a05bc07d014201b400b8a1100164d2402a927b17ce26e203ec179016e005c098837300fa2724500407d82f204c402680b7002e2214095863700161c5c06d807d140e28643b2837302b6029407490eb25da479415c82a1049a09141d69003018604a44084131809a053205bc179110a04ac31b86b1009a000c0338131144627e495e80b68263000c442812b0c6e01341b981610eca04c40be80aa826322140958067026105860338161140105f650880a50b061d0a0bcc04d110a04ac5128a6114060dc40b28017000602ac4908a9282e73414538416f9a0a28e20b5c37306e229820b4c88505fe241c3a5864f1ac505968898a6082b7280c1b98a0100fa0eaa0a6ca23144a27e46088a288033008c39d9181110a04ac00b863300aa1a9400c8c051415048644286db240e3db2083d24b0f0d029674689f880171c8c442812b001604840268a39020e001c0068af7014a29c209ecaf71dda29c2097ce430255048639188850256000400b8d0500a9041e0908acd0dae002c37b845f0e96041c36640d194720a7c50540bd809e12c203ac12f084a2aa2003c007153e02f40728abe80db1b6c0364007965a001c4f9813d167e01d4987800c80eb01d4003813d167e03444f98a1f0006240c5a684df13d62c1203ac04d1ef6001c09e8075167d04f600380bd157e01347bd8055165a1dcc58d88dd1db5034602690591ef502f60268f7b000e27cc54480bd1c4a2c6a03ac075163502f654480bd167e01347bd8a1f01b6034450f40db86e2272400b40bd951202f400b804d1ef6444c50f40bd80022d3405e8a1e81a3001c4f9824b009a3dec0688a2711ba000c5a64007800e036c0ad814d000622140c380aa800f056c55f8007037604f20adc0db167e2c147b5806726922d340a9c54902a3110c1a6814f94fa1e1a09bc26d026d036e0a78abf0016001c42e806702a2126c25181cf01b5054642e8b1b001600340a78abf0be2001c06c847323d202c48c087d70b6e36640a080ce829f05340008b4d143e001c54f835525da2a220a6c007153e01347bd8a1f00ff139400b4007829a2afc07384eb134a287c0a783f902a2005c03f80070b6e106420d85f107de24643a789310c4d054600091531699053e0268f7b01ce2a241b8878b071a1d344718066829b395c073407f802e01fc5a68b3f160a152400683ef07362cb42fb8163020901fe36e807e827b2d348a98a1e826b163c7aa89fe824f15d4006411399da0032081c5df001903de446800c81930154929872f109502de1ba8332814711b402a409d9ef627e40238a25257a271451c804914be295c2a48513052e1194177808e807b16ec02a4017960200f459d8017016e0034594856f0bee405c5a280a3013a2a6a049c5b71fa2015200bc017007a05bc59d8b01165201542de8fc4807b00f44f68093009a296458b814924062a12049c0171576286c04980bd168d024e0648b4501262a6c0268a591326285c0bc40c9943617bc01e804d14b2005c55d8993017a2d1c7088a8507ee480c0a08178817b4d646114093807a27b4005800d165215bc6888b00807b21745948b01162e25b402a4017883e013452c80c9007a27b405e8b170292005c20f80c9007a27b40268a59017a2c5c0a48a1b01ca2a6c0498112817b107c064803d13da039405e8a9a8193040c4f680e5153602f408189ed01921c344c9812701ee2a6a093c04d14b23afc58b41139602029c3b8800c8207264c03c40c99326032403c89ec8193039454d80bd00ce1e1a05ec0c9017a1dcc59d40e5877603e2064cd09110a30243858a9b1436013452c812b150a2ca43b18b450c6e03947829195242a1af458b800d0aca06dc26f85e5165217ac2f7800d167617dc5a283a9165102de05b8a9b01922aec1db804d14b202dc54d80c915760dcc21190eb07920c4c50d40b7801602da064c0c90c16024a064c3f30bda264c04e8a9b03b2039c613812304d2054c204803a813b02744c9841f007a01e61f98f6b077610e403c8067082e0d043c3409d94362aec542804d14b23394875403d95760fcc4c9809d04e2024436e803d0206032454d410388261f6493440c995760fcc04e80910dba00f4005804d14b22d1450d83c309460dac7d9897a813b2cec594809d26921b7204ec09d019103fe3a68c86817b2d1c58080bd01fe137c48140ff809a296443684651e2e33b2079c3f31c2102de07380a387de286c05b8abb0146003461385ed1c222d1c1aa85ed03b20fbc611842304860fe4204887a8147286c2e9804d14b202dc5948abb0ade028c1fc9153150a2d1c3b386d70dee01fc12c845f06a2019c038863101d1028e05b8b0107de46b45a380f301221e2c3a780a281e72aec8a98b2916763a7c5fe85b7054e1d3447840b78826013452c929b0e9e02dc05180b481d72ff487940c9876a17dc00640c5a4ca2ab2015c00b0019001e003802a815f001c8b240a9800e0d6a04ec0070c2d02660038594812f001c8864091800e4842046c0071c2902060038be880ff001c764407b800e0a32039c0070f0501c6003875680d719740eb806b011a02fa035c65d03ae02fc50f83711485018e02389c5144a4c3c5234045817e2a2c4528a84808700e4019847c801b)))) (q (q (ReplayFast.packedGroup 6 0x42e532808514e101b609580e700d6000c14f8633114a2a2c7828b2e80d70fbc96c85f300d6049c03d8123079601b46c9405182561d94001804d14be0d5446880170d463ea472288a50bae10a44df837906ee11240288523049a0914373818e81e3005c31a80f1165e2bdc5938b0b08ea0a52078c56f01e2139c2eb915f0bee2a02078d15f14e1020e299808281db01ac030800c808b005c01e804d008a1a8c48b8a3701e10116026812b008a27e401e801701da1a1c3b9810a808b00f4901804481db282c95c8a38819f019c3c440bd89ce001a05dca01014e29c205cc03d220101f650180a71521014e9018a8a807b09dc0e180cf00fa014c0a489e1007a00ac4ee80a38146234a029c04d019e02f41fc805280fb03b41b280cf0ee6277c4ab83bb028200ac03392b3017601f473c914b095210dc05c88aa81db01343b98a41019e277c569898707d60fe45498871005502ee07680d90175033e0a092dd0be247a4067410b9482473458e40f385520b0a078cf0b151503a6232843c81bf2d047ff8b2e819b017408140c9824e01742cf40bb84ee370405e405380a602ec05b8a29138a01245fa802b04ee02f420b8413144a01f42274053816e28a43b98a391482028c13b862d00a618aa05dc0b71452288c0158243138a02f42098da5144902de4fc800314be454c05b83f90176030e12180bd8f163d2403340bb800602ec52f40539aee014a05dcc2313f102de4fc89c5008e092c0018c2314bd02ce8358a4680eb1c3403a8d5a80ab134c02a40ab89320152054c5bd00a9022e3548054810f174c2bf40838ba613fa03ec5d303cd00362f1800c80f71794006407589ee0032036c4f9001901ae0ec800c80c317b4006405d8bd60032029c5e90019010e3bf8052804b009402140538efa020a027c24b263500d651c812b0006297c00b86a31c8a0cec94c86f3008d00ce383876d185500c64dc89e50dc204ac3b6805b137100b6099939d008d008e48b867f008d00762db82270c3900664dc824b140d002e51c873d1415000e0368019110a002c00e874d00ba1da4001812b002e008c016803100aa1a940d48193033e168c3be81730e661cec3c282d1272500b6005801d00ba000c00c8885005a12cc4508031803a1da40058465110a04ac02e8003002e488c02a402d80460064066801d0ed2001c005805d00061d34442804d0e061ccc3be803113fa14dc27a8111005a168a018c04d0c92177a016c04d0b32068445080bd05c5008e00c88850046045c02a4023809a00743b4800b00ba000c0618023003a002c02e874d0efa01d42cf877f0016007402e80030e9e006406680e7009a0e9c8f98cb08047002c00c80cd01ce00743b4805d0006013400b888502561d3453a87330e761c0c8eb83a7001a008c3c083eb0b3e050402a80e90d4a01aa011c01d00320334005805d00061d3c4428cad007247cc064401d803201340118753005a1cec1b4801d05b60b5c8388d5f006100760058019019a039c016812d0e764a6c00e80df0215007600c802d0e760da444280230eaa01ec1c1838100160334073804d006641c417180350356313400e80b7018500d6026806100062f92019c019009a00b439d836900461d4c4c092650063030c029402da4ca0064066802307021ef43bf80ab0db622143aa807b009a030c01a8739129a022c442804d05c2013c9a292b11141008e00c80cd004622146b188c90016039c026803100661df43bf8ebd248632b403e849d137a03c401685df0afa02a40438ab3114100ce0188019019a2214026873b006a007c01980c3073a1dbc838807101520b6c4508591091100d61b4805280630064066800b01ce3ab41b480b700a5008e01186db240d008e01880231192002c00c80cd01ce221405987390176014c045811d105e069c01a40b38032221405480f305b641c4095801700aa47cc35280b281e747cc45040538f0e1e2c20d894c806b103c02a401980a600d446480f3110a358c3c3872f0242124c17f9265003103ce3958786806b002c0298169110a0bfc026874f00ba1da40018007006a1df43bf86eb050600b4079403580a605a43b48007009a221417f874f0016017400180e7272e0b1c2498035005a046c3c080f38ed2005c442812b001601743a680551c7247cc35280750b46067c07983950e5e0b9a08dc0ab07ce4e040f240f380ba1d342d181a100e903a60238a47138a21f451440ab883624da029c0530016385a03ac74d0b3a0172029c00b149e03a402980751a162b3c08d8e3280a7104c029926906f60d8a03ad26500e901f60f287f7027601f203ac00b01e60154442812b000e01d408d81290006192c0554129802e1a9498a91fe80eb001c074800b01ce2214095804d129a03c47198f6716ca0dec3c383f900ea0172079c00b01ce03a4442804d022a25340788e331ece05c41bd87870256001c1fc841300ba2d9403ac3a7001a139c03a40e99a4a002c02680e7016e4994061c017117a235c88988ea816f0134932800311ae23ac4ab8e25113102ae4429265015501f682d807080f701ec6b1406da4ca01b4003807d016e1d2c56640b7920e1a7c8d68907006a002c566805d0bd6223470080f3234901f60368cd3000d01b6026888502561ac431b806d257a01f4033810680fb0134001801700da2214095816f00a9) (q (ReplayFast.packedGroup 6 0x4aa04dc06101cd0246093805d233902361c39203144e312a02acaf50292277201dc02b0076217458e403b84d617c431485b7014500965838141070e26a40f681ff004a4bcc1ab85650ea215e4093846508fe432427380070db205d401d8aa080a3014402a808d13e9015636c864101222b045a08b07144207b40538d490136247c113855917f6407402a8948815b055c58e409b960e029c04a4091960e288404889f5014e01446a480998776025611385591ad101465108051002d0246048808d002d02460308aa109ca2882046c06100ee2a82043c637025501b651c8a5f00da04ac041c66f1c8901b61e1841f1a0e0534003406b800e139c5208569083e00e446b900d036e487409580670086289495e90028087006c0738c871c7a1894021406581060712030c01f0db2006a02fcc21052e27ac1578a56805f2734540802f0176391a027c5f7009d016e2f7805b0efa0134320803900ce02b44e98c4b155235246628a0680b7016c3be804d0c8200e42f78067015a352402f8b0713ea37dc6628a2080bf17bc033878b07f2454c01c89b920ce284202dc04d0072016605b8a28807317cc00180670072030458e802197fa008201cc0610be21df400d8039009a016c001849721fa137c0038c530256017c0718b41052e355c02c405f8efa17c403085f3009a00e424b84df00b643f40038c530256017c00187e7122a43ac03282971842005c7228afe80bf01842f885f30efa006c01c805b002a2a4c1ae87e680b717cc5548003160e019c02d8a0a809744048798141036e175461f8214807317cc033878b07f2013400185f100c21df400d80350bee2adc07e80e31d82286201ac0c5165e454c50940238dbe2ba41a0812b11ca001a00fc01b009a0244073801f00d6019c46580ec803f025404880e70dae008c0008037006a007c121806d01523a1a00fc16d0efa007c1f78409043e074402f80b10b460d0463940358002005c04a809101ce1b5c01b877d00460fbc01c8243081206dc88b8047006a012a01cc03900db2adc6118b4080733a1c75d8aff0a920572011c09101ce341c00183ef0036008c01c92d90702026a01cc001002e0254026809101ce006c011806b0256021c04c83ef1d7a026c01c812301aa06dc1fc806d02360234059409b812a013409580910002005c3be80231976026404380b5114a026c06840b59ade297a011c04d002e04ac3198023146e10ec32f4023812a04ac04880170002245c39e8a2914720d54011409b86aa245c33f40958006024400b8001012a0a7c073809b151600cc452812a8137005c0009113012b3dac0488017009a245404a409781b2097c0e891b4812301341f7802b0be2005c42e806723ce024452092991ec6234a048c001002e0a7c898803514ed01468898a8a807f28e4068838a807700ec18388df0da614cc6754037807e0312000c3ef006e025c00080030dba0242000c051142615bc04b8007006e22f41f780011442024450584e7201a48740db812b1a62071471e841b15d204640214097806e014402689f9018e005c509856f1a0e04bc5004081809a029202ccc21002d014601580378036282c07386d9002e000c13e804d13f21df401b8a1100ce11d468b8d33028239cc1f78a3104cd00de50c8a0b01ce000c13e804d07de01ac0528141020a17dc5094035853e44c453884751c6900868a98a1080370fbc03983ef012202d4073801b09be00843a980670eaa0204033878a804300d401080cb07de0244073803505d2006c26f80b50cc6025c026800300b20f8c1fc80510dbe1b1c08b803701a6026c06b8a2881a7035c52f409b840e035c4fc40518256000c02688050d9a005c31880870132046c06988a5017e390c02889f88133281c56091cd1451016605a83ef0122039c04c8034806f2804545810b150100d600d84df016a198c04b812b07de024402680e700060af436986d10a4e0f841f380170c621b7c1fc81b7010e00d402c85d880430fbc75e801b09be02d433180970122019c0738003266200841b69029021a026c10a80370d9a0bec0af849e806f0ba436f86c7006e045a04dc3ef012202d40738099860e019c816878a806f0264466402191f60fbc75e80b500ce02440738413020230aa00dc021016a198c04b83ef0122013403380e70d62000c2eb929b0bb606dc09183e507ce0fe434a836f0ea6006c36786df0e1a33ac01b89f914be011c5148a39010a00d201bc12b006e005c319808700b3390c0698a64806f114c8dd4021812e0bfc04d80b507de024403380e700064a6c0888021006e1934366811d00b204ac8ea8559044e3f9c7e7867d1e19047636f83ef05d202d43318097022d008605a806714960082069c0170256046c452808d017e034c4fc411b9516297c51b9130811b245c21386112009021e5a08a19239a011a010c3ef012202d4331804d0bb606dc1f185d7045e019c94d80e7060e026c1748097000607b41e187870dbe1b1c0468117004200ec08f81c7214a021c01f85f70bfe25fc50c818914d100fe01f8a46810f2adc7ff80c48043008404341178256000c0268017006a390c50080bf15163fe45324111816a019c04b80030faa1e1a04bc3ef012202d403380e7271e314c0888d6107b6025a088c0b502220fbc04880e718a6019c1e38cea82230fbc039c06100e5) (ReplayFast.packedGroup 6 0x1c01580150036282c880801f142615bc688885d1371007e0a0802b09ce198c43a900d04d606dc10a809f00dd006e00a802b000e000417a8e0f254e0fe400c900f0d7624ec55484e907fa2244611829d136900560268a290056001c51c84e700020f0c95e89f90d76454c1fc80188023006c095801107e60eec13486b4802300140088001009a00541e1810914322bf44f380a7009a011c001939d024e01741dd8d4b0129006e0028011000e00041778a18802b00140088a19002a2bf200cc6df0dc2036200ac00700020bd417780c7201d0046000804d000e00ac00882f5002a28e400c81cb1389006600083c301a9004601e80808017011c2728a18800b00040058011002a286403f800b0022005450c8afd00061b64020812b003201d400d8d4913ce029c00292e9164e46f42ac8227015635fa002ca1915fa279c053939d0009006e1f980728033002c0088015164e002c0088015130a00042b7817500f2279a00ac0b90001004600083c3009a000c023802b002201146b083f9144647b40df80d51389004601e802b009a000427189c500921dc2005c04d0016011c00083c3009a000c514806d002e00441fb86d90c8200ac61088cd1b520d3c1ec80ef0e1a203c915400b801601dc000400b809a005c683812b122e020c00540118006016c67a4001802a006c07c8023003e00040158015003603e404d800300b2004451089f500522b0404480ad00a205040498006802300040158015003603e4026809b00b2007c0018011004a001a008c015003603e400c8010803f005400d80f9003d006e00d804d002a0004015809b00060eec00f802300b20144012c025016a117463180d701b5009605980a50722480c02f80be8047007c000802b009a005404d8003026602d4016401b809a00040158003000e006c1dd801f003202d40994019803e000401580150136000c02c801900a605040494019802a0004015809b00b2007c0118a130032280490181410121008e00f80010056005404d800300b2008c53280b52405008e00a80010056026c00f8549144e00c200fc0010056005404d8003160e282c57e807d13b9006e00383bb0023013400a80010056026c0168059016200440178a6480230054000802b0136013402c8003240607fc6318c4b0a9202340184001804600540268001138a039400a804d00d628e2000c0250046005400089b913ba27840088007003604ac8e6801701ba038c4e9401b806603ec4e940118ade139c2b5921d13a604ac77191528003005403080070136006c04b80010be20fbc00f8025006a00dc095876d09523c9469881c50c7e019420c86df004e010c71e8ae9190e09bc1ee8115021e004405785b700e203cc3fd85650a7a0504806813515e900de00a8061000e0094370863711ca04f201ac01500c2001c1f78025036e00d43a7876d027e0f9a01ac01500c206dc44e8007013617c400080250f0e1e2c36f83f9004e010c09586370006454c01a8f0514c9009e01389bf121500960118015000601344d48b0714be2cbc4fa856f00c2026c2f88007151640341b881b71e3e04ac3b680428047008c0f68003004a182c02c8037017a02140618a071416013c50940c386aa2aa40628a65203a032c2b78ebb222e457c00b81ef053e195432e40858c16021413e40bd800602de5838051017a037a042c54906aa2aa201bc0230c1607b40018029006e152403e827c806f07b4011860b005200dc0aa8ebb03e2445a014c003005100de0f6802300b21c9436f8037141601f65138aa8806f01340f680030a1e137c2738007006e201475d80170e4e006202cc04d00b10096011804d004a28a402681ed016d00960118003004a28045328a8b00fa2a02037c06f0a1d01f61aa915308520fe4061402580460134001802516822bf455b8a1912fe2c9c099915306aa44c4201856f028e050c2008429053207bc12384e10bb500960f68025127e02c4901814100ad0096012807d009a008c1b881ed0006033c1fc8159071901f6026802306e207b400186df00fa02141c681ff18c6312c03789e4810b07b401186df00fa00961b88003071a050401288bd00ad00960a0835708ca444c80e801700de009203ec003160e282c0588aa913ca308c29c936c800b019c02686410db2352400240578b9617bc07f92f28047039400ac003009a2a845488a251406015c03e80150046273c0658165002d008e04288f91522015c1dd8683087209b4033841700461e1a065c05f017a27aa042c04d144a2a44001807d1542280c00a8057151a059400b80850196001a03ec0571522280c0018aa101ce273c03e806f203a143c232866f09be139c00b8007057a0634798880481cf2a4450180031542035454680e3a2a60fe41aa806f13ca1ca436f800f01b3380c09540d5877604da02bca9114060134512800300562a8400a854902d629841c5829700ae035c00380d502561db44e584650a260c640a740d58dc227ec189872481a70174093810281a3000c028406b813600ac0268a290006297c0308a2310ba01aa065c4e71ffe2a52029c00300a5031e36f81c5025502ee0db80f6812727d45a08ac10126032427380de816b0504093805d0b461194113850d09be040a048c549233e3aec04840b3a4062732016c04d005902c602a9160814711d46ab886d18b6))) (q (ReplayFast.packedGroup 5 0x1aac0a081f5003a0322009c001062e02ec707400f8002002c00180050c16003405389f50a9202d43558297053e0c5c18c80170f4e1c9461083f90032001a006c12700ba352c00480050c16000c04c400b809a0014305800314be28e44e2800b00ba049c05a804903fa376c0db84df00f5002e02680050c1600041e1806280130014004800d001601340078a29148e02a400881270026137c8cf824b138a2314232886c8027002c002804d001200340078a4701a600460548e9e801f001430580030ab200240068549001600041e180110cfe1c94007808b0dbe04ac00b876d0c7e1a5c34c848f100a001c6b8801309ce3ffc7a082f51425004e24780d2802300041b98005001a002c004860b071a05040088ffb018a3a7c093811301d20332008c005000200341b9838d028200242a4800b06aa004408980130b6e467c46c89c31d3e090c210804b13c1004e005800106e60e340a081130b4a16843a68bfd10e226e2008c005000200341b9838d02820f0c00485490016119443684df00220324528800700ee005c8f98e45025635848048da28023119443684df0b6e16448cf88d9084243cc2ea80cc801b0024554800d14e22aa49768000801b0d54505400b800a182c005800d15ea05748288af6801b003400380010026002c875829706e60e3402a8009002a004400b401580162bd4002860b002600041b9838d001a001c875814502962aa449d80030ca60a6c23581810fc229c460e91e501e22472006c00b002600041b9804d21d60a5c610803f002d002e005801500160004002801321d60a5c1b9838d001a00242a480670036001c03b80171392028c3be877f17fa06e443a400b80020014005801280372944273846508ea48740478016801b00040098005001a002e06090eb052e031482585b9001500360008005001a006c4ef8be114ed006e006800100260dcc004801b071a454c43a401b801a0014004854900260004305801b233e3afc09c401b87f2019c004842100d1005603380210011003601c800500120004009837300ce0e340a08015036e003426f8ddb013e08541218c3a802b0004009806701d5004e02680128023006c5054009800a182c026800100062c1c52f837307160a5c0048b1d165e2bfc7cd800ba0a2005c232818d1396001c092812a80130024026800314be00041e180f7036e328c8794009800a182c0268003016e297a002c003000a2d04004803b160d00260028003009a2d040008a5f135244040a0805703fd0016002800700020f0c0268011002a011c57e8ab71432002c1aa82f5002e002464f829713ce006e17a89fb02ce3d7c09540158002) (q (ReplayFast.packedGroup 4 0x2400683c3000628e45208d2f138a159c2c5904b18c6005c02f809c800f004c0058009000e277c002800f0002182c006801106e6019c3c58a7707f21d9c8f6910103de038498d40138016002400389df000a003c000860b001a0044033919f0f160fe407a4007800a0004305800b001a0024008837300ce16e42b385892096388c23280170f1623341fc800723a626e2008caf502ba01548394009800a002c033860b001200041e18003014200440ae80790ab2089c2e8878f02f63d2a008c009000a002c007806702a5003e0098001000600440038a2105ea003a009c003001600040268a5f1bee4402008c04d0006297c002860b01a1003e00483f30016019c13483bb0d6a021c083400d800201340058067000a00240018b0b148e2bdc59785491d7e05444f0400b800a0004001804d0016291c57b8b2f001a27840aa8a131bb6137c00780171dae47340bb82e90256368c003400f8196034a006c00907e60004005804d148e000c5978a1314f244c48898297002e30840b380068017002400583f30be609a40b184ab001a044c2f08c39088500360058009000a17cc0b183f304d236ca005c00b0ade00142fb8001000648e44fa801113b9002e0058001000a182c001800d141602d4880400d8002002c00180050c16003400789dd0026) (ReplayFast.packedGroup 0 0x60f04000400391b600060038001000a182c005800f009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41081 : (runProg 6 (evenMask 217) (s41081,get4 s41081 0) p41081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h86 h91 h100 h102 h107 h111 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s41081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z679,(R (R (R Z5220 u60 60) u86 86) u91 91),Z679,Z679⟩,⟨Z1558,Z6730,Z1558,Z1558⟩,⟨Z2423,(R Z7200 u116 116),Z2423,Z2423⟩⟩,⟨⟨(R Z164 u20 20),Z4059,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u1 Z823 1),(R (R Z5492 u60 60) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6831,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2632,Z7418,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),Z4447,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1049,(R (R Z5741 u60 60) u102 102),Z1049,Z1049⟩,⟨(R Z1922 u102 102),Z6906,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2858,Z7599,Z2858,Z2858⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4666 u60 60),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u121 Z1279 121),(R Z6226 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z7020 u116 116),Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z705,(R (R Z5310 u60 60) u86 86),Z705,Z705⟩,⟨Z1614,Z6756,Z1614,Z1614⟩,⟨Z2493,Z7259,Z2493,Z2493⟩⟩,⟨⟨Z263,(R Z4204 u86 86),Z263,Z263⟩,⟨Z884,(R Z5584 u60 60),Z884,Z884⟩,⟨Z1782,Z6849,Z1782,Z1782⟩,⟨Z2665,(R Z7466 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4505 u60 60) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5794 u60 60) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z6934,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7634,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z588 76),Z4711,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1339,(R Z6442 u116 116),Z1339,Z1339⟩,⟨Z2186,Z7064,Z2186,Z2186⟩,⟨Z3326,(R (R Z7768 u28 28) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),(R Z5380 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1657 u128 128),Z6785,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2538 121),Z7301,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4263,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z943,(R Z5650 u60 60),Z943,Z943⟩,⟨Z1824,Z6869,Z1824,Z1824⟩,⟨Z2749,Z7508,Z2749,Z2749⟩⟩,⟨⟨Z440,(R Z4554 u107 107),Z440,Z440⟩,⟨(R u71 Z1167 71),(R Z5850 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,Z6963,Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z7673,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z611,Z4947,Z611,Z611⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6602,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2264 u12 12),Z7122,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,Z7808,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z790 76),(R (R Z5429 u60 60) u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1704 65),Z6810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7360 u28 28) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4343 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5688 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1873,Z6887,Z1873,Z1873⟩,⟨Z2826,(R Z7554 u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z478 76),(R Z4603 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1215 84),Z6030,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2081 u100 100),(R Z6990 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,(R Z7716 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z644,(R (R Z5027 u60 60) u107 107),Z644,Z644⟩,⟨(R Z1495 u125 125),Z6713,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7155 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3445,(R Z7831 u111 111),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3522,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z684,(R (R (R Z5256 u60 60) u86 86) u100 100),Z684,Z684⟩,⟨Z1574,Z6740,Z1574,Z1574⟩,⟨(R Z2427 u63 63),Z7209,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4078 u102 102),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u65 Z847 65),(R (R Z5504 u60 60) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u102 102),(R Z6836 u111 111),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,Z7428,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),(R Z4463 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1070 u86 86),(R Z5757 u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,(R Z6915 u116 116),Z1931,Z1931⟩,⟨Z2863,(R Z7615 u111 111),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z576 76),Z4679,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1296,Z6318,Z1296,Z1296⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7026,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7751 u28 28) u111 111),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z714 7),(R Z5350 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6760,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7275 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z268,(R Z4216 u86 86),Z268,Z268⟩,⟨(R u84 Z894 84),(R (R Z5606 u60 60) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,Z6857,Z1791,Z1791⟩,⟨Z2678,Z7474,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z402 1),(R Z4514 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),(R (R Z5805 u60 60) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6939,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7641 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4724 u60 60),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1361,Z6474,Z1361,Z1361⟩,⟨Z2194,Z7075,Z2194,Z2194⟩,⟨Z3355,Z7776,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z773,Z5390,Z773,Z773⟩,⟨(R u1 Z1666 1),(R Z6791 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7314,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4291,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z997 84),(R (R (R Z5661 u60 60) u100 100) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1828,Z6873,Z1828,Z1828⟩,⟨Z2761,Z7516,Z2761,Z2761⟩⟩,⟨⟨Z459,Z4566,Z459,Z459⟩,⟨(R u71 Z1174 71),(R Z5864 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,Z6973,Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z7677,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z621,(R (R Z4955 u91 91) u102 102),Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6618 u111 111),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2280,(R Z7133 u28 28),Z2280,Z2280⟩,⟨Z3413,(R (R Z7815 u111 111) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨(R u76 Z796 76),(R (R Z5448 u91 91) u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1717,Z6814,Z1717,Z1717⟩,⟨(R Z2607 u116 116),(R Z7381 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4363 u60 60) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,(R Z5698 u100 100),Z1023,Z1023⟩,⟨Z1885,(R Z6891 u28 28),Z1885,Z1885⟩,⟨Z2838,Z7572,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z482 76),Z4623,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1227 84),Z6054,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),(R Z6996 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7721 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z650,Z5042,Z650,Z650⟩,⟨(R Z1499 u125 125),Z6717,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),(R Z7160 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R Z7838 u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z692,(R (R Z5275 u60 60) u86 86),Z692,Z692⟩,⟨Z1582,Z6744,Z1582,Z1582⟩,⟨Z2463,Z7227,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5540 u60 60) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R Z6841 u28 28),Z1767,Z1767⟩,⟨Z2657,(R Z7446 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z365 71),(R Z4482 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1075,(R Z5772 u60 60),Z1075,Z1075⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6922 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2868 127),(R Z7620 u111 111),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4687 u60 60),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6358,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2164,Z7045,Z2164,Z2164⟩,⟨Z3317,(R (R Z7757 u28 28) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z722 7),(R Z5365 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z6764,Z1640,Z1640⟩,⟨Z2507,(R Z7285 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z284,(R Z4236 u86 86),Z284,Z284⟩,⟨(R u84 Z906 84),(R Z5630 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6861 u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2719,(R Z7481 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),(R Z4530 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R Z5821 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z6949 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2920,Z7653,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4925 u86 86) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1432 76),Z6518,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2204,Z7084,Z2204,Z2204⟩,⟨Z3373,(R Z7785 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3727,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z780 u12 12),Z5400,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),Z6798,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z7337,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z316 7),(R Z4305 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1002 84),(R Z5668 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1832,(R Z6878 u111 111),Z1832,Z1832⟩,⟨(R Z2769 u125 125),(R Z7525 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4581 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1186,Z5962,Z1186,Z1186⟩,⟨Z2054,Z6977,Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z7692 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,(R Z4979 u100 100),Z628,Z628⟩,⟨Z1474,Z6638,Z1474,Z1474⟩,⟨(R (R Z2289 u100 100) u107 107),Z7146,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3422,Z7819,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z800,(R (R (R Z5462 u60 60) u91 91) u102 102),Z800,Z800⟩,⟨Z1725,Z6818,Z1725,Z1725⟩,⟨(R Z2612 u116 116),(R Z7386 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4403,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1028,(R (R Z5705 u60 60) u100 100),Z1028,Z1028⟩,⟨Z1897,Z6895,Z1897,Z1897⟩,⟨(R Z2850 u63 63),(R Z7589 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z486,(R Z4644 u60 60),Z486,Z486⟩,⟨(R u57 Z1239 57),Z6074,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z7003,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7729,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R Z5049 u60 60),Z654,Z654⟩,⟨(R u126 Z1539 126),(R Z6721 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2390 126),(R Z7165 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R (R Z7849 u111 111) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z701,(R (R Z5296 u60 60) u86 86),Z701,Z701⟩,⟨(R u127 Z1594 127),Z6750,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7246 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4116 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z869,(R Z5570 u60 60),Z869,Z869⟩,⟨Z1773,(R (R Z6845 u28 28) u111 111),Z1773,Z1773⟩,⟨(R Z2661 u116 116),Z7454,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4491 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,(R Z5781 u60 60),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6926,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,(R Z7628 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z584 76),Z4699,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1325,(R Z6394 u116 116),Z1325,Z1325⟩,⟨Z2177,Z7059,Z2177,Z2177⟩,⟨Z3321,(R Z7762 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z736 71),(R (R Z5371 u60 60) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z6773,Z1649,Z1649⟩,⟨(R u57 Z2521 57),(R Z7297 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4246 u60 60) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z932,Z5639,Z932,Z932⟩,⟨Z1820,Z6865,Z1820,Z1820⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7503,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4543 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z5835 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6954,Z2030,Z2030⟩,⟨(R (R Z2929 u116 116) u128 128),Z7663,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4935 u60 60) u86 86),Z602,Z602⟩,⟨(R u76 Z1436 76),(R Z6550 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2243,Z7107,Z2243,Z2243⟩,⟨Z3380,Z7799,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z784 u12 12),(R Z5406 u60 60),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1698 65),Z6805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7347,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4328 u91 91) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),(R (R Z5676 u100 100) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1836,(R Z6883 u116 116),Z1836,Z1836⟩,⟨(R u126 Z2803 126),Z7540,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z472,(R Z4591 u107 107),Z472,Z472⟩,⟨(R Z1203 u20 20),Z5998,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6982 u28 28),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7705,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z635,(R (R Z5000 u60 60) u100 100),Z635,Z635⟩,⟨Z1481,(R Z6682 u116 116),Z1481,Z1481⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7150 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3428,(R Z7825 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z808,(R (R (R Z5479 u60 60) u91 91) u107 107),Z808,Z808⟩,⟨Z1735,Z6823,Z1735,Z1735⟩,⟨Z2619,Z7405,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),(R Z4416 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1041,(R (R Z5730 u60 60) u102 102),Z1041,Z1041⟩,⟨Z1914,(R Z6899 u116 116),Z1914,Z1914⟩,⟨Z2854,(R Z7593 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z515 u12 12),Z4659,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1251 57),Z6126,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),(R Z7014 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5206 u60 60) u86 86),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z6725,Z1553,Z1553⟩,⟨Z2403,Z7189,Z2403,Z2403⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z680,(R (R Z5233 u60 60) u86 86),Z680,Z680⟩,⟨Z1559,Z6732,Z1559,Z1559⟩,⟨(R Z2424 u63 63),Z7201,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4063 u91 91),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u65 Z840 65),(R Z5495 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6832,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2633,(R Z7420 u111 111),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z342 7),Z4451,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1060,(R (R Z5745 u60 60) u102 102),Z1060,Z1060⟩,⟨Z1923,(R Z6907 u28 28),Z1923,Z1923⟩,⟨(R u127 Z2859 127),(R Z7609 u111 111),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4667 u60 60),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1280 121),Z6234,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z7022,Z2140,Z2140⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7748 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z707 7),(R (R Z5325 u60 60) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6757,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2495,Z7272,Z2495,Z2495⟩⟩,⟨⟨Z265,(R (R Z4207 u86 86) u100 100),Z265,Z265⟩,⟨(R Z885 u20 20),(R Z5591 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1787,Z6850,Z1787,Z1787⟩,⟨Z2667,Z7468,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4506 u60 60) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R Z5797 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6936 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7635,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4715 u60 60),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1340,Z6446,Z1340,Z1340⟩,⟨Z2187,(R Z7072 u28 28),Z2187,Z2187⟩,⟨Z3351,Z7769,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,(R Z5383 u107 107),Z758,Z758⟩,⟨(R Z1658 u128 128),Z6786,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2541 121),Z7303,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4267 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z947 84),(R (R Z5653 u100 100) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,Z6870,Z1825,Z1825⟩,⟨Z2755,(R Z7509 u111 111),Z2755,Z2755⟩⟩,⟨⟨Z446,(R Z4555 u107 107),Z446,Z446⟩,⟨(R u71 Z1169 71),(R Z5855 u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,Z6964,Z2038,Z2038⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7674,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z615,Z4948,Z615,Z615⟩,⟨Z1447,Z6606,Z1447,Z1447⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7130 u28 28),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3388,(R Z7810 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z791 76),(R Z5436 u91 91),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1706,Z6811,Z1706,Z1706⟩,⟨Z2592,Z7364,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z326 71),(R Z4344 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5689 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1874,Z6888,Z1874,Z1874⟩,⟨Z2828,(R Z7555 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4614 u60 60) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1217,Z6038,Z1217,Z1217⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6992 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3032 57),Z7718,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,(R Z5034 u60 60),Z646,Z646⟩,⟨(R Z1496 u125 125),Z6714,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7156 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3446,(R Z7832 u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z686,(R (R (R Z5266 u60 60) u86 86) u102 102),Z686,Z686⟩,⟨(R Z1577 u63 63),Z6741,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,(R Z7217 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4082,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u65 Z849 65),(R (R Z5506 u60 60) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6837 u116 116),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2652,Z7436,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),(R Z4464 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1072 u86 86),(R (R Z5759 u60 60) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1937,Z6917,Z1937,Z1937⟩,⟨Z2864,(R Z7616 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z577 76),Z4683,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6334,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7028 u111 111),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z7752 u28 28) u116 116),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z716 7),(R Z5356 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,(R Z6761 u111 111),Z1633,Z1633⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7276 u116 116),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4220 u86 86) u107 107),Z269,Z269⟩,⟨Z899,(R Z5615 u60 60),Z899,Z899⟩,⟨Z1803,Z6858,Z1803,Z1803⟩,⟨(R Z2689 u20 20),Z7475,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4518 u102 102) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1139 7),(R (R Z5809 u60 60) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6940,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2907,(R Z7646 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4922 u86 86) u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6486 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2196,Z7076,Z2196,Z2196⟩,⟨Z3357,(R Z7780 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z774,Z5393,Z774,Z774⟩,⟨(R u1 Z1672 1),Z6793,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z7322 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4295,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z998 84),(R Z5664 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1829,Z6874,Z1829,Z1829⟩,⟨Z2764,Z7518,Z2764,Z2764⟩⟩,⟨⟨Z460,Z4567,Z460,Z460⟩,⟨(R u71 Z1175 71),(R Z5866 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,Z6974,Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z7678,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z623,(R Z4962 u91 91),Z623,Z623⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6622 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2281 76),(R (R Z7135 u28 28) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3415,(R Z7816 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u76 Z797 76),(R (R (R Z5452 u60 60) u91 91) u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1720,(R Z6815 u111 111),Z1720,Z1720⟩,⟨(R Z2608 u116 116),Z7383,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4364 u60 60) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1024,(R Z5699 u100 100),Z1024,Z1024⟩,⟨Z1888,Z6892,Z1888,Z1888⟩,⟨(R Z2847 u63 63),(R Z7578 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z483,Z4631,Z483,Z483⟩,⟨Z1228,Z6058,Z1228,Z1228⟩,⟨(R u57 Z2091 57),(R (R Z6998 u28 28) u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z7722,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,Z5043,Z651,Z651⟩,⟨(R u126 Z1530 126),Z6718,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2380 126),(R Z7161 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R Z7842 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z693,(R (R (R Z5283 u60 60) u86 86) u107 107),Z693,Z693⟩,⟨(R u127 Z1583 127),(R Z6745 u111 111),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2472,Z7232,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),(R Z5549 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,(R Z6842 u28 28),Z1768,Z1768⟩,⟨Z2658,(R Z7447 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),(R Z4483 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1077,Z5774,Z1077,Z1077⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6923,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2869 127),(R Z7621 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4688 u60 60),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1316,Z6370,Z1316,Z1316⟩,⟨Z2166,Z7047,Z2166,Z2166⟩,⟨Z3318,(R Z7759 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z723 7),(R Z5366 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,Z6766,Z1643,Z1643⟩,⟨(R u57 Z2509 57),(R Z7288 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4239 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z910,Z5634,Z910,Z910⟩,⟨(R (R Z1816 u100 100) u107 107),Z6862,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2735,(R Z7491 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),(R Z4531 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5826 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6950,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7654,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4926 u86 86) u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1433,(R Z6526 u116 116),Z1433,Z1433⟩,⟨Z2206,Z7089,Z2206,Z2206⟩,⟨Z3375,Z7786,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z781 u12 12),(R Z5401 u60 60),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1692 65),Z6799,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z7338,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),(R Z4306 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1004 84),(R Z5669 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1833,(R Z6879 u116 116),Z1833,Z1833⟩,⟨(R Z2770 u125 125),(R Z7526 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4582 u60 60),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1196,Z5974,Z1196,Z1196⟩,⟨Z2055,Z6978,Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,(R Z4989 u60 60),Z629,Z629⟩,⟨Z1475,(R Z6646 u116 116),Z1475,Z1475⟩,⟨Z2295,Z7147,Z2295,Z2295⟩,⟨Z3424,(R Z7821 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u76 Z801 76),(R Z5466 u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1726,(R Z6819 u28 28),Z1726,Z1726⟩,⟨Z2613,Z7387,Z2613,Z2613⟩⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨Z1030,(R Z5714 u102 102),Z1030,Z1030⟩,⟨Z1908,Z6896,Z1908,Z1908⟩,⟨(R Z2851 u63 63),(R Z7590 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z491,Z4651,Z491,Z491⟩,⟨(R u57 Z1242 57),Z6082,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z7009,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u128 128),(R Z7734 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z657,(R Z5052 u60 60),Z657,Z657⟩,⟨(R u126 Z1542 126),Z6722,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),(R Z7168 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,(R Z7851 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3608,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z702,(R (R Z5301 u60 60) u86 86),Z702,Z702⟩,⟨(R u127 Z1595 127),Z6751,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z7251 u28 28),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4196 u86 86) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z873,(R Z5575 u60 60),Z873,Z873⟩,⟨Z1776,(R (R Z6846 u28 28) u116 116),Z1776,Z1776⟩,⟨(R Z2662 u116 116),Z7455,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4498 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5784 u60 60),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),Z6927,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2885,(R (R Z7630 u111 111) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z585 76),(R Z4701 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1336,(R Z6410 u28 28),Z1336,Z1336⟩,⟨Z2180,Z7060,Z2180,Z2180⟩,⟨Z3322,(R (R Z7763 u28 28) u111 111),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z739 71),Z5375,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1654 u128 128),Z6775,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2524 57),Z7298,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4247 u60 60) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z938 u20 20),(R Z5641 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1821,(R Z6866 u111 111),Z1821,Z1821⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7504,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4545 u60 60) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z5841 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,Z6955,Z2032,Z2032⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7665 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z603,(R Z4940 u100 100),Z603,Z603⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z6562 u28 28) u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2244,(R Z7108 u28 28),Z2244,Z2244⟩,⟨Z3382,(R Z7800 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z785 76),(R Z5410 u60 60),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1700 65),Z6806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7355 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4332 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z5678 u60 60) u100 100) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1837,Z6884,Z1837,Z1837⟩,⟨(R u126 Z2809 126),Z7546,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,(R Z4594 u107 107),Z473,Z473⟩,⟨(R Z1205 u20 20),Z6002,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6983,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7706,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z637,(R Z5008 u102 102),Z637,Z637⟩,⟨Z1484,(R Z6694 u116 116),Z1484,Z1484⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7152,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3430,(R Z7827 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,⟨Z811,(R (R Z5486 u60 60) u91 91),Z811,Z811⟩,⟨Z1736,(R Z6827 u116 116),Z1736,Z1736⟩,⟨Z2620,(R Z7413 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),(R Z4427 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1044,(R Z5734 u102 102),Z1044,Z1044⟩,⟨(R Z1919 u102 102),Z6900,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R (R Z7594 u28 28) u111 111),Z2855,Z2855⟩⟩,⟨⟨(R Z518 u12 12),Z4662,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1268 121),Z6138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z7015,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7741 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5215 u86 86) u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z6726,Z1554,Z1554⟩,⟨Z2405,Z7195,Z2405,Z2405⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z682,(R Z5243 u86 86),Z682,Z682⟩,⟨Z1564,Z6733,Z1564,Z1564⟩,⟨(R Z2425 u63 63),Z7203,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4064 u91 91),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u65 Z843 65),(R (R Z5497 u60 60) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6833,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2634 u179 179),(R Z7424 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u7 Z343 7),Z4452,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1064,(R (R Z5748 u60 60) u102 102),Z1064,Z1064⟩,⟨Z1925,Z6910,Z1925,Z1925⟩,⟨(R u127 Z2860 127),Z7612,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4668 u60 60),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1282 u91 91),Z6262,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2145,Z7023,Z2145,Z2145⟩,⟨(R u127 Z3255 127),(R Z7749 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z710 7),(R Z5338 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2498,Z7273,Z2498,Z2498⟩⟩,⟨⟨Z266,(R (R Z4211 u86 86) u102 102),Z266,Z266⟩,⟨(R Z887 u20 20),(R (R Z5596 u60 60) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,(R Z6854 u116 116),Z1788,Z1788⟩,⟨Z2669,Z7469,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4507 u60 60) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),(R Z5798 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6937,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7637,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4716 u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1355,Z6450,Z1355,Z1355⟩,⟨Z2188,Z7073,Z2188,Z2188⟩,⟨Z3352,Z7770,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z768,(R Z5386 u107 107),Z768,Z768⟩,⟨Z1659,Z6787,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z7308,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4271 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z950 84),(R (R Z5656 u100 100) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1826,(R Z6871 u111 111),Z1826,Z1826⟩,⟨Z2757,(R Z7510 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z450,Z4559,Z450,Z450⟩,⟨(R u71 Z1171 71),(R Z5858 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6965,Z2041,Z2041⟩,⟨(R u121 Z2949 121),(R Z7675 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z618,(R Z4950 u60 60),Z618,Z618⟩,⟨Z1461,Z6610,Z1461,Z1461⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7131 u28 28),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3390,(R Z7812 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z794,(R (R Z5441 u60 60) u91 91),Z794,Z794⟩,⟨Z1712,Z6812,Z1712,Z1712⟩,⟨Z2596,(R Z7375 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z327 71),(R Z4352 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5691 u60 60) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1876,Z6889,Z1876,Z1876⟩,⟨Z2829,(R Z7559 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4615 u60 60) u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1225 84),Z6042,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z6994 u28 28),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7719,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z5038,Z647,Z647⟩,⟨(R Z1497 u125 125),Z6715,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z7158,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,Z7833,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z687,(R Z5270 u86 86),Z687,Z687⟩,⟨(R Z1579 u63 63),Z6742,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2459,Z7218,Z2459,Z2459⟩⟩,⟨⟨Z194,(R Z4086 u107 107),Z194,Z194⟩,⟨(R u65 Z851 65),(R Z5519 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6838,Z1765,Z1765⟩,⟨Z2655,Z7437,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4470 u100 100) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1073 u86 86),(R Z5766 u60 60),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6919,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2865 127),Z7618,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4685 u60 60),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6342 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7029 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7753 u28 28),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z719 7),(R (R Z5361 u60 60) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z6762 u116 116),Z1637,Z1637⟩,⟨(R (R Z2505 u111 111) u128 128),Z7278,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨Z270,(R Z4227 u86 86),Z270,Z270⟩,⟨(R u84 Z904 84),(R (R Z5623 u60 60) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6859,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2690 u20 20) u60 60),(R Z7476 u111 111),(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4523 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R (R Z5812 u60 60) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6942,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2908,(R Z7647 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z594 76),(R Z4923 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6502,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2198,Z7078,Z2198,Z2198⟩,⟨Z3359,Z7782,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z778,(R Z5395 u60 60),Z778,Z778⟩,⟨(R u1 Z1677 1),Z6794,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2550 121),Z7326,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4299,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),(R Z5666 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1830,(R Z6875 u111 111),Z1830,Z1830⟩,⟨(R Z2766 u125 125),(R Z7519 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4571,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1182,(R Z5869 u60 60),Z1182,Z1182⟩,⟨Z2052,Z6975,Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z7690 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z625,(R (R Z4964 u60 60) u91 91),Z625,Z625⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6626,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2284 76),Z7139,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3417,(R Z7817 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z798,(R (R Z5458 u91 91) u102 102),Z798,Z798⟩,⟨Z1723,(R Z6816 u116 116),Z1723,Z1723⟩,⟨(R Z2610 u116 116),Z7384,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4379 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1025,(R (R Z5700 u60 60) u100 100),Z1025,Z1025⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,⟨Z2848,Z7582,Z2848,Z2848⟩⟩,⟨⟨Z484,(R Z4641 u60 60),Z484,Z484⟩,⟨(R Z1232 u86 86),(R Z6062 u28 28),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u57 Z2093 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7723,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z652,(R Z5045 u60 60),Z652,Z652⟩,⟨(R u126 Z1533 126),Z6719,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2384 126),Z7162,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R Z7844 u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z699,(R (R Z5290 u60 60) u86 86),Z699,Z699⟩,⟨(R u127 Z1588 127),(R Z6746 u116 116),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7239,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4111,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z859,(R (R Z5557 u60 60) u107 107),Z859,Z859⟩,⟨Z1770,(R Z6843 u28 28),Z1770,Z1770⟩,⟨Z2659,(R Z7448 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),(R Z4486 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1079,Z5775,Z1079,Z1079⟩,⟨Z1977,Z6924,Z1977,Z1977⟩,⟨Z2874,Z7622,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z582 76),Z4695,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1319,Z6382,Z1319,Z1319⟩,⟨Z2171,(R Z7051 u116 116),Z2171,Z2171⟩,⟨Z3319,(R (R Z7760 u28 28) u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z725 7),(R Z5367 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,Z6770,Z1644,Z1644⟩,⟨(R u57 Z2512 57),(R (R Z7290 u111 111) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4240 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z915 u86 86),Z5635,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1817 u107 107),Z6863,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,Z7495,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),(R Z4535 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z5830 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6951,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7660,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4932 u86 86),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6538 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2207,(R Z7097 u28 28),Z2207,Z2207⟩,⟨Z3376,Z7797,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z782,Z5403,Z782,Z782⟩,⟨(R u65 Z1694 65),Z6800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,(R Z7340 u111 111),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z318 71),(R Z4307 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1007 84),(R (R Z5670 u60 60) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1834,Z6880,Z1834,Z1834⟩,⟨(R Z2771 u125 125),(R (R Z7529 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4583 u60 60),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1197,Z5986,Z1197,Z1197⟩,⟨Z2064,(R Z6979 u111 111),Z2064,Z2064⟩,⟨(R u121 Z2963 121),Z7698,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,(R Z4995 u100 100),Z631,Z631⟩,⟨Z1476,Z6650,Z1476,Z1476⟩,⟨Z2310,Z7148,Z2310,Z2310⟩,⟨Z3425,Z7822,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u76 Z802 76),(R Z5469 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1729,Z6820,Z1729,Z1729⟩,⟨Z2617,Z7399,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z335 7),Z4408,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1032,(R (R Z5715 u60 60) u102 102),Z1032,Z1032⟩,⟨Z1909,Z6897,Z1909,Z1909⟩,⟨Z2852,(R Z7591 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z6094 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z7010,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3121 u116 116),(R Z7735 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z663,(R Z5054 u60 60),Z663,Z663⟩,⟨(R u126 Z1545 126),Z6723,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2396 u102 102),(R (R Z7170 u111 111) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3491,(R (R Z7852 u111 111) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z703,(R (R Z5305 u60 60) u86 86),Z703,Z703⟩,⟨(R Z1600 u91 91),Z6753,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7252 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4200 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z881,(R Z5579 u60 60),Z881,Z881⟩,⟨Z1777,(R Z6847 u28 28),Z1777,Z1777⟩,⟨(R Z2663 u116 116),Z7461,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z386,(R Z4499 u100 100),Z386,Z386⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5786 u60 60),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z6928,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,(R Z7631 u111 111),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z586 76),(R Z4703 u60 60),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1337,Z6418,Z1337,Z1337⟩,⟨Z2183,Z7061,Z2183,Z2183⟩,⟨Z3323,(R (R Z7764 u28 28) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R u71 Z742 71),Z5376,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u128 128),(R Z6777 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2525 57),Z7299,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4248 u60 60) u86 86),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z940 u20 20),(R Z5645 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R Z6867 u116 116),Z1822,Z1822⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7506,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4546 u60 60) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R Z5845 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2033,(R Z6957 u116 116),Z2033,Z2033⟩,⟨(R u57 Z2945 57),Z7667,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z605,(R Z4941 u102 102),Z605,Z605⟩,⟨(R u84 Z1438 84),Z6570,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2247,Z7112,Z2247,Z2247⟩,⟨Z3384,(R Z7801 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z787,(R Z5413 u60 60),Z787,Z787⟩,⟨(R u65 Z1701 65),(R Z6808 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7356 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4336 u91 91) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),(R Z5680 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1838,Z6885,Z1838,Z1838⟩,⟨(R (R Z2821 u86 86) u102 102),Z7552,(R (R Z2821 u86 86) u102 102),(R (R Z2821 u86 86) u102 102)⟩⟩,⟨⟨Z476,(R Z4595 u107 107),Z476,Z476⟩,⟨(R Z1207 u20 20),Z6010,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6986,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7712,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z638,(R (R Z5010 u60 60) u102 102),Z638,Z638⟩,⟨Z1485,(R (R Z6702 u111 111) u116 116),Z1485,Z1485⟩,⟨Z2339,Z7153,Z2339,Z2339⟩,⟨Z3441,(R Z7828 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3966 u60 60),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u1 Z814 1),(R Z5490 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z6829 u28 28),Z1746,Z1746⟩,⟨Z2623,Z7416,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),Z4431,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,(R (R Z5736 u60 60) u102 102),Z1046,Z1046⟩,⟨(R Z1920 u102 102),Z6903,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2856 127),(R (R Z7595 u28 28) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z519,Z4663,Z519,Z519⟩,⟨(R u121 Z1270 121),Z6154,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z7016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R Z7743 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5216 u86 86) u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1555,Z6727,Z1555,Z1555⟩,⟨Z2406,Z7196,Z2406,Z2406⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z683,(R (R Z5245 u60 60) u86 86),Z683,Z683⟩,⟨Z1565,(R Z6738 u28 28),Z1565,Z1565⟩,⟨(R Z2426 u63 63),Z7204,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u84 Z179 84),Z4071,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z845 65),(R (R Z5501 u60 60) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),Z6834,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2635 u179 179),Z7427,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 Z344 7),Z4455,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1067,(R (R Z5750 u60 60) u102 102),Z1067,Z1067⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,⟨(R u127 Z2862 127),Z7614,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4675,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1288,Z6294,Z1288,Z1288⟩,⟨Z2151,(R Z7025 u116 116),Z2151,Z2151⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7750 u28 28),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z713 7),Z5348,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6759,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2501 u111 111) u128 128),Z7274,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨Z267,(R Z4215 u86 86),Z267,Z267⟩,⟨(R u84 Z892 84),(R Z5601 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z6856,Z1790,Z1790⟩,⟨Z2672,(R Z7472 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4508 u60 60) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R Z5800 u60 60) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6938,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2903 u64 64) u184 184),Z7639,(R (R Z2903 u64 64) u184 184),(R (R Z2903 u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4723 u60 60),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1358,Z6462,Z1358,Z1358⟩,⟨Z2193,Z7074,Z2193,Z2193⟩,⟨Z3353,(R Z7774 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z772,(R (R Z5388 u60 60) u107 107),Z772,Z772⟩,⟨(R u1 Z1663 1),Z6788,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z7310 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4283,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z969 u91 91),(R (R Z5660 u100 100) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1827,(R Z6872 u116 116),Z1827,Z1827⟩,⟨Z2758,Z7513,Z2758,Z2758⟩⟩,⟨⟨Z457,Z4563,Z457,Z457⟩,⟨(R u71 Z1172 71),(R Z5860 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R Z6972 u28 28),Z2042,Z2042⟩,⟨(R u121 Z2951 121),(R Z7676 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z620,(R (R Z4954 u91 91) u100 100),Z620,Z620⟩,⟨Z1464,Z6614,Z1464,Z1464⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7132 u28 28),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3412,(R Z7813 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R u76 Z795 76),(R (R Z5444 u91 91) u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1713,Z6813,Z1713,Z1713⟩,⟨Z2605,Z7377,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z328 71),(R Z4356 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5696 u60 60) u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1879,Z6890,Z1879,Z1879⟩,⟨Z2832,(R Z7568 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4616 u60 60) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1226 84),Z6046,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),(R Z6995 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7720 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z649,(R Z5040 u60 60),Z649,Z649⟩,⟨(R Z1498 u125 125),Z6716,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7159,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3449,(R Z7835 u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z689,(R Z5273 u86 86),Z689,Z689⟩,⟨Z1581,Z6743,Z1581,Z1581⟩,⟨Z2461,Z7221,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5530 u60 60) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1766,(R Z6840 u28 28),Z1766,Z1766⟩,⟨Z2656,Z7438,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4478 u100 100) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1074 u86 86),Z5770,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6920,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2866 127),Z7619,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4686 u60 60),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6354,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7032 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7754 u28 28),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z720 7),(R (R Z5364 u102 102) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,Z6763,Z1638,Z1638⟩,⟨(R Z2506 u128 128),(R Z7281 u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z271,(R Z4232 u86 86),Z271,Z271⟩,⟨(R u84 Z905 84),Z5625,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1814 u100 100),(R Z6860 u111 111),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2691 u20 20) u60 60),(R Z7477 u116 116),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R (R Z5814 u60 60) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6947,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,(R (R Z7650 u28 28) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z595 76),(R Z4924 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 Z1431 84),Z6514,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2200,Z7083,Z2200,Z2200⟩,⟨Z3372,Z7783,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z779 u12 12),Z5399,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1680 u161 161),Z6795,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u121 Z2551 121),Z7332,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4303,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1001 84),(R Z5667 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1831,(R Z6876 u116 116),Z1831,Z1831⟩,⟨(R Z2767 u125 125),(R Z7520 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4575,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1184,Z5954,Z1184,Z1184⟩,⟨Z2053,Z6976,Z2053,Z2053⟩,⟨(R u121 Z2957 121),(R Z7691 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z626,(R Z4977 u60 60),Z626,Z626⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6634,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2287 76),Z7145,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3420,Z7818,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,(R (R Z5460 u91 91) u102 102),Z799,Z799⟩,⟨Z1724,Z6817,Z1724,Z1724⟩,⟨Z2611,(R Z7385 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z332 71),Z4391,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1027,(R (R Z5703 u60 60) u100 100),Z1027,Z1027⟩,⟨Z1894,Z6894,Z1894,Z1894⟩,⟨(R Z2849 u63 63),(R Z7588 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z485,(R Z4643 u60 60),Z485,Z485⟩,⟨Z1235,Z6070,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z7002,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7728 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z5047,Z653,Z653⟩,⟨(R u126 Z1536 126),Z6720,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),Z7163,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,Z7845,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z700,(R Z5294 u86 86),Z700,Z700⟩,⟨(R u127 Z1589 127),Z6749,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7242,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4115 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z864,(R Z5564 u60 60),Z864,Z864⟩,⟨Z1771,(R Z6844 u28 28),Z1771,Z1771⟩,⟨(R Z2660 u116 116),(R (R Z7451 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4490 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1082,(R Z5777 u60 60),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6925,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,(R Z7625 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z583 76),Z4696,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1322,Z6386,Z1322,Z1322⟩,⟨Z2173,(R Z7058 u28 28),Z2173,Z2173⟩,⟨Z3320,(R (R Z7761 u28 28) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z733 71),(R Z5369 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z6772,Z1646,Z1646⟩,⟨(R u57 Z2518 57),Z7295,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4243 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z917,(R Z5636 u60 60),Z917,Z917⟩,⟨Z1819,Z6864,Z1819,Z1819⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7502 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4539 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R Z5833 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u111 111),Z6953,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2928 u128 128),Z7661,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z599,(R Z4933 u86 86),Z599,Z599⟩,⟨(R u84 Z1435 84),(R Z6542 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2242,Z7101,Z2242,Z2242⟩,⟨Z3378,Z7798,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z783 u12 12),Z5404,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z6804 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,Z7344,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z319 71),(R Z4308 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1008 84),(R (R Z5673 u100 100) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1835,(R (R Z6881 u111 111) u116 116),Z1835,Z1835⟩,⟨(R u126 Z2800 126),Z7533,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4584 u60 60),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1198,(R Z5990 u28 28),Z1198,Z1198⟩,⟨Z2076,(R Z6980 u116 116),Z2076,Z2076⟩,⟨(R (R u121 Z2964 121) u125 125),Z7699,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z632,(R Z4996 u100 100),Z632,Z632⟩,⟨Z1479,(R Z6666 u116 116),Z1479,Z1479⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7149 u111 111),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3427,Z7823,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u76 Z803 76),(R (R Z5471 u60 60) u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1734,Z6822,Z1734,Z1734⟩,⟨Z2618,Z7404,Z2618,Z2618⟩⟩,⟨⟨(R u7 Z336 7),(R Z4415 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1038,(R (R (R Z5723 u60 60) u102 102) u107 107),Z1038,Z1038⟩,⟨Z1911,(R Z6898 u111 111),Z1911,Z1911⟩,⟨(R u127 Z2853 127),(R Z7592 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4655,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),Z6114,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2117 121),(R Z7013 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),(R Z7736 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5204 u86 86),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1547 u86 86),Z6724,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2402,Z7182,Z2402,Z2402⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z704,(R (R Z5308 u60 60) u86 86),Z704,Z704⟩,⟨Z1606,Z6755,Z1606,Z1606⟩,⟨Z2491,(R (R Z7255 u28 28) u116 116),Z2491,Z2491⟩⟩,⟨⟨Z247,(R Z4203 u86 86),Z247,Z247⟩,⟨Z882,(R Z5582 u60 60),Z882,Z882⟩,⟨Z1779,Z6848,Z1779,Z1779⟩,⟨(R Z2664 u116 116),Z7462,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z387,(R Z4502 u100 100),Z387,Z387⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5791 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z6930 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,(R Z7633 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z587 76),(R Z4704 u60 60),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1338,Z6422,Z1338,Z1338⟩,⟨Z2185,Z7062,Z2185,Z2185⟩,⟨Z3325,(R (R (R Z7766 u28 28) u111 111) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z745 71),Z5378,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u128 128),Z6780,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2535 121),Z7300,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4256 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z942 u20 20),(R Z5648 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1823,Z6868,Z1823,Z1823⟩,⟨Z2748,Z7507,Z2748,Z2748⟩⟩,⟨⟨Z436,(R (R Z4548 u60 60) u102 102),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5848 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R Z6961 u28 28),Z2035,Z2035⟩,⟨(R u57 Z2946 57),(R Z7671 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,Z4946,Z609,Z609⟩,⟨(R u76 Z1439 76),Z6586,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2253,(R Z7118 u28 28),Z2253,Z2253⟩,⟨Z3385,(R Z7806 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z788,(R Z5415 u60 60),Z788,Z788⟩,⟨(R u65 Z1703 65),Z6809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7357 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4340 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5685 u60 60) u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,Z6886,Z1871,Z1871⟩,⟨Z2825,Z7553,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z477 76),(R Z4602 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1213 84),(R Z6022 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2080 u102 102),Z6988,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7714,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z641,(R Z5019 u60 60),Z641,Z641⟩,⟨Z1487,(R Z6710 u116 116),Z1487,Z1487⟩,⟨(R (R Z2342 u111 111) u125 125),Z7154,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3443,(R (R Z7830 u111 111) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4055 u86 86),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u1 Z817 1),(R Z5491 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z6830,Z1758,Z1758⟩,⟨Z2629,Z7417,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),Z4443,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1047,(R Z5740 u102 102),Z1047,Z1047⟩,⟨(R Z1921 u102 102),Z6905,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2857,(R Z7596 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z520 76),(R Z4665 u60 60),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1271 121),(R Z6162 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u107 107),Z7017,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3208 126),(R Z7744 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5218 u86 86) u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1556,(R Z6729 u116 116),Z1556,Z1556⟩,⟨Z2412,Z7197,Z2412,Z2412⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41081 ok41081)
