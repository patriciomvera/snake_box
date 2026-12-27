import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981868287690473483) (lf 792718200033984532) (lf 90117)) (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1117012562409111624) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 1130514568150859812) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 12214255627) (lf 7969786155846221561878) (lf 106507)) (node (lf 58827831877675) (lf 1008900880974135340) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 1053965465221333078) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194349) (lf 1130514569895690302) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 828753601907441700) (lf 1812127763)) (node (lf 132504104607889) (lf 8486529193584326639668) (lf 132504104607889) (lf 132504104607889)) (node (lf 134154915848388) (lf 1103489669972656136) (lf 134154915848388) (lf 134154915848388)) (node (lf 2056427) (lf 828747002958528520) (lf 2056427) (lf 2056427))) (node (node (lf 120407194837147) (lf 7822338305145354944536) (lf 972888582535184458) (lf 120407194837147)) (node (lf 16711622839) (lf 9150503897146556252218) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 1103473178237517846) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 909804095509004300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 918820090991050763) (lf 122052099178516) (lf 1597573)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 8855392030659290234956) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 1130512369261789222) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 12885426187) (lf 8191246163922941165590) (lf 95118293082253)) (node (lf 97318390243469) (lf 9150638997438796218412) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167939596) (lf 126458467762266) (lf 5167939596) (lf 5167939596)) (node (lf 811091) (lf 1103512763877933126) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 16643981323) (lf 972878685722574886) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 864791188845625398) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 137998104789004) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 7231862342004387381256) (lf 3162371) (lf 3162371))) (node (node (lf 17594132414484) (lf 9150593950447406153752) (lf 8191327257303536304202) (lf 17594132414484)) (node (lf 34088820293674) (lf 128655343566906) (lf 34088820293674) (lf 34088820293674)) (node (lf 17248821465) (lf 1130525562327777302) (lf 17248821465) (lf 17248821465)) (node (lf 3277119) (lf 7010456379322219577356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 954857688331354156) (lf 111063023042580) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 819749695013699628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 126457528238156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726061) (lf 134705073340458) (lf 15906726061) (lf 15906726061))) (node (node (lf 647175) (lf 13690830859) (lf 8191210137324945391642) (lf 647175)) (node (lf 4228243495) (lf 1026919677798449204) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 126459138850916) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 6124949611188743929864) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 8412490000317058220056) (lf 118759604551722) (lf 819742003734659206)) (node (lf 65424633159703) (lf 8855392018564662329398) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930389) (lf 1103503963892465676) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 7231916385199915925512) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 7822194192156302082076) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893935505438) (lf 12885606464) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8634112179769926238370) (lf 137999715434528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227993) (lf 828753600296828940) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 954862082686615563) (lf 882787994900365334) (lf 319495)) (node (lf 12416508041) (lf 1026915279751938092) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 123159530176596) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503521126143398363182) (lf 1130534360165761072) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1140957193) (lf 131950455947350) (lf 891809487940616224) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8634031088580233429044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1130485978969063432) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 882780298318872584) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165338640520) (lf 102264782405656) (lf 7969885249331675054128) (lf 101165338640520)) (node (lf 135802505322647) (lf 8634112154473037873206) (lf 135802505322647) (lf 135802505322647)) (node (lf 51683154083866) (lf 16443179028) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277079) (lf 8191237149027105013768) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 8412535038512355262492) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 1117004865827602504) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 134706147213344) (lf 65427854647335) (lf 65427854647335)) (node (lf 116557292929035) (lf 7969885229540465754124) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 286727) (lf 1035911486239457304) (lf 891797393312530452) (lf 286727)) (node (lf 1017911383462019235) (lf 8855392004271011168284) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13624713411) (lf 1035953265466703944) (lf 13624713411) (lf 13624713411)) (node (lf 16175128805) (lf 1103512761596231716) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155211) (lf 981886982677020730) (lf 891813891356016662) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 8265123224305089069100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 1080989262411497558) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194289) (lf 1130534361105285182) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013723795) (lf 1117018060974129252) (lf 1071957877390688292) (lf 12013723795)) (node (lf 3959857203) (lf 8855473082258443518004) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1103492968507588616) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 792708304429383688) (lf 2056429) (lf 2056429))) (node (node (lf 120409073901723) (lf 8412670144302153367576) (lf 7305793463174249873470) (lf 120409073901723)) (node (lf 136902151184565) (lf 116560715481146) (lf 136902151184565) (lf 136902151184565)) (node (lf 15034212570) (lf 1130500273559961622) (lf 15034212570) (lf 15034212570)) (node (lf 3162411) (lf 5682272791614206427148) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 1026906486007955484) (lf 792724797103849492) (lf 1204363)) (node (lf 15369347237) (lf 126454307012636) (lf 15369347237) (lf 15369347237)) (node (lf 97926090784102505085681668) (lf 1117004865827684428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 60480320782378) (lf 1130525563401519142) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112710479093893) (lf 9060401224) (lf 84665214173210) (lf 112710479093893)) (node (lf 129754184655012) (lf 136350985551916) (lf 129754184655012) (lf 129754184655012)) (node (lf 130305886871749) (lf 131956025983066) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 1130525565817438282) (lf 2023669) (lf 2023669))) (node (node (lf 30238650343447) (lf 702645109585575960) (lf 7969849215037097885734) (lf 30238650343447)) (node (lf 3557179412) (lf 1008906378532159542) (lf 3557179412) (lf 3557179412)) (node (lf 53332287332425) (lf 137998104870924) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 6494001586253917896712) (lf 3227907) (lf 3227907))) (node (node (lf 10537353356) (lf 9150611964845915668504) (lf 10537353356) (lf 10537353356)) (node (lf 137451705688242) (lf 954868679756546112) (lf 137451705688242) (lf 137451705688242)) (node (lf 7181475939) (lf 1130494776270176282) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 738667307118886924) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 972881979022753812) (lf 4630683653)) (node (lf 11745419427) (lf 8855256905078282829868) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359235) (lf 981901273039814740) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676941) (lf 138001058758704) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 981901273039798283) (lf 90162772344864) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 12080185396) (lf 12819243183) (lf 12819243183)) (node (lf 16174915729) (lf 136354743648356) (lf 16174915729) (lf 16174915729)) (node (lf 2040053) (lf 7231754255613330292744) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346069) (lf 8412526029114077249560) (lf 1071965570347876394) (lf 48929945346069)) (node (lf 531458844581478422) (lf 1026920777310191670) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 136354476007636) (lf 134700240912404) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162383) (lf 855785093397463048) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 8633850931400998748188) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 123158187999296) (lf 106115691405487) (lf 106115691405487)) (node (lf 55531914428452) (lf 134701985955872) (lf 55531914428452) (lf 55531914428452)) (node (lf 3162467) (lf 7231916387398939181068) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1368199) (lf 1053941275965161483) (lf 6493992586751244533782) (lf 1368199)) (node (lf 11879620745) (lf 8633995055385167888428) (lf 11879620745) (lf 11879620745)) (node (lf 48383411142724) (lf 8634112170965712289876) (lf 48383411142724) (lf 48383411142724)) (node (lf 131407411994799) (lf 134703463465030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 704523) (lf 108863999754272) (lf 3288473609)) (node (lf 132503030849709) (lf 1035926877187522612) (lf 132503030849709) (lf 132503030849709)) (node (lf 981901281160872082) (lf 1103472077786349576) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121139288) (lf 1071931485487005704) (lf 8121139288) (lf 8121139288))) (node (node (lf 118759605084296) (lf 9150449835259330035736) (lf 891817192172601406) (lf 118759605084296)) (node (lf 9076653869361651925142) (lf 128655075131446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 134703328296980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 8191327221019652587528) (lf 3244315) (lf 3244315))) (node (node (lf 87045020344130017658339344) (lf 9150422815860589019164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362584096) (lf 1008922871206674504) (lf 4362584096) (lf 4362584096)) (node (lf 531485236082032678) (lf 137999715483684) (lf 531485236082032678) (lf 531485236082032678)) (node (lf 136348502523915) (lf 82465519747092) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 286739) (lf 10201686040) (lf 91262015504404) (lf 286739)) (node (lf 55528894341157) (lf 1053928081825906716) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 15301640264) (lf 14161600707) (lf 14161600707)) (node (lf 1974503) (lf 1130500274633703462) (lf 1974503) (lf 1974503))) (node (node (lf 42333143965709) (lf 12483387450) (lf 7305766419586253045782) (lf 42333143965709)) (node (lf 26941055131685) (lf 8634085127377715462188) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173263995018) (lf 1117021358502264918) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175177905) (lf 1103503967650562116) (lf 16175177905) (lf 16175177905))) (node (node (lf 29138736029715) (lf 1053968763756265479) (lf 101166210170918) (lf 29138736029715)) (node (lf 12282405043) (lf 128654940913716) (lf 12282405043) (lf 12282405043)) (node (lf 4353827965996922093590) (lf 1103503963624030216) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 140754267570412) (lf 909801896485847048) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 8043618172539944263818) (lf 1008889885857857560) (lf 7969903271426765963326) (lf 8043618172539944263818)) (node (lf 12953526425) (lf 119859250413626) (lf 12953526425) (lf 12953526425)) (node (lf 14967062686) (lf 1130507970141470742) (lf 14967062686) (lf 14967062686)) (node (lf 3326251) (lf 828744804203675660) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 1071947978161569812) (lf 1597587)) (node (lf 99517413499013) (lf 136349911810076) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 8634085144969901506636) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224444023324234498250) (lf 16443179050) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7526974222789667537028) (lf 128651921014856) (lf 882790193923620890) (lf 7526974222789667537028)) (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 125359358771296) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 1103512765085892696) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 8855139800492854706200) (lf 8781532975879558823974) (lf 84023517438318590189256710)) (node (lf 134152768102578) (lf 918834385313693750) (lf 134152768102578) (lf 134152768102578)) (node (lf 48933972287513) (lf 138001058463756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 7453232278088559411208) (lf 3293443) (lf 3293443))) (node (node (lf 1286284) (lf 126454038577176) (lf 1286284) (lf 1286284)) (node (lf 1564735) (lf 8633995066380284166208) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 101164465258508) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 11543085063) (lf 999906875724562452) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8043618180232095678508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 1080980466318360660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 1130511270421233712) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 14228217940) (lf 792724797103849504) (lf 1433745)) (node (lf 16040583343) (lf 8412634130898297126964) (lf 16040583343) (lf 16040583343)) (node (lf 16107798672) (lf 131957099724906) (lf 16107798672) (lf 16107798672)) (node (lf 8121147495) (lf 8781280757807751200776) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 7084369463003828371480) (lf 972878686393663536) (lf 18143619751945)) (node (lf 135802505339063) (lf 8634058111277509328950) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354476007576) (lf 16844587028) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293455) (lf 972878683709308936) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 810733699665920028) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 8634112159970596012096) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676901) (lf 138001460477984) (lf 15906676901) (lf 15906676901)) (node (lf 3342703) (lf 891813890684928012) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9739988966106397196292) (lf 837769595577647158) (lf 7010510428015306260502) (lf 9739988966106397196292)) (node (lf 1351817) (lf 8043735273822407524396) (lf 1351817) (lf 1351817)) (node (lf 50033081294923) (lf 9150639019429028773972) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436268718) (lf 134704671424600) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1187981) (lf 1053962166686400519) (lf 972881979022753824) (lf 1187981)) (node (lf 12953460909) (lf 12080300084) (lf 12953460909) (lf 12953460909)) (node (lf 48384216547396) (lf 134699301552136) (lf 48384216547396) (lf 48384216547396)) (node (lf 17249018103) (lf 675614713715015688) (lf 17249018103) (lf 17249018103))) (node (node (lf 50031738724379) (lf 83568655663128) (lf 909834889216999492) (lf 50031738724379)) (node (lf 106115288719541) (lf 864793387868880954) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126020317460381850) (lf 134705073340436) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178785) (lf 738667307118788620) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972785569808) (lf 105563585773596) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744825) (lf 14227767368) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 138001058660388) (lf 16040911047) (lf 16040911047)) (node (lf 774702708119928856) (lf 792716001010696212) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1106053) (lf 810733698323546123) (lf 104457765650452) (lf 1106053)) (node (lf 10773348927598900822020) (lf 8634085118581622439964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 15704342600) (lf 1613893) (lf 1613893)) (node (lf 2040049) (lf 1130507971215212582) (lf 2040049) (lf 2040049))) (node (node (lf 81000833945388945089052676) (lf 1026926277217255488) (lf 7969876227838769135638) (lf 81000833945388945089052676)) (node (lf 26391299309604) (lf 9150611975841031946284) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 123159932829786) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952497) (lf 1130514570432561222) (lf 17248952497) (lf 17248952497))) (node (node (lf 46731190542357) (lf 1080992560946429959) (lf 855785095410728998) (lf 46731190542357)) (node (lf 12550856883) (lf 8633913996089433210934) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 134699569807372) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248952545) (lf 6125057697579801018376) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 10201251864) (lf 7969885260326791331908) (lf 18143888236565)) (node (lf 9150449853405433594008) (lf 8634112156672061128762) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510329888) (lf 1130512368188047382) (lf 6510329888) (lf 6510329888)) (node (lf 3260721) (lf 693631310576697356) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 819749699509993516) (lf 909823886718533652) (lf 872488965)) (node (lf 1368103) (lf 8633886968994110799916) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 8855464088253328293964) (lf 125908377182341) (lf 125908377182341)) (node (lf 1126030764498763978) (lf 138001863180330) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 253969) (lf 112155958018059) (lf 101165404864538) (lf 253969)) (node (lf 7449485359) (lf 105565196386356) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 131956428636256) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 5534653800828964536328) (lf 2023603) (lf 2023603))) (node (node (lf 6715326495144419672198) (lf 6715389545532692463640) (lf 101166881308714) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 954863182332723254) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 1103490769752735756) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 101164196904968) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 131951596797976) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 9150539929242110165056) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772475619) (lf 1130514567479771162) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 909804095509102604) (lf 3195211) (lf 3195211)))) (node (node (node (lf 882795696314450053) (lf 837768496066019380) (lf 1071965570347876372) (lf 882795696314450053)) (node (lf 1368229) (lf 105564659515436) (lf 1368229) (lf 1368229)) (node (lf 13356253318) (lf 8855419056655101018196) (lf 13356253318) (lf 13356253318)) (node (lf 62129856897103) (lf 1103500667773452336) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433735) (lf 123154362794070) (lf 999890383049900064) (lf 1433735)) (node (lf 62126769446959) (lf 954862082821095476) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1130480481410842632) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 738665108095533064) (lf 7986798647) (lf 7986798647))) (node (node (lf 396334361072549908) (lf 100065759117336) (lf 7305793455477668479024) (lf 396334361072549908)) (node (lf 105015642841239) (lf 8634103147273783115830) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 137999849668628) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 7305766411889671651336) (lf 3227925) (lf 3227925))) (node (node (lf 35736342749209) (lf 8633886960198017777692) (lf 35736342749209) (lf 35736342749209)) (node (lf 864796144299327646) (lf 131954281152576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029808365607) (lf 138002265882656) (lf 61029808365607) (lf 61029808365607)) (node (lf 3219847) (lf 7969849200743446724620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778629) (lf 981884783653765174) (lf 792716001010860054) (lf 10268778629)) (node (lf 1515657) (lf 8855392013067104190508) (lf 1515657) (lf 1515657)) (node (lf 58829979639883) (lf 136353669906516) (lf 58829979639883) (lf 58829979639883)) (node (lf 925806) (lf 138004682702958) (lf 925806) (lf 925806))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 909835981346619424) (lf 1543675923)) (node (lf 132504104607917) (lf 8412724202890844700724) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 134702523547656) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018041) (lf 7305586267904576503816) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590831888008332066826) (lf 1053925882802536472) (lf 909835988728627270) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 102260353335354) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034767) (lf 134700240994326) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 101164465160204) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 10469572636) (lf 2886000675) (lf 2886000675)) (node (lf 140750441922744) (lf 131948912230472) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407143526599) (lf 1130511269615927332) (lf 131407143526599) (lf 131407143526599)) (node (lf 83571943997464) (lf 972859988789870612) (lf 83571943997464) (lf 83571943997464)))))) (node (node (node (node (node (lf 155653) (lf 1008889888475185176) (lf 101165404733460) (lf 155653)) (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 14630469704) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 1103500666968145956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 12214951990) (lf 8781442895090918227990) (lf 221195)) (node (lf 32438747488291) (lf 1053936877918928940) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291233317385788735498) (lf 1117015860944044118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107185) (lf 1103500668712976446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422740499) (lf 15033491552) (lf 891802890870800420) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 8634103146174271488052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 1130511267736879112) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 738665108095631368) (lf 2056411) (lf 2056411))) (node (node (lf 102814874558611) (lf 8412634115505134338072) (lf 999917876880851032) (lf 102814874558611)) (node (lf 136901614297241) (lf 954865381355978810) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 1130494776001740822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 972854491231715340) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 954848891969896476) (lf 747687700647411732) (lf 1204359)) (node (lf 125906229436579) (lf 125354795368476) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 9150539935839179931724) (lf 55530505183301) (lf 55530505183301)) (node (lf 58830516477995) (lf 1130514568285077542) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479126669) (lf 12886040640) (lf 8781541974282720559126) (lf 112710479126669)) (node (lf 130304007577741) (lf 128654404042796) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980293) (lf 8855491117547673960538) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 1130534361642156102) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 16644137080) (lf 999900283486847014) (lf 83418980732527781374738436)) (node (lf 6863008549520194945170) (lf 105565330604086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882121) (lf 1103472078054785036) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 17594132414476) (lf 123155503644696) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293658) (lf 9150666026733141884986) (lf 34088820293658) (lf 34088820293658)) (node (lf 140752589668568) (lf 1130534358420930582) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309887) (lf 7231817308207136849932) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 94567060389932) (lf 118759604551700) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 819749695953223724) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276964839556) (lf 9150639015030982262860) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177957) (lf 138003608223786) (lf 16175177957) (lf 16175177957))) (node (node (lf 385055) (lf 13691347020) (lf 7305793443383040573466) (lf 385055)) (node (lf 7449468967) (lf 1035926877187407924) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 630578717441228808) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 9150359763266782461976) (lf 130854232637482) (lf 1253401)) (node (lf 279253416822489110) (lf 9150539923744552026166) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 123709622493337) (lf 1130525561656688652) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244301) (lf 7305703361494888349704) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 774704903586414620) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 8634058116775067467840) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 134701314785312) (lf 1876069) (lf 1876069)) (node (lf 3211615) (lf 7231871351402665394188) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 981883680853491723) (lf 891795194289324054) (lf 581639)) (node (lf 1515687) (lf 1053936877918814252) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 8855464092651374805076) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 134702926594110) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 136348502523990) (lf 999895880608120864) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 9150539922645040398388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 1130488177992351752) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 891787497707831304) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757524684936) (lf 7822284261949826400280) (lf 8191327243009885143088) (lf 118757524684936)) (node (lf 135801968320663) (lf 8855473083357955145782) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033282596890) (lf 16845832212) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293463) (lf 7453376393276635529224) (lf 3293463) (lf 3293463))) (node (node (lf 35736342700049) (lf 9150404801462079504412) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 13690830920) (lf 35738356162593) (lf 35738356162593)) (node (lf 531485236082262086) (lf 138004682096672) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 9060401163) (lf 8191246158425383026700) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 155659) (lf 1053925885017407512) (lf 909811792090447892) (lf 155659)) (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1053967664244621384) (lf 14161584323) (lf 14161584323)) (node (lf 16711999717) (lf 1130534359360454692) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 1035930177937129530) (lf 972878684648833046) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 8486484153190006341676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 1117018059967332438) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419363505) (lf 1103490773510832196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 7231979450987862016036) (lf 14161207443)) (node (lf 3557187619) (lf 9150620987438333214772) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 1130514566271811592) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 101164196823048) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 8486457120597125791768) (lf 7969876249829001691198) (lf 120409073868947)) (node (lf 12416622745) (lf 1008908577555529786) (lf 12416622745) (lf 12416622745)) (node (lf 123160269373598) (lf 134702523662358) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195179) (lf 6051207673089068548108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 101166210138132) (lf 1335435)) (node (lf 12148056197) (lf 9150638988642703196188) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 13690912844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 58830449360938) (lf 1103512761730449446) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112711552835717) (lf 119855827861576) (lf 792718200034033690) (lf 112711552835717)) (node (lf 129754184654988) (lf 819754093060210740) (lf 129754184654988) (lf 129754184654988)) (node (lf 112713566560397) (lf 136354072559706) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 1103512764146368586) (lf 2056437) (lf 2056437))) (node (node (lf 47832447000599) (lf 7822122132363240767512) (lf 7305793449980110340134) (lf 47832447000599)) (node (lf 29140413874196) (lf 1026920777310076982) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769429) (lf 1103478675124649996) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 1286298) (lf 125354526933016) (lf 1286298) (lf 1286298)) (node (lf 137451705688218) (lf 105558888218688) (lf 137451705688218) (lf 137451705688218)) (node (lf 6778806339) (lf 137999044395034) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 747674506507845644) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 1053936877918584843) (lf 999903577189629972) (lf 4630814725)) (node (lf 12282290339) (lf 9150404810258172526636) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 1008922871206690900) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676909) (lf 1103486374122078256) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 1026937272333533268) (lf 792723697592205344) (lf 1187979)) (node (lf 16040468655) (lf 7822338320538517733428) (lf 16040468655) (lf 16040468655)) (node (lf 16175079569) (lf 128658296356966) (lf 16175079569) (lf 16175079569)) (node (lf 2007269) (lf 7305541231908302716936) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768329) (lf 8486313005409049673752) (lf 855785096081817648) (lf 18143619768329)) (node (lf 101717107957911) (lf 1080963973643943990) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866671256) (lf 137998775795732) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211535) (lf 882806691161735176) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 8855211860285916020764) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 8634103152771341254720) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778552356) (lf 138000520839200) (lf 6778552356) (lf 6778552356)) (node (lf 3244399) (lf 8191147079233580695564) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1630343) (lf 1116991672963498036) (lf 7305649325995941199894) (lf 1630343)) (node (lf 1450149) (lf 9150503889449974857772) (lf 1450149) (lf 1450149)) (node (lf 48383411142664) (lf 8855473099850629562452) (lf 48383411142664) (lf 48383411142664)) (node (lf 131957436268774) (lf 138001998348358) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3288604689) (lf 1138774) (lf 118759604551712) (lf 3288604689)) (node (lf 12953460911) (lf 1053941275965440052) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1130493675550572552) (lf 1744981) (lf 1744981)) (node (lf 991350) (lf 675614713043927048) (lf 991350) (lf 991350))) (node (node (lf 1269787) (lf 105563317338136) (lf 972881985465417790) (lf 1269787)) (node (lf 9076626847213796245654) (lf 9150666024534118629430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868874) (lf 134703462531092) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277083) (lf 675616911396077580) (lf 3277083) (lf 3277083))) (node (node (lf 87046200935750735069642768) (lf 102265050841116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738289045536) (lf 1053958868151468104) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040911075) (lf 1103478676735262756) (lf 16040911075) (lf 16040911075)) (node (lf 702645113813434392) (lf 738672804676943892) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 548883) (lf 774704900767711243) (lf 2818834452) (lf 548883)) (node (lf 55528894275589) (lf 1116978477548617756) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 1053968763756265544) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 134702523793446) (lf 2040039) (lf 2040039))) (node (node (lf 42333143932933) (lf 954868679756480519) (lf 7969849206241004863510) (lf 42333143932933)) (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 15704342614) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105585) (lf 1130525565414785092) (lf 2105585) (lf 2105585))) (node (node (lf 29139004465171) (lf 1053968763756265483) (lf 828759099599880230) (lf 29139004465171)) (node (lf 12550840499) (lf 131953475846196) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1130525561388253192) (lf 1777753) (lf 1777753)) (node (lf 17249018097) (lf 972852292208558088) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 1035911484024733720) (lf 8191327250706466537534) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 123157785346106) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1103489670912180246) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7231799293808627335180) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 101166881308692) (lf 1597603)) (node (lf 125906229502117) (lf 7527082324569524437036) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 1126030764565946594) (lf 16845832234) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7527046280383705464964) (lf 1105992) (lf 891797393312579610) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (node (lf 15906480269) (lf 126458870415456) (lf 15906480269) (lf 15906480269)) (node (lf 2056439) (lf 1103512765488545886) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279848181766) (lf 9150287705672744402968) (lf 7969885243834116915238) (lf 84023517546408279848181766)) (node (lf 134152566751396) (lf 8855355989767643299894) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526426865689) (lf 1130507969470382092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 7969741112153366380552) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 9150638986443679940632) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 9150503900445091135552) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 1130511268944838682) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 855760899175350284) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 909835981346619412) (lf 11074117765)) (node (lf 11879637157) (lf 9150422824656682041388) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 1117009263874195540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 1103490772168654896) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 119855827861590) (lf 101166210138144) (lf 1302667)) (node (lf 1071961176731410598) (lf 8633995059783214399540) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131956429389968) (lf 136355146301546) (lf 131956429389968) (lf 131956429389968)) (node (lf 8121147479) (lf 675614712372822024) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233365) (lf 7822239225953552613400) (lf 1071957878195994672) (lf 48930482233365)) (node (lf 101717107859607) (lf 119858981978166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454554264) (lf 134701180551188) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326223) (lf 999900281473581064) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 7527082315773431414812) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 126456722931776) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369543845) (lf 134703328296992) (lf 15369543845) (lf 15369543845)) (node (lf 3162487) (lf 972878683977744396) (lf 3162487) (lf 3162487)))) (node (node (node (lf 79791760533807327459983364) (lf 918834388870463542) (lf 7305658333195195957270) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 8265096202707324796972) (lf 12416589961) (lf 12416589961)) (node (lf 58829174317131) (lf 128657088397396) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436235950) (lf 134705074077790) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187977) (lf 1053962168632688730) (lf 891820483057057824) (lf 1187977)) (node (lf 11879686289) (lf 8265123228703135580212) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547348) (lf 137997836435464) (lf 48384216547348) (lf 48384216547348)) (node (lf 16712130777) (lf 6493929528659879837704) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738740763) (lf 1008889885857742872) (lf 972885284000301124) (lf 50031738740763)) (node (lf 12416639157) (lf 8043645209526441345082) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 138003608223764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 747674506507747340) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 954848888547246108) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 123151745466440) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911015) (lf 1103486373316771876) (lf 16040911015) (lf 16040911015)) (node (lf 810731504870522904) (lf 101165136265236) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 1138821) (lf 810733704162213916) (lf 107756703186964) (lf 1138821)) (node (lf 11611185315) (lf 9150593952646429409308) (lf 11611185315) (lf 11611185315)) (node (lf 46734143692867) (lf 16107044936) (lf 46734143692867) (lf 46734143692867)) (node (lf 136355549855972) (lf 1103489671985922086) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000834017446539126980612) (lf 1053947873035026439) (lf 8191237156723686408214) (lf 81000834017446539126980612)) (node (lf 26391299309580) (lf 125355869110316) (lf 26391299309580) (lf 26391299309580)) (node (lf 5167988804) (lf 8634103167064992415834) (lf 5167988804) (lf 5167988804)) (node (lf 974947) (lf 1103500669249847366) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 1117021359777448042) (lf 882806693175001126) (lf 46732801155093)) (node (lf 12282388643) (lf 8855274924974350483510) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 137998104690700) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248952513) (lf 738665108498317320) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 9150566928849641881624) (lf 8191246189211708604484) (lf 18143888236557)) (node (lf 1531963) (lf 8855473085556978401338) (lf 1531963) (lf 1531963)) (node (lf 6510280736) (lf 1130514567211335702) (lf 6510280736) (lf 6510280736)) (node (lf 3309873) (lf 6051225687487578062860) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 94567328710700) (lf 104465953177620) (lf 1409359877)) (node (lf 30239724199971) (lf 9150395803058917769260) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026937276964839618) (lf 9150611993433217990732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177963) (lf 138001997414442) (lf 16175177963) (lf 16175177963))) (node (node (lf 385041) (lf 1026932874287022156) (lf 8781442897289941483546) (lf 385041)) (node (lf 3154468903) (lf 954862082686779444) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 136354475212896) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 711652314142883974) (lf 774702703623634968) (lf 891809487940616234) (lf 711652314142883974)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426767385) (lf 1130512367516958732) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 891787497708011528) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148527) (lf 116561118134336) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 1130525562596212762) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 972854491231813644) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 864790093561856052) (lf 999917870841004052) (lf 1105927)) (node (lf 12416589991) (lf 954857684640268332) (lf 12416589991) (lf 12416589991)) (node (lf 126457193447558) (lf 9150566961834990714964) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856897071) (lf 1103503966308384816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1433759) (lf 123151745466379) (lf 108856349114400) (lf 1433759)) (node (lf 62126769446957) (lf 8265096207105371308084) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 134699301371912) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 747672307484491784) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 7822257240352062128152) (lf 7969876242132420296752) (lf 101715094462601)) (node (lf 100617327796375) (lf 8855464076158700388406) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 16844668948) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7969849198544423469064) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732825) (lf 9150395794262824747036) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144299262110) (lf 136352327729216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 56631493189671) (lf 138003205521440) (lf 56631493189671) (lf 56631493189671)) (node (lf 83571943604235) (lf 8191210129628363997196) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 10268844169) (lf 1008906381418037302) (lf 101165136429078) (lf 10268844169)) (node (lf 828759099600830600) (lf 9150539918246993887276) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 1117012562409111638) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584202800) (lf 1103489673596534846) (lf 7584202800) (lf 7584202800))) (node (node (lf 1812111379) (lf 14630469643) (lf 972886377069330464) (lf 1812111379)) (node (lf 132503030833297) (lf 8634085131775761973300) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 138001058430984) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303956054201) (lf 7969669054559328321544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590957989897477251082) (lf 1080947480969412632) (lf 972886383511928902) (lf 85232590957989897477251082)) (node (lf 106115288719513) (lf 1026922976333332538) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690001999) (lf 137998775877654) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227941) (lf 855760899175251980) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 7822338307344378200092) (lf 3422871587) (lf 3422871587)) (node (lf 140750441922736) (lf 136347495612488) (lf 140750441922736) (lf 140750441922736)) (node (lf 131407143526567) (lf 1103490771363348516) (lf 131407143526567) (lf 131407143526567)) (node (lf 954846692946640920) (lf 999881586956746772) (lf 954846692946640920) (lf 954846692946640920)))))) (node (node (node (node (node (lf 286725) (lf 1026904286984699928) (lf 855768595756695572) (lf 286725)) (node (lf 12013854883) (lf 8486457122796149047324) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1117015860944044104) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 1103503965503078436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 864793387331960839) (lf 855785094336987158) (lf 352267)) (node (lf 58827831894059) (lf 1080958476085805100) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 15033172054) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248952559) (lf 1130522266477199422) (lf 17248952559) (lf 17248952559))) (node (node (lf 5570224147) (lf 15033171979) (lf 855785095276511268) (lf 5570224147)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1103490769484300296) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 747672307484590088) (lf 2056379) (lf 2056379))) (node (node (lf 120407060603027) (lf 954846689658306584) (lf 1071975470918910040) (lf 120407060603027)) (node (lf 12953526453) (lf 8412670162993851039802) (lf 12953526453) (lf 12953526453)) (node (lf 12913148743045081579550) (lf 137998775959574) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 999876089398591500) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 954848888546885643) (lf 792723697592205332) (lf 1335431)) (node (lf 12148121765) (lf 8634112140179386712092) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 116561923440716) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320979018) (lf 1103500667102363686) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 112711552868493) (lf 112159246352456) (lf 8781559988681230073878) (lf 112711552868493)) (node (lf 130303739076749) (lf 9150666019036560490540) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480331) (lf 9150639022727563657306) (lf 15906480331) (lf 15906480331)) (node (lf 679987) (lf 1103500669518282826) (lf 679987) (lf 679987))) (node (node (lf 83418980840616371656237060) (lf 6346382606463792283672) (lf 1071957877524906022) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 100061330079798) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 1130493675819008012) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 8781388844198808289288) (lf 3195139) (lf 3195139))) (node (node (lf 15944663597068) (lf 8486529178191163850776) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 131953878499386) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 137999044313114) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 94567328825388) (lf 122058139484180) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 8043600165833586163756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 128656551526476) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 138004682096682) (lf 16175177933) (lf 16175177933))) (node (node (lf 647199) (lf 116554004594699) (lf 7969885237237047148570) (lf 647199)) (node (lf 7449600047) (lf 1053941275965325364) (lf 7449600047) (lf 7449600047)) (node (lf 16175079629) (lf 128658162139236) (lf 16175079629) (lf 16175079629)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 94568200896536) (lf 882809985133166634) (lf 18143619768341)) (node (lf 531458844581576726) (lf 116560447045686) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 136903762026649) (lf 1103512759985618956) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260685) (lf 7453277314084833198088) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 8412490002516081475612) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 119859653066816) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778798148) (lf 137999849668640) (lf 6778798148) (lf 6778798148)) (node (lf 3277151) (lf 7305658327697637818380) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 1008905281637974068) (lf 972859988789952534) (lf 1122439)) (node (lf 1368201) (lf 1116987273641525292) (lf 1368201) (lf 1368201)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090855) (lf 138001461477438) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473613) (lf 136348770959446) (lf 104465953177632) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 116560312827956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 134699301470216) (lf 14698569923) (lf 14698569923)) (node (lf 136356019617974) (lf 972852292208459784) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 118759605084310) (lf 8412580072309605793816) (lf 8781623053369664536624) (lf 118759605084310)) (node (lf 7010591510958326464662) (lf 126456051843126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 134702925594644) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 7969885227341442498568) (lf 3162395) (lf 3162395))) (node (node (lf 53328528744465) (lf 100066027552796) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738289045536) (lf 116554004594760) (lf 35738289045536) (lf 35738289045536)) (node (lf 531485236082262054) (lf 1103473179177041956) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 123154362793995) (lf 8191327223218675843084) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 286731) (lf 1116976279532273688) (lf 972862187813158932) (lf 286731)) (node (lf 29140078338083) (lf 116558702215196) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 1080989262411497544) (lf 15235326147) (lf 15235326147)) (node (lf 1892581) (lf 137999849701414) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 1116994971498381370) (lf 999900282413105174) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 8634058105779951190060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 15301640278) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194289) (lf 1103492972534120516) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 15301640203) (lf 7969849213937586257956) (lf 12013756563)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (node (lf 4353854988144777773126) (lf 1103500665089097736) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 2105581) (lf 882780298318970888) (lf 2105581) (lf 2105581))) (node (node (lf 6862900449933387776138) (lf 9150539907251877609496) (lf 7969885257028256448574) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 12482953274) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373598) (lf 138001058545686) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244331) (lf 675616912738271244) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 1053928084040663068) (lf 882796790993436692) (lf 1597579)) (node (lf 15369412773) (lf 128653330300956) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 9150566957436944203852) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407546245347) (lf 1130534359494672422) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112711552966797) (lf 123154362794056) (lf 101165404782618) (lf 112711552966797)) (node (lf 129753983254668) (lf 7822239241346715402292) (lf 129753983254668) (lf 129753983254668)) (node (lf 130305886871693) (lf 8634103170363527299168) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 1130534361910591562) (lf 2007267) (lf 2007267))) (node (node (lf 47832446984211) (lf 8412417942723020161048) (lf 7969876236634862157862) (lf 47832446984211)) (node (lf 3557064724) (lf 1053942375476953142) (lf 3557064724) (lf 3557064724)) (node (lf 53332287332377) (lf 1130500272888872972) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 7231871349203642138632) (lf 3260675) (lf 3260675))) (node (node (lf 10537353356) (lf 8634112137980363456536) (lf 10537353356) (lf 10537353356)) (node (lf 137451504287898) (lf 1008911876090298432) (lf 137451504287898) (lf 137451504287898)) (node (lf 7181492323) (lf 1130500273828397082) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 76968632778764) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 1053936880133685292) (lf 891820483057057812) (lf 9463472261)) (node (lf 12282355879) (lf 100067101294636) (lf 12282355879) (lf 12282355879)) (node (lf 56630151028807) (lf 1035944469373567060) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906480301) (lf 1130507971886301232) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 1080980466318344199) (lf 882795691481792544) (lf 1187975)) (node (lf 12819226791) (lf 918833285802065972) (lf 12819226791) (lf 12819226791)) (node (lf 16107962572) (lf 131956831289446) (lf 16107962572) (lf 16107962572)) (node (lf 2007253) (lf 7453115184498247565320) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233367) (lf 9150395792063801491480) (lf 882806693846089776) (lf 48930482233367)) (node (lf 105015777091751) (lf 1116992771199778870) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554264) (lf 137999044263956) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244303) (lf 891813890416492552) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 9150359765465805717532) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 9150611986836148224064) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789637) (lf 16443179040) (lf 15369789637) (lf 15369789637)) (node (lf 3285391) (lf 855785093665898508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 12080701492) (lf 7969732112650693017622) (lf 1122313)) (node (lf 12416491657) (lf 112161729380396) (lf 12416491657) (lf 12416491657)) (node (lf 48383411126280) (lf 9150621005030519259220) (lf 48383411126280) (lf 48383411126280)) (node (lf 1080995317913796782) (lf 134703731900490) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940489) (lf 1008926169741606923) (lf 122058139484192) (lf 9731940489)) (node (lf 16174686383) (lf 1080962874132316212) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 1103473177297993736) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121139288) (lf 6051207670890045292552) (lf 8121139288) (lf 8121139288))) (node (node (lf 32437673631771) (lf 918817891968155672) (lf 1071961177267748926) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 131953610063926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868826) (lf 138001997414420) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293467) (lf 693631310173995020) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919820304) (lf 8043645193033766928412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362469408) (lf 1080980466318344264) (lf 4362469408) (lf 4362469408)) (node (lf 15504007367) (lf 1130500274499485732) (lf 15504007367) (lf 15504007367)) (node (lf 702645106632753163) (lf 747680004065902612) (lf 702645106632753163) (lf 702645106632753163))))) (node (node (node (node (lf 548899) (lf 774704907143184412) (lf 96760244731924) (lf 548899)) (node (lf 10773132750418740527108) (lf 8486484144393913319452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 15435874376) (lf 14161633475) (lf 14161633475)) (node (lf 1974501) (lf 138001058676774) (lf 1974501) (lf 1974501))) (node (node (lf 42334217805837) (lf 105562176667712) (lf 8191210135125922136086) (lf 42334217805837)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173196812426) (lf 16107044950) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952497) (lf 1103512763743715396) (lf 17248952497) (lf 17248952497))) (node (node (lf 46732801122323) (lf 1117019160754192486) (lf 7231916401692590342182) (lf 46732801122323)) (node (lf 12148170915) (lf 136351522422836) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1103512759717183496) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018081) (lf 999873890375434248) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 1053925882802651160) (lf 8781623061066245931070) (lf 8043618172539877081226)) (node (lf 136902151184537) (lf 9150611983537613340730) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018337) (lf 1130511268676403222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 7305586270103599759372) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 882802288551657492) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 7822230229749414133804) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 123158993305676) (lf 117111747289221) (lf 117111747289221)) (node (lf 1126030764565946570) (lf 138001460477994) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 7527046286980976582794) (lf 1138760) (lf 972862187813208090) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 864790089333997620) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 9150639026026098540640) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 1130534363252768862) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 85772107743256) (lf 8191327237512327004198) (lf 84023517546408279781031942)) (node (lf 134152768102564) (lf 9150503894947532996662) (lf 134152768102564) (lf 134152768102564)) (node (lf 66526963769417) (lf 1103489670241091596) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 8781397851398063046664) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 128653061865496) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244527) (lf 112163071557696) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 1103490770692259866) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 882782497342226444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 972886377069330452) (lf 13221601413)) (node (lf 12416508069) (lf 102266124582956) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 14227783764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929871) (lf 1130512369932877872) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 119852807929867) (lf 882796790993436704) (lf 1433739)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 16107962512) (lf 136355548954736) (lf 16107962512) (lf 16107962512)) (node (lf 8121147447) (lf 693629111150739464) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 819738700836945944) (lf 7231979457584931782704) (lf 48929945329673)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 137999715434516) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 1071957875511640072) (lf 3178773) (lf 3178773))) (node (node (lf 999903581552459926) (lf 8412526031313100505116) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7084410014100092207262) (lf 128655746220096) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074083391570215076) (lf 138001863180320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3252619) (lf 1071957875780075532) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 954863185889493046) (lf 7969741119849947774998) (lf 9740205138888510980100)) (node (lf 1515697) (lf 8412670155297269645356) (lf 1515697) (lf 1515697)) (node (lf 50032947060803) (lf 9150666041026793046100) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407344877742) (lf 138003608961118) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1450129) (lf 1053962168901124186) (lf 972885277557686304) (lf 1450129)) (node (lf 16174686381) (lf 9150566944242804670516) (lf 16174686381) (lf 16174686381)) (node (lf 46734747664404) (lf 1103478674856214536) (lf 46734747664404) (lf 46734747664404)) (node (lf 16712130745) (lf 828744803935240200) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738707987) (lf 1026904284635660312) (lf 999906881764573252) (lf 50031738707987)) (node (lf 101717107974297) (lf 8633941019886220738618) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 138004682096660) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 76968632680460) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1080949679992668188) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 125351037157448) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577781959) (lf 1130507971080994852) (lf 16577781959) (lf 16577781959)) (node (lf 810731505138958360) (lf 882787994900283412) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 108856349032468) (lf 1204357)) (node (lf 12148056227) (lf 123155772080156) (lf 12148056227) (lf 12148056227)) (node (lf 46734412128323) (lf 16643981384) (lf 46734412128323) (lf 46734412128323)) (node (lf 1925227) (lf 1130511269750145062) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 1053947874981527616) (lf 7453376400973216923670) (lf 95117487743109)) (node (lf 24741830492172) (lf 8855473077860397006892) (lf 24741830492172) (lf 24741830492172)) (node (lf 5167988748) (lf 125358956118106) (lf 5167988748) (lf 5167988748)) (node (lf 974931) (lf 1103503967784779846) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 16107044875) (lf 891813892429758502) (lf 46732801187861)) (node (lf 12282388627) (lf 9150422830154240180278) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 1130485979237498892) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 6493992579054663139336) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 119856968712216) (lf 8191327254005001420868) (lf 15944730714125)) (node (lf 34638576050203) (lf 126456320278586) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321433) (lf 1130522263792844822) (lf 15101321433) (lf 15101321433)) (node (lf 3162431) (lf 693631311247785996) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483101701) (lf 918828887084204043) (lf 107764488110100) (lf 2483101701)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 125358016593996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726117) (lf 138002265882666) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 1053954470104891403) (lf 882806692369694746) (lf 647185)) (node (lf 4228243499) (lf 98961818452020) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 8634112179761805312100) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 630578716770140168) (lf 2056403) (lf 2056403))) (node (node (lf 819738705199775878) (lf 7822194189957278826520) (lf 107764488110122) (lf 819738705199775878)) (node (lf 34638307581975) (lf 8486457137089800208438) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 1130514566540247052) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293449) (lf 909801896485928968) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 6641602571436743295004) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 1008911876090413120) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772442819) (lf 1130534358689366042) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 999876089398689804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 918833285130780683) (lf 82466190917654) (lf 73735)) (node (lf 11879637129) (lf 94563771940908) (lf 11879637129) (lf 11879637129)) (node (lf 15436669062) (lf 119860995244116) (lf 15436669062) (lf 15436669062)) (node (lf 61030076833871) (lf 1130525564072607792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 783713206245867654) (lf 125351037157387) (lf 101166881308704) (lf 783713206245867654)) (node (lf 62125695672337) (lf 8412670159695316156468) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 137997836255240) (lf 6107619411) (lf 6107619411)) (node (lf 13798705064517816729654) (lf 792708304429285384) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 119307280507017) (lf 837753099346460696) (lf 8191237171017337569328) (lf 119307280507017)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 134701985955860) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7305793433487435923464) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777241) (lf 98966515908636) (lf 53328528777241) (lf 53328528777241)) (node (lf 864796144030826654) (lf 1053954470104891464) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780391) (lf 134705073340448) (lf 65428391780391) (lf 65428391780391)) (node (lf 85771235328007) (lf 7305793435686459179020) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 684626317392527492) (lf 1053942377691824182) (lf 855766396733571094) (lf 684626317392527492)) (node (lf 32438747504683) (lf 116559775957036) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 14630469718) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584202800) (lf 1130511271360757822) (lf 7584202800) (lf 7584202800))) (node (node (lf 3422724115) (lf 14630871130) (lf 999907975236206624) (lf 3422724115)) (node (lf 12953460881) (lf 9150593965840568942644) (lf 12953460881) (lf 12953460881)) (node (lf 134154915848402) (lf 1103486371437723656) (lf 134154915848402) (lf 134154915848402)) (node (lf 16711884985) (lf 8191029983444245594120) (lf 16711884985) (lf 16711884985))) (node (node (lf 85232590957989897410068490) (lf 1116976278525247512) (lf 999907981276201030) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 12482838586) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001951) (lf 1103472078725873686) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 882782497342128140) (lf 3162407) (lf 3162407))) (node (node (lf 6644097059) (lf 8633995046589074866204) (lf 6644097059) (lf 6644097059)) (node (lf 140750441873584) (lf 704584) (lf 140750441873584) (lf 140750441873584)) (node (lf 127008828350631) (lf 1130512369127571492) (lf 127008828350631) (lf 127008828350631)) (node (lf 954846689523597323) (lf 738675003700232212) (lf 954846689523597323) (lf 954846689523597323)))))) (node (node (node (node (node (lf 548869) (lf 1026904287253135384) (lf 882790193923571732) (lf 548869)) (node (lf 15235080355) (lf 8634031075386093895708) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 15033172040) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1130525563267301412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 981886979388424203) (lf 882806692101259286) (lf 614411)) (node (lf 90067113590792198824411146) (lf 11543429164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 1053967664244621398) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974511) (lf 1130525565012131902) (lf 1974511) (lf 1974511))) (node (node (lf 10403111059) (lf 15033524320) (lf 972878685588357156) (lf 10403111059)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1130512367248523272) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105595) (lf 74769609523208) (lf 2105595) (lf 2105595))) (node (node (lf 120409073885339) (lf 8265096191712208519192) (lf 1071978769453793374) (lf 120409073885339)) (node (lf 106115288703129) (lf 9150539925943575281722) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025195679) (lf 1103478675795738646) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 1071933684510261260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 85771235803164) (lf 101166075904020) (lf 1597575)) (node (lf 11611185285) (lf 8855473069064303984668) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1080976068271849548) (lf 55531042086981) (lf 55531042086981)) (node (lf 60480320978986) (lf 1103503965637296166) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 95118293049477) (lf 116553870278663) (lf 738675003700281370) (lf 95118293049477)) (node (lf 96768634421388) (lf 131952938975276) (lf 96768634421388) (lf 96768634421388)) (node (lf 13758980237) (lf 128657491050586) (lf 13758980237) (lf 13758980237)) (node (lf 64877763379250) (lf 1103503968053215306) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1237015) (lf 7084252369413516525592) (lf 7231979452087373643814) (lf 1237015)) (node (lf 3557179428) (lf 981884780365283382) (lf 3557179428) (lf 3557179428)) (node (lf 66526426882073) (lf 1130494775330652172) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 747672307753074696) (lf 3219847) (lf 3219847))) (node (node (lf 17594132365324) (lf 8855464059666025971736) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276699) (lf 136351925076026) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 1130493676758532122) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7969687071156861091852) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 981879286095626284) (lf 130854232637460) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8264961094718503436332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 136353133035596) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177901) (lf 134702523875376) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 116557561380948) (lf 747687700647411744) (lf 647215)) (node (lf 11879702695) (lf 1116991671688036404) (lf 11879702695) (lf 11879702695)) (node (lf 15101173905) (lf 131956697071716) (lf 15101173905) (lf 15101173905)) (node (lf 9224480056518695862450) (lf 828739306377019400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13745439023113) (lf 810731500642664472) (lf 972881979022753834) (lf 13745439023113)) (node (lf 531454995955236886) (lf 1008906378532274230) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 136904298930329) (lf 1130534357749841932) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293453) (lf 7969786148149640167432) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 8486276978811053899804) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 8634085138372831739968) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778798116) (lf 16844668960) (lf 6778798116) (lf 6778798116)) (node (lf 3318163) (lf 8191102043237306908684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 1026919677798285323) (lf 738672805079711766) (lf 1237127)) (node (lf 12416589989) (lf 11543314476) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 125358553464916) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 134703329247300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 1106006) (lf 107764488110112) (lf 2214731785)) (node (lf 11879702701) (lf 1026919677798563892) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 137997836353544) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 999873890375335944) (lf 2039929) (lf 2039929))) (node (node (lf 972878684850667656) (lf 8855301930079440338968) (lf 882809992917844030) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 9150639002936354357302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 138001460477972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 8191246156226359771144) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 8043618171436002656284) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362584112) (lf 981901273039798344) (lf 4362584112) (lf 4362584112)) (node (lf 495452590436827174) (lf 1130494776941264932) (lf 495452590436827174) (lf 495452590436827174)) (node (lf 136348770959367) (lf 693636807732150292) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 548875) (lf 1116976279800709144) (lf 90162369658900) (lf 548875)) (node (lf 55528894275619) (lf 1008892084881113116) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 1117018059967332424) (lf 13624729795) (lf 13624729795)) (node (lf 16712081639) (lf 1103478676869480486) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155085) (lf 12483354682) (lf 1071957876451164182) (lf 1155085)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 15435874390) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1974509) (lf 1103500669115629636) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 15301959780) (lf 8191327236412815376420) (lf 14161240211)) (node (lf 3959873587) (lf 9150639001836842729524) (lf 3959873587) (lf 3959873587)) (node (lf 4353854988144777773078) (lf 1130522262853320712) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 2007277) (lf 891787497707929608) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 116558433779736) (lf 8191246185913173721150) (lf 8043492070650799079562)) (node (lf 136901614280857) (lf 8634058113476532584506) (lf 136901614280857) (lf 136901614280857)) (node (lf 15034212510) (lf 1103486372377247766) (lf 15034212510) (lf 15034212510)) (node (lf 3309867) (lf 6493929530858903093260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 891803990382395412) (lf 1335443)) (node (lf 15369281669) (lf 131951865233436) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 119860458373196) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962059) (lf 138000520839210) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 125353386082376) (lf 855768595756744730) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 8264961099116549947444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480325) (lf 9150612004428334268512) (lf 15906480325) (lf 15906480325)) (node (lf 2007251) (lf 1103503968992739416) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 8486204919017992585240) (lf 8191237165519779430438) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 12214403126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865737) (lf 134702523580428) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 7305658325498614562824) (lf 3285391) (lf 3285391))) (node (node (lf 10537353356) (lf 9150620972045170425880) (lf 10537353356) (lf 10537353356)) (node (lf 1126004372998078618) (lf 12885491776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106993846205060452603936802) (lf 138001058578458) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3227975) (lf 792710503452639244) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 972885277557686292) (lf 11074084997)) (node (lf 15503646887) (lf 7084387488397454164012) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 1053958868151484500) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855504637150434525356) (lf 1103489672657010736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 891802890870751264) (lf 1302673)) (node (lf 16040452263) (lf 8265060178308352278580) (lf 16040452263) (lf 16040452263)) (node (lf 15034056848) (lf 136354877866086) (lf 15034056848) (lf 15034056848)) (node (lf 2007221) (lf 8190984947447971807240) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346057) (lf 98966247473176) (lf 891813893100847152) (lf 48929945346057)) (node (lf 105015777091735) (lf 12214517814) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006204568) (lf 16441933844) (lf 136354006204568) (lf 136354006204568)) (node (lf 3260687) (lf 909828288926007304) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 125357211287616) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676933) (lf 16845832224) (lf 15906676933) (lf 15906676933)) (node (lf 3309935) (lf 882806691430170636) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13745036271621) (lf 12080021515) (lf 828753600967917590) (lf 13745036271621)) (node (lf 1515685) (lf 954857684774584364) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 126458065109076) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796782) (lf 138002266783818) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879456909) (lf 1035947770391609434) (lf 130854232637472) (lf 11879456909)) (node (lf 132504104607919) (lf 1116991671688151092) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1130494775062216712) (lf 48933972254741) (lf 48933972254741)) (node (lf 991320) (lf 6124994647185017716744) (lf 991320) (lf 991320))) (node (node (lf 32437539397651) (lf 954846689523990552) (lf 891820490707484740) (lf 32437539397651)) (node (lf 9076653868811560468630) (lf 136351656640566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 138002265882644) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326235) (lf 76967961591820) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919787536) (lf 9150449837458353291292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 1117009263874179144) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 134702523777060) (lf 16577847527) (lf 16577847527)) (node (lf 702645114081869848) (lf 82466190835732) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733703893778460) (lf 12348293140) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 119857237147676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 1117021358502264904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040037) (lf 1103486373450989606) (lf 2040037) (lf 2040037))) (node (node (lf 80999653353768227677749252) (lf 981890277923356679) (lf 7305793441184017317910) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8634103141776224976940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 16643981398) (lf 1679437) (lf 1679437)) (node (lf 1974449) (lf 1130534361507938372) (lf 1974449) (lf 1974449))) (node (node (lf 29139004497941) (lf 15435874315) (lf 8781442903887011250214) (lf 29139004497941)) (node (lf 12148170899) (lf 7084387493895012302902) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1130534357481406472) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018049) (lf 1071931485487104008) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1116976278525362200) (lf 8781650082664010203198) (lf 1286173)) (node (lf 16711622809) (lf 125356808634426) (lf 16711622809) (lf 16711622809)) (node (lf 6510329944) (lf 1103490770423824406) (lf 6510329944) (lf 6510329944)) (node (lf 3244337) (lf 7969669056758351577100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 810742500255236140) (lf 891809487940616212) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8412526040109193527340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 8634103159368411021388) (lf 125907840311429) (lf 125907840311429)) (node (lf 1126029664987136202) (lf 134703328297002) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 7527046286980775231620) (lf 954875280248963148) (lf 828753601236353050) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 9150449850652492824628) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 128657893703776) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 630578715964833800) (lf 2023635) (lf 2023635))) (node (node (lf 100615985504407) (lf 6641602569237720039448) (lf 8781623047872106397734) (lf 100615985504407)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 1130511268005314572) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 792708304429465608) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 9150666008041444212760) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244511) (lf 954868679890862144) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789603) (lf 1130512368456482842) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 891789696731185164) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 819754097556504628) (lf 999907975236206612) (lf 13221798021)) (node (lf 11208532105) (lf 9150449846254446313516) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 8486484175180238897236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929839) (lf 1130514568956166192) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302663) (lf 119856096297046) (lf 891803990382395424) (lf 1302663)) (node (lf 35737416622125) (lf 112162266251316) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 74768938336264) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 9150404799263056248856) (lf 7969849220534656024624) (lf 48930482233353)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905995) (lf 134701314785300) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 7231979435594699227144) (lf 3195157) (lf 3195157))) (node (node (lf 18144022470681) (lf 8486313007608072929308) (lf 18144022470681) (lf 18144022470681)) (node (lf 864796144299327662) (lf 9150666030031676768320) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892455) (lf 138001997414432) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 7231979437793722482700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143287027277830) (lf 100064886964278) (lf 8781397859094644441110) (lf 9740205143287027277830)) (node (lf 1450121) (lf 8634031084182186917932) (lf 1450121) (lf 1450121)) (node (lf 58829979623499) (lf 131955623329876) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 134706147819630) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1117012563415990362) (lf 999906875724562464) (lf 1204243)) (node (lf 106114751766673) (lf 119858847760436) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216432660) (lf 1130500272620437512) (lf 48384216432660) (lf 48384216432660)) (node (lf 17249018073) (lf 7231799291609604079624) (lf 17249018073) (lf 17249018073))) (node (node (lf 85231410240267290920763402) (lf 1035911484024619032) (lf 1071964475802632260) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 105565599039546) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034775) (lf 1130488178931875862) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 792710503452540940) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1116978477548503068) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119024) (lf 128649974693960) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15503777959) (lf 1103489671851704356) (lf 15503777959) (lf 15503777959)) (node (lf 837753102903230488) (lf 891795194289242132) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1335429) (lf 837755301926486044) (lf 118753161642004) (lf 1335429)) (node (lf 15369281699) (lf 8634103132980131954716) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150531) (lf 8634031101774372962380) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076801067) (lf 1103490771497566246) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112709673787525) (lf 12885426183) (lf 7969885235038023893014) (lf 112709673787525)) (node (lf 26391299260428) (lf 126455380754476) (lf 26391299260428) (lf 26391299260428)) (node (lf 42336164282380) (lf 8634112174264247173210) (lf 42336164282380) (lf 42336164282380)) (node (lf 974899) (lf 1130525565549002822) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 16643981319) (lf 909828290939273254) (lf 46732801122309)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1130488178260787212) (lf 66526963769431) (lf 66526963769431)) (node (lf 1157561459784024256) (lf 828752500516749320) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143888187405) (lf 8855446045267516456984) (lf 8191327255104513048646) (lf 18143888187405)) (node (lf 32439015923739) (lf 9150639005135377612858) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821471) (lf 1103503964563554326) (lf 17248821471) (lf 17248821471)) (node (lf 3244351) (lf 828747003226963980) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 954857684640038919) (lf 108863999754260) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 7084369473998944649260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 8634112166567665778764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726093) (lf 134704670638122) (lf 15906726093) (lf 15906726093))) (node (node (lf 385031) (lf 1117004867103031372) (lf 891813891624452122) (lf 385031)) (node (lf 7449468971) (lf 1008905279020531764) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 8855473108646722584676) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 6051162634893771505672) (lf 2056371) (lf 2056371))) (node (node (lf 819742003801809030) (lf 774702704563159064) (lf 108863999754282) (lf 819742003801809030)) (node (lf 65425170161703) (lf 8634031089679745056822) (lf 65425170161703) (lf 65425170161703)) (node (lf 103972048106303450790821912) (lf 1103500665357533196) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178765) (lf 828759097586614280) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 7527046286976412385308) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 1116998268757917760) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442787) (lf 134701180551200) (lf 15772442787) (lf 15772442787)) (node (lf 3178841) (lf 7305649320498383061004) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 954862086109429812) (lf 101165136347158) (lf 188423)) (node (lf 1450151) (lf 1008900880974020652) (lf 1450151) (lf 1450151)) (node (lf 126457193447558) (lf 9150593983432754987092) (lf 126457193447558) (lf 126457193447558)) (node (lf 110620845065368920025317422) (lf 1103512762401538096) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 126452897726550) (lf 882802288551657504) (lf 1187857)) (node (lf 62126769446929) (lf 8486457135990288580660) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698586323) (lf 1103464381204840456) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 101164196724744) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007063) (lf 9150422813661565763608) (lf 7453376415266868084784) (lf 119309428007063)) (node (lf 135802505322663) (lf 125356540198966) (lf 135802505322663) (lf 135802505322663)) (node (lf 51683154083914) (lf 138000520839188) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227927) (lf 7453367386077380771848) (lf 3227927) (lf 3227927))) (node (node (lf 35736342732817) (lf 819740899860201500) (lf 35736342732817) (lf 35736342732817)) (node (lf 860289795624386718) (lf 1080976068271767624) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808136231) (lf 138003608223776) (lf 61029808136231) (lf 61029808136231)) (node (lf 112159246352395) (lf 7453376395475658784780) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1138699) (lf 1116992772475125814) (lf 7305703369191469744150) (lf 1138699)) (node (lf 58827026571307) (lf 981879282807259180) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 1026943867054456918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925744) (lf 1130512370872401982) (lf 925744) (lf 925744))) (node (node (lf 5570207763) (lf 1035951068658057312) (lf 1071965570347876384) (lf 5570207763)) (node (lf 16174817457) (lf 123157382692916) (lf 16174817457) (lf 16174817457)) (node (lf 134154714497220) (lf 1130507969201946632) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445854497302812229816) (lf 693629111553441800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 10201137176) (lf 1071965575314260038) (lf 102815008792731)) (node (lf 12416639129) (lf 8633995063081749282874) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 1130493676490096662) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 891789696731086860) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1080983764853276744) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 1103492970386636836) (lf 135805726941383) (lf 135805726941383)) (node (lf 83571944112152) (lf 84665214124052) (lf 83571944112152) (lf 83571944112152)))))))
set_option maxRecDepth 524288 in
private def p37088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e638283ef244b0d341eb5223a44a38b4911808924ae1c1492e8e610592498491c83db07de482c06e52399c8a0aec04280610e0a074c75a920d01921d343958781243e0cdc91c5261850a49747308de30e0a039c68b9261039e498c91cd23907ad498e35f86b304e60daa930c2c90e0a0bc41ed525d82de0a14384924585aa0aa28fbc2b500c21c1406492170e9a0f8439583d70f020cdc11f416fa4460a141478705054239147308085056605bc0d981d3039e3ad46d18de3241a017c07580c90e9a1cac3c091f71c5a485c91fd21f07c20cdc1eb51f782de06cc91182851c8a02141508e610566074c75a920d039e368c02f8de301d603243a487230f260a3c170870507c247dc1eb416fa4460a1415087070e0a05bc166921b87be0f6c1a683fc82df378c9118285054239849308d1701d2391471681f900c248fc0cb924f1b7a014c92b808901620acc042828f0e0a486c1eb83e105c21e4c39184b1094e1c843c48e971d5a0a1c01f840302de005a42ac8550ef948fe6f1923f24c2345a91fd223050a391492e82cd1c5a07e41508e6105660214382921b07ae0f84922521ba4460a141508e611c8a07e41598337247e486a930c26d1cf1497e3eb877ca4bb488c14282a124671c1c38283df24660f6a911cd47050a49646f180e301021c2472282ad24ba074c0e781cb1d6a368c6de819b2446052c92f522380be4834911924b01920aec1298e2ca4bb0a1492c82c90e0a497292fc2691a2d497691c83daa4b71f643b352598e120aaa92bc2850e121c1406780d107b60bdc07882aaa4ab1f5c3d552538fb21d2a142c2851cf149463b881eaa497040402f924aa49f1c14381819181160642924c3df05920ff2905c6bf0d66019c034836b24150a1672287051bc60a1473083ef07ae0cdc1a7834d1b4638b402f81f90576099c139823f1c16345c3be803d01ce052c920c7230e6a01c2142ce45050a0a4470582931a8e014c04482b324821c143818de3244609b468b9249032e02bc067920903220cdc1a7834d1b7a368c716810103f248f2924c05d01d6488c15980852492074c0e781cb1d6a368c6de920d0296493608080c924971d243a5874d0e461c9c39587710ece1d7c0f581790aee04c2924c2b3010a1c141ef83db069e0d341f08da31c5a052c0fc9242a48f072c8ff5241850a3914042870501a2035415882cd059238b473081f905220a4c7058d4700a602bc0cb924107ae0f846f1924504da345a922d24302a235d2921c0eb244601840f487710eea1c8c39587490efa1ce4064824100ee01c42eb844d007e3a8c22d8e96a483391414282c91cc20a4470582cd1c5a07e41588337069e368c1368d171bc648fe030823f0efa1c8c39a80e9244648f40a5800300e148f6030814b025e48ee11f92378ec248c63e68782a40304bc03891b18eb621563eb873490a31dcc397c7d90ead0a163818285151d0f6624b847c850b489472280850e0a1c04428885514aa2a8c142923107b20f8491b82c91cc21cbc6f143d98e0a0f5c1ec87051c8a48c41ed82cd07ae489435f86b31b460dac900838106fe2aa48d88944a4631c0c38081d3039e072c75a8da31b7a156c75691cf24623a8a91bd23724730fbc73c523787c239143828a550e022a8c1428851244a0214730923703a63ad46f1920d01d6485a91bc705246b1c1c1ef923386f20ff2918c509150d48b62538490a40348b407b8101240148be0468494a45b017c38283d707b60cdc15882cd026a38b43b181f9047e48ae3998784a45316a431252278f0a03243998750a4331c143819218a44b378c911c1b30e0a1c0c0da81b71b7a368c910c08b2431487e0fc823ea43b164475a521b87b2368a90cc1070329485e170921581921e4c909c7d70e911cbe382870301d60b843c987990e461cbc3a487770192483475a858d0b2607b40cb920f032236f2908c26b07f9483e0cc8d74a41b1c0c38084bf09763a8c8e78eaca4171c1406b80d907bd482638280cf240f03441ef520587fa0f6a901c5130dd148066de91ff8e0a1c0c8fec08b032947ee36886eaa3f3148c54351f7869a39e21ecc34f1cf10f5e1ec80db07ad47d638091f385a219d2103c205040e1b1a8f8c2fd07f947be36886e8a3cf1b3c8f351ed85aa0f9a376c51f0dd947ae26c84f2a3d31b5c227850ca3cf0c44198437d8dc21b2438b837d0dfd47968e48034871f1b24189838f0661478e0f083e8a3c30e2c366831306610eae38283aaa3bf477436342ef86020bbc06e46818d021c428eec02f006217028edc0a30359476636d85210256143a8ebc51723ab136427851d384020eb28e8c40f0919473e046840f092947363be87d70f250eb638283ac8f3b1f5c3ce45f58f9a1d822f6c5ed0bea1b1a8e5c313065d472610082030d8d471e0358458a38b1c043828ba0a3870b2c339448d811a12322cfc59f0e214706685855b1a2546fe38e8710a377023420491ba88b701ac203845aa37b0194079807ca377128c24651b98d5e1c428dbc4770abd46d63268710a36711dc2b151b18da6149c37651af821e063a8d6c6d50dd946ae27084e3006946a6376869f064d195e32a86570191469e16d867ea34b0c3c1d983a0977b15dc26e855e975b2ef428f852317592ef65d5853517792ca65948b250a6a2d1a594c51f0a462ca28d1c2db0531) (ReplayFast.packedGroup 6 0x33ea488c085039e34743808703239e486c6dc8e231d5207040fc84c3142a47da16ec0851a3a1c0438191cf24360ae414782910526244416d82dd187e36e47118ea90382018494584c3244d327e9398780987f1c0c38084bd0c4230fc64f8061251e23c264fc4bd0c4230fc38387030e02327c3958781251636a46f3855b04de0ff45e14c9f8f96198a61fc0851a86381c714808900a6018407880b32516125c258877f1d261c9c20192689223347490d82b9187e12f4310865f0f961cac3c089111c522466030928a92231c0c38089190c22244494e8c9e92331c0c380891919464a76945928f8ab636a261fc0850e021c0c8e782b91c46018494587810e561d343808703239e486c6dc82b91a3a3aa426181c1019228560758dd882db002435d86b30c0e05b45cc8a149827108c2e54b998e024a9c1408cca942b28540b6808500124a3c0e7921b02de030415c8b991b5207e4945877f0e4e1e2c1448621245a36e25ccc70902da4a74154820b045228540428009251e1acc35d860702de030415c922d24de2e6471181f925161dfc393878b050e1c0c650827102e6342c07491f697331c1438187010c42304c5cc8c9f197a05c42e58a25084602b461f529d80121acc35d8607153d28560b68009251e1acc35d8607039e486c0b780c10572496450a92a1010a349c68f8d21251603ac0da9226942b13049508d3a82db002494786b30d76181c0e7921b02de030415c870302da383471d8cf3098203a494e8d2900724a8c2318e39237638f46948dab24461c0c38081ad1b8e066c9558a2508ee2852955c1b50336032404c92a98e921f5c39f529da55205b46798e3b01124a742318e3901e212c402a80b2a55305b46798e3b039e486c38492590552022494e805308c638e407884b1035602c20b6c009251e1acc35d8607039e486c0b780c105721c249118e0d1b5638ec26080f3035605b413882a91bd207d4120877d0e461e4c5148d291517039414b82e29453022402680ae82db0ae4384870304e20aa46f481f504821e04395874d254e28a40b6817101920b7454552a78e0a2e72952c04d035d4a8e01c873300ea090439a80150e461eac22952a185262a7a94fc0eb01d2339a937c4bd09823a62399c77d0f0a1c8c39987350f6649ba94ec009251e05bc06082b91c1a38ec67984c101d248b471e840508a61eac3d987230e661cd43c28075000a090294dc1cf00ce037294cc72b252f1d34064526fa4de01d294ac0c908a61d34949c7d50f5d4a3e03080631c414a2e0fc8240a45b0224381870124590306060928b19ee4a360738dcaa51709e47244b9b85022e6a90cc7070e0a1afc359836b07fa0f5a142c4050a12115a060c16f24c2002470882c3018206cc0e781cb1b5a020c14240c181820024708816f251a38bc947921925154a3e0fc82c300c21c0c380921b1b5a4a3c12085df1caa473c72b86211a3a3974948c55b194d4a3e90d8dad24c20b0c03087810e561d3406481c11a3a3972946c0851c5d4a2e93082c3050b39241378279050948660449218818305bc93080091c220b0c03087051a5a020471780c125164a3c94680c907be035490ccdcb036a06dc6d692191b114a3e0fc80810586018438187010e961d34393872b0f161e0412085df1caa473c72b862105120a546f6826f1c914a2e9458d2c818300247088e2f03f234b40b792610586018419b823f0f021cac3a680c1251b02040d9928c8183384471781f90586018419b823f0f021cac3a68d2d01024984060928d81924a2e0718dcaa4c31c0c38084bd098248d672b91cf1ca90306060921b1b5a06d46e5521b8116486268ec7030b2103066c481b71b95002638282cd001206cc91a83da801305bc92e921b059a1c1c382800907fa0f5c1ed833706ba074c0e58e49010a3634132926080130afc04282cd0e0a09541a6826107ae0f7c1f081d3039e030414280091a423474692926519b10a166e58ded19ee49946c44009810a0a4c072800881831c0c38080c1097a130c26082852513473c74f52878ebe04ba942cdb7239e36e2941c071000604ba940c6211cdd49fe04b82e124fb1d043cac7d90f2949ee04680dca4f349d40645271a4e2032293bc7d50ebd49d63af92738faa1d32930ccfb00be0ae40748dcf1b5e49840a5810124e31d3c2fa812ea437096490d479b8e661e6a937c00708a5002615c87030e020b8490b87930012017c03187231b0a36643c491cf051218846cd5223810602146d5521b859a1c1c3829223243549b66d581bd1b0949ae6f882911c6549a63dc847ea49b1f5c3ad522382de06cc0e981cf0396497404282bf244637b46bf8da71b82381c07584c324ce49340a58df104c233aa933c1991aa9488e0b7925d057e02140e781d30366488c6e58d891cba130c932926719ed493602f924ca4cf0984724526580be00f4073814b24c701c4909c0c924261cd2911c16f24ba07dc0e581cf03a606cc38482a90522098c91152619b1a39d402f84c30191488e04487030e02363402f9223245a39ba92ec2631c651dae3e6876aa4470afc04287030e0212f43108a8d05121e2c393874b019203ac6d2855b1bbd48163838705019e48126fccdf919d6118c6fe4285857e021472b8e011bb23aa414880eb0986485a0b7c709050a05bc1549223247239e292bc5d708ad)) (q (ReplayFast.packedGroup 6 0x4ab26aacd55028a35fa948d2a325214ab61ef837b07b54a8e16892a18e024a7633a86110ce11976382865ca5230b54060526d86120c9a934d2911aee06d46bd523f85123a6606492530f151e263eb878896c32d8474c8d28a433052c0384d378e061c0471e91cf1c753496381870109221c9c24b8ceb80720262651c1f90bbe091a5e8c7d50f012e660a3812e96c30a5c1498de8935b1dd4489c7d50e71244638187011a16473c683472b80c2328a391c0851c1917763818701097a13041cfce23239e388219dc05f019249d409a416d8e0614242c88e2881830cec00485dd1c4605bc060816d2432383404287010e06473c71084c11b060ae41cf8dc4867705b4004921904de0cea32ec3db06f20f7a19dc061067617740b6816f01820ae4381870104f219748e78d9b1c02342c0fa80e9007a244439582e30ca61c8a395c0610f2e1cac39c891292230a4471e465d84f217740b780c1057219747008dfd135a13042ef8ceb1bfa0184381922d237634946fc92a28cbb05bc060816d0bba244403082b9001207d432e8d0b05ba03a401e872384821df43918735122701c40a58dd88cbb07d40b780c102da1774488800906761c0c380808d1226177c393849501020a5c018865d248e1572489c0c1135a07d4030816f057209043be87230e6a244c683803d00e2052c6eb49ad81d203949168cd8922705bc260877d0e461cfc04680c10e061c044d6922d237633642488d0301020a5c0228912935b1df4391873f007a1ccc231808d0e061c0491691bb1a6e124404082971227125c04d491180c20ae43818d9b1afe33846cc81f501d213042ef82410e66118c8dd8d948677002435980c10bba1c1448883d70d7e05b41b5833b1b0a38f402f870507ae0cdc0b782b90e061c0435d86b3011a473c30384951c1a38ec01884c10bbe491c5e88913048a49b43c0872b0e9a1f2c06482df0cbd24460b689111b0a24442ee80c1001205bc38187010d761acc71e91cf0c0e383471987010e06473c046805f057247dc1bc84951c76371c01883ff0982177c07581b7248e2d844d6812b08ae1ebc91192989223177419d8e6f00120cec0b780c11c2a1acc35d87010e06473c30382b91cd6177c5cc8c3e8e4f1c0c380808d239e12442538d3a867702142ee816d02de030415c80090e061c0419d8e231b0637148e7839f0982388219dc0c104f24a7c13780850bba05b40b782b90e061c0439382911afe380491f91cf036e37f4260833a8bbb0304934929d02de4a8431085dd24d2244425e808701820ae419d81b70e4e0a4491f52a78e022f5291fc26f1b811c9e0fc80610e0a0a243c4878b0e461c9c3c9877f247e0b828fbc70507220dfc1eb433b83f2018415c87050e0247dc06482910e9a1cac3c0921f066e0cec1eb8385064e2c42950c5dd24d205bc25e808701820ae46e392a104f233ca950c1b724ca09bc6f4529d81d603a413c8ce6a52306dc0de8da48bbb49a40b7816d0182361438487010c4209bc6bf82a90bb94a3e3c592738f2a0b8a934c00902da486274cc2911a49244600489111c29328e01d8070922305bc00480c11c1a1884384870104de0aa46f385dd85222a8a1cfc1b704f209bc67792651bcd0b7671185df1d3105b60b681cf243605bc06082b900121c0c380922305ba0e7c2ee8e23011a328c4888653245a46ec69384911c3a0a4c022849705c649f404d52598fb21d0290ad21505c5244600489110181328e072922d1a4d2446380922d24b2349c1498aa28bbb05bc00481cf243605b41cf855d05ba488c06087030e0217748e78911052238041378e6e8bbb05bc2ef81f900c2030415c87051d32328c32e82890f121e2c39187270f261dfc90f833707ae0f8417080e50bb919760b785df01821c14381865d245a496469d8a8f14aa03940b991f6994705bc2ef80c1052617769168d3a8bb30cdc90f455d8e061c046d48db90bbe473c6db439f839e486c0b685d7001205bc1cf8da90bbe36dc033845c873f05bc16e81cf00120e7c3108ca31a3a38a21cfc16f05ba18840b685dd0bb249a42ae86a7073e4712934c7030e02329a651c7030e024a4216ec1cf2436488c0b6816f01820ae400487050e061c047068dab00c2177c71d91cf1a3a328c71e8e43097a07042ad80c90e921d2c3a687230e4e1cac3c987670f721e0416e9269047e0cdc1eb83e105ca194c6535269851e1c0438185df1c76473c71e84bd002200540fa817908fa37a40cb809511fa34a4904c0f111e3014c05742dd80c212f415c80c90e961c9c3dc87490e461e4c8fb82e3002a194c241416d839e486c0b780c105720024381870102da473c68e82dd1c1a390c6d58e3d0986021c6518061039e34747218705038223c406492170e9a0f8439583d70f020cdc1224ca381d6371a478c1cf1a3a390c2ad81c1010e018490d828f11e2032406f80e901ca33cc69481ab145123c6147808700c21c143a5874d0e4e1cac3b387b90f02091412083370022005490483df02f211f406a8197092e025405a8d2885bb073c0b68d1d243605bc06082b900120b744888621187e36a44788e28987f021403081f925160a243bf8a158fb21e2a478c16f001203040b681cf05ba244431084bd010a0ae438487030e0207042ad88f1151a0aa41378271142a03243a6872b1c2a1e049454a1581d2) (q (ReplayFast.packedGroup 6 0x39fc01983ff0a12495c128532f810a4ca40d982bd24ca098c6e74e0ba65205ac35581cb0366021c70586211c6a371c1628e3304aa49946f44e0b866e4ca402e932f2662175c1428e0b0c0637f412a8e6a9c17382c12a8e78a663036c06b870104a219d40ff8e0aa65f021c99481cb0366036c38093310cea021c02e85d7050a180c73f8dd7265e38ea998ce891bc63914997c2bd24c94ca611c816b0d5607340e5921b036601746c18d7b1b22368407393211b0a021415e80c90e9a1f543d79329066e4cbc6cd86212646368a997c0db01ae034c02e87030e02473c24a8d9900660ffc20482511b2a175c996c46308a54ca690d81cd1b424c840e58d910472360c6c282bd1af6039c0d9805d010a03243a787cd0f420f0c1f18d8d04b63622991c0db0e024c6e2f98674847307340e5921b0366017498d82391af636446d080e705824c8499180c90e9a1f543c0921f1b0908e6036823926524cae073929f1b954ca698d921b03664ca4160888111e323c40a58d50a64b487c6e3488180ba4a0c3e38785047e0044002920084734c6c0e681b300ba4ca416088810472377c0a592830f8e1e1490f8e42a507017439e87632505220699482c1263606cc02e80e71aa2371c0a380f9243e48dc0974239a6520b0498d81b301b6017438082390f9a1d3c3c1823f048a00342eb80c90cea195e261920c84734ca4160931b2436072c35f86b304720dbc0b586ab0366036c02e870126564c94440932d05ea19c45b68de30ca6195c64fcc9f04894cb63828b1f149a0a046e3532ba636486c0e586bf0d6608e41b79326a6534c6c90d81cb0d7e1acc11c836f039a017438192c31ba23a1c073814b00e21cec3e6932516a54c9e3818b52a64b1ddc3b081b301a601743818705029604bc09980f70aee064c0cb81eaa63b06cc069805d0e061c140a5812f03d203dc98e531ba6364c92920d2410e914c9690d81cd1b424c840e58d91058235ec07381b300ba4c8c06487490fae1cd46a5803b02a201c2991c0851b094c863818701097612fc6cd91cf1b314c6e0e5805d067a4b0c6e880e7029601c439a87d70e921d6c98d931f857638d298ec19703254c6e0e58dd10296039c0e68e870366017438187011ace03e409885091cfe473c74080870976032298cce4d067a362298bc705258b0b249625315a5aa2dd2929c0170192494c3925311a62236f2989c06703a204ea988c39d1c891ea63ea87a88f6b1e943da530f8e021774716930d85964b82985c7c70ed94aa695480c8a6131d2c064530781ce3712982ce2f073a3932912c705244934c60cb819b054234c2478c14711e1376e4d681e89b3b376c6ce530180ba0384980530381ce03846e58dc105423482980c09700e64bfe4898742a5fb040409752fb89ba15dc2b052f98e0a072c16483daa5ef021414352f580ba039c0db81e9025e49dc3ba52bda4364af46a588f182a235ea3c7c5130b451d1e3c787c70e8d0a8604480ef054223c2979c78f002e4bc63e38730a5db1f343a74ddb9bb635ec0ab8ce09bb7053c0a68ce69b3b36746ed814b1a1d4b863468670a5bb1c141f783d6a5af1d4406452c99b62486c6c85273a43636ba8fac30906511aae35592c923ea4b7490d92d71c9a364402f8dd1036e49cc06d81cd1d0e38d40758701010a0acc9708e890ce219d433b85d7242a30fc25f8e190c0639fa970c4c325d949ce90d92d71b2237440db805f1c9a4b8438187010e0a06540188e3524e64a8474492ed097a4bbe24a8e80a5db0acc04280eb01921d2c73287d90f16098c14481f91c3149ce7268e3505660214075870125da0b3c70c8c3f03f2175c144866b0f1619dc93952ed85a64bae1318e64a5d33994973c27919fd4b6e12a8e64a5af486c38392db25ae0fec97152d78d7e1acc384836f06d2095415492d6a5b71afc359870925ae4b541b792db06d14b561f092d523894b8e380870525c54b9618483a4a5bb47d4964870707f64b72971d2d516e94b86384870101120aac42652dda5ba369296fc061243e36aa96ed2c91b5a47d46d8870107c62f528fad2c923ea4a446d652db84aa0aa28fad2c10d7e1acc90d92c7039619748fa836aa5931aac96452d387de36ba964d2c925821afc35987010e0a2a8c17883d707b6073c13a825f06d54b268e286bf0d664b4c6d892d705e24b5413a92c8a5b309d41b352d78e022a8a96ac70125aa0ecc5ea52d58e022da2969c27524361c0496982f115454b4e3808bd50d7e1acc1b491c50e0239941d98b688d571aac8e252d184a60d9a967c1cf06d54b36732825504b637d41488e4c8e4f1c9c74052c78e0a4b04962c1cb07bd1aae35583b1258e0e941878dab24364b12964c25f06cd4b1e96392c904de36ba964cda7052236b413a8daea58f0ec438092c707662f549648707259709d41fd52c98e0e0fe2963d21b07624b1635f86b30e022da41b4826306dd1aae35586bf0e020e8c187830916d22c441b98330a437072490d52c38076359a960c2d1257f0b2406052bd8296051c6a847578eae1f6439b52bb86120e8a95ccdab0c4236e295bc4db0d4d47068e08ce2a56b0acc15a8e0ca3eb030438383fd0e0a0f5c12791f4873f12fc25d839ea5671c140e7834f07bd4ac60768a28a55f4abc9588d1b0332347a958c19f03363532957cd511b4a067469052ad8e0a) (ReplayFast.packedGroup 6 0x4c40a580d700ba19647178e5d05764a2c28485d708ba395232cc039000a000401b80e70366036c02e8701056a37c417280c90482065c33b86590ce2490a121cd310296039c0d9805d03d2065c121875b0ec21f5c3e687350f261d3c3c18071006e00040028039007e35346f8c1b3019e036c0698701056a0b8417280c904820a3c33b8659015e19c46a34d4d819e034c69692d51ca1090e0d980e7029607a40f787070e0a090c19b83d71a620ff40e9812d00ba47dc6dd8df1026203e46a651f783a606cc0808199026235cc6f8c7030aee47dc4ce4d3184860cdc0e9814b01ce04b40d980d700ba4b746d78e75010604046988df1007a07d490087350fae1c843ad801702620ffc28484591cd534c60968daf0106052c07381b301a601746988e3303d2492c15d877701921f3425d84bf0e8a3494737520180ba495a675c2390296039c09681b300ba48049878455263a36c4726810125fa4bd43ad819703361f5c6758d330e6a01cc150803d1be94c760d99201261e052c07382c111014c3e900812d0472052c6d481010c064bd2943c39d077d4806093812d03aa08e49008da91c32180c943530192261e5a943c12d1b52052c07381b324f20e7470652798202020c9438176a40304b40a580e70366035c02e8707067a36c47328e8501060404900819724f207a41fd87750eee1f543e68e350e521ce43af874f057604c4064930100e6005c22583ff08b239fa980c03d04ce37d2900c33d260108e638283e104720cdc1eb9201067a49e4980cceb025a049c0ea814b0e064c3c2c4859326014c3e06780d3006e00e401f8d3325aa39f2980c12d1b62039c0d9805d00e61ce43ea8775260207aa742c1f91c6933ae093812d03aa1c0c6758e7d08ce3a14961c59d0b1133ae0968db10202020c09381d50296039c0d980cf00ba4b0c098875b0fae1cfc3b8930103d6164c2678497096233ac69953018332359a96ac4b101614b0e06b87030b121674742850725aa39fa93cc12d0e0a0cdc1eb833d1b62040409381d50296039c0d980d700ba1c0c0cb927903d61dd43ea87390ebe4b0c09885890b3a3a1428384671cfe39f496ac40708b149e60968705066e0f5c09381d50e0649e2961c14b01ce01de02e8076a50f1c0c3b387d90ee607ac93cc5930b1148061f0870504720cdc1eb812d1c320ecc0d5812d1b521c144f586038332356211cc14b01ce04b40d9805d0472090c6d4808325fa1d6c3b087d70f9a1cd43a78603019248046f39257807a01c2900c0e700ba01c401c8d2705424ad47084603873e38a40e98e1907c64c3c70844558296039c15a8880847308e4121c05d029606cc22a92fd0eb61f5c39a87610f9a1e0c0a580e70366036c02e8701110201c415d82c3000a090c2eb86751c8911560a580e7025a06cc44082bb1b5508e609681ad032e052c0738127036601746d4808302024bf43b0875f0f9a1f543a7876902ee05e411c922d1c4508e604181b30d7e1acc2ad8e2903a60dbc70c92d5076a11e4064412d839a08e409692571c5104b622a86031c1604b2301c0850102021c694827fa45a38f2096c12d2652072c0d9805d04fe38d46e380e702964804064874d0c061f540019286a403036c38082c5056e3914478d2e11c5d180e9948dc70296039c3d5427fa652486c4788603025a4ca40e581b300ba09fc00192c3025e0af493c427f8c0604b499481b301a60174381870504fe064c07b92008c0701b4073929f01c2180c6e5427f80da09fc99581cb04fe37e40d9924180ba498a6fcc2bd0566393213fc1cb0366036c02e870104fe180c3d580c9057a0afc9708e888f570174920460382d61aac06d870101ce3484916932f1bb109fe0cb816b0d5606cc02e80e10c0609fc931460381c211540969329039606cc06b805d012e1d0c3a087d50fb21d7c3a581330192142415e82bf1cfe3a24301845c88ab04b499481cd039606cc02e8e871bbe390c0738085057a115406487490e9a1f5c3ea87710ebe4c741f18e7504b6397222ac1cd1c8602149948ddf0296036c06987030e021c149998ea9239e125474f8031081213040c98e931d6a065c01f8463245a19c46a1868d26020a4c72e412da65208e40e681cb0366036c06b80d300ba1c0c38083371bf238a47438ddf01ce052c7218e75010a0af412a8e07007a07dc93280710e6a1f5c3d5872126663aa48e784951d3e00cc1ff840904a2005c74985d7025a118c22a533381b61c0425c84bd1d3e3ad4983c6030ce937e611c8df924af383411c9219073e4ca46e2814b0396386498381b300ba021415e9262a43300ec6ac439f8e061c041cf4df99bf2382e2619323241937e699481cb00ba37e43d587d70e6a382c01e92572432374292bce0b007a37e43d587d70e6a4ca402e92571b8e48660739218a6630b1472252579bf21ebc3ea874d036601740368085057a495c06480e7253e096c6e5532f8c424b846f14e0b9bf21ebc3ea874d039606cc02e933104aa4cbc6fa8dc1010a0af470553319bf21ebc3ea874d039606cc7198259010a37d492bc05d057a373c705c0e7019137f61f182e49bf34ca4705925704b2034c02e806d0e061c0470091cf092a37f41ff84090a1237e4228532f9c6609546f45257a65201740e583371c16495c997925ca4af036c06b80d30e061c0474091cf092a)))) (q (q (ReplayFast.packedGroup 6 0x485c380865517a9272e16d92a705b61c145bb806f05024972393c70700de1c0406d87390ce200241fd872713962f626c8c14b25e9272e1f192cd1c691c9e037870101b61ce4338800923ee1c1c1fd812d0e122f641f187271b62023c0cd81ad0556272a393c3e31d12364425e84c10e4d364609692230366017490a473980de1c1c3848df11bae00241fd91f70e7209641544d8d82964bf252cd26f1d4612e475647398e72052c0a88d911ab629641488d8c9b233a1c0e88d908e7319dc39c8da694b30f8c52c473980ba00f403887390faa1e5c1718dfd052238d26d3c06f025a06cc90681d1244e35fc6fa8da724ce37a41ce9278a44f0964037520f8e9203226c6c06f1b1a0744906ce0704aa39d2705d22d1d0136360a58d7f04aa3632527c3e3073a293a6f8c06f1c1619dc096806f244606cc02e8dd7001247dc0648df10e921f5c3c98dfd25b547de6fc82b71c6937c606492150e921f5c3c98dfd1c6a0a446fa4dd7a64601ba6cac7030e0212ec25f92849a4b07e46e347518be23952037c70101b64a7403741278e061c0425d84bf1d02473c73f406f80de073c09387238e460b0c1628e188e4738b41608e88824f1d4403781cf024e1c8c6f18e891d6a39140968dbd010606cc02e920d01921d2c3ec876701a61c0c380839d241e05dc0bd80030ab63ab42488497255633ae9168d468e471d4403781cf024e04b438187010e4638a47438dbb1c860e7467584bd09824a247544ceb9c8607e40968dbb010606cc069805d0e061c04064874b0e9a1f643ea878b0f5e0a343108ea9239e125474f83ff0812177c9968e928e471d4403781cf036601743818707098636541fd87231bae020c064874d0faa1ebc6928ceb1b8a38647118df11c213a161f18bc499d733ac38381cf07f61c0c7428e2f1b8e38f46f8c3e30ab62f12675c4c30366017404180c90e9a1f543c08707039e0fec11f83371c6a37c46758dd90ab619626f8cceb07c637c432c4ceb8106130c3818bc519d637c62ad8e569baf04b46d547238e0e01bc0e78d9507f6130c09681b3010a1c8c6d48db11b4a36b40fc83e319d536562618751025a06cc069805d0e061c046ca86ab244636ac95c80c90c42473c24a874d0aba36dc1ff84090faa36cc3d7932c9b2b130c3a881b300ba020c064874d0faa1ebc3918d250e9e1f343e28d950ab638f26cac1b3019e160c2c98d3b8d2e1352692c0d300ba1c0c380846f092a0ffc2048e391c1a1d6c69b472389861d440d9805d010603243a787cd0f421d343ea87810f5e1d243eb873f00de073c06987030e021c8c8e78491092a125c1ff8409245a36546f88dd71a76066c6924df181063874693803f033602626ebc05d1b3b177c9454d9580ba37146eb8dd50eb7177c996472383661c0c380875b0e463a023adc7030e021c141ce8b91078a2e842ad85590c3e388c19fc33f06721a9a0eac7030e021c140ea8dd08ea301bc0e78127025a1c0c380870501ce03846d28dd11bbe378c690922d1b8e07566ec839d0c42156c5c7406f80de07546c24239a44e09020eac06f024e36849908d8303aa04b46bb80830366036c02e8701057608e46d186750ce2175c12087850f8e1d4406480e90d1a362211cc06f1b060aec0938da1264204b46bb87030e0208e46cd87238ab60f963108ca6847304b46bb80830366034c02e87030e02473c24a8d9907fe10242ef8d9508c6114c3d787d50e9a03240738d7a824f01bc0e881d31b2235ec0938d8d07c609d46c4412780de07446c181d5025a35dc04181d31b220b046bd80e70366036c02e87030e02049c12085d70cea368c2ef8d99239e366c25e80c90e961f643c58d85073a188414641d583f23612093c1d100de04b46bb8d8303a6364416081b30f021f543cf8d85073a0f02037c2390e460f9403783b1024e04b40ea833d0eb6367222cc45904893676160812d03664b7c3c087d50f3e0f0a037c06f047237426a6c70101b64b82698c6211c6933ae161805d01d203243a4874d0fae1f543c9878105ca090432992a688b34734172406f847234c46ef83e50e4604b46d2806f08b2036c02e87011b9e0fbc6e580e919d6378c33a86710bae19dc17287970faa1e049458dc699d7194406043e5847204b46758d3107ca3692698c1d31ba10f9611c8ceb1bbe0f84391806f263e3a1402e8d3104821e143e387b31a9a3a0425d83e49a9b034c3818701239e125473f83ff0a1212fc22b4d3181b6035c38085d70cea3a242ef845d1cfd0f9604181b300ba1d4406480e907c901be39182390e0a0f5c19b806f08b30aec6e3406f80ba04046988dd90ab612ec04181b301ae01b499287850f8e1d4439887630eda032497e813502f24a7c0378509032e375c98181f508b20ffc00b4d3183661c0c38091cf1bae142409a8dc70ec20aec918921e99d71c8c11c8127025a0ec46d281d50eb70cf4160812703660174036875b1b3a4bf43b087cd0f064c923adc70325851c8e11c8dc48cb31c0c382932707662e42121c703178908e611c8ceb04861964391833725ba3852391c659047233ac12181d31c520e7c391812d1b52052c07381b301b6017438092fd0ec21f343a780c91c1a0afc9708e2c8cb333ac95180c08487074c0a580e700ba34c412187750eee1f543e687390ebe1e043a7879900e2052c0d9805d0006) (q (ReplayFast.packedGroup 6 0x48b48dd8a4f05562e9452a82db1ca22df42318e548c3f0a4c92b833e85db1564141812d0c3e0bb43ad80e104a60b243cf475b825a0a0c2ac861f05da02343818701092a10241ff82b10cae0704041805d01921d343ea87af257e04b4478805d24de38643ad8e7c85db1c0c38091cf07620e7416986b30d76181c3808705111e2e745d0865305da2e9230fc28300de187c3a0879e8c3f1564096861f0e021c0c14191cf19d6363432b8083038223c415f805d01921d343ea87811b3a030470c4d8d818239fa675c28300de1d0604687030e021d0230fc12d0d661c043818283239e1aec30385590382020c0378705073a187c5ce8ba10ca6293c5d2461f8c3e0384675461f9c5a07e415e87010e06473c046865700ba03243a4874b0fae1f6439a878b050e223c730861f052610246a384ab09251d0607a87410929223e13a8e788ab301bc3828559111e499c71a82cd07be0f6c19b835d07c236146e381010a1236440b88b8c91e305bc744488f825a391470682c3050602343818701092a1024902479fa45a48e230fc05d1d46369c74b4559850604b432b81c101060174381855924ce37c406491bb1bd238e22acc0e103a90cfe01c809a8507156c1418d8d0ab638f414182b1025a195c0e0808300ba0e7419f82c71cae03a4064874f0f9a1e843cf433f825a156c7568e3d05060ac432b81c101060174944855b1c461c04382839d1742187c2ac81c10e9e1f343d0833f07891e7e8e283c0850704b42ad8ead0ab2195c0e0808300de01743828e3d057e223c74083df066e49e4064874b0e9a1d3c3ec87d50f9a1e2c3af87810f421e7c141488f9c7a1c141ce8891111e037407a88f0a513032493cc0e71bb147161f18dd89b1b4b04740479f86ba49e46c68dd885070afc03787051c461e7c74083df066e0a0a3cfce2303f20afc0e08083073a0a341e2861f067d0a0e02e921e825b020c037805d0e061c04096879f238a02348e784951d3e390c2048e93007e118c9168d4301c20a0c15882cb059e3974714829303f20a1c03a89130f190a0e04687030e02125401382830ce147163cf812d01063aa495082b105960b3c1688e5d1c523a1c72180e903f206fc944847923894a2602e870124bb48f411c51cd85ca473490f4e1d87de39d23cfc0830e061c040e0855b2542035415882cb059e0b443cf8e3524de3a0472684910946125407483ff1c3a48f62eb92318d0e19aa3cfd2a1059e0b2c15880d50ab6070409680830e061c0491891cf092248b4251849507fe481491c868700ba1c0433585d71c3a38843cf8e549c3b017425f92991c3948e607480e11a59387602e87af0f02114c231928b1c3948162ad81c1010601740ea8d371c72038401c84bf240948c616782cb0562017471e8e571c461a1c3cfc1f90e021c1433585d704821e043ea8ba50f1a1e7c14382db07814816231925c949f1c0c3808a4e9a7b01bc38283df066e395c2f982b31c4607e491e8dd8949f023424a8027050523c672b8e3d07621c1c384870501e237641fd8d3d05560c061498a4e85071c0c380808d246212420bac073028604ea096c17102ea0a0c09688f105a20c0474348f19b4201bc38283011d0e0f7c1ed833707c236446ef412d82e205cc041805d025a4a8415882cb05a2094c71a81271c9a038401c82932552025a3a0c02701b90a0e14183011d0e0b449598e7486030e7472142838e0a019c096828324de0b4403783db2566156c38088f1011a0374338830124090a0e096855b02ea05c40b9808300ba1c0c38084bf24724a8c1298e8101c200e40468491092a125c1ff80990e861d043ea87d90e521d2c00b8283019123c674082d111e148e6033806f0e061c0471e8e35011a124416886712463132406e48f1a56639ba096c39d025a499a32ac5d7047104b61ce84bf0ab6020c02e87030e0238f46e381d5011a12440738039092e4aac15882b711e101be38080db025a195407480e100de36b468f922d25c248c2705c5f708b9375e1ce8b909bab3ad42848da296ff1c0c6c28e430a1231f213fd22d1a85094e7438d330ab6382a0eace431a52156c13f406f8caa03a4073806f1b96075491c8dce83ab195407380e11a4248b46ec8dc71bae378c31087030e021c146e881d5073a100c5c78dd508ea12c45bf41d58caa039c0708d21245a37640378dc71bae378c31080e91b9602ec09692231ba207541ce8ddf03a235ec080928904a63702944c05d007a07dc979828c8ea71d4c0645285873a1c043828621174149e66d0855b1b3549be38187011cfe3a1c8e7855b1d01499e69b855b1c85497606487490fae1cd403a5257892e1242925c1470261490e02e814b02611956037825f0ca948c609692278d564ae46de520d8c42120a6fac7030ab6285a6f8c2bd266137a63a487d70e6a01746d3c03f08c601d25ecd2391ce9272e38093068cab195403782631c91195603793230ca91ce61ce8b768cab04b40378655001237446e38da5073a195403787090e0a373c12a8dc105520a4452a4727a39e3aa232ac06f01b61c0439c8671001219541f192ea8cab1ce4037870101b619c4004870707f61c9c4e591f7025a488c0d9805d0e061c243828bd90caa36f47229311149e2dcc5ba82ab242e11e49168eac8cab04b491181b300ba19525ecc12d244606cc02e8e890cab) (ReplayFast.packedGroup 6 0x18846c24b99867a2e6247ece450bbe383247ace0d1b0a0cf45b248898116493c0ca802311120372479c03b028e01c2444c0ef03610f9692a8734825b070c0e38da1243636ea093c12701ce03a46e5812d024e039c72a412d824e03a4096888924662224037812d024e03a407083e501ce037c381870111ea34cc4788089245a3a0431088f301ba0bac1f58bc291eb04b44778889824e03a49468e3504be049c70683e51c8a01bc09680df0e061afc3598d3b1d2601ac47e80dd05d64b6412143e5949e049c1ecc0e92519049e1f2812707b203023dcc05d23990f66951812682f70f8c5b9412782f601bc38183d9024e19662c88e8687b323d41ec42438cb2090a30fc3e3048516161bf836684ff4984730417b87ca05ec060817b07ca369a0bdd23907ca04b4041805d0e061c0444491f701921d2c3ec87670f161ee413f817b0b0a23bc4788e7f239e3a046988621241a12040098015092e05e41448197051e0a4c69980f1016916160bd827f1112020c02e923907ca47dc064874b0fb21ee43a487d70e7e04b438187010b0a23c48e28e81011a48b430f8d328b0b23d40bdc17b1c66161471d8b7f80d2382a2c2c17b1c6a0f94096806f0e0e161432c83fb0485161638183530b222dfa13fc88b02f72224096808300ba1c0c380817b0e4603243a5874d0fb21f543dc878104fe0f6447a8e7f1c3223c48e78e81251648342eb840308b639f21ecce3524720f9409687030e0e0fec7428dc684ff2224041805d02f61c8c064874d0faa1e0413f83d9073a38646ce88f087b304b46eb427f825a05ec35986bb088a181c444808300ba1c8c064874f0f9a1f1438183d904fe16121ecc12d02f61acc35d84450c0e1c0c7288e4482f722241f280830e0205ec6fc88f51c3207e432a923082f738d4444817b24720adc69b8e0d0d0e020c02e80c90e961f643dc812d0e0219c433580d10caa134400a83d8911306fc0da8dd082f733ac1f28df9247204b4041805d0e061c14064874b0fb21d9c3c58e391c320e74444817d02f600440cb8287051e0a4c1488d272412379a71cc74d0faa1e0402e87011c3b48f49454ceba47204b4041805d0e061c046758e35037e032492b874b08c61f6471c87670f721a1c8dd8e1d0ce238f4068847d24cf125c268523987ca48e406092a324730f940969238a46b1c0c3809234a4af020c02e80c90e9a1f543c0874b0fb21d9c3a487d70f261cd409687011c1a38d474480750bae000c002866b02fa08fc33b83b305c948e63818705260a2e42919c8ef1c99482e95a82bb1c2148162d6862687cb0f941638069025a01bc38180f511fa03728e2c4052419375e3818705172123d609688ef8e061c146eb43e587ca1c14164806f07b60fbc905812d0e061c0447780f50e82293c06e8e2302de23d43108e0c91df0f940968a4f02de1c14164806f07b60fbc90587030e0223bc73591cf01ea39bc06e88f50c4238ca477c3e50e0a0b2403783db07de482c09687030d761acc2228a4f02de181c2ef88ef1d5b03d406e4e5580de0b2438283db07de373a64fcc9f01911c9e15d921e87cb1c9c09687030e02293c4788e551cfe473c1f28e809a631c0c3808d3111e939564788e191a771c0c35d86b3088a3952393c12d00de1c0c69d85910e061c0452786571d6a130425e87271d2534ee13f81bf01060174527872301921d3c3e687c5025a1c0c3828dd71c8606fc09685830b2603d469d4ea3833637d22c2ce290b0a32842278c029d3f1eb474bc7d90f71124604684909d271c0c3828b91073a38ea744c05d01921d243eb873500ea001411c42fb85f603721f2c3e51c6939563038e518bbe328270ec1bf025a020c009840502fa0e7471e4de991e2369e168806f24651d46064927502611166037805d0e021c1416883db07be19c433a83e1066e19dc2eb85f10ea211647104d8d81921d243a687d70faa1cd43d78073000e1142675c70105624a725ecc7030e0248ba5d2c33d1633188458c4ba180d20b1c06e49cb859e272a52ac3e316e9293e380930c91171c04445465580ba1952445c2cf263504b613f812c8eb716742c64559867a2202176c2b70582384213fc70300de1642129c33d067504b63818701025a094c17691cf1d3e295413f875b1d0e156475a8a4f057e1304041805d03f2177c11c475b84fe020c0df839d0eb509fe070827e8eb73ad415f87010e06473c74f84c1011a017406487490fae1cfc3ad8e5d245a187c6a1475b8e021c0c8e7875b1d6a3a7c26082bf00ba03243a487d70e6a1d343ea87af0f02097c75a82bf1d3e1304037805d0d761acc3828e290c0e07e42ef82471116114c19b833d000e36840398143027d29561298e428eb71c0438191cf1d3e118c8dd8e9285db094c75482ed0eb63a1a527ce2917b200223adc12d04a603040378705059238741ed4559836a377a176c12d04a63ad49428e4285071b6c3534253825a01bc141855905da1d6c52780e104a60b343a08008949f1564096828305da1d6c47882bf011a195c0e0808300ba1c0c38080c90e921f5c39f8a4f0012393430f8252949f0a0c176806f058e1d023adc1c101060e743ad82c7245a1c1438482ab14aa09641318b611c911d6e034808d00de1d6c3cfc0df01b91d6e15e87010e06473c32b806f00ba1c2438280c90e9e1f343d0825f0782))) (q (ReplayFast.packedGroup 6 0x5f4711855b1c5101be382806f025a0b7409382cd07be0d740ba888924d105d6093855d0259049e03787030e021c14093808d092a1164093c12702ea04b4060812d00de1c0c38282d107b60f7c1f083370b221c0c382808b00de065407b924f032e486c16e83d91b2207146ef43d99af606ec6d0412782ea049c6d48dad024e0b7405c80c3025a01bc38087051a7636ac16883db07be0f8419b87b90cee19c216ec12d05ba0f642aec88b00110f6616e855d00de04b41ec82dd85ba023403787030e021c1424a82dd08b305d409681271b5236b415a862301810b7609682dd00de1c1416683df069a0f6c383845907fa1576037812d059a222222cc12d05ba01bc1ecc705059a0f7c1a681271b5d0b7609686bf0d660b7422c921b07b2155e97c931707de0daa22cc0e7024e369216ec12d00de1c0c35f86b30e0a0b7415883db07be0f8419b84590116486c927819506d6065c07b83ef241634c222cc705025a01bc15883db024e36a415a92d31b590b760ba812d0182155c381870505ba022c037819501ee493c0cb812d243605d438082d10cea0f6c1ef83e1066e34c422c84b91a7a366a2abc12d05ba4b043818705011601bc0ca80f7249e065c90d812d00ba0f6c1ef83e1066e4af4698808501921d243a687d70faa1dc43af81e9025e35ea16ec175025a0ec40938db91b520b7425e8de885bb049c6dc8087025a01bc02e870501921d3469d8dab0faa0b443c085d907bd05d6096812700de1afc359870505920f6c1ef83ef24e60daa096c12700de1c0c3808705025a36c4045819500624bbc093812d0d5605d470c8e350c42222c4784175824e04b49648175036e37420bac2dd025a393409392c90e0601bc6b3814707b21cac39a87d70e920ad4043805d019212ec32c412d85ba049c0378703025a155c034874111161c8c3808703239e0234093806f0e0a1d843808703011a01bc3828175092a049c037805d0e0636b46bb92231b7a03a426080c90e9a1f543d78bd907fe10246d9846308a214242c88dba82eb049c037805d243636b49118dbd01d2130406487490fae1cd45ec8031081236cc01f846302e9155e381812700de1c8c16e82ed0e021c0c09691cf08de049c2ae92351b6e3884074921b0aad157616e812d0e021c0c046806f0e0a157424ac195006212522aec2ed0c4611bc093805d1b7a36b46d4855d098203a45ec84091b66118c7448733001a0902311c7010e06473c093806f00ba2f64018840923fe36cc6d68db71b5236ac01f846301d201d439a87d70efa3872096c1270d5604b469d921b1a4e04b469d870300de0b741ec921b1be201743118d9b1ade38f401d8147010a1eac06486570b223aa2311c12d1a761c0c03782dd07b2486c6f8805d010e188c06484bb097a4872311c1270d560ce402e87490fae1cd4311862111e6356a311c7490fae1cd402e88f31ae90e7e1f181e8867333ac6d1416d9cae38bc3108e60825b222c47e806f0e06164416e812d24360f64176805d02da383490c8d831ab238a40428147073e498a0b6c2dd02da04b4045921b00de0f643818705032a008c01882ed0672155c22f8a5903f2021402e85d70caa4a2c25d87851b4235cc3e3833d028e4a0a2abcd99122e35b219ccd5b122e3612096c2ed024e01bc3818db91b5216440938dab03f21aac31180871b5a03a402e87030e021c140968dbb1b2a08e406486550e9a19ac3ea86770f02485490f82810db20ce45c885570d4d05b644588f5243623f416e83d905da05b47118a599b3635bc48bc33d028e220247ec12700de1c0c391c591025905b620284b9010e0bb43818705011601bc0ca80f72436017406487490e961d343eb87d90faa1cd4392875f0f021c8c47e8d831ab205b492548fd8e061c14045806f032a03dc90d805d03f2005c01d8d4b067a487a391d21b1ab636143918e0c91eb049c6dc888b05ba049c6d6806f0e0616440938da91b5607e425c8087056e03a402e8701025a49723a0cdf923ee38ba391c1470e550b7609386ab00de1c0c3808705149e0b746d888f10116065401887230c424bba391ce3505bb293c03782dd058e22243a042dd824e01bc38187010e0a0b74391808d239e1d8624a8db700620652391c2dd149e1c8c03787030d7e1acc69d921b11120dbc2c887030e0a022c037819501ee486c09386ab00ba04b447a88fd1a6e388c6cd8d6f03f20cf40a38b1f025e0a043b08a4d0f9a0ba43c18b6d0ca6091a47ec7030e0a022c037819501ee486c09386ab00ba021c25e86211c1a356c6c28147067a04bc3b087cd0e9e03240738dc691eb049c09687030e0a022c037819501ee486c02e8e451d6a2e6404286570ec21f343a78d9d01910b7603787030b221acc52786bb088a181c391812700de01743818701025a0b74237808d092a00c41ff840923fe36cc6de855d08c6130422989170f5e1f543a680c901c248b468f42dd8d66293c35d84450c0e1c8c09386ab0d7e296469d921b06de23d40428da70c420b7475488fd1b35369e3818705011601bc0ca80f72436049c0968da31baa38b419e833b1b3b039c6f148898e061c144444d3b824e489a699c085067534c66c28d911b8d1d0609386ab00de36f43a092b891fb142464748f58d661aec222860711fa23d25ccc05d1b4635d45cc8e2c9a4f070c6d18d9b19d7) (q (ReplayFast.packedGroup 6 0x1d9e0378d0a8ecb01bc683476180de340a3afc06f19ed1d3e0378cf28e9b01bc677474b80de339a3a4c06f19c11d060378cdc8e7301bc66c473180de33fa395c2d101b91c8e32487108cb3055c0f546579bb601c232ac08301f606640bb46238b7a00d209ec0670279187e25884d08bb303a4395413f80ce04fa2abc64d055111e615b80eb07c60b8222fc7950f150ce638e91b485db01ac22f42878dfa154213fc6410555090e3e387a284834c2c3c240c9808e1afc35980c92436155a0f6c7a50f79032613b855d04e60324023870505920fbc1ed81d305aa0ec403787030e0247041f38bc2824f1f5c3b240c984e601bc0f64047819239bc0648e65024e0904064855d010e05ac35f86b324360da4355870707ee090c23c804704ae1d0413f87411c92373c0e1805f01d60f8c935921684ff021c90d8d7b1b12188c1f18338808f049c06482410aba09c402341958102039414b8043012d03260938241019201bc68582611c4609b470081f51d020bb490d8d9b00be0cf411f877d0fae1e4c35f86b306de395c0b586ab0e0e1c141fd8dd901d60f8c58b82e1050238f2064c2790c3d011e38383fb24360a1c35f86b306de187c043816b0d560bb4121847908f611dc3118047019e03246e28dc1067a349499287850f8e1cc46a880f90bb103260e182ed24360a1c0ca865501d60f8c06492170e920a3c3eb8a290ee2065c32b419584fe06541f18b61242d06566968ded1c5e0a5402183d8808f486c14382ed0c46022c3818705032a03dc32c8dc51b82354419e81f5008e08fc00b92f10f091966927819703860bb490d82870caa03ac1f180c9242e1d243eb87710caf07a40a28d550522356a32ac2871c22357c6f6931903ea48ec3014623a43635ec6c48d7f037203ac1f192170522361230fc06f0e0e33fc67b82b707f6187a19cc70100c6226c6cc89cb0671187e043921b00de33dc94f8ce119ce017c0e183e319ba03e40a2861f039a344c25d80c90e921d343eb87d50ee21d7c0f7812f02620cdc2bb82428c3f01bc90d8ce100be021c381924f032e07a43bb87cd0e9e032425d85911a25180e07c8145025d177604581cd1d59176602380168abb01bc67d4241824e09dc1204301a50239e2143c05f00c2360a120c16b0d5601bc68581ed949e345c3108cf2824f01bc09381ed19c609846d741ed83da4bac09341ed8e0e09041fd870503da395c6ec8e3d07c61ce213fc0eb01c634b20f6c12704821c1c1fd826500de33dc44581ec8483049c037827f024e01bc12085d9024e09740378d17250a33ca13fc25d19fd090612e8d0a83ab3a641464127824e36bc037827919c505b602891bc824f049c0b6417580de4b9a0b6c06f25d104b614b80e5242d049e0ea812d05da1afc359870707f6049c0b68e231cae376403083e301d60a1c75481d106de09fc6cd416d824e04b40ea817503a21afc359836f0e0e0fec17687010e0a05b41208dc51b8e378c6bd833d0ab9090612181bf01060f8c07592e308f20ce402f80c90e9e1f343d082410c42383413fc33d164509060df8e2d1c8a0cf4943416d8e021c140b69305262905d6383812d07f60754037824119ee38446e5827f1cba01840ba428780de342c0328dd9037e020c38187050cae03245e28b770e9205c43eb89f10ee24a940d681e901da050c03e42418e0e04b41fd81d50e060904143860307c60c0471685dd1c52156c44b81748c0719546ef430181da013438383fb060206fc04180eb00c20bb425e80c90e921f5c3c9877107c6019403e814303de37f42c9867709a90c0675a855b0c3d0a1e037870319ce470474242418e0e0fec0d6824106020f8c44f8286860306b46ef92af1be90a1e1f18301097a05d41438d4286031c0c75a8d470ab6066c4f6424180de339c3118d1283c70184120417585da06fc04187030d7e1acc2ad817504862f141b7815b133a079c0f1858301924bb43e24287833627c20f6c06f0e021c1468b8cf319ce18841ce8a5483ab049c38080db2539049e09681271c7a0e7472b870707f637641f1870516ed049e09682ed037e020c38187070e021c141fd81271c1a38446e2839d07c603ac4428b7516e611e42ad80c91c521d242c687d70b261dc430181ec824f1c0c2c8812682f71d3c064412780c21c1c09683fb05da06fc04187010e0a05ec18081d5073a1964143855b1bbe0f8c0758b7508f203243a587d90ece1e2c09382911c0e09b473a46598caa39720eac08f0e0e0fec7178dc703aa187a180c7090e0a0aac0d68659073a1c8c3b0855b1bbe0c046a147618e061c145b98a5107c60a4c69047238e061c146e58d2d1cba066c2ad89e68cb31c0c7178d291b8e390c0cd83e30ab627b20bdc06f0e061c146798cf719ce47041ce817a8cab156c143c27902eb1afc359870706ce0fdc121412d82ea04b46a69226825b04b4143806f1a1609cc73742878d7e1acc32a836f0bb20a1a32ac17503a209dc03791c111de33ca311cea319b117666a68174825b01bc096428784ee0a1a2aec39d16310a1e0378cf3073a0a1a24ac4dd236d116626c86a687b34aa404d428780de1c043828cef19c22e9468b417582ea293c143922685bb0bac06e428784ee01bc38187010e0a33fc6858d17073a18845c78d1d238105d60378cf304e638ca096c27719fd049e143801103f2) (ReplayFast.packedGroup 6 0x229421288ba915f109c21088ae9abf0b6c1f343499abe11421a1c3430d3e0d22754c2b5057240c248bc621122d3a8e2ad847c9d33188423f4e938ed61d1404c4e8984b641da743c8f10e853a1697f8096962f012458b4e81a39e474473fc63f0c6539d607480708eaf119c277875700e539be07c81011ed91d5e3ab81229ccb1c9439b475180be1d42730c29303f24bda72ec1f7052a4bda72bc5bb0dc61b1a72ac0d10ce1394617b864d014a0aaa22fc2b305c2117c97b4e4d856607dc14882889c9349f41714e458392041c0a04e438dc20ddc37f4e3d812a128271dc3b107510a8e15180ef016538e61e38e3586320ea2717cce707f938b626c851509e538a62d386a69c47169c2e34e218a8e168a70ec2f107f938661c683309c230e1c1984e0d8e2e1c42705c5411bc5381e31d87109c030e5437f4dfd881e0bb26fcc5a307fa339c1fc4df58e061c426f8c7130e2137b629484f688870204042829d84220a7221dc43b0042110a6f4c0f10165379e36185d49bc7137c27e4ddf8832127a6edc3130759376626f84fe9baf08cc1994dd586260cca6e8c0ad0361373e1c383349b9710cc27f4dc7845a0cd26e2c7190e21370621985d49b7b14642794dbb891215aa6dcc1870ad936de04180871b0536ce38d82ff07f936c6279869d0dd136be20c85c49b5b16dc2da80349b57137c2b542fb85d20bea14dc2db053536a608e81a49b4f14643744da587220ff26d1c6d30dd1368636687109b3b021c040849c9b37021c0428d849b330bc41fb4d95810602046c8c1e10345362626580dc9b0b16a43154d8389b6158a3d9c0610f664a4c915800da52e00340f14d7f810e12f43d74d7ba3b6037404481ac9aef01540584d7588a60f9403a4d73833e025a6b7c5b90c610efe15b83e325ae090c1df4d6d81ca126402283d89acf00fc23184531abf0f940394d5b9ab2458423391589ab3118c232915a9aab01340584d518392041c0c64d4d8c9a12da6a5c5650f292f0e04b8bc303d5351e08683130319350e1f181b90cad34f61bf81409a77070c19e812e9a6f174c21f4ba58c7a2e9248bc29103ee245a698c1cf0275188e2df86229a5b15542c545ff8b3a163a2fcc5f90bfe1b1a694c5550b21349e16483029a4b104c20886c683ab021415e839d03a9279e15189e69a4315dc0f54d1f82be4c4a68ec1f52402215411f4d1786220cba689d2ff0131343e0e881389a1718fc31b4d07a49a4942348c6990d221c42681c5a70b9133fe070803900e133ee15f929699ef19143884cf387b60f74677c319075933ae32382ac87970f2c06e4ce78592074c7564ce383a61caa670c6730ce233762dc863699b3073c033872a994704ec64fc031238d30fe0f58099178749643b94ba58b6618da5ccc7590e852e4631d8636971f26b40f5489b92261d6493b889b00e51d1e075819f00820a4c3a34017826217d400b4b778d262dd6347871096e7034406783da854b0a943884b6d880e471a58fc7af24a12c6620d8122962f13bc0914a5985a219ca52ac3e107b929460e7813e949f472411b4a298d9e1b241cc49eda4da04824f3c4b30165272e32082a8922f0acc9478288922318fc38848fd805e0424198823691eb0e6c1f083d491e70014478c91300e123be07884b10165227e20384408e8f025c3a382889137048c28b8130912f46c4038488b881a102c363488985a20f72442c307064d1e3610a877b0f191f660728043052e1f523ebcbd10e4d0db65e8823e86cb0d9435c836c8fab020493f412d810204b21ecc08107b108e603082388fa7018464f47d181c64aaa399c0630e651f3e0db92648f9b0adc6fe47c9810e48323e3c08723891f160318ca2850b12ec1424603836e180a3e0c1b7248511560db8454867f020419f47bd857630fa3dcc06f238101d602e807480e30174038407380ba01ca0bbc08302ed08fe030823e8137020404d4289810a0a220bcc08302f105f6041817c88a7018c22940978102025a23fc08708fd1146031845088af018c22b424780c2091a122c061048904d602f81348263017c098413380be04ca097c05f025d11f6043847c8903021c240409981020262146c0850519120e04384828517021414547298faa1ca23dbc7d50f811dee3ea877a8eb31f543ac46dd8fae1b722d7c7d70b5d1ebe3eb920e8e431f5c39047ab8fae1eda3d2c7a50fa11e9e3e387ce8f471f343e247778f9a1dda392c7d90e491de63ec87a68e5b1f643bc46dd8fa61b722d7c7c90b5d005e39680168e531ca400b47258e4a005a390c721002d195e073805d0cad1c9e03087268cab06d432a465da58219723d0c0f309a902de04480b68167022405943338d9e0cca247c08d091d124e04684928c671c04319425180d2094227ec6cd09f915b6381856c8c6f1c0431b456f8e0615ba2b8c7030ae115ae381856a8273019c09c414180ce050203ec06500f902c604480b0815f022405740b5811202d209dc0670275175636585d48a031b3428044fb8d9a13ea27fc6cd09fd18d638086348c731c0431c46318e0218c2198c6cf06610cd63678334865f1b3c19746ff8d921bfa1d7c705075d0ea638283a88f2b022c8d7418f8116063a0c6c08b0319064e04581928ae71c0c2b9445d80d61172064c46f01911e2e03789108f0b1b3c8e54781881e471a3bec06f1a1d))))) (q (q (q (ReplayFast.packedGroup 6 0x165a941c4a71efd4a0601380190d9a1b2c2208d68a4ff00e49315279a10e052c8735275a116052c87552738a6a1bba937c49700d601a4033805b08c600fc88e908921d2453c16180e7036e01c439a87370e7a35fc92c879b22f20b9425381e101323f42805d00b001e115a935c12309d61522859ce8701312e660cf8b989f4b3e94859819d1f6d3e960cf81991f4949a6035806720c6051c80e52658a6a147447152618ace163292ec1f52001495e91985489dff101423e4ed589b613c275dcebb1dae3adc0cd8ed49d773aec75e819d1dfd3aee0cf81991d75494610885caa49f009c00c86450b9e10fa5ccc0991732048a6bac015000a35d2925c42509ed490e0338160a437019c032921aa47b1864470523b8c961c4291cc11b09ed48d60a590fa847b480439a823d0f5d359e2008d66a467033430c84d48ff31fe491988d90a6e22a2919c5210a4a22b23fcc8030ff214743ff523180d6019c0328f691dfa141c7b3522781ae163a90fcf51029a3bd290dd21524363b7c0338065243b051477a521b80ce485490bc0651e15485690a814b02a23fca90ad017028e417a85cc63d091d1fde06687f6a1570334854cb7709a940860a3814b2041208e0c381aa8fe7208c3f950a780d6019c03290891e9a052c874480990121fe422787fe9bcf379c197508d8b2e200a82ec0cd101d404e8d88132a0170ad43d95001856a08e2399c73303c53ffe18c83ae9ffb100423084509fdf07d47f3c2c303c53ece02680ed00f93eb60108027005a00cc8d584fa8c7316e431c4f9d895610242464f9b8572039494b45658aca47f27ccc55b02f92b760de81010269280e02f81c525ad275615d824692930de41fc485f90be2524496811b1405252608b811d1311217e4a489d502322b723f9c7eb0ff604743f9482390be205c08d882290bf046408b885e9f1305c42b04ef18e0a1c426d3c50109c210fa66ec6e107021bfa47cc42511cb16a42e2437586ea479a46bc4230b89233e2e3866d8d361baa0b7c70102de0b4433648c78d4213b42e448bf8b4e1712451c317066521fe32985ad0c4921f632680ad055521ee02a80b690f3023466e4877a2ee3d54231917e90eb3cac88d8463223921ce888911f0c42449242cc85900fd21c6044864b04660ab242cc08905e2215e11282a6908f089419a48458e2e151437f407f80fe224240ec577103920ee08c83bc88eb084414c407f88ea01fc49148378db216b4353481d82564232407c68709a91fde34784d480ff1c5c03f80d501a60f7c1fc447580fe203c23a87f7241e206c40e887b106e21d443b88398da6369a41bc71d0d9a024443c81710112022c85c8f9f0502025443e891110e5209e0468ba5011200b400d863f104d20b621385c48fef022404581ad0fee20d240fc47717791fde3fb881f10ea024443c817125f621da40fc7f7103e46b428f88c6903f024436a881f02e220b240fc0910daa207c416c6ed11ad207e97d88ea902b18dc31c863b0ce51fde29591ad0a561ba436988768fe3405c801819b1ef111d641c86d50dd22114291883a80ff40141c9807f08ea1fdc40f8839070a20dc1c887f1061e2054420882b82360ca240ad20f0122211c1c2883707221fc40458815022e05c47f3812b1089209e22084b6903f0bc404482a704160e1437586d524da215a40dc6d50dd51fd618387f490170c1c194447588ea1fde4388391070a1fdc42c8307241e207c3fac117065111d69078391070a40140468475103a206c3fa8281105a2e944158807842249b23fac7ef0fea201c7f747f58fde032c00d87f520ba201e09588268feb05140a8807d1de111d61c8801b070a0a3c802808d011200ac045887f050211d445188bf1f123e640a2880b0fea2e9411b880704223e6a23ac87f01aa034c044839d07be3eca238c47108ea494a45fc293052a067c8558267214d228e044808b1eda0a4c14a900104ce3ff243fc8a310fe066c0ce901290ff228c0448f7503323eb2407c0d501a602341ef80468fcf14ac6d8450f88ee1892048c08d011602421dec4d90a3613ca03fc88d00fe483c417817111f221fc187808d011615bc2b888e50aea135c26f88cf077a203c1c3886b08e7047419443bd8db604ac28d850e8777136c296811b09e501fe044808b00fe06b441743a3841649b2048c4df0ae101fe03f80910112022c1c88385101e21ac08b8f6d1ffa0a547ff40918112022c1c88267070a203c43581171eda40041498ffe80ff21fc18783a307760ef41c8884f01123e74407884f0fce0f84046808900fe022c1338225055621ac320864d022e246c45f8f6d201640040488473242d3e7617882a68bd717ac36343a585020e92451c08901163e74854819f1ffd220e44183b3114548361879214a15f16a42e350198112022c7d0cfa11f67483480c819d1f653e867d090aea4331b3c388521582e20e8a907c089011606b2802c02901a605027d0d005033e3e82906c19903363dea7ddc19d1f75482e8d8812ea4130154059450d8d361a8428643a185020e8274fc4b9080a115c74f8482a3ef03d426951cd80c207d439051cb897a10142ef8456a393021c25d87aea38b0b040e39296a38303940758ebca37b07d410a51af8d2e13428adc04f00f9456621285caa0ef136c2b050318b52172275ac0dd1177022c1d648af915e) (ReplayFast.packedGroup 6 0x130c038873523921ebc829808125053aa619e8454971f052c5c7807094071f8c7548a0303f207d4035826f22053aa646f803f0fc607f4035806700b6422482881c522f2429c87480870976039c89f82bb24c5387e39a807094070d0437e88df007e1f8c28981fd019a01ac033826f04ea1a3c82884d1092e1924259861b0fd2175c501907f21c244ec8af81c501ce0aec25d8238940701ac03380e9056a078c3bf925f2456496439a8071140641ac5b08f949407280c0a584bb21f12d8614b809a8fd31bbc3f448df8fc608f4035904c8fc71f8c231823d00ce3fd40a5901a8fc7118c0fe84bf047a0d04066806b00d2019402d8b61038a14243f1911b11be135482e869710ee45342ef80e92016000a46fc5090a261ffc2a388de8fc707f411e846316c201a481682750fc640d26adc5090ffd2d860338ff491ef0334754423d804e006411e843f019a185426848e18a12237e37788e28df7019c03281bb038a3baa11ec3410832144c236855903fa1bec46f8509038a12fc13a823d096201a402d8f731eee128c7c08f6f010e052c001423d897e125c46f81c504ea1424034805b01020384251826f11ee40a480a902511c2052c900823d202523de0708039010201a402d88f70296000c03890230e6e0a5c92c809a91ef01a402d9011089a403a470c05b202a40e4812814b050a0f9490048df892e019c2588f6b1fd206ec46f82751fe1237e03380651da6038401c80691fda016c226826f1fd522560fa823e8ff301a4035902f056a09d481b47418502469237dc3410df601ac0328765116e458c7fd46fb92060d040fe85750ab2033426784a30e8222dc8b184f90ad61bec28987f90dde23da3fcc57711cd1bee03580650eca1bec38847418a920e5c2a5455983fa01ac033903f1fe6142480b80671fe6019476f814b02c21ffa081d0010892040a1a0d05703fa0334033805b0e8201bc46f87f90682118c23292810ab22254840909901d209bc5bb906d09a2419401e8497096206ec2268f96912b07f41a090570e8201bc46f87f908c611942ac850908ca118c940806f019a2ddc26888e1112a35643f1814b21e9156694080cd00d2019c83a912d0a1215621a0c1fd20ae1d0446f87f900de0334035806900ce0d0489990731c3e119c282912b0ab32ddc2ac434183fa415c3a088df00de0334035806700b60d046cb909f20fe119c07482b5212e2ddc13784d120d6418c251803d02ae06ec84e807123921cd21a0c1fd20ae1d0446f87f900de033403583411ab6458472991630a0a1c44349855989a2225447043418e8201ac1a0814f24690d0615a874101d207f40e288df0ff215d44408559066e0d045b085050ffe0e5c37588e296c301ac8c685a301b2035c38e83dc8ff301bc066806b09aa1fe45b08e9b16ed2d863fc80cd09aa01bc231928116ed1f8e25f805b038a14243f1800381d20ad43d787510e6a000c03847f98ff2236428e8523072e240246fc74100d607f446f927522f5237e03581fd00ce0194232928e912b019445b916304de12c41578843112a1c445b0875e912b1c748d388948e83415c0fe80cd00d601a4033806500b61d0476e8ee31dbe336c7698edb1dca12fc0e28509056a118477091632532225446c88df09a2238424b84b105be0b6c75b83d904de010c76c48df80ca01a476d806b1dc6009c00c84c50d0e10fc774860911bd236606684d511b219dc29a923d11c54a6606691bf2151237e2ef88dea0af07f4035806700ca09d482b806b00ce019493a917b251f4224282814f02ce1ffa93ac06700ca1194845850902ce49d43ff528d84ea45ca945c1f904714a26108832ca50322dc747524f857624628b1c0cd095e493c2684e87852e3a1c19f515da30609d48b1505b8386156282bcf4d1dea3d44785816724c9415600c8de91e4f191c388444d856a07d414b83d9013611343a18bd103c5032603280c90ebd232e0348065056a0acc79348b7804e006436686cb088103260348065004e2f640648766915f22bc45b842311954146066868f094a1342827c27522b91c8e36587229ff7168438848ff8b3a45d22f0c69f065107f6032806b03fa3b8c6b5905700ce3fdc3a080cd0bc2167482a8163029e119c82687ff0a46145c40687fb1c164a2482d88fe9d532ddc26848ff80d6402480e81a91d523dfa2f0c5e1019a48cc48084d50c2223fc7fd852311b13fee91991ef120107f60fe84631ff64a04032874121553fee0fe846308ca3fec06b806700ca16748278ff9203e058c0a5880920a2378c2c8528981ae0334011818f0362416e5bb861ea0a3009c00c90218c1a11027fdd28100ca1d04033905b1ff641442d09021236212bc38851b1819a009c00c84d1087a10fc304854310113b9e8d887c09d53066c3f541fd80ca3b9c75481fd24661fe42a88ee483fb01940338ed31dae49942ce8ee483f707f40fd86a6a4cb053428387fe9d530194773806702c61674289806700ca3b4c2f0923311b22404285c50b0dd11ec603380651da606dc06684d500d23b6c0358ee300b61a5c82e8edd1dd23aa407584c10bbe1ec422b800f00261d423d8c7b1252617d494b800b026117862c992648bb70a5c1ec41058d9a2dda081c2b500b64c2480087250bc2176c08181050d4d1f4604187d0a50f0b042ac52858e363bc2932d23324ca)) (q (ReplayFast.packedGroup 6 0x8f401d8465019a458c6da84cf092e12c473089190aea4232730d05f1dc63e426dac0650aba3fea48cc0650192019c0b087db0e6a493411e80f9123243b469dc1c50a1204c248cc0c901f21cd49268737007608f4034805b0f82180c0db84470a12112c392912311ff08ec3d748778e6a493411e846308ca03240339173210e03e443b88ff21ce14243e04877847a118c034911b0e6a497c066806b00ca135482e869710ee45342ef82b9123244f25c7c027003223c625191bb0ef7378c21e4399852e07d415a87d911e20f843a1877b17a246f411f8325066e0e62478c297012d20a60e2812e900b0ad4074905a8ff7144c37747eb84de0cca3b2c2db07d90d062128517233108f6035823d21d20d0413a90e08837070c9434341819201ac11e806921ae43a41a0926901ae008c2ec82b50e6a1e2420d81970eca3edc7d2818d21b60e6c730476581920d0411e806b21d2106c0cb806720c603e4934806921ae176439a924d1a761cf43cd82b501d2033400c80af051e0fa4170441b80d6019c83180f924d201a486b85d90e6a1cdc397925901d200ec09184eb0eca43cc210841b01323edc13790cf239a021c3ef84a721f11d960358027003210f424b84b101323eda3a6c5d9056a484a2acc1b701ce2e3a11ec559036e019c03581bb2142365c1a080c902a201943b2823d0b3e16743a6816310861fa60d887ea847b019c0358d9700ca08f22acc34101920544073803b019a1fa426784d5092e1fec2ac806b00ce1b2c45b8d971d1634e40d880f9033e2e6421288288ff7033426a84cf00d612c42ac86cd0d923a2c23385491d35156603580650ab11fa61a080c902a2039c01d87e90fe723c43ba47e98b260d04064815101ce07ac3a6c06b01920d043a6819f00ce3e5407c80691f8a3f440a880e700761fcc8b18fdd08ce3f8437e905104de3f7c0388fbf0fd2100c8e687348fe7019c0358f951a7201943b2859f0e223f8c2d081630ff63f823a6c199032e054403580650eca035c06680670046006405884b109661d340c787f31d16425c2cf8edb2336058c8cc87fb8a0a1ffa3f9c0cd003202c4253806b00ca1d9423387f30d5e3a6c2ce856a8fe7033400c80b10966129c25880af00ce01942cf8edb0ad6058c28086c50fe61fec1998425046620123a6c06b00ca1d946da90c31db6119c862434180d601943b280c900ce341477c80f90e9a3b847b28f0f028a06dc09892770eea0d0477980e31d953bce2c9806500d6019c77c81b7028a34143b281eb033e3b2e76d8eca9dc7067c7714eed810a07e43924ee980823b8e07180989dc3019403580671df205242898edd82c61ffa61fc041033a048a480c7590ed1237e0b1880c91a719146e247b1833e30fa3a6c0c900ca01ac0338ef906823c3c0a280f9019a1d3426884970f623d940b185170ff614042588ecb119701043f1c0e317311ec6064806500d63d34032806b0b3a3d9c2d080671df206dc0348f2f1a0a1d9413a8f4301d63b6c3888ecb0082237a3a6c06500d634142acc76516ed0d06032806b1a0a08f63b290aa83fb1b0427f41038a3a148c9198900819301ac03281fd06821f8c06485591dc6019c03286fd1da63b5c28487b102861542064c7e3068207f403580650e9a032411e8f0f00ca040c13a8f0882071bf42d088d302061fe63888285856a01940338eeb0df6234c25f805b10861fe482891c10bae3c443d98284847b03243f1921681931d343f1823d068207f40358065037603242ae8cf91e9a3d2c25f840111963b7476d8ec69dbb019402d808101c61d4c15d8f38919701940358f4d00ce3bd428484bf01b21ed422b85d70bbe232c7aa40c98e9a1f8c11e834103fa040c064806b00ca3d7476e8ecb008a038c3b281bb0b422ddc46f87109dbb019403587651db71684421871091bf0334035806500b6134424b84a51ec63cec25d82bb07b20a4c14a8f4304ce3c8a421c70d019a12cc82a84d0819307f411e87e311be234c3a68103037603340328b7704de09d4268864d09661f9406485091d8a3b0c75f82911085280e032805b14061d4c8e080e31d89280e15a8a029db312fc3da84570bae1fe275cc0cd09a2190c45748df83fa234c1a087e302063fea469c57501ae019c032802700461c0c3a48bd923fe14243dc88d28207019466d40c986821bf40718081047a1f8c3a681fd03761f9425f8065019209bc13a8f211e8207d40218102819307f41a0823d0fc61d3413780e3010206ec3f28509097e019413a88df19ea032478e85a103ea1c443fc85d70472280e15d8f3691bf10040718081097e06ec06c806500b60ad43a987b508ae175c2ef87f9055e210c14b8f2511971a1c33947f9819a1c243878b7709a2192430d47e5819a019c032805b0e92337c77b8eb9008a038c5bb84d104de09d424b8eed089a3bca3a6c7e3047a0d040fe806b00d2019c0328f2f1e563bbc79684bf038a168478285db80ca01a4676874d019a016c3888b7709a209bc13a849709663c647948ec1009603ac46585da8fc701ac03487e3205e1f8c1a08a030fca1684037806b1ad61c423f2c7e30fca01ac80e47e5819a135433b84cf11be00fc3f181fd00d6016c07381bb0ff2429c82e869700e245fc937873509860b0c3f287ae8ff306ec07380cd099e01ac033805b1fee052c3fc905d20b2) (q (ReplayFast.packedGroup 6 0x10404080f900ca0b8c7768f06825f010404080f9036e038c0978ee28f8303640a180f901ae01a4032805b10ee10f47668ebd1d82125c04384b9080a06dc13a8ec501d60ad414282e30a123a5c767847d0ecf16746964449820a11243a6412f8e86496493b82e30262031c223812e8bb3159c0c74449894610f2082c0c30e9a050c06480f9047a0334034806500b63b2c2ec81050fbe06dc3b384cf092e129c2248f2d1e823b2415a80eb033e3ba492c82e28893033426784a7092e06dc07c806500b6100402492330892031c05e84c105c64964771905d1da1112606684cf094e01942248cd70f81112606684cf092e06dc034806500b6067c071812f08923ca415c905d1e691d9e0a185d90fbe009c5ec80f90b2616742a187e1080201243b388af0d963ae47fd4767836e019424b84a70ece02f425f87b11d9d1d9e034806500b61d9c794812f1d891d9e0db80f900d2019407587b11d821d9c76747e1836e01a40328f2d1e823d8415a80eb0a1212fc3a847df80ca33943e0d051004e2f640668ffb2151176e1378f02820b08f43a680c30bb23b2c0a180c901f201a4032805b020a3c447988f5f1e8a06dc200804901d60ad41718eed1e790a160db80eb0ea1041611e823b01b21d3406185d91d96050c06480cd020a0a1426787f7096d0a1606c85d9028601942ce85a10a86151c14281b7038a3c52142c7c10e22101425c806900ca23dc24b87df0bb63c1478482851e29176e25c85db080a12e4032805b025e280c76785091db11f7e034806500b63cb4786812f1d911f06032870f0d96340425b88ae820b12e407c806900ca04142ce8edb1a2233946768cf50ecf071428480eb056a1d42082c0cd09aa48cc08285488e731b34364854881b3036406b92ad008d17660328027010e17645ec87668bb3176404380cd00ca1ce425384b31a121c4476d869309a91ce60668065099e1f7c2a18edb0fc2108468045d9810e0204066806519ae1ce47668b7720a23fec26a42e38eba0b8c984444981f21ebc3aa926a85c7112c09840c38e9a08ec0a1823d019201bc2318449018621dc171827521bd0b8e034806f10ee43546e980f9019a176439a924d1a7643dc2ce90a88187112411e8463019200ec3a6823b028601a406190d51f5609bc21e80e1218e125c13a8e8721a1030e11d827508921d3411d823d01921f0406180e101d23eba061c43d0946125c0a180f9019a030c2ec8735249a34ec04d82e31f7a19dc2ce84d4887b03340138019099e150c21e409b8bb21cdc92c803b112e026a061c03b01f2016c7d780c304de432a171c03b01f2176415a87350e7a1e6c17188971f7209bc0438405239a3ea244bc0f90076016c061829304de43223e0c449047a118c064803b0476050c07c805b1f6a0384061826f2199112611e8463019201bc0a1874d0476033402d8449001a237c26a87c10d2e033443b84d51c9e2dda3e0c0e70076225c06684cf092e135402d800d01f2035c69d87c1088e112c097858f0d2e3f2a46fc1b701ce00ec0a180f9004e00642c9859d0a86239c470843d092e1ec446f8d3b04ea3f2a470c1b701f2238493b877503d6067c13a8fc891cf039c0378877112e238669d904e90ef22dc47f444981ce08f423180c9007601bc0a1874d01f201a4224859d0a86151c43b88df1a76389c47f912e91bf039c44b48778e9a16742c981b7019203e411e806910ee3f0c897819f1a0e34ea43bc74d0b3a164c0db8513019208f40348027003210f424b87b111c23f1a224c1b701ce00ec2248877019a22dc26a806f16ed21de06684cf092e1354034805b1f86417434b80811dc644c488a873f09820ae43d74449819a1354267806f00d212c470d8b76801b06dc07380f90bb20ad439a8913249a497c3e0844f08960032061c08103ea030c90084471cc9030e0fa808101c2480439a924d24be473409884490186078a3a6c0c910ee051c033806502c61ffc0648877028e08f4032806702c61f6c231846500d2016c22588df225a4a3487a8d5901ce06dc3a648df847a237c06480f910ee051c032806702c6356c473846508c64a0403791630b3d29560cf81991f4d239e11e846508c64a04037919d171e23fc11e80c90076119411d8069226a3f948d0915d010210142ec8735239a09bc88748df91ce21dc064814700ce019491988de91cf21dc11e84650ddd21de43b823d0a0e239a43bc23d00ce019452a816310ee112c3ff487794aa0194064806702c61f6c78980691e6608ec11e8db5066e0cf47ad81b700d2019479980f901ae016c13a8f47056a03ac0bd87510eee1424918858f01b2035c2c988769b6b1f6c0db806501f2016c730927101d636d2765c2750475398603480651e660ad46dac2751e8d295603280c9028a3c4a11dd21b047524662a187fe90ef29540f7423b80ca21dc67c855d019a2464854412f8082020407c81b71dc6038c3a1873f24ee1ca43d7823b025d2466032806710ee3bd411e81611e1649943ff8f510a1216747a948ffa2c6033425884cf1b8a134243bc87701ce03a486e887701ce038411e8463019a1a5c2688fb10962439a43bc0c9007601c443b8735249a1cdc064803b047a1194034806700ca016c0b087db123243ac8459121171e180c0db80f9230212e420288ff0e49246603280c900ce058445b873724b2) (ReplayFast.packedGroup 6 0xea2794c3ad1e4f0ea40e5818e9e431c147904f25894e3c8e17a82aa9e43129c34882aa9e330bec01a80ab05553c5e17d82a9055602ac10d8034982f26cc2928c169e2b181c30d4f11a35613fa787c6d5169d21de046887700693c3620c84fe9e1332c46468bbd19393c1e3668df49e0b14d42918c809e07147c8d64efd886a13fa77cd1fd03593bde0e583da987f30fc5874ef38c323322777d1ef1619033636480cc9ddb14546454ee982d6360a771cdf119a53b8620c88e49d7b1c1475e4edd8a5e300a76dc17125c93b6628c852f17ed3b4628c8c809d9f0724083818e942314645084ecd8a561bba2f0c5e10dd53b2e37e8f0a9d93136c02d4d5b823a046c49a452d8a5a356a760c51f0a6a2f926dec4d91b793af63658b769be31b246f847db8fb6059a706c6c91c193ae63298c6e8ddb1b4c37645e3889e178a743c6e90da62bc2742c42523ad39d617882ae8fcf04743f34dbd823a36f2732c11d101522ce00688b2886f10dc730c2350ba936d628a8c909b3704741964d8d845217526bac425206106860f081a09ae714a4295851517f5356e294851512e1356608e84f69aab0bcc1574d4b89e634de3528328987f18ac2d48b04978746b45594b998a5214ac5634b8f83c2166a5b0c0571a6d29560718bc2940707440a041d5837e07523eac0e50fa90b8e07182e293cf02047cd49d5884622fa4dfc0612389196607386588e8f0acc3a345db8112176a48cc0fb187d24360218b6091ff07047cc48f7807a46f2473c0f5235d238e0208d728f9b03ac3e647c9897a1f223e3c4b90f8d1f1615f87c491c3073493045d9839a176246fc0411dc521161ca884491b3074c44448cf81e2279a301c05f0c050cfe070833e83231c0c382819300621c040c8922f0396011a45ec313075115960e68564916f07346a548af80a608da44bc491091e137c43bc40909fd21a6010848e90cf177c399485d830e15ba425c187108715b436283ac907b020c04292e48887110c3f4480d8422233a3ffc427093d1fe60c384488887367422186491181110e48684430ffe190432687f88fff20f431f87fe90130c641b3480382360ef23ffcd9b10951fe66cd88bc8fd336743f447f78a821bfa3f4c85d0c9218fc4348d9b10cd0d266c68001001e0d223f2c14b250d1f8e07487328fc31b141b547df86260eba3edc169027d02d607880b48f830a4423c47339aea1cca3d8c1f913a91d3621390308e9729547dd90b48e9348547a8472b982a194c60c46fb982a108c620428780720a1a2b2c10f0ac9176e03280ed0e55142e0ae8fb2895303b46aa444d937e271421389c08893137c2b6443d875a0f7a1b6c5f105d90a1e0708e8500e108f6087856923f908ee31f85bd090e18c2097c7191e4d040e01d8e7481b3073c1ee40c98e5a1dfa061c055015d026e28d85210a4e317a033c05100f9016e18386a68033177c7f3400d8032003411e80c900ce016c2328463213201943a488771f2e058c832819f02a21fa202dc06700ca1d2466f8efb08c23bdc8b1805b01363bf428180c311c6033638a87108187019c0328efb0a763b7204dc06700ca337c3a4859e80b7040c46c40198032003411e80c308c6016c03380650135030e006801900ca019c66f809b8e9242aa00cc00d047a032400c846300b600ec2ce85a10b26019c0328749019a1c4476d916320c2426c7c980e702a206ec34792670f61016e03388b71b2500660338065001a1d2411d823d19be3fec2ce806700ca3bf437d8eeb00d23bbc66f874922c6210c3f2400d81861d3406c80c30192026c0a387db047a118c01d80190e9a03e411d806900b6164c2ce812f01ce0a1c897800d11ce2382143c0c90136051c11e80c31ab504be034805b21ee43540e284bf0a1209d400190de8137030c3a680c9047608f404d8145050e1bf42a786cd0dfa0db403480650b42167478a82751e0a1fe478440d9a466154204dc0c30e9a08ec04d86fd1019026e061874d0a2608f428587fe80331d3411d86fd0186154400c80c90e9a08ec37e80c3028a2034289823d025e1d3411d86fd0186153a00cc02700321124810874d0832144c236874d019208f411d80d906da01a443b8275087a24642ce91b10a12125c86c90e31f7a03a404d443d819208f411d874d0186036421e444988921d3428984190192051c23644498186202411e443d8a26166c40140d986da22dc066806900ca016c0a38f0522c621dc13a8ebd1e1201048e0843d099e125c06c443d9ff60db6032874a85c701043d8412f8a162462094c77f047d036606c85da820b009c00c84a9217210fa06cc1f5056a2d84226874302520db2061c23d019208ec3a680c3020a112406c8143087a009c00c84410a8604bc3e0843f092e03e406b806500b621dc7668ebd010e12e42028275036e3b1407582b5050a0b8c2848e971d9e34b423e47c180d2019443b8ec0825f0064013843f092e110427580f900d20194020812f0fc63c12097c08f0032009c21f849701ae0334032805b025e3c4426a84050f8209d478491c10fbe07142c78f148f830ad41618f090d1a3c5a21ec7c10832050c21e8497086609d4020851301f201a403287e11e0a3cc40718ee3097210145cc873f0f563b5423e47e1811e019402d812f1e123c448e082b5080a1f7c0e28f150b3a495a3efc05b025e)))) (q (q (ReplayFast.packedGroup 6 0x1242503c4271da927f62d4805b148d05de30c81769213109c2128bdc82ef024c4ec8177121218546628b111546334c5038cb6921318540498177198a3c946538cd3196e311426d852b1e7505de30c809313b205da404c9cd0f1a28823b6c78d14ad19864848a228c1f015c220455f82d60eb20bbc61502ed0686127880882ef27f40d0809308de183c507817719922aa410888851b0628445b7417789b619dc1cd8a19245236142f082bf022a157c6c184c3038205dc3b687a723f6198250cccb10a561ba436a8d8316be28460b58cee941f32646558c9d151e281e29582112351183e57b8b15178e0c6430749fd81263c9424841a18c2a06824ecc4c5092106860d089d91622047466292891545276630a80931e4a06846538cc51622311426d811d09eb109c27a41a18c2a27f44ec8f2503423bcc85788f90422299a500c78d155127f65e581a093b3024c24849c98232253a307cee9075906865818615160d024e04981a10c8a191c237884b0c1e307c5038acf14ed183e30780930342190c633878d0c8e29f2307cae50127068432286430c8e11bc42580931402287c4ec89c90c1e27f2500c6450c86191c5008a19023a4a2408e8a68940330dc5678a96812711bc50780930ffe0684321884b1446024c5078095093b11bc24e40938342212c04986451401024e0498a0f03421914321811d1581283e0d08a0f1eca19143238a6c941f190c3238a9a8127283c42581a10c8e11bc1cd86430c8a26f451b80931465283e23781a10c8a190c56b87ff160d068630a81a085df0fb4177829e939f0ec48f642ef833e0cb20d0c1a105de2b944e28c7285df185417749298a5214545fe462b8a3214bc5f9444d8ad21b1a177c44d0e0a3b8c22682ef034218ac42589dd12131e344e747e7823624a2315c7051be23322226c2ef089a131442586ef0a3214ac50742ef889a06845d882ef0c5628443f382111b351f9e30c8aa08c5704743f38db10a32131464042ef83422ec408e8c3105de18ac944811d10162932315c2ef023a202c5af42ef823a11bc1778e390c564a2430c8a568c570c64315861915510bbe08e8705011a321c6568bcd14360f1c6f8818912120bbc1fd4bcd8c322f32656c31908de32b4315c11d065a0ca4351862b052a0a446d483e702d60ec41d74cad8c322a62643c7190e2632bc7168c8a98632ec45e5c11d0bc12ec65d88b10978f2bfc2958bc297632c1c581c8f915911616127858495a708441934a838422340a508c619198511362268c730c2a11340d08a10944b014c05b4a1195ca271653e8c670f1b0844857444d909606843c689dd089a27f44e4860f0c2a287a307c211084e271451585c90b4e183c51249c58b921a8450884f0889b18540d0884b0f1a11342378a010ffe288a226c9c5089a239251cc211110928b610892890dde13bc81847ff884e361424f82950e991e3630a81a10f1a28b42378a39023a11bc5348a83012a1ffc24f842118152a0e30c8c4294d329a454b842709ea13645414a398dce04740cb8a3915a6025424f8427190d2b4e9448c36947304745348a97084e13dc28c8a82945b11bc5698a39012a127c2108ac48f1b18543c681a1145a11bc08e8ac1159f025424e4ac1a51230f2516ca9b1eca29b23c6c61503421e342d4882d15ad1e362378ad1146e025424f84211581024e6c2842724520afc24f874d012a024c0fb878d1cb9286e18c83c7075d20263718808943328e45818ad3084e025424f478f80a602c20d0c6191e4a3cd40d08a0d1e4a3cd40d08acf15ca2eec237878f1e8e1ac41d483b1184a0f9c16a82ab011e127244ec1e107d60fb418282d51ebe0c9a3c7c78f060a0c9c10582a905aa0fb40f08c608f1f0fac63041a785ea0aa20d0cf251e6a28640d0878f034e28b23c7cf251e6a2b3c046846f113a2ec45e38f4710861b2c0c48cad1795069e79a8c3108de069c7a388430d621b2c0c483a907621e3c08e8eb51986310c21391ed1e851e3e5818ad3084e0bd47a141a7996a2bec08e8ed11b61068650c8f251e6a11bc0d08a1b0e323d1c36581a70f1e1bba50dcdb51435068679281a11e8e210c365816b031236446d4808f1e453ad66d885190a5e132c4548eb49b2302342378ad710da2c1c656c42705f63d0a0d0cf251e6a2b3c0d04a199e4a3cd45678593034328640d04c3181a20ba424782ab004202c2567c2f905520aac0298f6694330bd479943eb83c20eb41d4816b076236441f5808f05aa0aaa0d0cf251e6a11bc0d08acf195a28646188afb084e3cbe08e8d36959f2b3c6578f6118652b3e5678db59e5e1bba567cacf023a0cb4194820b060a0ab41d6808f02d636a2567caf91ec22b3a0d0cf251e6a06847668cc3161e310c515811d084e36d427b41a19e4a3cd42378ecd0342069e5108f6113fd06860d08bcd1ec22eca0d0c1e11f2204740d081a702d6023c1d582ab07623d8a7c8cb0515aa3d86213849f1ec240c27b3c0f101613d962d4882c9ec70b541f54f618416023c1564f5f84160aa27aec20b064d3d1e38c8ef09e8b139c0c5856c9e87127c04782af1ddb082c2e54d379a6e13d26deceed195d321e6618c871b7a287a7a0c11d1b613cf626c8f3b884e13c279cc40f091d3cd60c3856d082a123a799c229055136362048d8c9e6313743534f2f8a32283a796c31907a6) (q (ReplayFast.packedGroup 6 0x264628b853113212c1628e853713092b6626e857723b1079630b81e4955b2ab47818ad895fb1c341fe41e5904607924cdc39102d10fc60f383ec83cb0fc44cd81e4957f046c4be41e583ca31e40d5816b157e30b4600842123ae31ea55fcd83188e11dc6694a1b89b646ca4cdc1e50c561bba454c8a9158e2bf42948ae2915322a4458cb990a6a2aea454cabf0a5e2b6a1f8c3f1114b2c144254749819613521f8c57d07e1190e5e583a88afb12c40d8409b8afa35cc29c898d0136314a315c57d1ae63b0463c457d8afa18ac65d457d9896317c2918be887e3079475e857d07e2190c6b9853918a614745f746439d7a15f44548af50e3e19242da85d504de0964138860d03ca0fc42a480310c8604f40d5874902d62294456c6e911571b543688b64915319245e38ebd044522964cd92fb132d0fc675e857d15ea1c7c32483f1006216d42ea826f04b2190c64d8cba8c87286c1e3817f02760d92304c5b7043e17522bec1e50a9219241f885b50baa09bc138816887e319245e38223814613520f2c3f108661c142be83f10c1210e4218843303ca0c4c9078333044630fc00688a5116222b44558477177a22a2304c4df030e190c2b841e587e210cc26681e515fe36443048cf69b23364429a851d15dd3646563851f1579361626e91d89a0716b4329862687e3185c1f84cb595ee15dc57843f18a02154430a8cb509fe1b0436281ab07e2140428981e50ba20ccc3778b1487e31b2c38287110baa1c7c0d880531c7202cc72280ed07e2058265ac61515ea1c7c65a85510a0133de7778b14996b192427f81ab0d8237041388e391c8a09bc0b043f187e20ea2657c0b3036132b604583aa8a7314e428f853512e1326e5ee8850987f2f2c01a8c3783060eb25eecbdd0a4e14ec5f94bdd92e6148c4c84bcb863e0c8401a485190a21ba25e3d22f096d2d1e25b80f109a9214636986d5168d1fe6091885103d507960f287f9160b061c51bcaf90b1d190e21981fb8812123a0f2cbc70e0a30fc0f2843303f632ac2bec643099907ee2be8a37086610640fd857709ba14748db8be2946f306428e8c928afb106451b8c8703f730dc2198c2a83cb30fc5828bdd195631f4567899d0a42329c63e88fb0b36165c2bd857d03ce07945e28e3916a60c1c36d812b068a0d1c5e582c103f620dc11c4bdd979a2f7451b8c87185611dc64b8c9510fe182c6474c87a5f632060b581aa97bb1c143218c4719a611dc5de8c96960b30fc62286491d7a2bd43828bdd0aee2c147068c96960b2c1438f4c458c2e32aa61fcc310ddd30de23b849a9863147c29a8bfc946f28dc2cb4bdd8b2e2f3628985009797135c27f4bc796a232ec3828643197232dc3058cb31763194c33c46438c8637c22c2c6e30b092d460498c84960b1bdc2804b0389ae13ea57cc1d307552bd636586491de12b3e2a2850085df0b6c17741af811e06ba560c4ef0ddd2a3616d867a94af08447114a378aee324a249c409092528ce28f8c9294032a3464d8a3916a127661ae83ae8ff710640d1c7fb0a01024e36986ea804f009c4ec81a2804f024c36681a30e32137c7a2870519ee009a0d1c619034522763238ef0901328e45b341a38346202465b4899a4a22a82404ccd324e630620d1c619034627640d188090921205e108876c9013205c4048afd03462bd42378bbd15dd21de1088aa89013024c32288170d9a20247908a0090b7191494248178346205c04984931063102420a84fe902f205c04981a30b5220c46d784fe906311bc26b86c5075a05ac2b186eb0da631f240bc093101219143668f469013068c23786151e11198636886d3191d127636183a88347024c366846f09be1fe40d192850c8e1914330849d13b62b5442d8a3a893b198404984df03461b3494286430c8e1fe424e89cd1442084444c449d8cc2024c0d1849d0d9a4a143238aa8893b024c0d186610f1a12723b6cf0d0b91127636692850c8a190c3238a991876025424e8c3a8d2b045c0d2466181261fe433089dd0cc2068c04984df0d9a4a1432286430c8e11bc34a864515ae16a446b8ac88d2b205c4188ad08cc3068c04986950d9a4a1432186470ff2198234ac1a30126137c36692850c8a190c323846f0eda38e42d486950f1a235c533476d987a216c54d469590362cda0d1c61501261fe434a84df1e8a15b443b81a3113a28cc404876d09be131452b8a930422137c44c4a338126137c7a280269207137c52b489d90ee33220d1c16b08de28ec01384c513b62c1455b8afd187e07840d1829511333c3481848778126137c3fd84fc804f123c0198027004221da436c54309f9216e04a88319e1a127a40bcad1012a28da34aca33090a024c26f856d03123d143fc88171062191c3668ef110b61a543238a9690cb0c641e883a890b7191c04688991e2d20c632386cd090a3d1c26f856d03123d143fc808d10ca216c32388311e2d2196323808d12062b04658485b8c8e227240bc4850c8e023440b885b1e2d205e2428647011a219440b8f1690cb191c3668f47011a21b44328af915830bec54bc2a914d3082c857486d890a0234323886d1e320c7c1f54a5789fa144c5c74a33912e024a50fc0eb24b9286628984fc82ef015c27f40938c32024c0bb8c7894230f741d44177812605da507c4dd18a505de30891fb18dd024e0bb80930c8a) (ReplayFast.packedGroup 6 0x6bc18c8313060a22c450784590506147c4da44598b522bdc50c8a7f08b2291250cc2111aea08444428b26941f1c1406686c513fb061c3528570936b136c2d48ed5084a29746438a408507136c2d48c3f157a0a0c55545e38ca6178a458c313178e29f22afc4f1084a298a1ddc3bb0fbe31e46b9855f140e311a3efc1af0e0a2b1406643bb87761f7a422c17f15f11f7e6698c7911f23072288c38907f10eee0d783bb0aaa1f7c71c88b102fe27144228c7319262da460c89b509b61b6c0958511089e184c66548458fbe1c1475a8844938b1c542c88e20916306bc38280cd10a312cc0d64845938a211436f88b111f227f2422c1af108a23e44288bfd12fe200c56449c5835e27144288ae48fbf0eec3ef8c73187e3062458c8f918351f7e3828eb5077622c43ef8c3f183527f6533838f182922c63ef83ad02d623e453388f909b62ebc2b18ee9041608441998ac88fbf1c1475a8c77075a05ac53e8bbb18aa13742b18ee904160844572838d065d0eee3828eb51ae6329c3ef83bb11f22ffa1ddc3bb151d1f7e3ef8a7090a31c541c49211065d211638a85471c010eee1c783ba8fbf31641c7861318ad1bb62128be08abf157c63d405b8b52016a295c4db141d0e3e32987fe83cb131c06e41af835e07946588845035e07943768c8c835f28cc1828313035e0e3c57d8ad315210e3e51986c5071e286442281af14660c64428438f8a563a1c42281af14660c6456c838f14e6291c54486d509b627f21c7c7df071d14ae42285a9035e28cc18c8313060a2abc56d86d515b24adc57941af94661b140d78a19116106be0d78a3306320c4c42288b10a5628b65708b3f147229da458ca33063221140d791ad16d1205e10890308a3f0c1456941af916221142d48a3306321b140d7881717ca147c29a8a5c835f21145198319062606bc6c88bc2916322c44228a3306321e3470c8be4916321145198319062606bc4588a2d15592b6656c8a339cba28cc5a84e5d835e28cc65d4b0388322c0a5efc42d09fd28ce5ef884514663a1a5efc8451d0e14d428f8e5d17be297428982111d8332dc8184e878dde211272ece5d0fd606bc6c84e5d908a1fac7434e198a3e14ac5374d8584220c9c351876c96772c5459d8aa8996f10642804c358256417a616c21d045600d2615cb6914722c425f2d1ad14992f7e4228d731d9a2f7a516cbc3235a28b45264bdf98ba0eb40b592fb18a92f1e3c68ae4908b06bc0f2884519912ed61c88db2967728e45b74845835e21145544ad98d8a3972422c1af19a606bc4228a6d8f1a2c52534c313070a0cc2452c313178d21160d78cd314d23752404c809161d20763d5873e8fff42bc33d82910c4d1f7e108903109de0cb22afcf3d18590fc63228ef0872b109c2128bde86ef0ddc19841af872a06bc0f28cb0872b06bc65b81af072a38e41f8881d072b208c0d783950fbe0c6464c8c85186a137423b855e8fbf06bc3ff83f0872b06bc3ff882307e20c643828eb51792326454a8c85072a13742afc55f0ac50fc654a8b5514722bfa1cacaff19720844774438f94722cea0d7c3f11c7207940d7838f1046323464e8cc5160e2d7c26e8577060e20dc66091d90dbe26ac615884518cd06be45283f11c72208c0d787df072a329c6498b6915b226d21ddc61319410e562d4839507761374643878d14990eee5438a39169d0e565478a3916a506be71c81af194e324c6398577185506be38b85a9176a29b41dd839507fa0b545f2907702d630ac0d78a86985714542cb4be598aa2f945a243bb9856136c1dd899912b2321e1838282985731545a28d85131d2ed62d48a6d0aee1e345434a6d98fa2d4c62e8459860e1b6c22c48a594da2bc44528c8715ed29b61f8881d86260e24198438f87e238e40f2838f0712376c53681870b1232746468b5f103a26aa536ce45027a0c841d647df908a1adc14f43f19046079476083f1193a30f4662881f19190fc676083f10ffe29b43ef4b37884a3092536ca6d1da22cdc30c8cd0966f11dc5de878d15e129b656b8c2b166e29b23ffc3131c311f7e1f888230c3232a21f8cec110461f7c5da8ee31dde3c0c1f88b111926084497d888502d633bc5b443f185b611dc5de849b0ffe106462a8acf07e22662781cad718562cde10892fb110a05ac6778b369dc7208c3ef8ee3151d1f7e7608823176a0e3c76088231e061f7c777ca6d1da32a8c40f8a868fbf19dc768816b1dde1f7a781cc7d133a079c290859a976b2ed45e08bc5103e2f52779c11b1a953bbe1d88d5e9dd3468c3108a8c9dc73ba457b4ec19d82079441181ab02d6323497d8c9c9d833b040d5816b10463b8c1c78eef15ee4bec5784eef9dd24bec3c68c929dd31e346534ec1835605ac3828eb510463b8c7688ec09dc72a1c97d8a8e9da33b443b281e7133a4bec4cc4ed199524bec64a4ec1978a4bec5e0429f8a8a13f20d7c211035e0a7a75ec5a90d4d3ad63228df09cbb061c51b8db89b6b1b146b94db1890a2f2a6b9c18707591a9625681ac8ac31584352832699ef0844596c3270d46171a313c5a90c4d2b1630c864e94c72cb45318a391589326e2948c3f884a3b525f9c11b10152f9618384dd05052c1669282ec93232c145f2852112dd25ce4c88bf30a3625ca3f5c7eb06613006085813c978f0dcc1984b9987160cc23d6c72f0f59))) (q (ReplayFast.packedGroup 6 0x8b47684edd891615aa76cc37123cd3b461b88d1685f30be438d83fa9d9b015c5564ec98ab642da3f1c2b50fc53b0601d80fb0332039c0bc8b5100e53ad625f8ffc9d0f03cc03281d301b9397625c840508a1390e07d81b502f119662ca81bb0cb1176608385d88eaf00ec3ab4e2181e616742674e1981e2129c058802109193806890833d22d537e61da83e69b8316e462c4db582d64aea6d8c46f0c61059e1c881669b23082c7114d8d8a12448a6a6c6c30d6a0daa679cf2b0bbe3d32643c64b03fa175263dc49d18b319043194c3f828a30fa575c63b15d5315e0568d4c886f193421b4c4f8c9237022edc1d30bb52436072890c91c7038c47143838dc21c541c18be6873303841cc4471810e11c244dc1491135312638e8df8877f06e41df4c3f836e2aaa615c7830e7601c400281e2809f013c8f24c178d9a2ffe2a78e7097ef0b5433f4be78a8e1bfa5f2c317066113ce08c84f297c3150c2d14bdd80aa06a25ecc0db0ce12f1e044808d096d2f0e045808d0ae12ede04580d301aa33cc65640ed81da02ca5d5cc97183a145c63c4ba98b6e087c125831b04112da6125820896a3496c39b4b3f8a5e146628c8bfc8c0318043634b3b83a60f6a59cc4df09c647f2593c31d23f929b65368bda8ddb1bb428c852f17552c3e90a8f0b243a3b7a57dc491008d2be62278c9695e710c427084fe95d719943194ae1a28245441498fd2955b02345564adb83a60eba3afc75f2522011a3efc1850fbd15be2c7856e95b3441c7e9829722a12b4e0e4813a958b452c7e6829722092af61898330955f07240838138955b102401a4aa39546407c772814b1ff12aae07c813095472a4c77d815120c92a4e0a281471e252a46310828895132f640234415882a12320ffc4ff0a021adc36284e32356150c0ff8a7f86d634c41b343cb8b660f2a538c4c51bd128ce5198aa894db2e9c1d98b6e830306042b64a658dc627143634a4d880e0c5229cc53917b9291e1b58a4582161b1a519ccd305022e9a18ac315062e00d24e2c31b138923be02a88ee945b2994549852914f5283e0e8816687970f2c31949c5863a00d2001c061000526462bb8c5492e3228c1998315006922968b5915107c643aa44cc3b312c114b6296899090bb267442dc57713310d2603183488d131b8418e83668797190411482a90d120f2a0eac1f903a9210e05081ac8fbf139c2b6478d8cc21baa1e5c2a90c1a470a17bc5b30c8218cc17b83cb030e210c1d582d103a633ca1e5c3cb0c8202b411482ac8a371e243b842f78b6619043198637011a1b2c1bb851b07961b2c1bb864105ee216c26a43cb8b66190431b8d8d09190f261e483ca8a370bdc0c388430756489c67143778c821c048df42f781420bdc155437586ee0dd4298851713310dde62a898f0a4a2fc21bacbfd0a3625fa048c2830f1a28b4141851301221e343ef831906ea28cc5878501083222621bac37706ea305c648478d850602444b888a50f1a21724b8c2830a2602444e28a3315511e363c68970938b27140488a6d149a0a0a4e2c8a501211f7e14189c5148a1f7c66949c5850602445078a47138a29f428c8a8694b7024c62a4a47850602445238aa9149b144c5194a4781220a0c5228a6d141f0dd44228a0e948b0a0c2898a330121283e28981af141e0dd44584a0f8e2a390a42ed1f914cd0246141809110ba283c516cc190a46324a507c51313fb3b8428049719592148c578485d812225c44fe885d154616a453e8a3d149a2a3c36a8ec893fb25c40488283185627165e3852f0f1a2b2242ec1af0e0a061c0d684b3094e283c42e86af0b3d26164c2852f0a6624ea4c2ca5b0a7624f24b8c09105060c4c5cc8845908a25c44bcc52f0a7626124b8c84517e214cc4b848458a32148c5f847eb8126206c59c47df9db22fac2918c4e8ddb2ea42918bb688b33b74624852317cd024637680910fbe1faa082c4a50e2102461418513035e1c140668091020a116435b8a4488b306bc28987150dfe2a1c5338525072e2512082c091050606bc38a810514fa2a247108845138904160d7870513fa0332048c2830a2625e40d78705019a024438a86c908b205fc523409189be35cc0488a0f020a13ea4bcc1af0e2a1c1406686ed050628b453889791c4221144e289fd9b6a27f2538ca2d0f1a2b2428b8af0945b2f1c51649958d8a13ea4bcca7f132a145c4bc48b194e229dc4584a89951224fc28b893a951314c428d8a5c94ff14c428d8bf694ef14c428d8bfc94e3314c4c6852517dd22c64be8517132d02463628efd030e024243bce4503550a0e3778283116221dc531c6c509f9283e0c3857090ef21dc6b988b1035e1c642d188450b2121de5078cd30506283c37688b1162a21dc7604a478e1a16442d14a45895e13ea519c1af14331c5466e4a0f835e0a0c38a8705019a22c432786cd08b228062d1818702fe16424dac0d1019e0f72048c6c5012236c42b848b1850606bc2a086ed19a606bc2a087de9013082c81847eb90122a8222cc70508b11f7e5368aa88ddb0c4c3f5455f870a36ca28fc2c907b90a0e377828289b730b4197445989b606b21ddc4270dd90a0e1dd828308b1136e259871088b30c641898b3a85071f7c1418319062628b422c851f09b6280228fca0f035d116618c831308b1136e26d855e88b32bac26c855e8507) (q (ReplayFast.packedGroup 6 0x39c0e48f6d010607447c290511ee60b0403081b30ee21ddc3d78c2b097e175c78c8f7e82f7425c7b58f6f01ce07247b6808303a23e148288f73058201840d9814302f61e8c7bc86fd210a3dfc25f87af0f2609d47bb909d8cf21f3284bd0972137052c7b75097a0a23dcc19e82c11ede039c7548d1d212d42661358f70a12f3dc41358f76a11b1a3426a507f839e3dbc0a58f6a8fcb1f947b74f19897637f47c0483181d21e9a1a6c34d1ef51e9e7f48eb682f705ec3d1cf8302ae3dba0bdcf6f1ef205ec2c1c2631ee505ee0a1907502963dac7bc86fd01ce06cc02e81cf1ef60b140e48f6d010605ec3d192d70f4e07447c2907f1e3218747c28f6d036615442a785930892160c2ad8f81106248ba842cb6d238e153c840c41109fd41fe2eb85df08ba3dfa83ac4c1097a3dfc3c08f8084c3098475b506585724192839c25b1ef141b60e78140a0d700f412a5069880611fa832c25f1eed09861308f78a0c73ddc830c2751ef12bae1ce817c95bb0ac416382c91ee63dec0fc833d048f091c91b8adc91eb23d40f74a45821229121f7c3ef11b123d60a1814b02723daa148c2b305222bac47a92f684ab3de412a8f7084db09b47b8505f83720adc3d7505d810a0af494b485590aa3e3e0af8f7885770aec7ba485582860cdc7c18d1b1a323e3c75b816906a60d541a58f7310aa3dfc692cd25238d215605e80c708ca3dd40fc823f10aa01da82dcf7906a63dca743c4bf1d0e3e1282cc3531ef10d361a68f78a0af02149454e1f836606ec2ff8f84800309143e9925f0002387a229c5df09824a4c5e88453002a00620fdc4a303f5415614887bc9d0f12e47c0808d1d0d09b61368f78a0a73dcc828c2631ef1413e0e7904d827e40e67bc815b82b6057c75b84651f0540de00c8f7e9fd309e47bc4f8f82b63de22f7c5df0802130422b45eb8bde17aa3f8c64705ea0c3210bc2170fe12e765e98b9d07662d927c5cb5f179e0ecc5cb489992b222644b5414fa1d63c2c0a7905e956f053c0aa81571fd128d651a829505223e3a51acf8b052641a24decbb913de047455b493793ba263a492c925126e270408d89bc926f045c08c8a34924b24f4492811d126d40d693c8f4aa063052c0994ad182362b427d8c4c30f5d34867d882ac826306f42fa876b0eee04c469081789fbf01547ef4d5b80261142502c3ad03960ea24ebc92f140a046c4eb49dd9ab627244ee502f8d8610f2816c4231c7940a6086818c97132d145c483b317752e365c68b4f07662f0269ec01f00661102287c5ad0a1d058e0b48d3d02c540960468b909f7f1924812474b8e963efa812c433178d408e2dc8d0a99d702246754fb1803600ac17a82368adf034c046808b0add189e14086269f4b190443c48599bb6216231cc08d0c713c7667086349d8b43940a5908499df022c6774ec39f4a3ec275fcec31e3a3afc1488ec49e3b0a4c14a8f1c9e6f023404586b70ae1205606a808d10293c6e0cd81ea9bb7022c6ed4ec39d863c6c14b8f369be3191c6f85021886607f4627501d806213947a3c5711e8e15aa80dc2c9075a072c06e501580620c845d283ad03161232809c08d1749398632584391cc140464e582ad01de02c2807c5b70442313a186c2250551044e18681130651403636586ad0d521b2430d825f0c0d0cfe97f833ea0171b2c364824f0c3540263518326a00f49543df466d8cda17121f2c3e51cb93ff62538ff981e213427fbc27707f93fd616182b51cbd3fc60fa8fed856a078a7f5c4b10875134e2c984d29fcf12c46bb4b3f8d921b3464b8b3f18a93f963858fe383a6168a7f0cfe11d16399c23282791a013f8623084671cd209e46824dbd82c609e40b24a2d8d921b3431548a98d9e1b2436688a90d9628b41088dbd18c93f7e36586cd113d3f764a6821113513f36505811b13b52c2e577811b132d26be4d7811b1615217642e89a29f970e4c6cc4fc9876649141f34fc581420aba54bc2d5152d291e1b3836b039e291c09d4fbb81d248027cfc43309f52b6e0e68ada9f2f0c2c19447d987c60adc3ec4025806600ac012801f0c852bae7cb92008ff303e40db87f881db013407645ab80a637a2226c705089a0eb220fc5b915d5085e7e28fbb1f3d001e14b8015000e1dfc92c872d121a085c2d5841f0b893f1e1b98d169f8b067c7cf4fc385820912433c4c110cd3ed62838c3e9f473e8c0ce81991f693e8e7d1819f21613ec67d88f7e9f7f3e0c806819b203d3ef6803819b20353ec680e819b20113e7e7d881991f3d3eee0ce90ac9f73242c427821110d53ede3bb87989f5f487c0ab814b21153eae016843e9f5300e404b47f3820204c20f8c7f303e13e9e2ce81d109fa138c09d4f9b8aaa063a7ccc29305660b827cbd30105c13e5638e83fa9f271fcc0f74f9185821eba7b3c03900e53d8e36a86d316493d8606784d09e8700747a14f5f8062007431f863d087d3d1e0e6818c9e8b074409f445f83ee0a4422f4f43806210fa445c03300620c8c4454f3d828a3de279ac64101992b4e0838ad29e4b04fc09e80cf1e47007403e42398f66114c007c00f002a08e2790cf21179225ac0ee89f09e433c8450e81db13453c860f381e112693c6626186629e2f1c341544f098c8e0aa2781c4890ae13bee02b82369ddf0c541984ee98b0205e492d87c29dcb1c0431f8e0c9dc7) (ReplayFast.packedGroup 6 0x3dbc00a8f77193e3dfc1238f870bbe042c7b582bb1ef2003c0738240801f0714284800e848f06fc7b780151eee0b2c2fd810b1ed6071464f8f7f0a120aec07b875102963cf4120c2731d6d005600a87a68473177c0074015906200540dfc0851ee900560858f6b0576071464f8f7f0a1203dc84d8750801f1ecc0078456800b00540028f87004600a4001801985963ab200acf7702163dac8288f7300320cf47bd8337002a05ac018801d004600a400183df179610f200ccf77002a41447b98c9f1efe042c7b580191ef606fc7438eb708aa3dba0dfcf771062042c7b581bd0106327c7bf82bb01ee000c19d85090a0e05f67c285ff1f05006600a90511ee6042c7b580230052000c06e80f31d6e3aa47b74015906200147c390511ee6042c7b581bd193e3dfc15d80f700060b447bd8f75067a0e740df824102fa12fc2aa85911f0900168288f7302163dac0de8c9f1efe0aec2ef84c1000a00547bb883104a20cf411c8f7a802b001464f8f7f20a23dcc2ef810b1ed606f407b800305923dd47bd81f915ba0e7419e82470a0e1f147c28f830efe496c3b3817c800b17ec64f8f7f098241447b985df02163dac0de808300be0aec96b875324561ed412882551eee098400c8eb7002a001422b812b24c509560858f6b20a23dcc7bc8c9f1efe13040de82bb0106017c96b922b0bbe099c7f78f7084a3327c7bf84c102163dac0de82bb010641447b985df0fa509060858f6b0106017c1ce83bf1edd08e61648f771eea20c482b41d582163dac01180290006339c07a8f7b17420cf47b941bf8ed22f440fc815b867a08fa085c03102161e0c0ea82511f0e0b2c7bb81071eda0b447bd8f75073a20c411c82bb1ef209e475b81bf0286056c03b8f6f0e6a0f8c3ce83c0837f07541288f87059e3dcc0df8f750e4e0cdc001813e837f07541288f87059e3dcc03081071eda0b447bd8f75073a07e41658f77106208e404182bb01ee00c43bf8bd1142a496c94b828d02fa12e430e8254821707541288f87059e3dcc7ba81f905963ddc41882d11ef6041c7b6810b02120aec68d8d190bae17e47bf81bf0482078a128c1d504a23ddc1638f751ee609b43bf834d0bae493a1a6c26d0efe07541288f77058e3dcc7ba81f9206e00c4176426d820e3db40ea82511eee0b247bd8f75073a0b1c7b981f904720aec07b8031142a496c146817d0c3a188412ac555245e3e02128c2511ee6041c7b681d5059a3dec7ba839d04aa0f8c7b742559062117c12a42619062177c92e826c84a300c41a68831047201840838f6d01060aec94b80310006471c7bf85df08a61f4c19b904c8473041c3008f6c83ab042c08480311a3634640ea8f7f0bda0bb20eac2611f0e00a4011800301ba037c0ea8f7b04a23dcc0838f6d0576177c260823884c300a4011800301ba037c0ea8f7b04a23dcc03081071eda020c0858109057600c468d8d190cea18743178f810bfa098430286c7205e3dd419b81f90e4e1dfc5e88a151d2e4a5c1468173090509860018107021207541308f7a8bfb346468d8003020e042408581d51ef619d43178f810bae17e42fe8f7e8c5f18bc13086c68ceb07547bd810b0212346c68c85eb23e517f601480230006037406f81d51ef609447b981071eda0aec25c82398c02020c3e98239066e413a241c61d0b721e7a1b0c34f1ef109861b0843c83ab17f43b582610bf6041c7b682511ee6042c0848d1b1a3207542eb85f91efe3dd40dfc1bf057603dc01881f9073a415c927817d09721dfc2aa8f81142a48bc30e828c83ab00a4011800301ba17f43b582610bf6041c7b681bf04a23dcc07b80310c0a120c7c081d5245e3dd42aa8aea890700c4130879905da3dfc2fd81071eda020c15d81bf04a23dcc03080290046000c06e86050ea607b420286750006187469484828f3309842fd81071eda09447b98031021600a4011800301ba18142fe876b01ee3e143cc8f8111fe0e747ba479f890610143c147999eda07542b6922e83ab018430e81d51ee918163028f85097e1e0e1768f7e8c0b000c33984cb0b1d17f613082bb04a23dcc2fd80290046000c3cc87831d5a3dbc7bb83e305ca19dc33985d7249e3dd22fdc0230052000c3cf4261804600a4001879f1f0e09447b980310bf6177c13045fb820e3db40df82511ee60aec7ba905700620d362608261a38e3dfa128d059021604240178d1b1a3209441308f7f0bfa1814363426184c200a4011800301ba037c68c8d1b0216042401782510bf63e1c2608063020e3db404182bb069a180483592628c0306d47b7434d8006050c09f42bb856218047c3802f05760d342f98250869b0aec8398f77056e0d32300d065057517ee2fd860085770aec7b94247858614242ef82468f9b039c0ab80728f470afc5484793a4561ec20bdc4bf0f263dfa001c7a720a23dcc03081b302f63dec0e581d320fe3dbc7b68f8501ce020c0018f7f0f263de413a8b6d1eee3df415a803f24c51e4e26184bb1f0e1e4c7c0400382f63dec0e58f6d01063dbc07381d31f0a073c7b58e6f20fe41447b981b3097e142469d80030bea3ddc39d9201213105ee0bd90628f27103c1b6417b82f6425c7b58f6f01ce07247b6808303a23e140d980cf07c61e8c0f7859309aa41447b982c100c206cc33b86870f9a3e1c7d887928f4705ec84b8f6b1ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26b43e643bf81f61d5a1cdc4bb1d450dc602e82b524c50db61408d0286c30e2c27e86c509c2138c26d4355a02a0bdc794434d8c8e3c1a1a5cdad046608c20acc11702b10d2638c82c6867b3c84875433b8c6e3e7415643398b0e06020cdc6a90d660ce2022c04501c6066c749817885cb0e2c19a42cf8c820ab2163c7011c0d0aee33380dc852308947e342738c9a0aba136c3111da20dc496883f684c3129c248425586322c9a129c6b70d8a0da2128c281089e44fa123c71d07f109162dc85b30c350906323864d09a1053e7d7814e837f0c640df42398e0a4b041ed42318c9617520fcc2af083220220eac87702c106fe6dc8adb0b1d05f60e9858e82f7190431b41738912342a09ac2310665042e255849280eb03ac03a40f7833e1f6206fc33d0c0648dc7e1402385961a34181400b894e21a46f4400588063a62001c4ab241100068298f7900020ad413a8f768003414c011800b01be03447f48eb7000603dc7b881f500021cd43c4925f047e0cdc00290611eee0a447ba400181ee3dc47f48eb7007a00047b5800b01be426c03840f784de3de2011d05300023dac7bd81c30016037c7f487e51d6d00160008f6b1fd2426c75b4001800a000c0a0905b00023dfc09a80231eee0ad47f48eb700023dfc0028003028204ec42a800b01be40e43994023800a000c0a0802306c23dea011c00b000a000c0a0813b02860cdc06f8fe91d6e008c7b982c11a3a4262011c005000641640a04001800a000c09d8f8f000a000c0a0813b10aa050c19b800b01be3fa475b8d1b1a3203d47b781691eee0d4c1a7835506963dcc7bd8b05056a06e42eb80008017002c07b8f7f02fa05ec7c08f87000606fc7ba862120a23dcc0fc810b20c60ad4002924f0efe1e1c50a8e970f4a0a3432f839b0cee134424b84810aaa05cc01141bf8216418c8288f73056a20c40df90571ee906fe07b8f7f02fb175c22e417b81ee1e047bf410ba0ea042a0abc5f108b903de002800302ae031407b813b10aa05020abd0511ee604d47f48eb720c60ad40ab88310e6611947c18e1f1edd055e8288f73026a418c15a8fe91d6e20c4002800301ee050409d83370286000209ac5df021503de07b810b80163e1a07bcfe91d6e418c8288f731ed60ad4418800310ce130411c84650a1205f205cc6850d0101de268833909a901d615c9296801b16cc2ea400b8ca21a1c8308f7710623de47b7813501e63adc1318f7304de002c7c18157017203dc03b873d0f3642740df400b81e63adc7b8803d01a23dbc41886870dfa00340858f7f02f6002c2eb80750cde1cd430e87891c9a3dd2085c5f108b60db4337861b082618f42ea400b856a20c4002800302f6113c0858f6b02961f3c900800b1dcd05ee0fa82b51062001400181e324be1cd49008143029604ec7b5400d800a05ec7c2800d1a3e3daa07bc5f11efe175c09a80f31d6e41847bb8f7904c63dcc15a8f6f106219440ab80b900ee1f8c39a873d02f6497c3cd80f71f0a09141f083e3066e23647bd41359ef2160c8308f771ef23dbc41886870ca20ad413c826f1d6e3dc40fa81351f06055c90087350e7a497c3cd81e3213a175c0dfca591ef504d615a8f6f0d0e13542ce8f8502f604d47b581bf0f9d04d600280030217057c09d40f78cf20b9205cc46708ca3df47bf8069880e0db2011d1fd1ed900560dd91c8801f0f8c0f7400d9ede3adc0a580bd018a031c0078069001a3dcc7bb8f79002a3dec1f783371101005605e80c500d24a1c7b9400f802a000c00c800e802b00b40468f8109720db47bf400d829602f40628005000601a47b984551d52003419b8f7b00ee236439d83e10eee23d42c9858e801f3dbc75b8f77001e000c00a8f73004636242f986728047000c2c74015801e052c05e80c5018e001400184551d520cdc7bd88d907c2163c2c98d8911ea29643bb85d71855003e16782d11ee63aa47bd4005800600a4011803102163dac64f8f7f000a3db400784c1097e12e47c38f851f02159c24688e11ede079416782cb05a23dcc7bb8f7b1fd23aa475b400f800a3db40858f6b057603dc01180290006003c7c28247002a06fc06e85dd01e63dbc7bb8eb702960a1200ac247002a3dcc64f8f7f048202e41288f870bbe3dd492787870f6a472c2f78f8123763df205cc247002a3dcc0078f85193e3dfc0858f6b01ee02e44188f7703aa0b2c09a8f871eea1d8c2ef879284a3091c00a8f7302163dac15d80f705a23dec7ba81c3067a34ca120c247002a3dcc0078f85000a3db40858f6b057603dc2b38f81010e09041288f8705a23dec0e1825284a300147b6800f1f0a159c7c08555048e00547b98c9f1efe177c74f86211ee90906123800f1f0a042c7b580f7017220c47bb81d5059604d47c38f750eba3a5c1204247993e3dfc0858f6b0a0e3e0c0078f85000617fa00ac00f1f0a00547ba82cf1f0e021415d82c71eee20c40858f6b00be0b347bd81c30ea607b412080030b2109060028f6d193e3dfc2aa85670f8e3e0200ac00f1f0a17ec0028f6d193e3dfc0858f6b00be0aec01880230052000c7b780dd036e03cc75b814b002a141c7c1859d0b1615542b38f81010e101498492411d2e00fc01e847d1efa3dc424b8b60802b003c7c280051eda327c7bf810b1ed60aec07b87510692021c2318f811efa159c8dd400fa0a6) (ReplayFast.packedGroup 6 0x1fe22d5c1b1025e234c2d54eb7a41e2b7275ac647034d3ab605681ac9c3f0e144234b719d52307228cc51917e11cf6907873d10ed2c8633480dc8827387c5908e1f08262dc270fcb7d07662cba6b7ce1f1add0b4e12682d286c3150c1b04ea99ec61baa751c0d109a10b9e17382f301b910fe21f8055036116662bb85989d3f2b4c0d54e9984e20752749cfb3036121460e588511ec11f9e4a387e685bb0bf416e415983b60562459c8b31e21139e45984e695bb22cc56e49d79166275a39ec8b30e790d864598360869722cc1a542bb91660aea743c8b324f539be4598ecc803322cc00c4e499166406a532c8b314c936b64598dac85bb22cc16e46439166190a721c8b31ddd2ab64598aac83ff22cc0ff43c991660f2218ac8b30629079645981e492e322cc4b849c591662712616c8b318592f2e4598bca8fcb22cc3f242fb91660bea6bdc8b31af5338e4598ce299cf22cc67340dd9166037201ac8b3006938f645991aa850704bc1a48282928f047408c894692db109c4b64e2f8c46316270fc7810c0d384608e91ea9c0f22cc00c8d029c03193470645338a6613ca640cc812575373e32680ad05592a5e54b867a95832b042f04dc58c561ba26ddc6c90c3536e64598dbb091218ec31a84c919c5127624e817a9b5f18fc24481730c6a16e452c4c0f97de0eec6074da39166139c76e80348c4722cc31144db9166136a549c0a104fd14862908a929b1319043884a45885a13ea2f1ca45027516b62d685e29a670e146994d6d854606c2699c26b0669347e1c382469a3718fc2ff46618cc21ba2531ca630661346638d8da09a071c741fe4cb594c60cca64fc5550919304e19986c509fd1416282909484e702b41394b319c02422a592c4ff0d8a0cc2540c6df0dfd290e282909293bf0eb41d586c30632074c4448c588b17137c3ca404f87221b347088dcf193e1b1435f86b9062e162c616804f2485162e1c888471c221b145ef858b150215144ef8a4318762a645108f0d1c79290e54085451b9e38443628bdf0416290c6098c4694872a042a28c1c93bf0e444238e110d8a2f7c2c591e7196a1b4c36a8b49164a2cc4521902d13bd32d69018a80993f0e1c8f388589503298c7084a5f9502148c52f4c4f84b23c522c5c38723ce06ac0d88e450b15312e65a8afe977f1c2c1fe46ed8dda2efc28b8bb898933a5c00240d381a6376c1ed4c2b836e35b25ebc6d31e1d141e21384a08a0b141c28485052319141e8c7850723252e8e03184c12529139e27384e500692dae5b58bd707662e8a610c44f1d852d464228b5115c5301632085bf0c652fa60a3819497c3072c1d39028974303a402e82b90982498a4f5c0cf09a925364a689ea96d315dc5fe4b61804e36aa593cabd23ce0f5a575c71d07ed035e814897901ae23d418a4ae38076039c0a8807094e703d426a45218a723014290897c8a5314a45394add8d8a13842718c2d06652a4e29c899717f614dc6414a918a0614148484a8b8b7e2da2526c07b04f528d67cf86c1189d27c628e84dd0aee47a24eec90d24fa2a2a49bc01b1f5516c62d88230829b0534769482fa03220ba44fc9dd126e283408b8ae48f3f094c166879e80af015c2e9889e93af086c113803485c303ac1708fb703dd25364eb89f0926724cc7e68119022e2b8a499c98d126604744a649d787662792415c3091055267e16082bd2221056e0fa800702b5259e4cf896703c224c24d6c10920d925e6086819292e7144c4a5cda31e1e1ba247fc6db16dd1f160da87c48787071c1e147838b061e0a240c1b509010f0601f83c082b70b040ad48fd836e40c247ac485203923660728f988123170c04842838b860a0a458c4b91dfd226e07a908c91031c745f048778e3a168a1a6c71b0699008e07a802290d31c0479a486781c23d9a42ac5031d6921160cc8e4290630724910406581e23f9a027c065009d202618f82088fe703e444d47e58a8631223f1c01d11f905260a48a928fc3211445847c7880e42023e2c0e31e3506f60de87f28f7f00c409e47b785263ea23d9c27722a11e9e02a8409095610fa1e1c2c507850fce1f987108f4b039472480968f3f1adc3f045f98e2e17e23ccc6e90d36235a3c9c2d90cb619ea3c1c68b035d1dae26a8767819e163a3abc54109f91d4e09d838302811cf638e8e2f048d1cce5fb83fc8d17193477846838d9648ea340c4d909e519d63268da08cdf191c8df465f8d9a3712317c64b05e23cca302d1431faa0a4c8a94601999e33543298cd2842b3b147a4419581020174070927e800f07d40308297008602043bf800724b21cb43928195022608522ffc71d243117f629189788a5b14b44b98be9130e149462545fb810a48fa228c451146a3e320acc12b02b10e76888839d223117e61c485ef865e1ae437f45ed9b5e13ea2eec5a71059162e07681608b0718fc778400d8c7a0032294ca670a521474537458182e61b04781453d82be2b4a1cac39517da108c6104511836e07aa249c68b0d061c42241c153162d12060a88ec088bf1c5c288406b80d62932229c18d032607342b54005897a0012228c08f146a419c14b9078818b275c0628119023a252a062c98b022e2b7a05ec53d0f7e1edc92a877508a2031405e81ea887b12fc2ca850308a2401c29e441387662eba1f7c4bb0b2a16021e0c4670cb2)) (q (ReplayFast.packedGroup 6 0x18cc31a808d0c450e1e1c487fe86b30e1c1ac83f882cf157c0b3495da2023f0414a911084db31c42108c4282cf059c1c2833482cf0f841928167045a09b2456ca2b173e4834652426d927e32420b3c26d0dce059c3f0893f05223b8c456495b93d6481c26a416782ce0e1c13686e712b6345c14882771156234c6e2495b84e2059a4a5c649085e379a0b3c26d070e256c68b894b02ce144c5ab494b870e345c373862b1295256e116826d127f1b9c148861a86230c44371836706221b8c781493b98062da460348a397e230445f18a0718050d66198835902c120ee01d803900011ffe38b83fc80ff09b40be838500fd17468ad833489e71c748f8407f89e61c747fb8e1f09e601fc3e391c680ff1c742ae921900fe17447a8917b0c9e118c257917280ff1c7403f859d07fa0fe413588a3065e345c36286c317c2216436a8449082e1294248407f8b9e2af48f3864f00fe10b62168c1e8e671ccc29b851d132d1cce4d08525190513ce027855109e51cae21984cc8d0307d40038fec89e71d2422fc4db09f909463248da082fb09440be438f8e56306a0bec38f0c2619ac0278ed118361cac5fe838915ba423c22f817d230e1174284917e871f150476042518e66325470f86130e2e0e247688cd1009e2b7422e825113710a86361841684a30944095907b2112113c150425196362d8c1288a4885432e6c54e426d85420dd41c78681070a25f41c7854f0e3a274430684f306221b8c136824f1e0513ce56e908b0b5a13cc629812b168516b62d6898c89e713cc0958c8a89e723e45ae438f8c2613cc41d83891db22b74335872b211e1cac30b8e1f14d20e3c3ff812b17ea2de43138a5c8fff29043ff8b2a871f25dc49d838f12e913ce279883a8b5b23e44d544f38c2619ac30b83891db22b7470f8a690b5a24fc27988f9191913ce30b84d912b623e427989e092b7185c095908f0ca623e4660493f934a24fa2d6c38914d2184c76c8add12b625744c5812b0b5925763358eb9211d256e534895a927f264c49f836d12b9269647c89a493172e0c3098e1f189a0db4537497b970a0a0453a45ad8b5a2cf24adc95b0c26387c4c5836d127920ee4fb897b13ea2fe441d8bec93ef31dc4fb861711f232224fbca2f18ee20ec30b88f9134d25f61c2897c8d031a045fd497d92fa14b42a590eb137632ec0ee8a3092fb152c75b468193ee2fbc340897c9427265c64181dd14250a861508ef0991723e464542a19e0a347c1c38d03054228c2782c3871a061c741c185470bde09a40b34ef19de23c1460e860d18f23c4e47c8cc89e0b0e1c2a4862b13a13bc638b83871dd329cc1fe4cd1a4221e12648c9951621274630089d085430cd479982a1042d2f567428c90932b2f546688cd28ba317442e78995065d33463998cd09da31b841888ed10e2e0e2413682591e053b2e21286a189e21a842e24ec187123ade38b86ff0d720cc2399c3890e2e1cca754cecb1e2526964d385ad1349375e45586ea9a4310642504ceba04210cc807823511650ab604482ac9607191c0448d2105552bce67582fb1f8a0372438cfbf201e3bc47cf42338b52171458186a6826b21c411981351bae2bcc21c83149c9300cc17a89d71e11369e2b381cd0b2135560d880a71ba221b42a18da6983f1a741984beb827a2c3a5accc69183e27545f549d18cd646124a3c5531ce11f9e4a387e713a12d5e14888ac86973adc27f413591460d2c11886c302692d265ad8b5716b216b45a4469d8d8a1a7268dc5431d8123fe36988fe8f6f03843db4bdf8e02346a4d6c7171f950d661ac89ac873313845ef437180720e62098c0e906e10406080813083e3039c0f84c2d811239225f2c1c11dd12f5e210849a8fe700ec3f943ef83760fba1dfc155077d2eb6075905e8daf190480843cb8c820f2a1a5c8710695190e65686428b5b1b5c2d6489d8e322272027c3851b8e013a594c26b1a052b765f2813c8cbf191c32f4a5f8c9a02946aa4a11940a28424c0c6c51651032606481e286c31094211898085230d841488f7a86c318341b046e995ba2f7c5cc40d381aa034a28cca5f0a310d861b083110dc60dcc1278f0306cd0d867548bad17ae30b41b0804f0dd130b68f086e98dd2297e291852f18a90d865eb86e90a4614bc52f88eb06c231525d6cea90dde148c29d8998971708ac19a4b2997be1a7252fcbad1652148c29a8f0514be1d045c549e5896a06c236acc2d06691a7677e83148a671ba434e86d512b22d1429989e49efb0e2c72144db870a1b1427184e109b53dee5eb86ea83ab0e440ea4f79870a1cf27bbc13d09c613f20e7c38b1579059e1c58d1f0fb6073c0b34f7585e2234a7b9c1cb11113dc60c180349edf156c5a84f6d831215c2799cbe106612e6619a822b1c8516ae79982a885cb1b3c5cc82e50d7e16aa61ec42118793dae29d852f13113cf62718f3c9ecf0bc46814f638c9646fa79ec22f043e00d279acd0307f2339c2d14f338f1e0aaa78dcf51208605448754f1989920372141c70505053c4600e80b29e073c0c1b54f0f9c7a1b1a786c17123653c1e1e883d301b93c0e188834f06613bfe27e8ef19c7a10d42804eef8b1e07342b84ee78a762ff276ec1d301b93b4e11c8a889d9b0f1c1fc41a1878e0de40d04ec58722154a760c3910e79234e1c88d028fcb0e443f247f9828a) (q (ReplayFast.packedGroup 6 0x19e42fc8cc480531bec09c826d009e0c3c309866b07ae0cd4105821d045600a42c48799082624ec1c791968f33388c63788f919951bee13680d3061e0cd430c882e8dab172c71186fa861f24c4136429f972a2d74661830f053d0e26018848b09ce3d1a136c335045608b410e820b009e04e45b8888314da1e641368389005322b447a80291c850e261c48cc91aea31e2136c3350f32220c0278a6d027208b45b883d708761b54315918b04da451a3ccc8590f31220e3cc8611115604e46e248598e02266a3ccc04f066a08b45b88139045608747bd8859099a0cc45368305062e1e64148426d84da1fbc408897a90b30cd406984cd105f08ac4fa8d0b0b7a1d2472148118842109461d47ef884610946114799915a3c4c1c446d58272152214fcb9507422a62148c29114f5063e3cc8ecb184904e602783d701a60cd419886c5062e04e414f8a6d105e1b541cc818f144a25e42af85892182412c7ed819d1461063e1cc8981112e3d1a09cc97314c5034e4ca80d281af09c419740d3957a013c1eb818f01ae034c19886b902721efe38a86fe8273013c09c80d707ae1f847bd8a6d22d517be8c891470c424652148cc7107422e1a06bc84701ad088e7bd8a6c81af013c289813907ae034c36783350662082c10e822d04561afc18b803504461c5430c813d0c262c3c44c89850bde0a4406b8419019a172c25a8fa112590a4609e8b0f11321c5436186bf0d8a144c1eb85ef052203322f7c6c5144a17bc42c864f1be917be4bc89ab1f423b2c49545d18e022442252ca6d0c0245b2111c1390a9d064e38a85ee8273298c069804f0a26150419a8331164a082c1168317083204f41eb86ef14da085425240d3809e04e40658ddb01a617448028811042a220c448418fa00a02240458b0f11323e843f74139908e2af40c787bf066a0cc4138822b062e013c1eb826b04b2088c09c852d12a104e65578139019e02bc0c947bf831e152a0c9c3d711323e8449a418f957a064c027818f07ae1efc30c8335066208ac3628305062e0c545228997016e04f4290895693371b3c5bb49979ef622644a1895f074226ca3dfc1930c3215420c9cabd066a09c419a821d0456390c0188e3d009e1efc1cc8b0f016e064c6ec8aad1e8d1efe3df8e42932b03cc2e8498587ae26124c5c0d109a9063e42383350456063c49f8330930b104c10a897e831f063c498c6190999063e19a822b016e08b40c7804f0aa6026c26687e31c8616f455e8b271722255c245893092af2c3c1348257114a2cc45708a3e8fc71f8c09e418f866a09c4380818f0c320cd4115821d1c8616f471e86cf12ae0c4c36386110dc9255e0c78619066a08741158e43006238f40278981027a255a0c7c335043a08ac7218e3d130a0c4c0188e3d031e122c7b6858f1b4525464528b3112a1063e01889eb031d2616115804f04e22604018813d07322c3c05b8192930300c442c495787ae14842a8814f126322644ab492781b6033c181418f831e0eb20c9c89907ae064c4a28fa1124e469c498495b9eb6118c8c649578b1221748c9493f8d8617fc18a48ad91ea15bc01a485989163d1a3c2c14f12ad16b62c485ac8cc3162433085ac8e6719cc3ff45ff890e342a2fcc653198116b68c1855f997632ac2bb8c9688bf18fc4be442d890e2e921c4c8ad16cd0e1e2fb827a870b260419943598e062bea151c985014729ec298894280ff00c4220404f8146013c13b8386809f0e14051804f1a0609a419a404f809e0e14051807f1db20cd41988269062e0fd40d8906d02ca3eca051c07f01460a8c1c4871706b210b422f854b1a06091c76c8abd258a06aa22fd20f0dd110b603f82a30e2e0e2419886bf24322e2c6b683868547028c03f86cf070a013c907871d1a06091c1ac854f164a479c0d881ab17164c5c8df842d0545013e2a4804f0aa1028e76080a28623483c21640a381460e1418885d306690c464cd838501462e2c2af861b0622216422f8b990b5a17e420680310066265a2fcc93f137516b62af83851336186c1888add029d136e2d689b2844704f40a740a380fe3de405183850abe1334324822d1bcd028e4cd855f09b6186c1c2807f062221645cc8add0a021c7431584cd13d6088c12c8225014606bc49f895b16622d0c5ae8b4d1d0a2dc2051c70d090e08ec25b80a31641088e38e84cd070a1c343c285f3044612da2f9c9eb099a00c42428ffd1df1136e03f8f790abe0e14774407f870a01fa0b3cfef03c60ad48b2407f8d9e01fc1638166894b172c4d4416782ce0cd20bec5f304f5059e0b3807f09b612942fc822d02fa216422f45f9848a1c0402785510bfe0cd47af821d04d639bc4d044db866a12940b3822d02fa216426d84fb02ce013c5948550894b01fc0b38ee5131617e42a084cc80ff01fc19a4311849e0c4203fcb2900fd05f630d8259062101fe19a855f00fe05f44f0429188ba129420b407f852226544fb8c1d02ce013c4ca89f70a420a4403f45218e6614824cac167009e15440bec6e702ce0f840be899493ef1c5c54047338a721cca03fc3e100fe26524fac08d090e3df24d0cafd0c6d059e0b386cf13420b1e38d82c693c308b430d49a58c8239d24d0c167070a26845ef84f309a1268676c8d33070a0fd455e895a932f10ec5568d0a931709ac1c3497d8ce618ca4bbd1c30fff) (ReplayFast.packedGroup 6 0x3afa051c0a30a6231d48d38bb881af00a41c6804f0d9e09d4137826301ae37541eb836d06e229b4398818f182613e417286510bd62f6472a8d47070a35dc42b8fa119a627a4510862713990e161cc83bb0d390b9660982e509f237547a18937112e114c6ea8a6d07ae0ccc35c86c30c0e01ac02a8fa114610b961cc83bb086a25c20c7c04f005209bc6ea838d06e20db413182750bae0e2c30e8c1308320e147a1813d031e1904157808f0942311a0c7ca6d07ae21ec0c782e4870b0e6431f843510f225c21b8c97301ad0db6014838d0716153c06b426d815600d211dd1a717b5063e64b83711375035e014826304de09d4027838d071632d411d8dd516e2035c0c7423b9baa0ccc182823b0aae2dc406b8f7b04d908ee3618b7101ae0f5c2eb863f104e0db415780ab062a019411d85f104290db631f863716e2035c1eb83850bfa0db21c2d12922ae443415a81f503c6001c2538fd886e304ac5b7436d85460cd44db8d5f12d10cd62988c78862f00a41c6861b005209e4014838d009e0e2c13a826f04c613342eb83171baa026c2a9877d0e3e0f5c5b88335032e48647bd8a6d2252455c8868f5b06e212cc7ec433587ae035c894915721e244347ad82b503ea078c92f873515c6412218bc3bb07090b9683884510f7a41f2150c96f12da25d214fcf7b15523dec6698ba717b61d045b74215853e08544ad429fa3123d5c232918a8523283c3ed426d99a6332447c8290842b119c2308f58831f10ec10a8b7081af25345c480d7031d08561eb82150a9e1f848c54215816e08547b58532842b0d84211853b10361bbc59a4193929a104c5c68c211739046614f87fe81af046444c40d382820582014c19301a6035c01486cf03260d2419a822d044a0b943f1804f0c320f5c7bd8a6d066206ac749830502d608544af89b3074a250a0c9cabd00520db406b83170c2e09b40c98029108e0cc40d886bf019a193c25684b508ba0a8218bc19304da19ac0278f7b07ae1292136c3310052064c36188151732008436280d7066a08b418b893f09160e843ab845d087609b21d0c19313c20cd218bc225062e06c449f81ab0166033c8fe4193957a0cc401486130742064c5cc83bb9ef6248a1d0ce990669064e3098317009e0f5c09e8193080e17dc59287e10a9e2cc40d6cf7b16dd064e18b813d004200b4309860d0d861ae402783d70052211c19a827104b2313c0c98f7b1caa32bc37487e10a9e2cc43c24193804200b409cc93f1bd206c206bcabd00520db406b86190c2218547bd81390832332445f8cce8273035c0278f7b0272185430c8b7107ae1b3c5928cc918f2109473e8b768273013c30c822281af133406b823b032606b42178139035a10641dd41398272331a0d6c1ad032611720d6c1ad05420cc20d6c5f30051064e266860d009e035c11d8f7b07ae184c5b88a6d032606b42038b250c56152466485ef231610946384193809e13347bd861314da1c7c1eb81930812011c25792188327184c2dd8021005a00cc59283a1082e139c0c943a18c2612140c943898d6e1ad420b42a18d8a0a8206bc02901ae0db69078b9881af035c1b6861308b90db606b8407164a10440d6804f07ae3dec536836d032506b6046840f1731035e02783d7043a035c02381ad0c8a0e22188c4f7118e13c20d6c0d7043a00a40d683110c2619aa188c61707422e2c1888441081a342a1d0c63f178e2e641c7c5bd0bfd06b602783d701ae011c10e86cf0e3e174490c8bd9071e12d401480d7241e2e640d6803108160db48fe438f80520cc436286c3241e105c5cc40d7843a035c36783310d7e02e21c4c6852431035e014808d1732121c7bd8485006219ac5ec83890c26013c1eb8a6d0e3e035c90c4389a3fa1a9206bc6bf01ae1cc21b6ceef0ad50cbe5c98bc907662d52187c0d10ce50a7e33586230c5a0354399426d8d8a1b0c20b8815173108ae1658302843b1a1c26641cf98ee3ae463940d38e0a266a014c0d3039e211c01441938a9218ac2c4855f2325063e7c58b8904da492a05bc7ef10223192014c18f0c3218540c78029098a013c0698b8b005208ac10e8b71087602dc1eb829f1ef6064c53687ef1fae0e243f7832f22160c141489145052a23e4550429f8052063c3678348843b18440c741939ef629b414f418f81a600a40278b8b031e0c3c7bd81930c2e08b44a58a6d065e3df4182891b111a0e84427419381a600a40c7830f0456013c10e838f0a8e064c10585c70daa30246058b7b14c20db460646d596922f3c6628b970e822a6a2e3d0af0b96171c60c84250b4e31a21c7c04f1ef618045548cd5151a2f6a187c22b171627d44138f7d0b7a342a10ec613009e034c0c7821d1ef600a4536829f04563dec5b88335041642bc5ea8c70843b2e2c4fa9022831f371c06980291716063c1c787150a8e064c37f821d0daa1c543678df51e6e0c3c32746d5809e3e2c5af8a23172e483464e438f831e332440d8b5e8713082c85785cb12122d62187c3891ef9063e0c7838f00520c3c0c9820b0da90eee7768334871f034c0148547061f063c30d422b8a86298a0c7c22b14c6184c5b883350416063c187852f0776172a187cb45103631e2136ca6d0a5e1faa115c0d30052151c5b885430a260cd4105818f831e1fbc2e5402984da186413686170df600a466386130273)))) (q (q (ReplayFast.packedGroup 6 0x1ecc0ff80a909e6019a0ffc61706f21544290860d0c2a13342d689d10b6605ca054c379094a0d5c1af86170c5e183430a80a903fe28c42e3821f045e174c45945c786f2183430a80a9016a09ec36587b309fe173c1f9836515a6085a1abc26506ad0d7e30b85510b8e18542664357894a185c1ab87e10dde185c3f0854f049e09341bc861513a216cc31e897c86af093c3c68379094a1984317824f06ae36cc0544357894a18bc125825f10ba0d5c1af86cb04b2408405a887b0b9a10e4787487b80b222ca42ec379094a2bac330c24f0c2e0de42a885211bc61982003c007112921662c4918310ba312c08d8c5d1322318240acfdd12851ece35b88148f631e343004103a1163d4419b814f2086040c07c920a894b1ec425283cf079a1ecc17e80dc8f670de468147b1894a1e5e38e894886c7447425f912282770d8c09d44a5894a14842a8837910b23ecc7e9887b0bae093c890837907c20cdc8a087b117a21e5c46c87b2825b0ad40964859894a14842a8837910b221ee6d9861a90f3227c821485986f245041bc824f22423d4419b872724be1cd48758ae32085211e0b78826894b0de438b84a5079a0f3c8f880dc80cf019c27f479f9dca1332252c379108d094e3608e611c7909463cf825282df1b8424340a98e3a3b341238617094a02a4300816f04a107fe30b860d1c720e6417681ff0c0219ac60e8c97199e28cc227914883ff10cc006822f03fd215e6698a33240a333a304c4332042182411788b28b8f171c51a8f3d1f3d01ae37086ff0e1a01ac27e48478e2e0fe2417ca23160e047463347f789ae21b22deca7b023a2732243c7150fed0f46765896286231094188430d86320bd4323827f07520eb405083d30b7a0c32179c31907520eb41e885bd090e0bcc54945bd8b7a060c31189d7014e0b3a2f1c9cd022e250a18dcabf158d07764c68c5f03ba282a09dc5e323ba04ea10dc31b04351296252871d1d9a17ac054406b8c321c04360806b1035104e1e783f881531c74681824723e20bac1e780a90825209e4cc897f1d0a263a40dc6e10d92205636086c5148d204615088be8ff71e045b684b6884f311c2138c788fe3084416d8ab48fdf121459b422b861e08aa2f7c5ef0069086e10d8a8a8fd70d2c66747e395ca1ef67658ac88c4f1c043134799815622ca3c2c7011b111d0605381b08e6709dc13882728df7006c0168441178d0f6e09b816084a70f6c12946e9805e0c6c1258a7e8daf0bd413f46d5971245a2352c27f04d60b3a34ed2c107bd1a1692483f889b7136c74d4669848e09d47ca40a989be02a2209c1ab082647f2293c9cb059e0e3c04480ab1796149c3214533891205ec24e86c10a65193e1d48e51079117fe6e086691421178620b8c8c8347105c0d180931919068e2ff8029034619b432786850bc204746124685959620e4566464f93a62b044fd462d8752273c4e546278b7229920d1c66d0832068c336842714b517fe3fd866c86c3260c4c4842112e90a861b082a08bfb0e442a18881052217ce07984d08bdf00ac72445eb8d9a17422e3c4e114890026380870507ae093c8f9800904ba48942ae45bb8052293a2abd20f1c0d14ce6dc8dae808b06d4022452781de30b2273c8e5117e332a26dc4631d1d02a690780a8896b1b5c02a801d0042376425686c31e5112b6246817a894b1b341bb44878c8231645028b2112f91216213842317e1114633c849b0ca236c2217c42f0a4e148c4bf442f9dce26621bdc37b07f9105e306878c881b30c42068c0688273c440d8440d8a463212205c63d0e021b2c8df440785e203021ddc71d0b460fd40e98590867f0cfc67f42e1856e0f8c17043a5971a104c2278b9c80ab1b5c02a82ce874331ac628844f17d90e36611809514f50e2e2dc8d6e870b45448bd90eb22e646048908fd321160ad403184b918550dce3238af286e311bc5d2436d81ea133a1a5caf918390ce66298c6d089e2fba199c0b7181d01ae126897c805301ac8f38028862f3e8c7de8000862b2a844728a98861b0aec319429f9dee2cec2b640d781ae4092116c0f304f508962628548842b293406e41398a4631f206bc6c11785032629c86ee80d70dcc014838d0192035c7bd806b044a04e43f88a3282732e9c8d28b6e81af1c044cd806a814730f4608406b80520e347bd8cd5009e00a41c680a31ef604e4035822d053e192c06b4139844a028c7bd8029071a08543008a8d02722aa2112c04f1ef600a41c68bda842b183403540a380520e34186804f042a00a413a838d044a29b45ed8d5f01462aa2186ccd5044b01ac3068dd6842b01ac1168dd4827308946ea40d7974e2f6c7e48b6e819300a41378dd481530ce406e406b80520e34035861a81471904186406b805209e405180a901ae089419986b900520e347bd86c3241e098c0d880a700d6181c328867919a902a605180d711de06c2051c04f00520e3405182251baa2dc41eb80d7051e0d2c2eb832504ea098c1398f7b14da02dc7ab910b224e455447b81f5056a0322051c0d7062e483c02781391ef60d2c014838b071a1b3c13a826f04c6375419983d716e229b435f84db014602a418a82151ff606c4259864e842b175c10a910d22ae44a48a385f1081e17bc82a42e581ea349c1d4413981ae00a41378333241e04e4054c05901523fe20c7c451028e) (q (ReplayFast.packedGroup 6 0xac483781c91d0d053688e85c71c26385413e814d1e56388426884cf224618bc7e0804d025e02ca0a6c27d223a40ac0a285c700da039c29c87350e761ddc3d68197033e3f0470c80650ace21d4891814d20de07246a88e4510ca3a1a3d6c5c7099e1dce0a285930b3a07ac0dd912284fb44748158145216e03ec0cc81b504fa3cac01d80e70f5a1dd43b9891324b601cc0bc879710e91eb688e827d1e56039c81590b7036a06640a285c703d6164c267427da16e171c71084cf224609f47e0804d035602c21dfd02b033203ec0a29121077e2c5c795876980a2446a260d02b092e129c46f8fc0873b171c743902b0ed21954260911305920e72260d02b01f606d43b481790aaa171c7438799224a130488e840f239e3a042dc82ec898306d40418063098201d23ccc14505960b44889839f22310146204805111e10efe81580e7077e446c5b691bb223a155423284808f1b06d481580fb20de1e3479580e70fe60efc3b4911b02f21e5e2aa91ba8f1b144c0b2906f205603ec0a2816d22362c5c3aa924d1f6a1e2e3c0911c873f03ac1cf462f8b26434c04084bf00c640ac0a285c70376038c0cf8b1f03d60ac43ba8e8724ee07248378509155509f68158041010212fc0318593028a07040ce90d301c61f1452a8b1f0ee6496c32a827d22210b8681580fb097e05142818be50aaa46ec88d81ef90aa1eb458b40f78a1217ac569906e800740ac0a285c701ee0f8c1708fc103de0a3c001862f0ee117ae28185090bd64482398c15d19451b8e01f87cc8da301947e046bf919e3fea35dd1250572444a344c86701c2344a330ce131c2a2dda327c2b101b914fe803853e8ba70a5c19f4145a1a6174c83781452055174e0a18ad30ba63cac0a186438b8e3c8c81585c7216e06648ad8fb322023f0413b91130fb234c488c4639890242da317d11f010e2eb22ffc19f1a0e30fa2f5c15d20dd171e07880f31f823cac2f585c719fd01a62338465223601a488e45c781e63cac86980f11f8203d4889902b0e6e49640cf85c68bd703cc79590d30ba7054481545c78f6e444229ccae32055101e4c381e1125508e63098619135a19ac2034229830e171a085c7e712de27cc08b8aba8183192c35e87010d661aec35f87030c1a1854114866b0a720024023810b055e09dc13a855c80131afc3598705080e030411c83d7001209d4967433b85ee0cea2e3c9df10951706936820b07ce0b5478445bd86f238721b8c3710ac516b625191bb099a382c21d455181ce2c7a29cc6cb0baa1c2436345338ba610ea10fc21f148514862b3848c813300e4070839b103a0262102c249040a2842282c08519f513ce1c882fd05fe13cc12384d489e7483c67344a584ee3d542ef825f1e550f3e2aa8588842b0b7410a437b81f6156c5f240cb80521c040658067241e02240458379042e20d2065c797079a0de40148e3907063dd41bd808d241e404c1e782ff019618e431a863f03463ee44858e231229032e065808d19c218fc26843cfa026483c0468afd0c6a338426281a3111a3ee4936886a86f71c741bd8797079e0b7222fc5bd147510de38a8be6885b1bac3698bfc867716cc21b86cb0a6631642168643179629641d6864f140a17fc3ca862680ab192c2d982f7001a0cec0b9805487a30e040b743a79c76357a1b5c6eb0da230521b4c0f910510d962ef84c120010d7e031808709724a5a1abc2b511290cf67a78f530ab63c0219ccf7b0abd0c8e1d686c302f50c7635883ac8637194c54b424f8422093a14fc3d7008d094638e8722849f00a4558424d8a322eaa0aac3a70645054e0aa8cfe829b493492a8509097e356c69d414995462adc0a6814902a63baa0a6cab7029a3b5a117cd730b21087e548850483ff1c141eb804708de1cc41d2878a837f30442428be280ff007403f413b8dc21efa081c7c705d9032602e80631e9902a626184c122f9027e0648058800f0ad4003406b92fe26c4227899880b3016403380a900d6184c29085ad2086378c4998e930c2614842d686e30dd218448218f510076184c6f18933032e39c48908337099a1c7c24b91b5013e22bc7e980e101321d0c3eb9140813f441c78d881480d702a402c8067013e148403585ac813f1b8440d86ff0e1a13f42969043013e3ecc13b827103622b641578924813f13f4296904310b2040c74f809f037e0d948a882c9053d040e29688788153019c02c855110361b8437486190a9613341cc8efd006a2714344836b15a60eb45b984d480b3016437385510a72093c30d8e7116ed016602c86190a4215442d6824f00d711748bd8de30672410c18d89af089e2c2a02cc059099a019c12f825904e601ac2a5852d067901ae12c8265049601ac3cc887a80d7093c1cc861b0dc21b2412584351c7a00d427e80a903fd0166033826504be096402c854b0a5a441c8a8806b013f3a7c8458103036e43aa035cf1b208643ac4b3885f124a1fc416d83d080b301ac03384cd049638f4127861b04b20994366813b086a1b843628059013e087c78383688277093c360824d08be27ac09d8250843f0c6456989d880d701ac26641ff863a477a054c6f70bd501ae125824f0c361b84366839900d617043638efd138901ae127861b0bd61bdc0354067894a105c1bc84a503fe185c033854f0fc21cf4499904280cf0de425286cb06ae) (ReplayFast.packedGroup 6 0x1dc40a2839f016907a60dc902b028a067c471839f03d20a3c88983e10045060604b9119037205348908045223e021c81581450ca20b140f9911b05123f0402080e3033e06041708b6d223a018c2028ba31afe12943b8839f22250b8602e82e0830307cc88d814d22420e740c08f2a873b0a247e0902b033e038c0f9911b012e446416281b9008a447c043814516da44740319309163e49642c982710ee6238a170d2130f990a260f9911b2246171c7098e1511de12c4120859f099d07ce04b9119058a06e40a69121008a447c043902b083213bc0da8f2b03e6018c88e82890a02229a144c41905110a2e24c88ca83e7011488f8087029a448404b911903720b140da8f2b083207cc230911d051344640a6912104ee140488983f508ba0f8c30986ec83e7011488f8087029a448404b911903720b140da8f2b03e6098607580b483e7011488f808703720b140da8f2b080640ac2778049028a4a5c98487590f522854214849709323f0425480ed032e0a3c58b80110f4644420dac05d08ce039c90986e2812f05348909123008a447c81585c72222025c88d804909de100c0f98f2b02d2017423380e70dc61cd439b89130f561de421484991f82022467191250a0a1f240da81b70aaa42dc8378831020e3c1c68741f3a05605348908097223613bc8918045223e05142e381f3224a176c6718fc10116126446580fb216d07ce8158097223601248919111008a447c15f81f319ce022c04490b70352085c7e087dd09321f420f9c045223e4444310911b2056171c7098e15222609c488081f71c9a1d1c3c88fc103da001424b84cf0382134204bc0971e56171c888804504e209dc880911303e6449434382d10ce213448118a5883e703ac0fb8045223e40ac2e38621122e1d1c33b861f1f81025e0a69121012e0606232877a812f039c815803b224644440a691210f9a1cdc92c81811f82067c04b87b712ba09ac88941818e6e1cbc39a8789205600ec2e39111008a447c0a2808911de01946718edd19ce0a3c0cb912510e60ac488987a30516393400889ec829b448c2ce80718b8e198426a40519dde1622022c78103023f04869902b033e01c488d804900a205140a68497008a3cac43a86888303129c0c041ef8c8641ba0e0c12f01d9060686980510f0205320bcc555245d02f679580b584ee444a038c0510f0217fa028c0511f8201c40268181016a446c255875a816b07bc0cb8181081e02d485b80bd2246070481580fb00a23f048908145162e1d5409381790aaa129c24641ef80a23f04038804d0b8e07ba0c0c0511f8201c402685c7030207be25380b0830302f48919121223a01c481580b5216e03ec0a2819703de1da2038c0bd224602d485b80511f82448423785c71c263854795807101d2444c2538781223a11940c0819705c21a4426941818a0640ac0a280650346446c277853f10a902f60288fc1094e40ac05e911b016a42dc0288fc122420604010804d091a3cac2aa84670902434a0c0c0bd223601447e085c70162065c869902b224202d485b80fb028a2c5c3ac839d03a21e3205ec0b500a23f042e381ab1aed02d60288fc108de171c7098e15094e098489180b5032e12a4795807101ce434a05ac3bf0ad2385470985c700a23f041309123094e448405a8181095201948698f2b0782446a05ac3bf1bc6385470985c700a23f041309123094e4484237902b1d0e02f425480b1016a019479580710042446c0d180e9091e13bc50591130c8203346f891f6817b0efc70a8e130b8e01447e082612246129c890808d08de1f7c86981bb017a123c0f98f2b01ce01c20f9c61d056201340768035051e07cc60291110512146c3cc40bd8b2a40ac0a283ff0812103c88d911d09de118428180bc877f385470985c700a23f041309123094e448481581451f3a4744246911b223a0ffc86984ef08c210f2130c4a70ace07342908261004202cc320859f0b190146890902b011e010486980e3033e014489183bf216e159c8dd911b09de176483787f90b2623822ecc1b10bb10efe8698051224640ac0cf91210f1a07441ce8759077d0e763ba839c80a311bc3d9902b2242051407181bb033e16540f580510eea446c949878a8f673cac070807180e2447a31cd02b039218e48694071a2423cac2e38071099e40ac01d8145092e129c2518fc12236119c3df868880e344848158f2b00760514038873524aa1ecc88d878b90aa1e2a1f2c3e500e51ece7958e131c2a1ecc38c8b748f67171c268902b092e12c47e087b30f7f067c86947b381c240ac01d814521651dee5b6911c8ee7440414b9113205601040a2869704ee1334795849701c242ca3adc4090ef647423a2c6111bf918be3b990d28bff128c0a690d284fb40ac0a2906f036e06f413e849711be0b8c39f85930f564bec458911d0f421306308845c84fb41bc0de81b720560514260911b09320b8c2c9827c898341bc0b68b6d02ca44747108d8c84fb171c26741bd836e40ac07181450b8e30fc2ff875d0b26496446f8497099d011624b846f0946129c260911b1f821d0c3a292590102038c3ac92770eee011485b878104f90116071902b033e1dcc0a280fb0f8a011448c84eb177a06f4837815d0a9509f613e81cd0ace1d6a1b1cc3f20dd09f688e8063205605142e3912306c606ec07b93091556))) (q (ReplayFast.packedGroup 6 0x29ec22f8d3681af0ef491c842117f902fe2da85d481771a4c05d86450912035c2c086350312199c78c40bb817e3dec05d40bf898a132434b86870ade3c1c7ff818905a63c6205ec24f16b902ee05d84c50c321c0c32280bd017e15d48dc856a817f32ec3158596817b1314381864524322d8426f8050817719143819219004e159c18e83f0816b2f6c65d81e1146102c638f8da0812f2c846e0407d904e26aa039c0f1017901c62b4879480d31b2c7b1404d8b6605ec1108235202a122c01a40498066008411b4045814e0aaa01dccf31ea9005e0a1852c8007434c03e80170006446c03481bb008a447c8158145009a02d401d8fc101c6126446f80bf0e861cfc92c857724ee00540388c3f00ba44748378f2b03921cc201dc04d00fa005c00180690376011488f902b0076447404b835f009249dc05d8874807700ec27580b100f9012600b902b0006446c02480690376011488f8145012e0d7c949891300e502d601d84eb00fa005c022911f0006446c201902b009201a425d81bb028a03dc7e080b1223a025c1af80712526244c74b847d084201ce0398e5d016a3caa058c5c71c26385405840f78806126446f881d08f902c68e38021016202f625982411bd102c67fd871109aa1c4c2a44071802e011488f8069097606ec0438063012e4c22026c03b008a447c001911b080601a481590b70ab621143b781ed0736125c24c84211f82120479581ab095100ee8158003223601240348045223e051402690b701f606642ad803b0245013603e8003223601a40dd8045223e40ac0a28e131c2a01c42c980bf1f8202c407380eb1e56444c02686be816305148158045223e01a40dd8003223601c42c980bf1f8201f4058906f0a1602f205fc49905c502f62c980172056000c88d8049008a447c03484bb037615d404381451e5601742a89297032e244c76780730ad621d427291c6816301f403885a10b26005c815800322360124022911f00d212ec0dd8087028a171c70980f90ff20a2c3a881971f82142488e91c700620084208845301621a2c05740bb8a1603dc1b1409781ce03ac05e407d802e011488f8003223601a425d81bb010e384c70a9121036a3cac03e8b770f4101f689080032236011488f902b09de01a403e90b7010e12ec0dd8017036a3cac04b80bb0aaa3b3c28081970b2a05142e38e131c2a1cf45bb827709a2444c62b80eb163e233444982db107d02ee890902b008a447c0348003223601f485b8087097606ec00b81b51e56100c2e38e131c2a025c05f83ef0f863a5c05d40bf839215d40228e131c2a140c722911d238e11742088e570ad6095205dc47d092e126426784d103823f0203ec0fb0332156c241803b9202211200bc003223601a42ba8045223e40ac2e382b1002e00ec79580b5223a471c22e802d0822037403e9121012e3eb430984ef039242dc2b9855b08b2316a03ec03b1e56005c2e380b5223a471c010807d056200b406e8045223e384c70a815d017642dc13e81cb1f82446415b82c52226449435f889a817700ec7958069002e171c05a911d238e008403e815d20de02ec022911f0006446c201902b028a06642ad8101108a1eec093839b0ee2125c3d640b580d203dc28485eb03dd00ee0368003007621d422e85f1224a0afc888403b800601b405f80bb056240ac88d804900d205142e380730e761ddc01d911d238e00b420880dd016a05840a6862f09fe065c014810a829b133c1cc854a8077051405d82b1008a447c25d8d670bae0604889803b0d1a19ca01dd1250cb600ec60d40b5808a447c0e48ec90c71005e05d902b0006446c0248045223e051400b906f016a3cac0a6911d10ea0f920a6c2b10b8e471c22e802d253644642f882c5224902fe795911b20560514890816909de119c280896e816b060405a4017817e011488f80032236100c815804900d206ec043814501f230fc00b814d1e5606f40c09112837b09a488081f7222106061599110829b17d439d853880771a5c34386ba8007000c837902b00d200ec61f92770eea05340a28181017614442c985c7037a3f0425884ce830301a4001906f007640ac07c8045223e12ec0dd8087028a1d4414280e7017900ee284877a8007000c7958181216e072404580e7205600ec022911f00d212ec0dd8087028a171c327924083033cac8158045223e3dbc0344003829a011488f8069097640ac0b6815d224216540c0800306f642da001c08b0ef601a40b6815d224216540a68045223e12ec0dd8087028a171c031827104ee440488980eb00062c7c88c82b919b244920c0c5030ef505368158197033e1b42034c045223e01a425c911d097a055c8924097a05644842778045223e0514837816501f23ecc1458fc080d30604892814d224207a40348f2b04c2025c88c81b9008a447c04381f322362db488e9111133e018c96b879b04e209dc88087c1222507ce0c09125029a44840f4846102ae44720f4c097223206e40a69121008a447c043902b03d23cac01d80e7133e0b820f4c097223209840f981e9056e02d20f9c14d00c64474890902b16da471c88d8fad09de229a0f4d1230302449404b91190372011488f80872056171c98492d70f5e49643cd877103d23f04044804d03e6065c0cc80af216e0a3c0e680dd059611e488941f38372011488f80870f5e) (q (ReplayFast.packedGroup 6 0x78c34d8346802b06ec0cf80e315c61cec3bb829b043a062439b925911be196439787790e6a1e7414380410cae017418583e7024e0b1400a8115052a0af493688850789045623a8299041a045200ac49b002a0b041588e890646096c89b432382be25fa158d0bb22ca420c1589116822b0c8c009811508550c8e027833102450c2e02780e3033e010414b82d706460c9c00a81150616126c198c41d0e410c8e091812501fa0c9a162c1bb033e038c571873b0eee07ac39a924d0082195c61f86030af60ee40ca4127809e06ec0cf80e315c61cec3bb81eb0e6a049c02086570caa21141da8579248108760dd819f01c62b8c39d877703d6164c39b925911be125c10e42b186a6057c5574189809e06ec0cf8ae30082195c489805d098606241628194853706ec0cf82870082195c158829a858b0b141f342b185ae0ac41f382bd22710ac615883e1051e03d434b83028537013c0dd819f01c62b8c39d877703d60104920857b17f906460f38c60810b12ec25f90a51bfa428a041d0090b91020656a89db012a28ea027c04f0dd61b4c474405580aa082c193830503de01360268354809f020c042804f114236544828325124202040c88362810b02044194083805221ba040c921009e020c45088530102021430c829b12390a760bf8eac810737440414119823205ea043c0a1014e05fc0c189cb012e25da041cd9d1181013e043892100fa151c027836b010e248402783230322020c3f48e0c8107064414e807d009e151c289871d010638041af83308107020c0408da9102506460c8922286bf1b242218df501ae36dc40040d78236035a198c083010236a44104323810e248403e85470a82013c041808110c20cc43fe429d80fa013c2a085470106020414e88610ffa0c8c198c69510490c8e03e804f0a8e0daa14ec07d009e151c3648323053a1fa440c91bf1d260d7a14ec07d0a8e013c191829d06d61fb214ec081010a0a74198436b9d260d7c1b1c44301990cc603e8513023636dc364871d01ae0ef4198435f810a1d3a198c8d511ba22e43248df48647020c0408da913920692043c33106462484014835f010e2ef4474435f91aa218c1b1886306be200440188c90e2e1c142218da086bf0d7c47d4363907a221a1afc07d0a8a020c0438d83177a2312198c32311da236c26e8083010e158a191c9210052110c3818e0c863b0c443d38e6f059d0c46320849d06463dcc31a42d389c6137c27082d30e8200d2177c6cd0c56251a174c5411eee117484f424f849e2bfa171c08d01aa3c7214fc705053d0b864ff8bb303c230ca169c0330c8216fc2468636857f453c8b483e321d10ace6b08d630e210a2e2f18a3a851323fc64b420184023c9c8e94285916e13f212ac4df0b2101f61c9807c833701847c8410b85da116c7d6407d8c3200a430b810b00fa1c5c5788ac9089e066c37f86b513ee2c1c12a8aff0a3a27545d88ad7162205cc625858908ba467a12ac07d160e2bc412a8e8515c9066e0148b1300fb01f40cd427d895e13320cdc61706fa066c20c810b117e2d7a0cdc07d0e2e0df45a7810b0dfe1adc4fb8b2f089e066c28b84fb1689066e22e917a80fb01f4405410b8c2e1c5c37f86b7021609f40cd89f7050a387454f4285991e33046598c150422147418884fb18dd09f613e8419033627dc30b8cc124a22a7a13ec7171c39042e38b86ff0d6e1d5c30b819b00fa27dc6478c6f1982136440189b104fa16a4665810b09ea3102085c10b0e2e0df414886ff0d6a05cc13b83ba84fb17142128c1484ab1c5c37f81f78d6e1d5a0cdc02913ee2c32085c7170b4501f638b86ff0d720cc403e89f703362b0c03e87170dfe1ae419889f704fa066c56f810b0a2e185c7658b008337095413e807d13ee26c408d8c6e821701f438b86ff0d6e27dc08584fd1899042e38b86ff0d720cc44fb807d15d2046c12a899280fb1c5c085807d0dfe1adc27e8c5482171c5c30c807d0dfe1ad435b810b033613f46308bf118ee2ec463989f102e631720cdc619099a042e38b86170dfe1ae419886b70e7a13f40cd82850216217c0fb88be83371c5c37f86b709fa1cf403e86b90662227c38b86ff03361adc27e873d0c3227dc1be816502d2391403d827725620eec1fa82171e6e15c42448cd91382073c30242858c3205a403d84d080fb13ac142811b0c2e095403e42858e2e1bfc35c833115e2185c5648e85160d09f638b86ff04c31adc27e42558e2e3fdc0b440938126105c28c8513192627f4646424fa3ea2e4a120c5970a2606c4280808f1a4108e62038962846b046c69b4199a57606648fa41898376130c03a40598dc21b9c1c0861700b21c1c37f41758c8206220aac9450c9a05d411a81551c1908d638a86c90d160f5c1c0884682eb25140ba89ad0d921c54345861308ba211c44c806b22d105d64a287150d921a2c4d68381236a22640ba42218a6e14c463041f790be108c21282a113f6045c56541f384160dca026d013009905563808238821b04340aa41ef9f7e33aa0b3c1f502cd07b601e9240823316e408c41e9837a30420e4c8bb1ee20eb20dec617037907062168c1c837b3074306836a836b0de46cc418991ae108c2d2845083033c1c71a414d85d20aaa0a2c21105dd013602680548203250c51d811b14f502f605e8a4a81f7125c0d140f79476) (ReplayFast.packedGroup 6 0x2342f885f70bae343472c8e831d62389402e80e9056e3fbc340877f17a234fc74b80f11ffa3f7c2688ea51d1e125c20184bd08fa08340cd85551d5e048e0d9859081eb0214366829b115102363658dba8073050c00c815f19b635746ab8d65100a3522011c26f04b2008c7338cf900ba006472380e90d961b343678003056a015c299860f1cd2125c25180af009239b401c828f09720cfc1ec8dcd03ae07643ea402399f200fc0118e770032391c36486cd04b2000c046808508ce39c43c085490a9e39b42ce8143097a39cc6e681bb0261023636586ad0d521b246274023802633e4734801b88c60212009c6cb0d92004a00cc30b04ea0214011846700320bc400d82e70d62281403686c9005a0f6c1eb8122803300648e386cb0d9e0124046402380321c3c47387fb1fbe09d4733401984ea39a4042846304ea01b4011801b0d2e403400c8f61092e0b5c19f80af9cce12c4697402d8d92305a011c26b051e00b413b8023238e1e045b6845d0042175c0468cd719d234046848de9092e097c0ab8ced1a2a3fbc6788c490efd02360118b6d011a471c010803101ea1b24366870f04ea097c34b88e714e61fec05781c102861f845ff41c1832e164c6e680f50d521ac436481f10ab20f8418182e5124e349c0e0836714da05046c7408d807e00f46fb402384ee03d400d870b0d921b3413a8697201a0b2c011889b1e6a0fe42a7929b02c100b6016829504ea38c2016c2751bdd006e36586cd0d9e00ac00d802d011211041568237011a0ce41988d3486731b34365870f0df60214468842111850cc66fb82951c6d023615686cd0d961c3c356808d0c6e0214424884d11f22102156c70f04d60ab2191ce730a12362a185c27504ee33e2174cf4113110b5e6e6870b0e1e33e40a882b285a71b2419c42338466362a0e0c6a90d620b240e0423399f2052c6e64223998a194c66341e9997a17e465f41c186ce3dea0dfc4bd032906f66768d050bbe3452091c2231cc5019e0148066810b0b4c60a81e9010a306416b82330382186418d8c1a810b0b5c1748baf0616021418c862d037a3644608408585d200a456481bd182222d416b8b7d0612388c45f820b0832048c6e78085037d048e0148ac9038227e4091847312fe2b3c5f8430b965e00a456483070db206f460888bf1c52202c20c84ed09ae13fc5f842e9838201f42898717037a1c0411986c905d237d46d088a285d33b940e042d7837a304416b8029159108d638280cc846700a456481e9046633dc53342338c9a07043848df1099a07043268233070625fc5f183d1046908ce3268be3038208cc2a0854712fe2cbc5f98bf084670ba42d48b2f046612142e24233860e2ff436d8232846b2fc4242823485d3190460c42d794ae299a169c613038106060508180858b0e0404f42c1863e0eb214dc52f05350af65528b6b15890ac62798da48437050c5f540c183463dea05fc431017d01a6060806883471bbc28c80290dd61b4c57882b1150e105c47586ef0126144c217840d1aaa068c10d8efe85631bac369880d0bc10a6e29a8c60825307ac09442998d5a1b2c78a404f809e1542149c04f06c907b602781ec851b013c5d04287809e287a098c04f026101d602780748503013c920425b809e494a10ec04f24b908660279000841b013c4df41eb809e1c920f1c04f2611066e02792968313013c96b4175809e1ca209cc04f0fa5049e02787ce824b2c3c0b089ba82472ebc4fc8117065247d4182862d16f9048621a8e3c822b05c41b840ff8a8201f2063c5df0cf1021616984fe8083300c0638cab022a031c65580ff0082021462e8419159d03fe07f8cab018f031c37740ff81fe317402081158c2e327207fc0ff022a0e4c3098db3194232a45d8879f194d04562a0811481ff2f14090854119322f1407f899c8243267408a8c9901ff079c07f41158c26286463e8ca1089e26740638b5302560ba207fcc990b36031e0638c9d02723112063c0c7133a149463e40c7818e04e465583831932147463e40c7818e144c30980411942317407eccb7117d031e7bd8caa810b02143368caa810b184c45f8ca080830104655883918f9010630c804100522bda020cca9180610942e5820b04222a3c0428041185e23e40ba8ca6810b3cbc50b404197ee09ca00ac6cd0d92153a009c5f10c3500460a88011009e08740c481bb033e038c571873b0eee07ac2c9873724b2237c24b8659050e010432b8735032a0b5c1f38127058a066c07e827505610046571873724b206ec0cf80e30e761ddc0f588df050e010432b8013043a06242c984970cb21cbc39a925f249a0174063857b097615e461f8bd716a2048c0928011061603fc00a81e30bae02141b690bb0a7a459207fc05d033e0a1c0dd80410cae2b8c39a87370e5e496446f80e30e761ddc0f5801309762f5c092830b043a06242c9849701fb0db48a9401586da0ac2009c04f031206ec0cf80e315c61cec3bb81eb0e6e496446f86590e5a1cbc39a925f050e010432b8913002a04840928013002203e407f80fd09e23cec24c8219022a0f9c14982d70c52490425f857b041a0d141a186d903c5083692f823f041904560dd865724be1e743c4805d1a860a6482e84bf0af604541d982810e4e083610685e90d36179a106c5af0dde1b743534115857a0a341e288370c4a))))) (q (q (q (ReplayFast.packedGroup 6 0xf401f804f0876128c262856b05a6068c2af404f9fc2136a01fc4c1000900f636686cb007a1b240028225087500f601e8023002a001400c80570e7200fc6e4823701d21a1c6bc8de1038a0ae4261826f1b7e07b40a38d4e807f00fc262808d0d0e037c0278151046e3522027c1bb0d961b2404286cd016e164c231851300ba1b3c06c8ea11b2e0ae4261815f009e253c15082e881bf1a1c01f808508c6131404681bb01ce132c2c9805d0296036475082b9098607b40278d6b1bf6065c0cf878f1a71036601f80d9098612ec3a28eaa81b306ec09880d90572098c71540d98376039c140408d8376039c00c8687046e397c6c384c302960a0400c8ff504c6383a02bc6c90d9a089402b808d098612ec74a8e8d1bfa199479c408d9ba602343438e94811b08dc6c9814b0376006472780e9057207b41378df680af374c0dd80191c9e01747458687097e3a5403a9277046e364c284814b155635a2011c03d002a00140468d9f004608dc75740238032396c0428015000a1b2c366846708ca3a4474e843b0962015c24b84c51a82008c702408d9bba052c0db80191cb61a1c75982b901d202140468e91007e118c1408e9d097a1d14753408d8032396c15c86cb0d9a10ec25184b11d4e06fc6a0403d802a001436586cd010a00f439c84c50876399c23184c11cd100f638586c90b4605a417740238442174a00ac70b0d921b3400a8d110046337c36486cd0a9200f46828509011a33e201ec0850a26111423540238d921b34011803d0a9e3432046cd05097e018c00c8cf5000a1b2c36684c50876339468081bb08021a1c68a80752526115c13181bc807b1b2436687e0804733e438586c90d9a057c00acd0d0b4618aa008c9b9023631da007c6cd0d9610ec3878fdf0ff50016007802300321b2c36480850022186c2eb801519ea3434674803d1a02118468285f10bee34546768ff10d021dfc66b8e9701e23ff42688d09092e0014678403d99d2343400c8cf50d961b34387843b0962125c37d82af19ae03d448684c70e863f945e880dd1fe20b3467640158d961b2401180110c36175c042801503661b2c36480230022186c2eb801516da021400886cb0d92008c30d85d7002a17c42fb803d08ce075c70d8ff124be1cd40e0403d803239647588e2502ce1a043bf8d3f1d2e03c47fe8fdf09a23a947478497000a38fa00ac08500321b2c36681d9041a0a52008c6cb0d92186c00a808d0aea003c00880230032175c06f8bbf04f637bc6e68e47070e39dc80582cd007a039c0dd82b901520364119828081bf0064131823701be37ac6e48e5f1c1e361c2618ff5024d037e02e80e901be36fc7048de51afa06ec26180750432052c47940df81be130c25d8e2b1d561a047fe8d4481bf03a406f8dc31af2071410e40df81d206ec10e8e2b1b020ae40934015801e008c00c8a5902fa1b24366854901be0b4400c86b1002a234c50883d681bf0dfc00a408d801e004401180df02a602320b0c59d0a91054e007802300321b2c36480d105a20b3426a859d0c36381472d8e271d6639042eb868120aa35043108ffd1d4d037e01180190d921b3419b900b04f60dfc1a785530b3a396c6ee8e2708aa367a046c0190d961b2404680df1c0a396c6ee861b04c6175c7138ff124be1cd45718d7081bf1b2436681d30b3a3b141ee408d80322efc739803983a60f72008cce50e721674688801103761b2c364861b0bae008c674801919ea33b4340828719ae12ec7fe8d08801f054c007802319d233f400c8cf5011a175c67281b9002233b4340828719ae03c47fe84d51a12167425d8d108023098c67c400f8022054c04685d7032a1ce42c9859d001e058400a400f80321c2c1fd86a90d62098c1b78a29028600e406f80e91f761cd439d925f0eee3fc47138dc31c2e071c00740df8032392c6e48e0f01be361a0cac6c902a61b342a78085002200f40a9808d0046006435881430b0a057c1c3817d032a39a42318e7b1c9e3a546e981b905190656385801907ee1b2401186cb0d5a1ac4366870f0d5e106421d807f094612c40d88a030c620abc2b58f7b1e520af411d83148023054c046802300321b2c3668deb1be60adc042829b1bf6118c6fb843b00fe128c2588dff1a4612e40e18d7d1aa600440a18195037236fa008d3131c0a00446df41c3803237ac15b81c317d2354a14dc0191bd603a42fb83871bca08dc6be841b029636fa11bc6c90d9a057c2a7415382a602342eb802300321b2c366808503b208dc68682959cb23a6c2318e8f087612c469f8e710d02098c7124237810a008c00c86cb0d9a083467a8cfd1a0a0adc03184611a0210ec25184b1092e342466b84b90086039414b83d903723392106c08500321b2c36486cd0e1e119c2328e8b1ca610ec2588497055e34e414b833f02860a8a0eccce91bf611947014153804602140a98ce90367380c2338b6d1bed054e04686cb010a17dc2f885d70d9a06cc0a984d1087603c40ec81d7803233d42338e4e82a7021404685d70032075c67a8e5f1c1e119c7f78e4f24be12c439a8d2b02a635720ebc08d0e1e075c3fd41d983b2119c676868119ad076670d86811a69075e0428fdf03ae386c2338cec83af175c0fa8fed24be1cd40e08d0103ae148c59f41d78d921b3463c84ef19b5070636486cd1f7614ec19a41b38032) (q (ReplayFast.packedGroup 6 0x7440028cef030212d4254831905660eb2002c0bb03a2002432389b50dae022410e81b906220014246421d8f1e12d2002c7050062008400287fe83a3107c18585270416185471180c0834f004c05584ab03a102ee32381a70176087430a841f061603042d3820b05de172210ec1610012082c01480bb0762086430a821d055e05ac0c38041051a286c14d42af875a0c140fc4237864230da10ec0c1055e1d3410e40bb8e0a02ec43e869901e906961d88319075a0f9c0b5823705ae069205dc0bb0c2a030205dc085017601040b0800905ca086420f830b0762169c2e185c5084a0b8463042e582c20ec400488f9043b087463042e18182326c10ecbbb23c60872157c2e107d20aba159cecf04de0492100c8e5043107e619381e880130be438d86470d0e00240464027852a185410c80c1004e08042d4808503f214742cb42018aea2d8417241f991ae0aca013c6150432030419180bb002a2c0c38282e50b12009c0fc80ab1dc20364199802f04023c5a199ce3d09f6144c2cb829483f31c1432384b701b207e2191cdd1064506160c280408663235c04243238c2a0864060829b007a239218fc60d01810c5667b80c181823322145c0c1051504960608124861b03044dd428981820a22170c0c105c102f606080bc8203030408040f7818203da05ac0c101690c2e0608cce860703043f542f38182215a177c0c1084d077606081dc85d303041a542e58182157a16cc0c114250b5e06089bc85a7030429542cb8182248a163c0c1123d0b060608aee857b030453542b781822b52159c0c118510abe0608bb2855b030453d42a78182213a152c0c117b50a8e0608cd485370304623429981822e9a14bc0c1192d0a560608cba851b030463c428781822e02141c0c114a50a060608b1c847703045c34237818227ba119c0c113d108a60608a30844b030451d42238182276a110c0c113c508760608a0a812303040488af5199108660608cd2841b021428e859a840f07842cc8903008107b6060802903d20bc40fe81ed1992084463c9159010907f60608aa883db030417f860d0c0107ae765808483d3030458a41e5844607a20f1c27314be0bd426a41d989be01020bdc30d05e503ee380808102f6105407d817a832b137c27086c10959037e38080df0329075e6ec804083a32f1c45941c9871e275a0e1c56b008107062248040833f0b646fc40b78c8a483c1238d0310a20b240f2406988420212027c0691ece0bc402780a1033d013e05b82f11f2a1c742de8f671ba23dd40278e93038204bc1a68491258e197402081d30f7107066e884d0833f09bc15340b79ece3dd417883930e3a16f46e88f7b08763a4c1998761033e02dc15380a109a106fe28b8084837b208c02041b9830e08a41d58843079106ce8ba91710ab642f205bc0b7036105560aa8940817324b445f892e800b001405c41a3800a3492082c0050209067e002866e832b0014313417d800a1e120b9c005058d059e0028b0482cb00142e84161800a22720afc0050b75054e0028282825f0014097414b800a160a0a3c0050f0504c600283f2824f00141a44123800a124a03bc00500ed03ee002844c81f3001444540f5800a46d2074c005237d039e002820681bf001472b40d9800a1a4205bc005054902be0028b76812700142cf408d800a1c42040c0050d8d013618c804c80b71fbc0424057910207442a18dbc809f00141bb404388ba39aa01fc537010900f62118084805b1fdc02d4023884a021200cc63d0c110056002868a802716fc017831f058205cc793400f83fa16d42db8439039100160118085002a004c00280190d961b3473b8e470572003c73484611cce00fc138843b0cee37bc24b89dd015d003e00280191c8e004c73b8085002a1b2c35486c90d9a1c3c0078e6704e209946f7800308ba1e048e3838b0c56175c73683ff01263fc425e80b70efe125c74b847d0aaa006472380150a261c2c6e685a302460a1a00ac005002a09e401e815d0059005601e80150d921b340b0403f8026001435486c9007d00560028279005a001413882791bde001402180150286099413c808502ca013c0cb805700261c2c3878e771b1639cc73382b30006373415c805f038a130c02580f903ea03ac03a81e303d61d6458c404f800a1b2c364804f0c361b3411284a880871b2c00286c904e2013c30d867704ca09e40d8870f00320abc02b80431a5d015e00c8e468087004c00c804305723fd47154043852e010c04286cb0d921b3436789dd0f4a125c07d838d010202dc797404f8bae00141388013003209e41328def1cee362c7398e470006130c0e282871b9900fe1328298807b001413c8e708027004c011c2790009005636586cd1fd5004e009800501e6203a009c00501e61a1c00c8e470d961b2404284d104e2004c30d8def1cd209942eb80030d023fc469780af0f0e3ecc7fe840108c21ed47368e71097216740ae832308ad001601f803d004600142628014807b28b401e4023807a021400286cb0d521b24366870f004634042308d050d0e11743158b7f0716131404980b6807b013c01e8d0c80471b2c36680230875013e01f8057002b021436586cd08760054027405780460214027803d8d9a005600a86c902c1008e00a80050d5e13142518050802b001436586c90d9a1abc00a80850046) (ReplayFast.packedGroup 6 0x4bc30a80a103d20a941518885035a0c641d34173842206e20a6cbb5061904c669485a2825f00a40e080a0825b327c31b40918e1a011431f80908203327c78e40a1808a07f204bc33120ed021e0b592fb030d011604b804f035605fc0c18087014208640bd8641176e147c4448044814306ac0c3829709ba05ac8d98dd10535021e0d581870142025c02781010356060c5db8705025e043406083a9004a1b14182831905123af410c8087063a05dc4594101875206ac0c382d3062607a40d58305030e05ac0808219064e46cc1058dcf0535040604b831303d20c140d5804f0e0a04bc7ae80878c822edc04382ce8143137414b40978142025c080829b052a0a5c0968a37008104b608680c109ae076414685151e75028608082950262028410c40ad852e0a2479840a1853611dc5de8296812f02b4165817f025a025c05082e704fd04b60c38101053608641988495052d0406756816b02020a5497d8296815b02b40c3814d054604b40a9c7b10cf1053600283aa815b02b410c8131825a060400283a918f60eac182866702fe07cc0fc412d85960a8c11b86410cf219fc32882d5008b011471740ad86160434060812d05361934056831b054504b630e810d08ee0c8c30e80c10616169c3d88624821b06f430a82f7043237443068245061502b600a871b176e02b40a6829d1e3104060c38eac817b06fc8f540b380421c7405981b5078e02f2059c021005202cc0f440ed8c220d32059c00b01b102be01080af06f206b40148021016607a205ec029001602f40f440af815e340a05ed1f5053102be014802103d2008417880af0016202c00591f5065a183406080bd2512068414140d9901606b2029c053065102ce005880a815f02bc01082eb05fe19cc059840b0f6102ce05982fd05fe192426840b7a2ee006c8bf40b3911e03a2057c02105e200a418581e90182295c0fe408185420d82010c61701fe184c1c9800b00423a4c68182470aba04c405b843b08ba019e81e80579dbe006c81f402180fa184c1c9800b0e3a0f84010903d0b3a11748228e1d202e40fc25f81bb00c6006c76f92b104ee09c413280012066409c0968002804303fc03f843b0726002c6b1807d07c2164c2ce816d00ca12bc82290171dbe000437d80e3037620ec033821b1f25002e005805700420074014889e804300840058029006d01de01191d4808f008c928403783d20474114402180ae0a3200ec54700f9002e0d8800b035600740b587010d5648b402381cb258e0f3432e8e330ce20c0200ec1b10e3a03c4027920f032e015c1f0859301d212cc07680b3006e00741bc84130196019c681855702860e0c0f690ef03e23d5200ec1b100ee03c402780e9096602cc010801d003e03b401488770356015c72281d50cd2072c08680af1a06049458782eb07be061c30b86f3066a02042d289ab05421712057c8770726153a03bc1ab0e3a073405780772596091a057d20f06f20b7468140778e3a0ac40d592c700ee0c34557804f036202bc076814900ae153a057c0770e3a0ac41868029009e015c080816504a2024406081e90422046c936823a80ef167403e400b82e606ac02781b114e2002c00e807701b2491c02340778362013c26280ed02e6002c3af80ae80af1c7407f80770c2a00240608057061a0db40d8836f0356144c0a988ef09fe1af459c80d903960fea02bc05711010706060818f99ee07a203bc18f110201da0c7c05700ef03fc1868077031e0dc202bc86d00ae09520c7c0ff0362346c7d981ab15a6049203bc02901fe0e44186837306f2063c5698f25180204fc0e084ff019e3d840fd80771b9615f414580c1044207a20c7c0ff07220c34014818f06d613fc38e86bd036236842598ff8848b1ec4287829a831f0de41c8827504de098c38e80ff061a0dbc27c8029031e12bc6e5857d096239d412280c0831f03fc20c818f0dca183406082010e3a03fc186836f09f200a40be88ef036209161458d8503d1063e38e8f6106ca03fc1868b6d06de00a4122818f0b9e03a20c7c6c31d4605b4186861b0c0e19c44e588ef031e06c4145424581fe13e420c8081048a173410c837791ca03021b9c71d072203fc186859d06dd0dc6014836a86df14042d1816d1f4e05221b6c02901fe0c341b5c1e9022e08a2110c117147208820fdc70103f61ee21b2c7050e0207ec34e804686c726d426a435f83b213f2198c2950aee0a5a15bc02906620adc67b82bc86ab0adc30a8353807a03021a7c03d0941070e0ec81c2869b22fc185408588d202121a5c46d01090d262238084868f112c042434588ca02121a1c46701090d062308084867f1494042433b889e021219cc51d01090cd62aa84e8808315b402043338ae20102188c48900810be62b4804085df122c02042e58b0e01020c5c18b0081061e0c3804085c31c0c0204019a026006204bcfa5012d05ee677817a829b191c0a6420584960812150c5c305410b5e809833a8163192c30a80b085670a34157ce6503590a0620c8ded01090746436830c837300a40f44181800a22f20b0c085171a0e945c483411f1502ee4ea8084811343a437e90fa80a70c241838280800b02ec00281610052009a002c00519de0f4c02982fb04fd014e0b080bb03a2001418c83ad19de060425a821d00a61d9c0448dab0316122c2f740898176))) (q (ReplayFast.packedGroup 6 0x25c0318611054649b4107821323ea04440ba87cb1902239433c83b50cc5026e01b80131ba2003400980c10536065401e8200812f00dc0978298812b0024152408f801a0c24194811703a1021e01480c1010e33dc11140878182021c151405586a60a6a028c1fd02e6030201bc013006e01440dc822900120a94029c19907d101460048063005207a401b82a5052e0c0c114834706921844025c3b5076e03041518b2d041e084c038811304b500de00480050531006600681d91dc213fa004c0190166003400c8009054e025a004c1b90032002c004860d02ed006614b80370662006414a4037801a00dc02282190096106421983768097075c006403780a2012c004860d006d014600681d909fe1064028843301822394022821880a300340ec84ff08320a6c027c4a1011e06c2026c1d900a2070a025c009063e012c14d803d0942172c04788e50416269410c404b85c2003433a8045001a076410c85a90eda082c1788f16806f030414d81fd045202541a740198672165a009c0c103fa00a40c74009802600240fe80190c2a004a00cc02901820c2c52b81e88027004c00c863d006d006600680190e023462022c1d9062201440254019808a003400c861a80970c440e14045801a0114025804d019617f2026c0450999012e05784cc808b1854060830b0b4e002415b40378c76186a006c1b9001a08a41928054801b00346e8800d009619dc022804f09990036022804d001a102c05788d305aa07b433e804a801b013401b800d0c1a012c33b87b105e500360298309009a065c02283e1052a0a340bd89291056047c04d85970b36082c0dd8657001a10641a5409ba4da014e01b8298809b013404e404b808a0a8c00480a7013600dc0dc8053055a012c11d40538372014c151804502360532029c02903d202940228379014e026c01b80528137011405380a501560e442a6809b203e07748f582d8815700a405280450722227a053c0a5025a0112052c2a31b660112050cfe30261027659680c0809b01340604091925207aa038c2df03be0fb2022c04500e208a2043c1e9028a07f2038c02900ab0a3414b81e9049a3842022c071054a0114146829b00aa001414c802903d249b4105808705aa02444e5821881233d94060864b0551021e0028299005207a4936820b059606c40d5808f014e05ac97280870432286c0c28f650182192c6d685d5083219ec310849e810f0f2c28380c080e3374402282a500ab469c0fe400f9ba20304007804d842207f2007d26d001e0a62022c0450545003e048800e808b0114026828d052a185449486a10181013614680450052013416084d9037e13c2026c61501820134936820b04223ad40fe404d8c2a03040228055025e01c4026828280e31854060871902fa0802026c6150099015602280291e5e020c1198211000a03da026d2510181012e30a80a0808b0a3430a80230181010619d8084806f021c02281ae805b45f485f855b22f1009e17280408027054c15140058026001471a8029008a07a401b802d00261c1432f8026806f00dc06c402d80260014656804518f60ea4190802d0096033c0e4864705ea16aa025cc7b195a0aec17d804d04fd00b638281231395004e016801304fe0b3c133802d002609fc1678269024a00b400982cf00960c641d68045020e089c02a4013805a012c71a8641008a023c00991e700e202ac04e821d0b560b540d24071808a00b4025801306320eb4432864105c60154087810701be25f46a6812504ba095c4e5405586320eb44328f2d0c820b8c311811912fa01c406f4013805a012c18c83ad10ca190417180130062062c080802d0c820b8c0258e35014a3c1a009c04500aa004c1c7826c80ab011418c8e3506a2190407d8623013a09d42d5404b808a00b4025802903d20acc114404d87520c841d580ad0939012e32082e300961b0c190863700aa0eac352804d015b033c04e8f9b05de2f2a02ac04b0d86190431b89b50d4a013632081a70439012e3208a1107522814068851f05a216ac13f81a70c6900b602582890059012e18c8054805b013410c81ad00520a5c02282a50452012c06081e90fea0c340168207052901560268045054a08a479683ad0752162c1d883e9015a02d2026c0290096030402281e9051a00dc0118d36809706e402584eb0c2a0602025c04504521854026821900aa0a341518337023a11cc6cd8f2f02263e5c351869f0416012c20c85b1054a0b1c18587b110fe17943c9840302510156192817f05190136192861505ae013402a4181851a00a40f4804504520a94165864b064a015418c8ba904a60ea41f583b1052a0fa4056c86d03b60c3202ac17f008a07a4114828d035a0c1c14b805504320364442836b041607bc186829b030202b426e84770b4a46cc118819d1bbd060638281d90d0621b438f417f808a07a4157822882f70cac1058281001905de94480c0825b0e440574037806e0a32059cf75016503a68b3801b22d1028640380c0812f1f940574087825e18f4007c705010e03a40de800f051a06ac0b58096810f021c05082a5017f469c15140878c2a04ba007c1ab0e0a01140978087041602fc907800f0baa10e481081bd030604b40d780e9006a2f2c1028208801f1b0c007408780521c140bb80e9035605ac0de83310ac22bfc04382c082ef) (q (ReplayFast.packedGroup 6 0x5ce11a800482e3002c14f416f8b5a00120b5c43700090566005820482a705bc002414d801607fa09dc13b00090516005822a826b002c493412f8016349a096c00b065d04a60058b8c824f002c769412580162532091c7530009047e0058f8a823b002c5ce41198016226208bc00b1711045643480048227002c790411180162eda087c00b16e5043600589b4819b0334002410799ba0012081c5470009040637c800481ff1c5400240fd8dea001207dc6f3000903de378800481db1b8400240df8dbe001206cc00b1781034e0058bba8197002c1eb40c180160f5205fc00b12c902f6005896a81771bf400240b58dfe0012059c00b164502c60058bce815f002c5e940ad8dee0012055c5450009029e2a0800480fb01f450440a5872e001204ec07d12550246005822f07ad022619c803e810f079401181ce80b309940014051800a144c37e80891d52006c873403f800a1864014800b19722f2401f91a7152900fe0028071196200fc3098cb3008b36440f184cc807f2bfc50e803f00fa04746a581bf190900fe50e803f000a184c6598617000a151407e8cb0807f002c0438f21008a014401f8cb3000a241c08b87f5049e2d54382860b058900fe01f859a80a3001430989b0807f00fc4cc8339134500fe19f803e808b002c79085d702060244022806b067600fe01f8c84808b002c0438f210bae040c0488bcd08320114335872b21fe22fc0f24045800a144c26689eb0b1e1d2402290fd00a2016419f87f5169d0246048833b0b363212048c0890009021e0028087129e026c0ed8af1006e2c3419f833b0121026e0058ab8810f00143098005010e185c5834087800a002c5868ab90136078457f8087000a169c2a286b70bd9026e2d3809b15fe00142a285c5083213ec35b8087872e021a04dc20d15e102460818088810f121c002407d8016315402a807d18c1015602a8c55000a00a45728b45010e185c1cb8c670c2631bc19d8a3914fa024405d8c24812300140058715002a11741eb86d4810f002c5dd898f067e056202ac00b000a00a4043838307022eec5728055131d021e6308c55001601f619c8b8f177501560ed8117202d01061c08004801700141c9800a804332140488c8c803b32cc0488cc08017008402080230016015400e802900e220bc7168c8c8083001438b8e1d00aa29f404d803700aa31bc52b8086804301540108c55000a008402a803700fa144c0208c6e8137185c633402180160014043807d0a2635640028617003a0244511400b800a185c002802100aa3184005807d0a2602f427b802318fd002e005801d010e0154630811d1439025e18b8ec300363aea04ac023117d023e01184f68117295c4d54085804624f200ec08f003a0084266401d800a0214002808b003a023c4f5408b800a1c5c00e81470d0a001438b83fd04be09ac20983f9059235ec0458214811f2ed40428004810f021c0148071160d00860108004810b0154042807c804300740104087800a00a4043894f003a2bfc048802900aa2b92043c00500aa01f40a18085815e152a041c7a10ab901c630b800480c72d1c2664055800a1c5c03e86fd23e2186407f84d4805b00b40d940538d1e09f2028c85b1345013e02780511eb20d0c8c640518682006c7ad404fa3163d5c1a29188809b27ac069404b9776064411c402d867a006c016403d857e0d0445240378c26001200cc33922f5004e0028cdd03263e8405c400f8c320012004c0050a8203fc38a80090dfe003c309838103fd003e00287150a8237c433a835f001b001438a8f61026100260fb800580320a54014800f006e004c004800d000a08a414c81e900960c342a18871007a0a6a025c01303d200240028299006e0dac8fa403d801e003404784d703b23c3408a8218806f004c007810d1ba20a6c14c800d001e004c09a81e90746321c20c804e8033004c0078009001a164c00c8dd1053602c414b82e10aee090200cc0090b260a5c05a820c802702540fe800f0c2a02fa007c00f002600dc19880190182171414b829506721432007c00f00a900de009800f0182003414d803d093611bc0264013806e0034009804b001e0ec402883590cbd0146006801300961c0432f404b8026049c0fe82190372003c060829b007a205a01bc0130c22004c0148037001e0d541a680c0806f00dc0098095001e030414d803d010617040284037853200a40f4831500120014007801301820af401e80ec802700240098005025e07f40438094802700a40098053006e012a029c095044a469c589404b801e03041418287007a4942009c00d03d2004c6aa830d001e0064060829705360cfc01e80848027003c04a80c1001a08a408982c705360a64151803d24da014c047819f00e2083c10983b703b211c424d400f852e004c14a8339001e00241148b8f0549004e0dc8063098a003c00982a30012001404a828f012e08a4038829709ba012c7c482988097071c0608b2d041e13742bf82c7053205c476d83b50096158c23d85fa812f002400280950452014c14c40638026003401481e90012003c00281d90532023c114400f801e06e201bc05124d9006601b80131ba20c0c308800900c6004c060871f02fa086414b829b052a207c00c4063801a00dc0098d5501360c0c06084ff08320a5c1a4834705d20024152830d0372) (ReplayFast.packedGroup 6 0x96038801901da0cdc012855d1ea609ec79f84c30572009c1ad835d1e16059c7a480eb037603241f1818904860f0a013c00f000a008405581431dea009c7a580870c3a117400c8f4b038a017c26183371e9a13342008509092e04cc3ae92771d2e279c23f8ec71ffa3d3a013c1c500be130c00c833708b610ec7a68509026649dc4f384b11d8d0096010807b001e1352010c00f0032020c01085c300521d2404f402180e2330400c8029191a243c19d8043013d006600780050042009c01b845d004a040c0558e4500e227ac4c5804d021201fc1d680c1003200e40394027804204f40188a51027e2a240028c01015a3d147228025238e27ac7b08105014e009c391807f00590096010800502ba3c92010c07100420094015803f03ce0014289859a805700140158c8d0a26266405581eb18a900ae0198021005600dc002833b006a02ac4d589591472251400784cd1c46082c22e81e3022643a201ac0050a2600d45af8077168900d6010802b004a00cc01f803518ce28e453e820d03c228340078044806b0084015833b006e0014289800f23aa1064266845d131605543399169001602b40a580388067009401080050a2600a45838ab30066253c05587e2806700fc01481e7186a2bc2015c02b006e00142898cc1136202ac6378077191d00ae012803700422d940158c8e805f008c91c402b807e079c61a402581b200142898025016202f4055807701a500960598037025602bc19d845d2111008601b80050206029c0148021113e0094002810320763fcc22e903f202e06dc0158fb304e209dc1328001001e409c819800301ca29640fa8293208d00ae01480050206117481f802b1fe5009622e8029000a040c0538021113e3fcc012903f005716748228b0f0a12253c4058954804b3ecc000827104ee0994813903302b6000a010c037000a00740a680a7004201c421d8029020603ec58789e5129e05cc08c896101f211046da8bdc804300dc22e8071006e001400e814d014e040c07f8b0f004a03d40408020804b0014081801d161e01c40078025134e02fc8d38940804b00140818029003a2c3c4a780a7004a24e40238952804b00745878037000a040c014894f014e008451c808480430014081903500d645ba00ec00502063a4a00cc0e91e910016002813b00e200dc00c801d003200dc22e8071000a04ec01f8929005e008200cc0050276003c26687490032001409d8c61004a0ce462a4025804a00dc22e917b06763152012c03718de001409d800f099a1d2400cceff004a1352002c005006e02bc00280d9067600ac00280d9006e117400c803e8057001403880ff016a1adc01580b10b4e171420c802309f6034a015c005006e02ba002c00f006604340aa80d1000a369c7fe80ff016a1adc03880cb09a200f427d86b903a6024401b8a590d6a39fc00a845d0056469c10b800b13860cec4e3400ba2fe021c8b74005801e00cc086815501fe02d435b80cb09a2028401e84fb01a2002c16680d5006e1ad400a812f08ba1c140158389066639140c580cd096600141388809006a01e401b845d234e0dd41c24005801e00cc086815509a2032c07f8015005601c40b4814f234e001201ec705095e0232019c03708ba00cc01e8063011205b404b408980c603cc007808909aa05ac35984d1006e1174019803d012e12bc0494097a2ce45341f190e68113018c01b845d00660afc452802b01a202241328c8f018e000a031c00f00c60a4404b80d113d5018e01988a500c63ddc7a280d10a59018e01b845d057e053c035403385aa19fc015c02b001e01c401b8cc718ee0254666402b805600dc085800f006e333401f8c95067200be19d917a805703fc05a86b709fa003c01b802b00522c240388cbf191e31ac0df802322e6356421d84b10362289a015c0ff016a1acc01b845d00e2003c014802b005e00cc19d83a119122bb451c85dd150a03d46134033801e00dc22e802b22f632540df8c76805f2d2c5a0833b037e45ea015c0ff04c202d2012c0f3003f00940868033003e00ac0318bcb019e00bc07680410496058c53f40d181fe168a012c02500c7018c00f80330056271407680410496043c1b3406380e2003c03180d106be003426640d1819e01c40078063012e00bc0a080d1018200cc01b82ed098e0d7c0a48d2d0232036a04bc0a50fb501ce08e88bf023d018e69e809700e6018c2664097806600dc17680f1019e0344060804f005e063404b812481b7087c4cc407380e603b406d80cb00e234f401980df05da0584027800f01ba17ca06dc07301da1ae407f80db01ce28041d740e781fe002c2d140db80e603b435c80ff01b6009404885a280e7007c073817300e606c2073c033006e0bb407f80b50082032c13c803700e234f407340dd80c603fc06e85a3039a06aa06ec6b9006e018c07f84c700660bb401580dd01ee0eb4098818681ef092435a86b9006e01c407f81071a7a032c0b0804f04e20822031c033006e0bb40388d3d13d6135406880f300c6041c0a380c101cf0584027406389aa03c401989eb024e29cc01b870d020203dc03182ab23b60c3c0af811701ce056411e415f8066007c101815f0c6605e417c411789aa29cc1164039822e008c08f400b801600e2025c00b0095004e005801282ab002c1b1400582aa00120b0c00b02c1)))) (q (q (ReplayFast.packedGroup 5 0x1ba40388037000622bc13d80ef08ba030c01540038032000c00e800700520014005810302a6009c01b803304f604d422e8039113e411a01cc029000a002c081801902a601c419b889f0586019c0008edf204e01fc0708d1d02462c3a019c01d000e00a4002800b020600640a9802701da1ba40388efb0092471c015c89f00cd001e01480050016040c00c81531f6609dc13882650006227c003401d80160074005802101fe00ac0118165083201c401b866b03ca3d5422e80b68057009c0388037005200ac6668cc7154e2a0c589402b804e00840058071006e0014081802b028a055c0198031023626c40458944806300dc019807100622a7c45f8a9a806301c401b9289191a330401880b0806700a404d8b0d147a2bc4018c2db0676453a015c0270042002c01b8005020600a4018802b22ee3d5422d917f208e01ac08d815101361d9451e4031804200142898ed50c7e0c4431a402b80e200dc01c4027801603fc01880270e6600aa013c00b006e0454335802100e200cc013803989ce0792018c0210032002c0388153000a040c014889f006210ec01ad03d0067008c05140318032002c0a98005020600a444f802100e200dc24b845d005a40fc81e806b02da3b7c2ce806502de4114587800120822b4c20282170132400a016c029000a040c00c815300e2008c42f80571f6609dc1388265000e000a015c55d01e9009e00c815301fe39e48bb80f50875008600c800b02a600a457280210032002c07f8071006e054c62a8c6718de0cec08a866b039e39e48bf80f508b6016c8bb402580aa2832010c0190016054c038803718ce29f452b8c6e801700dc005400780320cdc8198001000e409a005c00b000a008401280ad00de003c0a1845d099a262c4f5858f0ce600ac05b8031004e00b2018c0a900ba01b40028a7319fe1cd4489924d00a200c4844917d229e071403a403180320cdc00d9175210e142447e402d9f9e006c7e8402b800a02b4037802a8017001401280ad00de003c005802b84fa0232005c019001e0014010898b0ce6133424b81370b1e1174012806d00e202b4055805100ce2b8c39a87370f56496446f802b005a002c8b78fd10c3a3ff48349178805b01bc00d80271f9d00ae05484d501e23f52012c00f0ed6003c012830f09a900960128271004a09641358f3f0032000c15a8f551ea6130c19b8f0b01d606ec09c845d0075009600c800f000a0cdc01282770aba3c7c7a98f55015a097c261800300c207d4161823f17a23c2c0dd819b01c63b1c266802789660232012c019000a00840a18337004a3d548a9918722120574847904706d21d8c915835700b1) (q (ReplayFast.packedGroup 4 0x841b780128037002c01082850b45005600584fd09c60d7c007801513d63e6a00ac0050016000c7bb80010292140420c80370216003c038800d0042133400a80c3002702e475d8ec3068a1d2a006c0030016004c00685930036014c010879702e2023200dc00d0b26008417080530119004e00e800d0b26032c27d86bd0d8a076400083cf002604a419c85771ed2467400d81a3233d004e0d1804e801b004c006812c80270034642800b0a02002c00680cb16da00147bb800f0ed6087a006c0cb0056029c06884fd0aca0d7c20c80270042001401b8071001e0dbc00684b10352004a015c0a70a01009e0538b6d1f5a471a000c279000100860808000803b03f4000401984de0002005c0bb0001001e13a8000800b029400040038082000600780030032002c0388001000a054c01081030052001c00e811b000a144c01486a109e21364573401d80420064002800b00e2054c00080290206001c28986a11355001e040802300d22b42001c00b003201c40a98001087600d40104001801603fc01b800102ca19aa000c029000a002c081801902a600dc0388021004e00740198497000e000c12c825f208e40cc813802b08ba0ae4000802d00622772019c85f012a0312015c45d0962019a001c01d000e00a4002800b020600640a9802701da) (ReplayFast.packedGroup 3 0x6a00ac0090006001404a80d3002a31848d3859b03ce012c49e827309990056004801514722d12006c013001a29dc04a801b80e200144d54017800a26e2006c00900e2319c52b800900e2319c00c8007000a005400b8529001a09cc40840158012009453e827300b622fa009c009000a01c44a78b0715ca29dc3de400d813a0026004811100190026000800b06be140427e8009019e007c09080131a520342009c00f0999002600584fd09c21404038800d004200240098147087d004e010800b0b46003400584fd0d8a0d7c0108adb0261002600585010002005400480c30036002c2808419006e042c0388001000a))) (q (ReplayFast.packedGroup 2 0x2d042d38023105a2a0c59980f51491001e00b8015001a0064003800f00e2004c0088cc7147200bc004807d04e629e2008c0090026005c00a800d001e01c40088c6301ae30e2008c0090026003c00a8395001a001463b801109ed005e00a800f002d00560068019000e003c00980150012004c0388c671de6) (q (ReplayFast.packedGroup 1 0xdc0018001000d000e00280130002330400189b0800f00246374003823629dc0474001801201c40018013001600840078001001a1df400a800716b6) (ReplayFast.packedGroup 0 0x2900e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37088 : (runProg 6 (evenMask 217) (s37088,get4 s37088 0) p37088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h100 h103 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have u140 := (R Z3433 u208 208)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4019,(R Z7057 u74 74),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z5011 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5685 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z6380,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4367 u63 63) u127 127),Z7244,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5278 u107 107),Z1032,Z1032⟩,⟨Z1895,(R Z5798 u107 107),Z1895,Z1895⟩,⟨(R u116 Z2905 116),Z6580,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R Z7491 u28 28),(R u1 Z398 1)⟩,⟨Z1228,Z5403,Z1228,Z1228⟩,⟨(R (R Z2188 u74 74) u110 110),Z5998,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z629,Z4849,(R Z7755 u28 28),Z629⟩,⟨(R u84 Z1429 84),Z5540,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2423,Z6182,Z2423,Z2423⟩,⟨Z3501,(R Z6895 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4079,(R (R Z7079 u74 74) u80 80),(R u65 Z23 65)⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨Z1723,Z5714,Z1723,Z1723⟩,⟨Z2735,Z6424,Z2735,Z2735⟩⟩,⟨⟨Z287,(R (R Z4467 u63 63) u127 127),Z7275,Z287⟩,⟨Z1114,Z5308,Z1114,Z1114⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z5831 u63 63) u127 127),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z6650,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,(R (R Z4731 u63 63) u127 127),(R Z7593 u28 28),Z461⟩,⟨(R u121 Z1280 121),(R Z5431 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,(R Z6044 u80 80),Z2249,Z2249⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4887,Z7837,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5583 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2497 104),Z6224,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3610,Z6923,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R (R Z7131 u28 28) u74 74),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z5210 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1762 u100 100),(R (R Z5746 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2807 126),(R Z6482 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4551 u63 63) u127 127),Z7367,(R u7 Z313 7)⟩,⟨(R u7 Z1146 7),(R Z5357 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6718,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4778,(R (R Z7648 u28 28) u85 85),(R Z545 u107 107)⟩,⟨Z1361,Z5470,Z1361,Z1361⟩,⟨Z2280,Z6090,Z2280,Z2280⟩,⟨Z3373,Z6831,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4927,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u63 63),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2556,(R Z6296 u80 80),Z2556,Z2556⟩,⟨Z3727,(R Z6961 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4275,(R Z7194 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5252 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1820,(R (R Z5773 u63 63) u127 127),Z1820,Z1820⟩,⟨(R Z2850 u63 63),Z6532,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4610 u107 107),(R Z7437 u80 80),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5378,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),Z5964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z6740 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),(R (R Z4825 u63 63) u127 127),Z7714,(R (R Z593 u74 74) u80 80)⟩,⟨Z1386,Z5499,Z1386,Z1386⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6130 u28 28) u74 74),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3427,Z6860,Z3427,Z3427⟩⟩,⟨⟨Z774,Z4960,Z774,Z774⟩,⟨Z1606,(R Z5661 u100 100),Z1606,Z1606⟩,⟨Z2633,(R Z6346 u80 80),Z2633,Z2633⟩,⟨Z3935,Z7018,Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4030,(R Z7061 u74 74),(R u1 Z10 1)⟩,⟨(R Z859 u85 85),Z5018,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u65 Z1692 65),(R Z5693 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2693 116),Z6398,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4392,(R Z7250 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5285,Z1046,Z1046⟩,⟨Z1905,(R Z5804 u107 107),Z1905,Z1905⟩,⟨(R u116 Z2911 116),Z6600,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4686,(R Z7530 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5409,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨(R u126 Z3197 126),(R Z6782 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z641,Z4862,Z7769,Z641⟩,⟨Z1433,(R (R Z5550 u63 63) u127 127),Z1433,Z1433⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6192,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3517,Z6901,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4098,(R Z7096 u74 74),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R Z5050 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1734,(R Z5723 u107 107),Z1734,Z1734⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6440,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z291,(R (R Z4478 u100 100) u107 107),(R (R Z7295 u80 80) u85 85),Z291⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z5312 u63 63) u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z1956,(R (R Z5836 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z6664,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z499,(R Z4739 u100 100),Z7601,Z499⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5447 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z6056 u85 85),Z2253,Z2253⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z4892,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5588 u100 100),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u57 Z2512 57),Z6244,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R Z6932 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R Z7141 u74 74),(R u1 Z44 1)⟩,⟨(R u84 Z944 84),Z5219,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1768,(R Z5753 u107 107),Z1768,Z1768⟩,⟨(R u126 Z2815 126),(R Z6496 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4559,(R (R Z7399 u80 80) u85 85),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2072 104),(R (R Z5862 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6723,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z550,Z4793,(R Z7672 u85 85),Z550⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5475 u107 107),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6102 u74 74),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3382,(R Z6839 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),Z4933,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,(R (R Z5637 u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6306 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3765,Z6984,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4299,Z7204,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),Z5264,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z5779,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨Z2864,(R Z6542 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7446 u28 28) u80 80),(R u7 Z340 7)⟩,⟨Z1212,(R Z5385 u107 107),Z1212,Z1212⟩,⟨(R Z2131 u107 107),Z5974,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6747 u74 74),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z598 u74 74) u80 80),Z4836,(R Z7734 u28 28),(R (R Z598 u74 74) u80 80)⟩,⟨Z1390,(R (R Z5505 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2339,(R Z6138 u74 74),Z2339,Z2339⟩,⟨Z3445,Z6878,Z3445,Z3445⟩⟩,⟨⟨Z779,Z4977,Z779,Z779⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5665 u100 100),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2638 u52 52) u179 179),(R Z6356 u85 85),(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩,⟨Z3967,(R (R Z7038 u74 74) u80 80),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4048 u63 63) u127 127),(R (R Z7069 u74 74) u80 80),(R u1 Z15 1)⟩,⟨Z882,(R Z5025 u107 107),Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6408,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z262,(R (R Z4420 u63 63) u127 127),Z7258,Z262⟩,⟨Z1077,Z5294,Z1077,Z1077⟩,⟨(R Z1921 u103 103),(R Z5812 u107 107),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u104 Z2920 104),Z6618,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z443,Z4693,(R (R Z7568 u28 28) u85 85),Z443⟩,⟨(R u121 Z1265 121),(R (R Z5414 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u171 171),Z6018,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6787 u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z649,(R Z4869 u107 107),Z7783,Z649⟩,⟨(R u84 Z1437 84),(R (R Z5565 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6200,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3525,(R Z6907 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4118 u63 63) u127 127),(R Z7106 u74 74),(R u65 Z32 65)⟩,⟨Z907,(R (R Z5056 u63 63) u127 127),Z907,Z907⟩,⟨Z1746,Z5734,Z1746,Z1746⟩,⟨Z2766,(R (R Z6454 u28 28) u85 85),Z2766,Z2766⟩⟩,⟨⟨Z295,(R Z4498 u100 100),(R Z7299 u80 80),Z295⟩,⟨Z1129,Z5325,Z1129,Z1129⟩,⟨(R u104 Z1963 104),(R (R Z5842 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2953 121),Z6698,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z515,Z4748,Z7611,Z515⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5455 u107 107),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2257,(R Z6064 u28 28),Z2257,Z2257⟩,⟨Z3325,Z6812,Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R Z4897 u63 63) u127 127),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1553,Z5604,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R (R Z6936 u28 28) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4249 u63 63) u127 127),(R Z7149 u74 74),(R u65 Z65 65)⟩,⟨Z969,Z5227,Z969,Z969⟩,⟨Z1787,(R Z5758 u107 107),Z1787,Z1787⟩,⟨Z2825,Z6504,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4588 u63 63) u127 127),(R Z7412 u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5367,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z5870 u63 63) u127 127),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u57 Z3020 57),Z6730,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4800,(R Z7693 u28 28),Z557⟩,⟨Z1374,Z5484,Z1374,Z1374⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z6112 u74 74) u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3388,(R Z6844 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R Z4940 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,Z5643,Z1590,Z1590⟩,⟨(R u116 Z2599 116),(R Z6316 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3825,(R Z6994 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4316,Z7218,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5269,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1873,Z5784,Z1873,Z1873⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z6554 u28 28),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4633,(R Z7457 u80 80),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1219 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z5982 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3102 116),(R Z6752 u85 85),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z609,(R (R Z4840 u100 100) u107 107),(R Z7742 u28 28),Z609⟩,⟨Z1421,(R Z5509 u100 100),Z1421,Z1421⟩,⟨(R Z2346 u110 110),(R Z6158 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3469,(R Z6887 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z784,(R (R Z4990 u63 63) u127 127),Z784,Z784⟩,⟨Z1639,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1639,Z1639⟩,⟨(R u116 Z2645 116),(R Z6364 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3984,(R Z7042 u74 74),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R (R Z7073 u74 74) u80 80),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),Z5038,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6416,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z269,Z4446,Z7268,Z269⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5301,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R (R Z5822 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u104 Z2924 104),Z6632,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z453,Z4709,(R Z7588 u28 28),Z453⟩,⟨(R u121 Z1274 121),Z5427,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,(R Z6030 u74 74),Z2245,Z2245⟩,⟨(R u126 Z3304 126),Z6793,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,(R (R (R Z4875 u63 63) u107 107) u127 127),Z7799,Z653⟩,⟨Z1443,Z5577,Z1443,Z1443⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6208,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3548,(R Z6917 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4196,(R Z7122 u74 74),(R u1 Z36 1)⟩,⟨Z917,Z5204,Z917,Z917⟩,⟨Z1758,Z5740,Z1758,Z1758⟩,⟨(R Z2771 u85 85),(R Z6464 u85 85),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4519 u107 107),(R (R Z7333 u28 28) u85 85),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5351 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z540,Z4769,(R (R Z7633 u28 28) u85 85),Z540⟩,⟨Z1352,(R Z5464 u107 107),Z1352,Z1352⟩,⟨Z2261,Z6074,Z2261,Z2261⟩,⟨Z3353,(R (R Z6819 u28 28) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4902 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,Z5615,Z1558,Z1558⟩,⟨(R u121 Z2544 121),Z6272,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,(R Z6940 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4260,(R Z7157 u74 74),(R Z87 u74 74)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5246 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5765,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2831,Z6518,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R Z7420 u80 80),(R u71 Z328 71)⟩,⟨Z1191,(R Z5373 u107 107),Z1191,Z1191⟩,⟨(R u57 Z2086 57),Z5956,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z6734 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z4812 u63 63) u127 127),Z7705,(R (R Z569 u28 28) u140 140)⟩,⟨Z1379,Z5495,Z1379,Z1379⟩,⟨Z2308,(R Z6120 u74 74),Z2308,Z2308⟩,⟨Z3415,Z6849,Z3415,Z3415⟩⟩,⟨⟨Z764,Z4948,Z764,Z764⟩,⟨(R Z1602 u127 127),(R (R Z5651 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2626,(R Z6328 u80 80),Z2626,Z2626⟩,⟨Z3868,Z7005,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4340,(R Z7227 u85 85),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5274,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1885,(R (R Z5788 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z6568 u28 28),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R Z7468 u80 80),(R u1 Z389 1)⟩,⟨Z1223,Z5397,Z1223,Z1223⟩,⟨Z2164,(R Z5990 u28 28),Z2164,Z2164⟩,⟨(R u116 Z3115 116),Z6757,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z621,(R Z4845 u100 100),(R Z7748 u28 28),Z621⟩,⟨(R u84 Z1425 84),(R (R Z5523 u100 100) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2403,(R Z6174 u80 80),Z2403,Z2403⟩,⟨Z3489,(R (R Z6891 u28 28) u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5677 u100 100) u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2651,Z6372,Z2651,Z2651⟩,⟨(R Z4002 u100 100),(R Z7049 u74 74),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R (R Z7058 u28 28) u74 74),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z6386,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4368 u63 63) u127 127),Z7247,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1034,(R Z5281 u107 107),Z1034,Z1034⟩,⟨Z1897,(R Z5800 u107 107),Z1897,Z1897⟩,⟨Z2908,Z6586,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4670 u63 63) u127 127),(R Z7505 u85 85),(R u1 Z401 1)⟩,⟨Z1232,Z5404,Z1232,Z1232⟩,⟨Z2194,Z6000,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6779 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z631,Z4853,(R Z7763 u28 28),Z631⟩,⟨Z1430,(R Z5542 u107 107),Z1430,Z1430⟩,⟨(R Z2425 u63 63),Z6184,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3503,(R Z6897 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4082,(R Z7082 u74 74),(R u65 Z25 65)⟩,⟨Z899,(R (R Z5046 u63 63) u127 127),Z899,Z899⟩,⟨Z1724,Z5715,Z1724,Z1724⟩,⟨Z2738,Z6428,Z2738,Z2738⟩⟩,⟨⟨Z288,(R (R Z4468 u63 63) u127 127),Z7277,Z288⟩,⟨Z1118,(R (R Z5309 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u104 Z1951 104),Z5832,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),Z6652,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,(R (R Z4732 u63 63) u127 127),(R Z7594 u28 28),Z462⟩,⟨Z1282,(R (R Z5442 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2250,Z6046,Z2250,Z2250⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4888 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5584,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6232,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3611,Z6924,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4218 u107 107),(R (R Z7133 u28 28) u74 74),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R Z5213 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1764 u100 100),Z5748,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2809 126),(R Z6484 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4552 u63 63) u127 127),Z7370,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5358 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6719 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,Z4782,(R (R Z7651 u28 28) u85 85),Z546⟩,⟨(R (R Z1362 u28 28) u155 155),Z5471,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2281,Z6092,Z2281,Z2281⟩,⟨Z3375,Z6832,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4928 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u63 63),Z5628,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2560,(R Z6298 u80 80),Z2560,Z2560⟩,⟨Z3752,Z6963,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4283,(R Z7195 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5254 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1822,Z5776,Z1822,Z1822⟩,⟨(R Z2851 u63 63),(R Z6534 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R Z7441 u80 80),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),Z5380,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),Z5968,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6741 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z594 u74 74) u80 80),Z4828,Z7727,(R (R Z594 u74 74) u80 80)⟩,⟨Z1387,Z5500,Z1387,Z1387⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6132 u28 28) u74 74),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3428,Z6863,Z3428,Z3428⟩⟩,⟨⟨Z775,Z4964,Z775,Z775⟩,⟨Z1614,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1614,Z1614⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6348 u80 80),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨(R Z3939 u107 107),Z7019,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4036,(R Z7062 u74 74),(R u1 Z12 1)⟩,⟨Z864,Z5019,Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5694 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2694 116),Z6400,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4402,(R Z7253 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,Z5287,Z1047,Z1047⟩,⟨Z1914,(R Z5805 u107 107),Z1914,Z1914⟩,⟨Z2913,Z6602,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z428 65),Z4688,Z7531,(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5410,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨(R u126 Z3200 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,Z4863,Z7772,Z644⟩,⟨(R u84 Z1434 84),(R Z5552 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6194 u28 28),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3519,Z6903,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,(R (R Z7097 u28 28) u74 74),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),Z5052,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1736,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1736,Z1736⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6446,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z292,(R Z4482 u100 100),(R Z7296 u80 80),Z292⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5315 u100 100),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1957,(R (R Z5837 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6670,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z503,Z4741,Z7605,Z503⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5448 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2254,Z6058,Z2254,Z2254⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R Z4893 u63 63) u127 127),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5589 u100 100) u107 107),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u57 Z2515 57),(R Z6248 u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,(R Z6933 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4239,(R Z7142 u74 74),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z5220,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,(R Z5754 u107 107),Z1770,Z1770⟩,⟨(R u126 Z2816 126),Z6498,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4566,(R Z7400 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5363,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2076 104),(R (R Z5865 u63 63) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6724,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z551,Z4794,(R Z7688 u28 28),Z551⟩,⟨Z1370,(R Z5478 u107 107),Z1370,Z1370⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6104 u74 74),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3384,(R Z6840 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z4934,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,Z5639,Z1582,Z1582⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6308 u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3821,Z6989,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4308,Z7208,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5266,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1843 u40 40) u52 52) u164 164),Z5780,(R (R (R Z1843 u40 40) u52 52) u164 164),(R (R (R Z1843 u40 40) u52 52) u164 164)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6544 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4620 u63 63) u107 107) u127 127),(R (R Z7449 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5386 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z5976,Z2136,Z2136⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6749 u80 80),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,(R (R Z4837 u63 63) u127 127),(R Z7737 u28 28),Z599⟩,⟨Z1391,Z5506,Z1391,Z1391⟩,⟨(R Z2342 u110 110),(R Z6142 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3446,(R Z6884 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z780,(R (R Z4978 u63 63) u127 127),Z780,Z780⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5668 u100 100),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2640 116),Z6358,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3974,(R Z7039 u74 74),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4055,(R (R (R Z7070 u74 74) u80 80) u85 85),(R u1 Z16 1)⟩,⟨Z884,(R Z5027 u107 107),Z884,Z884⟩,⟨(R u65 Z1701 65),(R Z5698 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6410 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z265,Z4429,Z7261,Z265⟩,⟨Z1079,Z5296,Z1079,Z1079⟩,⟨Z1922,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1922,Z1922⟩,⟨(R u116 (R u104 Z2921 104) 116),Z6620,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨Z446,Z4695,(R Z7578 u28 28),Z446⟩,⟨(R u121 Z1268 121),(R (R Z5416 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6020,Z2242,Z2242⟩,⟨(R u126 Z3301 126),(R Z6789 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z650,(R Z4871 u107 107),Z7791,Z650⟩,⟨(R u84 Z1438 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,⟨Z3545,Z6909,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4119 u63 63) u127 127),(R (R Z7118 u28 28) u74 74),(R u65 Z33 65)⟩,⟨Z908,Z5197,Z908,Z908⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨(R Z2767 u85 85),(R (R Z6456 u28 28) u85 85),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z296,(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z7300 u80 80),Z296⟩,⟨(R u7 Z1132 7),(R (R Z5326 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1966 104),(R (R Z5846 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2954 121),Z6706,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z518,Z4749,Z7614,Z518⟩,⟨(R (R Z1339 u74 74) u94 94),Z5461,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2258,Z6068,Z2258,Z2258⟩,⟨Z3326,Z6814,Z3326,Z3326⟩⟩,⟨⟨Z705,Z4899,Z705,Z705⟩,⟨Z1554,Z5606,Z1554,Z1554⟩,⟨(R u121 Z2538 121),Z6264,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z6937 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4251 u63 63) u127 127),(R Z7152 u74 74),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5233,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R Z5759 u107 107),Z1788,Z1788⟩,⟨Z2826,Z6506,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),(R Z4590 u107 107),(R (R Z7413 u28 28) u80 80),(R u71 Z324 71)⟩,⟨(R Z1177 u85 85),Z5369,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5871 u63 63) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u57 Z3021 57),(R Z6731 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z559,Z4803,(R Z7696 u28 28),Z559⟩,⟨Z1375,(R (R Z5487 u63 63) u127 127),Z1375,Z1375⟩,⟨(R Z2294 u100 100),(R Z6114 u74 74),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3390,(R Z6845 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),Z4941,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,(R (R Z5646 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u116 Z2602 116),(R Z6318 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3850,(R Z6997 u28 28),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z163,Z4328,Z7220,Z163⟩,⟨(R u84 Z1013 84),Z5270,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1874,(R (R Z5785 u63 63) u127 127),Z1874,Z1874⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6558 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4634,(R Z7461 u80 80),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1220 84),Z5390,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5984 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3105 116),Z6753,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z615,(R Z4842 u100 100),(R Z7744 u28 28),Z615⟩,⟨(R u84 Z1422 84),Z5513,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2347,(R Z6160 u74 74),Z2347,Z2347⟩,⟨Z3470,(R Z6888 u74 74),Z3470,Z3470⟩⟩,⟨⟨Z811,(R Z4992 u100 100),Z811,Z811⟩,⟨Z1641,(R (R Z5673 u100 100) u107 107),Z1641,Z1641⟩,⟨(R u116 Z2646 116),Z6366,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3986,(R (R Z7043 u28 28) u74 74),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4060,(R (R Z7074 u74 74) u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),Z5040,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1714,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1714,Z1714⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6418,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z270,Z4453,Z7269,Z270⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5302 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5824,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),Z6638,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,Z4716,(R Z7589 u28 28),Z456⟩,⟨(R u121 Z1276 121),Z5428,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,(R Z6032 u74 74),Z2246,Z2246⟩,⟨(R u126 Z3305 126),(R Z6794 u85 85),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,Z4881,Z7800,Z654⟩,⟨Z1447,Z5578,Z1447,Z1447⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6212,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3550,Z6918,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4208 u100 100),(R (R Z7128 u28 28) u74 74),(R u1 Z37 1)⟩,⟨Z928,Z5206,Z928,Z928⟩,⟨(R Z1759 u100 100),Z5741,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2800 126),(R Z6468 u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4530,Z7352,(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5353 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4772 u100 100),(R Z7636 u85 85),(R Z541 u107 107)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨Z2262,Z6076,Z2262,Z2262⟩,⟨Z3355,(R Z6822 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4903 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1564,(R (R Z5616 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u121 Z2547 121),Z6284,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,(R Z6942 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z4262,(R Z7167 u74 74),Z88⟩,⟨(R u84 Z1001 84),(R Z5248 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5766,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2832,Z6522,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z330 71),(R Z4595 u107 107),(R (R Z7427 u80 80) u85 85),(R u71 Z330 71)⟩,⟨Z1197,Z5375,Z1197,Z1197⟩,⟨(R u57 Z2089 57),(R Z5958 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6735 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z580,Z4816,Z7708,Z580⟩,⟨Z1381,Z5496,Z1381,Z1381⟩,⟨Z2310,(R (R Z6124 u74 74) u85 85),Z2310,Z2310⟩,⟨Z3422,Z6852,Z3422,Z3422⟩⟩,⟨⟨Z770,Z4950,Z770,Z770⟩,⟨(R Z1603 u127 127),(R (R Z5652 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2629,(R Z6336 u80 80),Z2629,Z2629⟩,⟨Z3895,Z7006,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4344,(R (R Z7228 u28 28) u85 85),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),Z5275,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,(R Z5794 u107 107),Z1888,Z1888⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6570,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4647 u63 63) u127 127),(R Z7470 u80 80),(R u1 Z392 1)⟩,⟨Z1224,Z5399,Z1224,Z1224⟩,⟨(R Z2183 u110 110),(R Z5992 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3116,Z6760,Z3116,Z3116⟩⟩,⟨⟨Z623,(R Z4846 u100 100),(R Z7750 u28 28),Z623⟩,⟨Z1426,(R Z5526 u100 100),Z1426,Z1426⟩,⟨Z2406,(R Z6176 u80 80),Z2406,Z2406⟩,⟨Z3491,(R Z6892 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),Z5002,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5678 u100 100) u107 107),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2652,Z6374,Z2652,Z2652⟩,⟨Z4010,(R Z7050 u74 74),Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R Z7059 u74 74),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5016,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5691 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6390,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4369,(R Z7248 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5282 u107 107),Z1038,Z1038⟩,⟨Z1902,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1902,Z1902⟩,⟨(R u116 Z2909 116),Z6588,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4671 u63 63) u127 127),(R Z7522 u28 28),(R u1 Z402 1)⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6780 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z632,(R Z4859 u107 107),(R Z7765 u28 28),Z632⟩,⟨(R u84 Z1431 84),Z5545,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2427 u63 63),(R Z6188 u85 85),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3505,(R Z6898 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4083,(R Z7084 u74 74),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),Z5047,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,(R (R Z5716 u63 63) u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6434,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,(R Z4470 u100 100),Z7282,Z289⟩,⟨Z1121,Z5310,Z1121,Z1121⟩,⟨(R u104 Z1953 104),Z5833,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2947 57),Z6658,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z466,Z4734,(R Z7596 u28 28),Z466⟩,⟨Z1288,(R (R Z5445 u100 100) u107 107),Z1288,Z1288⟩,⟨Z2251,Z6048,Z2251,Z2251⟩,⟨Z3319,Z6805,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4889,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5585 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R Z6236 u80 80),Z2507,Z2507⟩,⟨Z3613,Z6925,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4220 u107 107),(R (R Z7134 u28 28) u74 74),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z5214,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R (R Z5749 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u126 Z2812 126),(R Z6492 u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4555 u107 107),Z7379,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5359 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2070 104),(R (R Z5859 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2963 121),Z6720,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R (R Z4783 u63 63) u127 127),(R Z7652 u85 85),Z547⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5472 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2284,Z6098,Z2284,Z2284⟩,⟨Z3376,Z6833,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z4931,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),(R (R Z5631 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6300 u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3754,Z6964,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4286,(R Z7198 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5256 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨Z2852,(R Z6536 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z337 7),(R Z4616 u107 107),(R (R Z7444 u28 28) u80 80),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R (R Z5381 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5970 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6744 u74 74),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z4832,Z7729,(R (R Z595 u74 74) u80 80)⟩,⟨Z1388,(R (R Z5502 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2334,(R Z6134 u74 74),Z2334,Z2334⟩,⟨Z3441,Z6865,Z3441,Z3441⟩⟩,⟨⟨Z776,(R (R Z4965 u63 63) u127 127),Z776,Z776⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z5663 u100 100) u107 107),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6350,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z3947,Z7031,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4042,(R Z7064 u74 74),(R u1 Z13 1)⟩,⟨Z869,(R (R Z5020 u63 63) u127 127),Z869,Z869⟩,⟨(R u65 Z1695 65),(R Z5695 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6404 u85 85),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4416,(R Z7254 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5288,Z1049,Z1049⟩,⟨(R Z1919 u103 103),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u104 Z2914 104),Z6606,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4691 u63 63) u127 127),Z7535,(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R (R Z5411 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u171 171),Z6014,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R u126 Z3201 126),(R Z6785 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z646,Z4866,Z7778,Z646⟩,⟨(R u84 Z1435 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6196 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3521,(R Z6905 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4108,(R Z7099 u74 74),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R (R Z5053 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,Z5730,Z1743,Z1743⟩,⟨Z2746,Z6448,Z2746,Z2746⟩⟩,⟨⟨Z293,(R Z4486 u100 100),(R (R Z7297 u28 28) u80 80),Z293⟩,⟨(R (R Z1127 u85 85) u94 94),Z5317,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z1960,Z5839,Z1960,Z1960⟩,⟨(R u121 Z2951 121),Z6672,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z509,Z4745,Z7608,Z509⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5450 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2255,Z6060,Z2255,Z2255⟩,⟨Z3323,Z6810,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4894,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5591 u100 100),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u57 Z2518 57),Z6252,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R (R Z6934 u80 80) u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4240,(R Z7145 u74 74),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R (R Z5221 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1771,(R Z5756 u107 107),Z1771,Z1771⟩,⟨(R u126 Z2818 126),Z6500,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4577,(R Z7403 u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5364 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5867 u63 63) u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6725,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z553,Z4797,(R Z7689 u28 28),Z553⟩,⟨Z1372,(R Z5479 u107 107),Z1372,Z1372⟩,⟨(R Z2291 u107 107),(R Z6108 u74 74),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3385,(R Z6841 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),Z4935,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,Z5641,Z1584,Z1584⟩,⟨(R u116 Z2589 116),(R (R Z6310 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3823,(R Z6992 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4310 u63 63) u127 127),Z7211,Z141⟩,⟨(R u84 Z1010 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),Z5781,(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨(R Z2873 u127 127),(R Z6546 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4623,(R (R Z7450 u28 28) u80 80),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R Z5387 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6750,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z602,(R Z4838 u100 100),(R Z7740 u28 28),Z602⟩,⟨Z1392,(R (R Z5507 u63 63) u127 127),Z1392,Z1392⟩,⟨(R Z2344 u110 110),(R Z6144 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3447,(R Z6885 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z782,Z4983,Z782,Z782⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5669 u100 100),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2642 116),Z6360,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3975,(R Z7040 u74 74),Z3975,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4056,(R (R Z7071 u74 74) u80 80),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),Z5031,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6412 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z267,(R Z4434 u107 107),Z7262,Z267⟩,⟨Z1082,(R (R Z5297 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1923 u103 103),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u116 Z2922 116),Z6626,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z450,Z4704,Z7580,Z450⟩,⟨(R u121 Z1270 121),(R (R Z5417 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6026,Z2243,Z2243⟩,⟨(R u126 Z3302 126),(R Z6790 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,(R Z4872 u107 107),Z7793,Z651⟩,⟨Z1439,Z5575,Z1439,Z1439⟩,⟨Z2461,Z6204,Z2461,Z2461⟩,⟨Z3546,Z6910,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4120 u63 63) u127 127),(R Z7120 u74 74),(R u65 Z34 65)⟩,⟨Z909,Z5198,Z909,Z909⟩,⟨Z1756,(R (R Z5737 u63 63) u127 127),Z1756,Z1756⟩,⟨(R Z2769 u85 85),(R Z6460 u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z297,(R (R (R Z4512 u63 63) u100 100) u127 127),(R Z7303 u80 80),Z297⟩,⟨(R u7 Z1135 7),(R Z5340 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z5848,Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6708,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R (R Z4750 u63 63) u127 127),Z7627,Z519⟩,⟨(R (R Z1340 u74 74) u94 94),Z5462,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2259,Z6070,Z2259,Z2259⟩,⟨Z3351,Z6817,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4900 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1555,(R (R Z5607 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2541 121),Z6266,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z6938 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4252 u63 63) u127 127),(R Z7154 u74 74),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R (R Z5234 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1789,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1789,Z1789⟩,⟨Z2828,Z6508,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R Z4591 u107 107),(R Z7415 u80 80),(R u71 Z325 71)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z5872 u63 63) u127 127),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u57 Z3022 57),(R Z6732 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,(R Z4804 u107 107),Z7697,Z561⟩,⟨Z1377,(R (R Z5493 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2295,(R Z6116 u74 74),Z2295,Z2295⟩,⟨Z3412,(R Z6847 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z754 u80 80),Z4946,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1600,(R (R Z5649 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2611,(R Z6320 u80 80),Z2611,Z2611⟩,⟨Z3854,(R Z7000 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4332,Z7223,(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5271,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1876,Z5786,Z1876,Z1876⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6560 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4636,(R Z7464 u80 80),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1221 84),Z5395,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5986,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3106 116),(R Z6754 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z618,(R Z4843 u100 100),(R Z7745 u28 28),Z618⟩,⟨Z1423,Z5517,Z1423,Z1423⟩,⟨Z2401,(R Z6168 u74 74),Z2401,Z2401⟩,⟨Z3471,(R (R Z6889 u74 74) u85 85),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R Z4999 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5674 u100 100) u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2647 116),Z6368,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3988,(R Z7045 u74 74),Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R (R Z7075 u74 74) u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R (R Z5041 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1717,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1717,Z1717⟩,⟨Z2719,Z6420,Z2719,Z2719⟩⟩,⟨⟨Z285,Z4454,Z7272,Z285⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5304,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z5827 u63 63) u127 127),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),Z6642,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,(R (R Z4727 u63 63) u127 127),(R Z7590 u28 28),Z459⟩,⟨(R u121 Z1277 121),Z5429,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z6036,Z2247,Z2247⟩,⟨(R u126 Z3306 126),Z6795,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,(R (R Z4882 u63 63) u127 127),Z7812,Z657⟩,⟨Z1461,(R (R Z5580 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u104 Z2485 104),Z6220,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3606,(R Z6920 u85 85),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,(R (R Z7129 u28 28) u74 74),(R u1 Z38 1)⟩,⟨Z935,(R (R Z5207 u63 63) u127 127),Z935,Z935⟩,⟨(R Z1760 u100 100),(R (R Z5742 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2803 126),(R Z6472 u85 85),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4539,(R Z7354 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5354 u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z6716 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4774,(R (R Z7644 u28 28) u85 85),(R Z543 u107 107)⟩,⟨Z1358,Z5468,Z1358,Z1358⟩,⟨Z2264,Z6080,Z2264,Z2264⟩,⟨Z3357,(R Z6823 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),Z4921,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1565,(R Z5618 u107 107),Z1565,Z1565⟩,⟨(R u121 Z2550 121),Z6292,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,(R Z6943 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4271,(R (R Z7190 u80 80) u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5249 u100 100) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5767 u63 63) u127 127),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2837,Z6524,Z2837,Z2837⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4599 u107 107),(R (R Z7434 u28 28) u80 80),(R (R u71 Z333 71) u103 103)⟩,⟨Z1198,Z5376,Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z5960 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3043 u63 63),(R Z6737 u74 74),(R Z3043 u63 63),(R Z3043 u63 63)⟩⟩,⟨⟨Z581,(R Z4817 u107 107),Z7709,Z581⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨Z2313,(R Z6126 u74 74),Z2313,Z2313⟩,⟨Z3424,Z6856,Z3424,Z3424⟩⟩,⟨⟨Z771,(R (R Z4951 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1604 u127 127),(R Z5659 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2631,(R Z6338 u80 80),Z2631,Z2631⟩,⟨Z3898,Z7009,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4356,(R Z7229 u85 85),(R Z189 u100 100)⟩,⟨Z1025,(R (R Z5276 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1893,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1893,Z1893⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6572,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4648 u63 63) u127 127),(R Z7471 u80 80),(R u1 Z395 1)⟩,⟨(R u84 Z1225 84),Z5401,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5994,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u116 Z3117 116),Z6761,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z625,(R Z4847 u100 100),(R Z7751 u28 28),Z625⟩,⟨Z1427,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1427,Z1427⟩,⟨Z2408,Z6178,Z2408,Z2408⟩,⟨Z3498,(R Z6893 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z827 1),Z5008,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2655,Z6376,Z2655,Z2655⟩,⟨Z4011,(R Z7054 u74 74),Z4011,Z4011⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R Z7060 u74 74),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5017,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6392,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4391,(R Z7249 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1044,Z1044⟩,⟨Z1903,(R Z5803 u107 107),Z1903,Z1903⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6592,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4672 u63 63) u127 127),(R Z7527 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5407 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6004,Z2198,Z2198⟩,⟨(R u126 Z3195 126),(R (R Z6781 u80 80) u85 85),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z635,Z4861,(R Z7767 u28 28),Z635⟩,⟨Z1432,Z5549,Z1432,Z1432⟩,⟨Z2431,Z6190,Z2431,Z2431⟩,⟨Z3506,(R Z6900 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4088 u107 107),(R (R Z7085 u28 28) u74 74),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z5048,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,(R Z5722 u107 107),Z1729,Z1729⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6438,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z290,(R Z4473 u100 100),(R Z7293 u80 80),Z290⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5311 u63 63) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u104 Z1954 104),(R (R Z5834 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6662,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z493,Z4738,Z7597,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5446 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2252,Z6052,Z2252,Z2252⟩,⟨Z3320,(R Z6806 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4891,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1485,(R (R Z5586 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z6240,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z6928,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R (R Z7136 u28 28) u74 74),(R u1 Z43 1)⟩,⟨Z943,Z5215,Z943,Z943⟩,⟨Z1767,(R (R Z5752 u63 63) u127 127),Z1767,Z1767⟩,⟨(R u126 Z2813 126),(R Z6494 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4556 u107 107),(R Z7398 u80 80),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5361 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2071 104),(R (R Z5861 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2964 121),(R Z6721 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z548,(R Z4787 u100 100),(R Z7656 u85 85),Z548⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5474 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2287,Z6100,Z2287,Z2287⟩,⟨Z3378,Z6835,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z4932,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,Z5634,Z1580,Z1580⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z6304 u80 80) u85 85),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3756,Z6968,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4291,(R Z7203 u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1833,(R (R Z5778 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2855,(R Z6538 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z7445 u28 28) u80 80),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R Z5384 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R Z5972 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z6745 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R Z597 u80 80),Z4835,(R Z7733 u28 28),(R Z597 u80 80)⟩,⟨Z1389,Z5504,Z1389,Z1389⟩,⟨Z2336,(R Z6136 u74 74),Z2336,Z2336⟩,⟨Z3443,Z6866,Z3443,Z3443⟩⟩,⟨⟨Z777,Z4971,Z777,Z777⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5664 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2636 u52 52) u179 179),Z6352,(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩,⟨Z3966,(R Z7037 u74 74),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4044,(R (R Z7068 u74 74) u80 80),(R u1 Z14 1)⟩,⟨Z873,(R Z5022 u107 107),Z873,Z873⟩,⟨(R u65 Z1698 65),(R Z5696 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2697 116),Z6406,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,(R (R Z4418 u63 63) u127 127),(R Z7256 u28 28),Z247⟩,⟨Z1076,(R (R Z5291 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1920 u103 103),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6614,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4692 u63 63) u127 127),Z7561,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5413,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u171 171),Z6016,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R u126 Z3204 126),(R Z6786 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,(R (R Z4867 u63 63) u127 127),Z7779,Z647⟩,⟨Z1436,Z5562,Z1436,Z1436⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6198,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3524,Z6906,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R Z7100 u74 74),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R (R Z5055 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,(R (R Z5731 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2757,(R Z6452 u85 85),Z2757,Z2757⟩⟩,⟨⟨Z294,(R Z4490 u100 100),(R Z7298 u80 80),Z294⟩,⟨(R Z1128 u94 94),Z5320,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1962 104),Z5841,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2952 121),Z6690,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,Z4746,Z7609,Z514⟩,⟨(R Z1336 u94 94),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2256,(R Z6062 u28 28),Z2256,Z2256⟩,⟨Z3324,Z6811,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4896,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1499 u85 85),(R (R (R Z5597 u63 63) u100 100) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2530,(R Z6256 u28 28),Z2530,Z2530⟩,⟨Z3645,(R Z6935 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R Z7148 u74 74),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z5222,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,(R Z5757 u107 107),Z1773,Z1773⟩,⟨Z2821,Z6502,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z320 71),Z4584,(R Z7404 u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5366,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5868 u63 63) u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6728,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z555,(R (R Z4798 u63 63) u127 127),(R Z7690 u28 28),Z555⟩,⟨Z1373,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1373,Z1373⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z6110 u74 74) u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3386,(R Z6842 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4936 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R (R Z5642 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u116 Z2598 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3824,(R Z6993 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4311 u63 63) u127 127),(R Z7217 u28 28),Z152⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5268 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,(R (R Z5782 u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2874 u103 103),(R Z6548 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u71 Z363 71),Z4632,(R (R Z7452 u28 28) u80 80),(R u71 Z363 71)⟩,⟨Z1217,(R Z5388 u107 107),Z1217,Z1217⟩,⟨Z2151,Z5980,Z2151,Z2151⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6751,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z605,(R Z4839 u100 100),(R Z7741 u28 28),Z605⟩,⟨Z1393,(R (R Z5508 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2345 u110 110),(R Z6148 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3449,(R (R Z6886 u74 74) u80 80),Z3449,Z3449⟩⟩,⟨⟨Z783,Z4989,Z783,Z783⟩,⟨Z1637,(R Z5670 u100 100),Z1637,Z1637⟩,⟨(R u116 Z2644 116),(R Z6362 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3976,(R (R Z7041 u74 74) u85 85),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4058,(R (R (R Z7072 u28 28) u74 74) u80 80),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z5035 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,(R Z5703 u100 100),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6414,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z268,Z4437,Z7265,Z268⟩,⟨Z1088,Z5299,Z1088,Z1088⟩,⟨Z1924,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1924,Z1924⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6628,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z452,(R (R Z4707 u63 63) u127 127),Z7587,Z452⟩,⟨(R u121 Z1271 121),Z5418,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,Z6028,Z2244,Z2244⟩,⟨(R u126 Z3303 126),(R Z6792 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R Z4874 u107 107),Z7795,Z652⟩,⟨(R u84 Z1440 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6206,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3547,Z6913,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z4192,(R Z7121 u74 74),Z35⟩,⟨Z915,Z5202,Z915,Z915⟩,⟨Z1757,Z5739,Z1757,Z1757⟩,⟨(R Z2770 u85 85),(R Z6462 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z298,Z4514,(R Z7322 u28 28),Z298⟩,⟨(R u7 Z1137 7),Z5350,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),(R (R Z5849 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2956 121),(R Z6713 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z525,Z4768,Z7629,Z525⟩,⟨Z1341,(R (R Z5463 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2260,Z6072,Z2260,Z2260⟩,⟨Z3352,(R Z6818 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),Z4901,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1556,(R Z5608 u107 107),Z1556,Z1556⟩,⟨(R u121 Z2542 121),Z6268,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z6939 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4256,(R Z7155 u74 74),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z5245,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,Z5763,Z1791,Z1791⟩,⟨Z2829,Z6512,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z327 71),(R Z4592 u107 107),(R Z7416 u80 80),(R u71 Z327 71)⟩,⟨Z1184,(R (R Z5372 u63 63) u127 127),Z1184,Z1184⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R (R Z6733 u74 74) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,Z4811,Z7701,Z564⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨Z2306,(R Z6118 u74 74),Z2306,Z2306⟩,⟨Z3413,Z6848,Z3413,Z3413⟩⟩,⟨⟨Z759,Z4947,Z759,Z759⟩,⟨(R Z1601 u127 127),Z5650,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2613,(R Z6324 u80 80),Z2613,Z2613⟩,⟨Z3866,Z7001,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4336 u107 107),Z7226,(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5273,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1879,(R (R Z5787 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2878,(R Z6566 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4642,(R Z7465 u80 80),Z387⟩,⟨Z1222,(R (R Z5396 u63 63) u127 127),Z1222,Z1222⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5988,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3114 116),Z6756,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z620,(R Z4844 u100 100),(R Z7747 u28 28),Z620⟩,⟨Z1424,(R (R Z5520 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2402,Z6172,Z2402,Z2402⟩,⟨Z3472,(R Z6890 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R Z5000 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1654 u94 94),(R (R Z5676 u100 100) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2649 116),Z6370,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3996,(R Z7046 u74 74),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R (R Z7078 u74 74) u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z5043,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1718,Z5713,Z1718,Z1718⟩,⟨Z2732,Z6422,Z2732,Z2732⟩⟩,⟨⟨Z286,(R (R Z4465 u63 63) u127 127),Z7274,Z286⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5306 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5828,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z6644,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,(R (R Z4729 u63 63) u127 127),(R Z7591 u28 28),Z460⟩,⟨(R u121 Z1279 121),(R (R Z5430 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6040,Z2248,Z2248⟩,⟨(R Z3315 u127 127),(R Z6796 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z663,Z4886,Z7827,Z663⟩,⟨Z1464,Z5582,Z1464,Z1464⟩,⟨(R u104 Z2488 104),Z6222,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3609,(R Z6922 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4213,(R (R Z7130 u28 28) u74 74),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5209,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1761 u100 100),Z5743,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2806 126),(R Z6478 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4548,(R Z7355 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R Z5356 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5854,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6717,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4775 u107 107),(R (R Z7645 u28 28) u85 85),(R Z544 u107 107)⟩,⟨Z1359,Z5469,Z1359,Z1359⟩,⟨Z2266,Z6086,Z2266,Z2266⟩,⟨Z3372,(R Z6829 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4926,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R Z5623 u107 107),Z1574,Z1574⟩,⟨(R u121 Z2551 121),(R Z6294 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3725,Z6952,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4274,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5251 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5772,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2848,Z6530,Z2848,Z2848⟩⟩,⟨⟨Z334,(R Z4602 u107 107),(R Z7436 u80 80),Z334⟩,⟨Z1202,Z5377,Z1202,Z1202⟩,⟨(R u121 Z2115 121),Z5962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R (R Z6738 u28 28) u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z582,Z4824,Z7712,Z582⟩,⟨Z1385,(R (R Z5498 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6128 u74 74),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3425,Z6857,Z3425,Z3425⟩⟩,⟨⟨Z772,(R Z4957 u107 107),Z772,Z772⟩,⟨(R Z1605 u127 127),(R Z5660 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2632,(R Z6340 u80 80),Z2632,Z2632⟩,⟨Z3931,Z7016,Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z194,Z4364,Z7241,Z194⟩,⟨Z1027,(R Z5277 u107 107),Z1027,Z1027⟩,⟨Z1894,(R Z5796 u107 107),Z1894,Z1894⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z6576,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z396 1),Z4654,(R Z7473 u80 80),(R u1 Z396 1)⟩,⟨(R u84 Z1226 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5996,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3120,(R Z6764 u80 80),Z3120,Z3120⟩⟩,⟨⟨Z628,(R (R (R Z4848 u63 63) u100 100) u127 127),(R Z7753 u28 28),Z628⟩,⟨(R u84 Z1428 84),Z5538,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2412,Z6180,Z2412,Z2412⟩,⟨Z3500,(R Z6894 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5684 u100 100),Z1659,Z1659⟩,⟨Z2656,Z6378,Z2656,Z2656⟩,⟨(R Z4014 u107 107),(R (R Z7056 u74 74) u85 85),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37088 ok37088)
