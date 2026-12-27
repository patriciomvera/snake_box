import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117657945825366) (lf 6272613637970259607564) (lf 155653)) (node (lf 15369347237) (lf 864790088797028380) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385855918090) (lf 1026926274868150330) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1130488178260787212) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155211) (lf 116557292929082) (lf 1071938082557329428) (lf 1155211)) (node (lf 103915460010125) (lf 1026938369496236060) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 112163071557696) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105565) (lf 16845586458) (lf 2105565) (lf 2105565))) (node (node (lf 10182981046450943836164) (lf 15436144742) (lf 855771896036704288) (lf 10182981046450943836164)) (node (lf 12282405017) (lf 7822239241346715402292) (lf 12282405017) (lf 12282405017)) (node (lf 122610245001371) (lf 954875279644983372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 1103512761730449446) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 918839887301017664) (lf 1044939574134636606) (lf 2214846487)) (node (lf 15235326147) (lf 136351522422836) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 123159932829786) (lf 15369789603) (lf 15369789603)) (node (lf 3178841) (lf 1103503968455868496) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 109960223064092) (lf 855760900920426508) (lf 1597575)) (node (lf 15503646887) (lf 1026920777309929500) (lf 15503646887) (lf 15503646887)) (node (lf 5167996941) (lf 112157300195386) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 1130517865075179532) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 1035933476740448320) (lf 8191210135125922136086) (lf 647199)) (node (lf 8781505959783715651750) (lf 125352782102556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 981890280339488832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 16442982432) (lf 3195139) (lf 3195139))) (node (node (lf 1252047977422446610) (lf 109961363914780) (lf 93469494558756) (lf 1252047977422446610)) (node (lf 34638576050203) (lf 7379562419573154644020) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 112158642618444) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 1130511270421233712) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 109961364193352) (lf 127558247841886) (lf 12819095703)) (node (lf 125907840311491) (lf 7527136373262611120182) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099005867797004452) (lf 15033253984) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391845) (lf 81372987424776) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483200005) (lf 819749699241558060) (lf 6051225691885624573972) (lf 2483200005)) (node (lf 1908913) (lf 963875879145439260) (lf 1908913) (lf 1908913)) (node (lf 5436465227) (lf 119853881704506) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 134700107235348) (lf 2007221) (lf 2007221))) (node (node (lf 7600842271574581133446) (lf 1117004866834595916) (lf 6272631660065350516762) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 11543199788) (lf 3557187603) (lf 3557187603)) (node (lf 65427317923927) (lf 12885934144) (lf 65427317923927) (lf 65427317923927)) (node (lf 3293449) (lf 1103486373316771876) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929289) (lf 819754098428919860) (lf 11140792358) (lf 88520954929289)) (node (lf 69823216705591) (lf 7896125296833490157620) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099679) (lf 123159530176596) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522871) (lf 1103496270666399806) (lf 3522871) (lf 3522871))) (node (node (lf 864779649745617040) (lf 1117009266021957716) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670172895966150788) (lf 954863183674900534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 16643981418) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 765686709349597192) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 98965107228724) (lf 7010555462912068419604) (lf 1368199)) (node (lf 26941055131685) (lf 954875276826345500) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252525640) (lf 136347495776314) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577650871) (lf 1130514567211335702) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 117656804900950) (lf 111061009776666) (lf 3422740499)) (node (lf 99517816152213) (lf 963864885371519020) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 963880279876485192) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 1103486373450989606) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 900819991233364022) (lf 122057602613296) (lf 85232590957989897410068490)) (node (lf 12953575613) (lf 8412697181293080428596) (lf 12953575613) (lf 12953575613)) (node (lf 141302345490641) (lf 8412724221582542372950) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 16846028880) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 1117015863091724384) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 125356540198966) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960547) (lf 1103486371437723656) (lf 7449960547) (lf 7449960547)) (node (lf 112159246352395) (lf 909801897425715208) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 286731) (lf 125354527219812) (lf 7010501415318493364236) (lf 286731)) (node (lf 125906229502117) (lf 981883680853491740) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 1116998268757737530) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902830) (lf 1130493675819008012) (lf 16040902830) (lf 16040902830))) (node (node (lf 1155085) (lf 9329000506) (lf 693636811892932630) (lf 1155085)) (node (lf 846771849111306380) (lf 14630469660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107619411) (lf 8043735284817523802176) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 1130531060154433562) (lf 1810621) (lf 1810621))) (node (node (lf 117108257235077) (lf 136348770959466) (lf 882793493800976416) (lf 117108257235077)) (node (lf 1499289) (lf 100067638165556) (lf 1499289) (lf 1499289)) (node (lf 9224362949183415074970) (lf 8412724216084984234060) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178789) (lf 1130507971483648042) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 1026926278358106176) (lf 13154058308) (lf 4228112411)) (node (lf 1613893) (lf 900819985864540214) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1026940570264436826) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 1130534362313244752) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 117656804573212) (lf 9395961868) (lf 1335443)) (node (lf 1368229) (lf 100064014286876) (lf 1368229) (lf 1368229)) (node (lf 114912724082829) (lf 963886874261880890) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1130534357749841932) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 105562176995392) (lf 111060741341206) (lf 1302673)) (node (lf 20401496108) (lf 136347495776284) (lf 20401496108) (lf 20401496108)) (node (lf 1531272257522516036) (lf 9150593972437638709312) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260675) (lf 134700912541728) (lf 3260675) (lf 3260675))) (node (node (lf 118208171548823) (lf 123155503644700) (lf 104464611000356) (lf 118208171548823)) (node (lf 1414164371814563866) (lf 8265006135112823734324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451407) (lf 8265105231896812109908) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 1103496269726875696) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 954875281389813836) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 8412580088802280210486) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616163) (lf 15033417824) (lf 61029942616163) (lf 61029942616163)) (node (lf 3178861) (lf 7010456377123196321800) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10000343173) (lf 11543863340) (lf 84672327663636) (lf 10000343173)) (node (lf 58827831877675) (lf 1035933474257109020) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 123152416636986) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 1130488178931875862) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 981901276059746388) (lf 91269800181786) (lf 14026940557)) (node (lf 12282405043) (lf 7527172396562072010796) (lf 12282405043) (lf 12282405043)) (node (lf 135254830145746) (lf 918844282260521032) (lf 135254830145746) (lf 135254830145746)) (node (lf 3244301) (lf 16845668388) (lf 3244301) (lf 3244301))) (node (node (lf 10805780629) (lf 918833290231250996) (lf 7010555475006696325162) (lf 10805780629)) (node (lf 11732696719620923899934) (lf 9150503893848021368884) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1008928926440472734) (lf 9150611997831264501844) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506491) (lf 1103509464806129726) (lf 3506491) (lf 3506491))) (node (node (lf 8265006124671624741008) (lf 14362542166) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729796874309) (lf 8412679167994082541622) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 1130480481410842632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 855758701897170952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 145140366778372) (lf 918834388602028086) (lf 855765298966937620) (lf 145140366778372)) (node (lf 3020251173) (lf 112157300195356) (lf 3020251173) (lf 3020251173)) (node (lf 114912858317001) (lf 136347898544186) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161192) (lf 1103509462121775126) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 119855828156506) (lf 1044919782925336602) (lf 14161191059)) (node (lf 1499191) (lf 1008900881645305900) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173128) (lf 8486529204579442917448) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3293463) (lf 16443031590) (lf 3293463) (lf 3293463))) (node (node (lf 119857170497674) (lf 100065759543350) (lf 107764890763326) (lf 119857170497674)) (node (lf 12953559217) (lf 981883683269722164) (lf 12953559217) (lf 12953559217)) (node (lf 141302345375905) (lf 125358687682646) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195211) (lf 16846143582) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 15436284006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362699776136) (lf 1035927978309894198) (lf 114362699776136) (lf 114362699776136)) (node (lf 7181262891) (lf 16845438984) (lf 7181262891) (lf 7181262891)) (node (lf 10201686044) (lf 5534689831825006821388) (lf 10201686044) (lf 10201686044))))) (node (node (node (node (lf 9518817198302440800260) (lf 136349643497592) (lf 6494019602851450667020) (lf 9518817198302440800260)) (node (lf 161631833481250) (lf 1116991671687872540) (lf 161631833481250) (lf 161631833481250)) (node (lf 981896882577490058) (lf 1026930672914726970) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974931) (lf 1130496974353940492) (lf 974931) (lf 974931))) (node (node (lf 9887797121270128132100) (lf 8456192011) (lf 90170020102166) (lf 9887797121270128132100)) (node (lf 12819243183) (lf 1035951066443415580) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 9150539929242110165056) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 1103473178908606496) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954846693886673028) (lf 16644137080) (lf 122056528871456) (lf 954846693886673028)) (node (lf 1482905) (lf 900818886352912436) (lf 1482905) (lf 1482905)) (node (lf 15101305045) (lf 1008918475173527628) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 1130517867088445482) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 1116998270905679936) (lf 13556711498) (lf 6375858207)) (node (lf 55531042086981) (lf 981884780365168694) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 14630764634) (lf 7047258149) (lf 7047258149)) (node (lf 3277151) (lf 1130531064717836382) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 125353386082332) (lf 1044912086343942156) (lf 1089541)) (node (lf 1368201) (lf 116553870163996) (lf 1368201) (lf 1368201)) (node (lf 121510062301325) (lf 1117009263874179130) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 1103472078591655956) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 127553416003606) (lf 1433739)) (node (lf 11879702701) (lf 98967589650476) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1026926276613275712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 1130531060557086752) (lf 3449251) (lf 3449251))) (node (node (lf 6715326495144419672198) (lf 1245212) (lf 127554355527716) (lf 6715326495144419672198)) (node (lf 105565801316524) (lf 864790092957876276) (lf 105565801316524) (lf 105565801316524)) (node (lf 105785658228184424664121374) (lf 963886876946251860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375413) (lf 1130525564072607792) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 13691453516) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 9150449851752004452406) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238713586335782) (lf 125352782151780) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3482023) (lf 7674566185375712411656) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 864790093561856052) (lf 87970862596116) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 105561572507676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040730831) (lf 125351439925306) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 1103473178237517846) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 14228185172) (lf 93468823470106) (lf 11879587985)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 135254830145686) (lf 8412670170690432434248) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211535) (lf 1130525563267301412) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1008905282778824756) (lf 127554758180906) (lf 1269787)) (node (lf 105565935485086) (lf 8412670159695316156468) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018337) (lf 14227947604) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 16443277380) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 119856968843354) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 9150566945342316298294) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257893) (lf 1103469878763061256) (lf 15638257893) (lf 15638257893)) (node (lf 3383707) (lf 107761266884616) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490069641) (lf 1026920779659116598) (lf 882786896731209748) (lf 13490069641)) (node (lf 103915728511147) (lf 963886874261880860) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724066449) (lf 8265042170506912530496) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130793) (lf 1130491477735243802) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161240211) (lf 123154363039840) (lf 738678305724858400) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 126455380754476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 13422641224) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 1103496269055787046) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 109961363914810) (lf 12751405118) (lf 15944730714125)) (node (lf 17248559281) (lf 9150593965840568942644) (lf 17248559281) (lf 17248559281)) (node (lf 9445746397716005126304) (lf 126458199326806) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244369) (lf 16846274670) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275589) (lf 1245310) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044949476249731208) (lf 136351656640566) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 876621) (lf 137997836812296) (lf 876621) (lf 876621)) (node (lf 100065759780918) (lf 81373255860236) (lf 100065759780918) (lf 100065759780918))))) (node (node (node (node (lf 1335429) (lf 100064618266652) (lf 7010555458514021908492) (lf 1335429)) (node (lf 12282290339) (lf 900819985864507420) (lf 12282290339) (lf 12282290339)) (node (lf 5436448843) (lf 981896874993221690) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 1103489670241091596) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 774698310208405636) (lf 954868683447631936) (lf 96767089967126) (lf 774698310208405636)) (node (lf 16040452267) (lf 1035953265466703900) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 8265123235300205346880) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 1130500274231050272) (lf 17248821441) (lf 17248821441))) (node (node (lf 954862087250813060) (lf 98966247473180) (lf 8560226086891635212320) (lf 954862087250813060)) (node (lf 2040001) (lf 1008905279020417076) (lf 2040001) (lf 2040001)) (node (lf 53332690034775) (lf 1035940071595622476) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 1130531061228175402) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 963880281621315656) (lf 127557308317776) (lf 14966595743)) (node (lf 112713432342723) (lf 100062672142390) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108474425541) (lf 9150612004428334268512) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440993) (lf 6272523563778688778248) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 136348502523932) (lf 7010438369321756573716) (lf 4630585349)) (node (lf 11879620745) (lf 8456192028) (lf 11879620745) (lf 11879620745)) (node (lf 990906280989769868) (lf 14362001466) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056518695862450) (lf 1130500273425743892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 109960223506504) (lf 6272613645666841002010) (lf 1695879)) (node (lf 1466419) (lf 864785690750566444) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 12885770304) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 1103475378200330276) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551422750854) (lf 1026915283241828396) (lf 792724799788285990) (lf 7896026205551422750854)) (node (lf 69823350956091) (lf 8265042163909842763828) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 981901275455766612) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 1103489673596534846) (lf 3522869) (lf 3522869))) (node (node (lf 1297089473536073758) (lf 981901277200597076) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 8412670172896167502018) (lf 112162400469046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071984270166999206) (lf 15435907174) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3252619) (lf 738665111585325064) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 12080701492) (lf 6272640663966070390804) (lf 13221798021)) (node (lf 95669055742090) (lf 1008916274136809500) (lf 95669055742090) (lf 95669055742090)) (node (lf 1712209) (lf 15435874362) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 1130500273559961622) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 7453340374375221149722) (lf 1204243)) (node (lf 169328347856932) (lf 918828890439909420) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882133) (lf 8265105225299742343240) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 1130534359360454692) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 1116991673835913268) (lf 855780692129726512) (lf 50031738740763)) (node (lf 35738356162593) (lf 954862085505450036) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 1117009264277127252) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440961) (lf 1103509465208782916) (lf 3440961) (lf 3440961))) (node (node (lf 6644097059) (lf 1026943870544150624) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745161) (lf 123157516910646) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016101) (lf 1130494775062216712) (lf 16712016101) (lf 16712016101)) (node (lf 3506559) (lf 9127526408) (lf 3506559) (lf 3506559)))) (node (node (node (lf 106507) (lf 100064887291958) (lf 127553281785876) (lf 106507)) (node (lf 103915460059277) (lf 1117009263874179100) (lf 103915460059277) (lf 103915460059277)) (node (lf 8265082710607389065360) (lf 8265060184905422045248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 1130500273828397082) (lf 2105595) (lf 2105595))) (node (node (lf 46731190509573) (lf 1117018060974129252) (lf 765699903489130528) (lf 46731190509573)) (node (lf 12819292311) (lf 11543756844) (lf 12819292311) (lf 12819292311)) (node (lf 1558297154224209946) (lf 7896161338824648720460) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391773) (lf 1103503965637296166) (lf 3391773) (lf 3391773))) (node (node (lf 1279038238836817932) (lf 125354526933050) (lf 909831584239665214) (lf 1279038238836817932)) (node (lf 5033730115) (lf 9150611980239078457396) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 136353804124246) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 1103509465611436106) (lf 3424597) (lf 3424597))) (node (node (lf 15369281699) (lf 11543085084) (lf 15369281699) (lf 15369281699)) (node (lf 58829979639883) (lf 918839882200645690) (lf 58829979639883) (lf 58829979639883)) (node (lf 630829) (lf 1130534357481406472) (lf 630829) (lf 630829)) (node (lf 105563317952576) (lf 6272586616372495335436) (lf 105563317952576) (lf 105563317952576)))))) (node (node (node (node (node (lf 286725) (lf 119856969080922) (lf 7010483400919983849484) (lf 286725)) (node (lf 15369412773) (lf 900818886352863260) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 1035933474257109050) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1103469879031496716) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 117656804573242) (lf 6272586621870053474326) (lf 1269899)) (node (lf 846773498580123812) (lf 14362001436) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728595) (lf 9150503900445091135552) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 1130514567479771162) (lf 2105533) (lf 2105533))) (node (node (lf 10182981059645553156114) (lf 15435874315) (lf 8191210140623480274976) (lf 10182981059645553156114)) (node (lf 1581239) (lf 8043600170231632674868) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029675210) (lf 8265105227498765598796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211553) (lf 1130534359494672422) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 954868684320047168) (lf 1071961172301512766) (lf 4228128799)) (node (lf 14161633475) (lf 12080627764) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 9150593986731289870426) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 1130525566220091472) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204363) (lf 112159246352412) (lf 8781505939988143390732) (lf 1204363)) (node (lf 127005875298467) (lf 100062672109596) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448781) (lf 13690830906) (lf 5436448781) (lf 5436448781)) (node (lf 2007219) (lf 134699570364428) (lf 2007219) (lf 2007219))) (node (node (lf 148439304486922) (lf 105562445267008) (lf 8560145016600784257046) (lf 148439304486922)) (node (lf 1450033) (lf 15435874332) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8412724209487914467392) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 16845635616) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033116695) (lf 116558433779740) (lf 7010555471708161441828) (lf 1252047979033116695)) (node (lf 32439015923739) (lf 7527136372163099492404) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701903) (lf 136353133035596) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326251) (lf 16443113520) (lf 3326251) (lf 3326251))) (node (node (lf 14966579351) (lf 13423018056) (lf 130856782774366) (lf 14966579351)) (node (lf 125908377182403) (lf 7822284278442500816950) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 1117015860944126048) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424615) (lf 666607517547266056) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 6272586620770541846548) (lf 4630683653)) (node (lf 1908873) (lf 981890277923356700) (lf 1908873) (lf 1908873)) (node (lf 6376005711) (lf 14630469690) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 1130525562193559572) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 90170288537626) (lf 9731940489)) (node (lf 3959873587) (lf 94566456180780) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1116998269160849472) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 1130507971080994852) (lf 3326217) (lf 3326217))) (node (node (lf 10805780631) (lf 98966247522356) (lf 122056931524646) (lf 10805780631)) (node (lf 69823216705567) (lf 8265060178308352278580) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708973774) (lf 9150593983432754987092) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3359035) (lf 134702925807678) (lf 3359035) (lf 3359035))) (node (node (lf 1008894837821472912) (lf 116558434123860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172896167501956) (lf 116560447045686) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1032298) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473785) (lf 96766150443016) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 864791193073483830) (lf 792714904183635988) (lf 1122313)) (node (lf 26941055131661) (lf 963882476215304220) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076940) (lf 8456585274) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1117028512710705334) (lf 1103496267982045206) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 114359544709146) (lf 10134659219)) (node (lf 12685058197) (lf 117659287601196) (lf 12685058197) (lf 12685058197)) (node (lf 66526963769429) (lf 981894678385999944) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 1130507971215212582) (lf 3211543) (lf 3211543))) (node (node (lf 86871821664394) (lf 981884784526180406) (lf 127555160834096) (lf 86871821664394)) (node (lf 12953575601) (lf 8486484157588052852788) (lf 12953575601) (lf 12953575601)) (node (lf 123710025113761) (lf 1008923971389489238) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227973) (lf 2007128) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 123155503890528) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 9150611981338590085174) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 1130507969201946632) (lf 7449960523) (lf 7449960523)) (node (lf 123154362793995) (lf 8191291192222633558024) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 286739) (lf 10201686122) (lf 738667310608580620) (lf 286739)) (node (lf 125905692565637) (lf 1008905279020367900) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 105561572507706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040706222) (lf 1103473177566429196) (lf 16040706222) (lf 16040706222))) (node (node (lf 42334217805837) (lf 475147) (lf 8191048005539336503318) (lf 42334217805837)) (node (lf 846773498580074636) (lf 1117012562409111580) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839151171) (lf 8265096213702441074752) (lf 5839151171) (lf 5839151171)) (node (lf 1153058959936684220) (lf 1130534358689366042) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 117110136316053) (lf 9329164394) (lf 111061412429856) (lf 117110136316053)) (node (lf 2039991) (lf 9150404814656219037748) (lf 2039991) (lf 2039991)) (node (lf 15101305051) (lf 1008918473831350348) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 16845717546) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 1035933477612863552) (lf 122058944790596) (lf 6375596059)) (node (lf 46734143692867) (lf 918834384642457654) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139264549) (lf 126458467762266) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490139) (lf 134705073340504) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 119852807454731) (lf 122055186694156) (lf 1597587)) (node (lf 15637733541) (lf 105557411708956) (lf 15637733541) (lf 15637733541)) (node (lf 112713566560397) (lf 981901273039798330) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1103464382010146836) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 105561572507659) (lf 114359276273686) (lf 1433745)) (node (lf 167130062790700) (lf 16643981340) (lf 167130062790700) (lf 167130062790700)) (node (lf 1531272257522515988) (lf 1026926275271098432) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293443) (lf 1103503965234642976) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 125354526933020) (lf 855774095059959844) (lf 118209782161559)) (node (lf 1414162721943142426) (lf 864790091615698996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451359) (lf 8412679184486756958292) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260721) (lf 1130517867491098672) (lf 3260721) (lf 3260721))) (node (node (lf 35736342749213) (lf 963882480644571212) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377215173) (lf 8486367065097252634678) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482279) (lf 1117015861346893920) (lf 57731273482279) (lf 57731273482279)) (node (lf 3285391) (lf 84671522357256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 1116987274648551468) (lf 693635712381304852) (lf 11074084997)) (node (lf 10994520700901422022666) (lf 105560230330396) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449862223) (lf 15033172026) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1103469879702585366) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 981901276328181844) (lf 747682206444732442) (lf 10805715081)) (node (lf 12148170915) (lf 900814490588217388) (lf 12148170915) (lf 12148170915)) (node (lf 122060220809366) (lf 112163608428616) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260685) (lf 1130514568150859812) (lf 3260685) (lf 3260685))) (node (node (lf 10268876937) (lf 954862087250280500) (lf 792726998811541546) (lf 10268876937)) (node (lf 864796144030826654) (lf 918833288486420532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 1026937271729553492) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522875) (lf 1130531062570352702) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453030032) (lf 1117010365533585494) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 1130484879457419272) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3219847) (lf 8191210127429340741640) (lf 3219847) (lf 3219847)))) (node (node (node (lf 17717329929) (lf 963870384875814966) (lf 8191210134026410508308) (lf 17717329929)) (node (lf 26941055082509) (lf 13690830876) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 7822320312737077985344) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 1130531059885998102) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 119856096591962) (lf 8781695098869074690074) (lf 10403111059)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498068) (lf 125357748158536) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3326231) (lf 16845684774) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 12215058486) (lf 882809986475393086) (lf 981871590588432522)) (node (lf 12953559201) (lf 8412724202890844700724) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564942032) (lf 9150611998930776129622) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244363) (lf 16443572328) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 1245290) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 12214681654) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076801067) (lf 1130514566271811592) (lf 61030076801067) (lf 61030076801067)) (node (lf 94568201674796) (lf 5682263784414951669772) (lf 94568201674796) (lf 94568201674796))))) (node (node (node (node (lf 1106053) (lf 10201653374) (lf 7010528436916257636364) (lf 1106053)) (node (lf 161635054706722) (lf 98964502642716) (lf 161635054706722) (lf 161635054706722)) (node (lf 981897982089117834) (lf 109959619084346) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 1103478675124649996) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136196747268) (lf 900825487650652224) (lf 738672808166719510) (lf 81000834017453136196747268)) (node (lf 16040468655) (lf 123152416636956) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 954868682575216704) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 1130494776672829472) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954862087250813074) (lf 1106046) (lf 127554087092256) (lf 954862087250813074)) (node (lf 2039989) (lf 918833285130829876) (lf 2039989) (lf 2039989)) (node (lf 15101305037) (lf 125358016593996) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 138000118513706) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 105563317846080) (lf 127556905664586) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 1008906378532044854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 1117012562812010586) (lf 57731139018789) (lf 57731139018789)) (node (lf 3318163) (lf 1130534363252768862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 9329000476) (lf 5682272796012252938260) (lf 872488965)) (node (lf 1908903) (lf 119852807700508) (lf 1908903) (lf 1908903)) (node (lf 121509793800333) (lf 116556688949306) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1103473178103300116) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 13422878792) (lf 130851950936086) (lf 1695883)) (node (lf 12953460909) (lf 9150395803058917769260) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 126456722931776) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 1130534359092019232) (lf 3514795) (lf 3514795))) (node (node (lf 7895918115861830975622) (lf 136349643374620) (lf 130852890460196) (lf 7895918115861830975622)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 8265123246295321624660) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391797) (lf 1103509463866605616) (lf 3391797) (lf 3391797))) (node (node (lf 1297071879269629980) (lf 1117004867975446604) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 117111747289221) (lf 864791192469504054) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 136354743648356) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359091) (lf 720650713075810312) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 963869285364187188) (lf 720657310145576980) (lf 13221601413)) (node (lf 96218878664867) (lf 954873077803057180) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 15301640250) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 1130494776001740822) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 14227767307) (lf 96767358402586) (lf 14027071633)) (node (lf 819754100241744018) (lf 918828889097732140) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1108007568553951382) (lf 116561655005256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 1103509463061299236) (lf 3244303) (lf 3244303))) (node (node (lf 50029859676187) (lf 1026919681288339508) (lf 130853293113386) (lf 50029859676187)) (node (lf 864796144030826654) (lf 8486457135990288580660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 1117009263874359380) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 16845930564) (lf 3350935) (lf 3350935))) (node (node (lf 6644080675) (lf 14630977626) (lf 6644080675) (lf 6644080675)) (node (lf 57730333810761) (lf 981884782781349942) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016103) (lf 1130491476527284232) (lf 16712016103) (lf 16712016103)) (node (lf 3408255) (lf 882780299661443080) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13490135177) (lf 12214919222) (lf 114359142055956) (lf 13490135177)) (node (lf 97318390292621) (lf 981901273039798300) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 109964048269376) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018089) (lf 1130493676758532122) (lf 17249018089) (lf 17249018089))) (node (node (lf 1220629) (lf 15301927012) (lf 91270202834976) (lf 1220629)) (node (lf 11437512784544503578646) (lf 11543593004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 109959619362888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 1130517866820010022) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 112160387203130) (lf 122058542137406) (lf 18143888187405)) (node (lf 17248559265) (lf 8486529193584326639668) (lf 17248559265) (lf 17248559265)) (node (lf 1153045214564843680) (lf 9150621006130030886998) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342673) (lf 1130517869235929162) (lf 3342673) (lf 3342673))) (node (node (lf 10773132750418740527108) (lf 94561892663324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 12214845494) (lf 1663051) (lf 1663051)) (node (lf 876589) (lf 1130525561388253192) (lf 876589) (lf 876589)) (node (lf 100065759813686) (lf 666609716570521612) (lf 100065759813686) (lf 100065759813686))))) (node (node (node (node (lf 1597573) (lf 100059182235659) (lf 96766418878476) (lf 1597573)) (node (lf 15503515811) (lf 954863182198259740) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1008918473160097850) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 16442818572) (lf 2023669) (lf 2023669))) (node (node (lf 918813498284261508) (lf 963875882433953856) (lf 792716003695263766) (lf 918813498284261508)) (node (lf 12819226791) (lf 125351439925276) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8412697187890150195264) (lf 14430134419) (lf 14430134419)) (node (lf 141303889002688) (lf 1103486373048336416) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1237015) (lf 100065759117340) (lf 1044923081460219936) (lf 1237015)) (node (lf 16711688345) (lf 1026919677798334516) (lf 16711688345) (lf 16711688345)) (node (lf 53332690034767) (lf 126457528238156) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 1130534359763107882) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 981894680130830408) (lf 14898937944) (lf 10671579287)) (node (lf 117111478853827) (lf 12214288438) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108474425509) (lf 1026943868799320160) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490145) (lf 76974940848136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 136348770959388) (lf 82473304375316) (lf 1409392645)) (node (lf 1351817) (lf 900825483422728220) (lf 1351817) (lf 1351817)) (node (lf 990904631520952460) (lf 117656200593466) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 1103486372243030036) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 963882479503720524) (lf 7010483408616565243930) (lf 1433759)) (node (lf 3691421747) (lf 918828887084318764) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1116998268758081600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 1130496975964553252) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929301) (lf 94568201404460) (lf 104464745218086) (lf 88520954929301)) (node (lf 35738356211743) (lf 8412616116499787612212) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162959) (lf 8412724220483030745172) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359031) (lf 16443228222) (lf 3359031) (lf 3359031))) (node (node (lf 123705863954585) (lf 1008922874964869204) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 918834387998048310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108013067185963174) (lf 136354877866086) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375481) (lf 91268592222216) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7231862348606289805445) (lf 12080021515) (lf 6494019607249497178132) (lf 7231862348606289805445)) (node (lf 94569476931722) (lf 1026930672914726940) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750412361) (lf 1117019159478976570) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 1130507970141470742) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 1026938371845161046) (lf 855768597501820954) (lf 1543675923)) (node (lf 169328347856916) (lf 954857686116761644) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348809) (lf 963880278534307912) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178773) (lf 1130496976098770982) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 98966248079412) (lf 882802289893998640) (lf 50031738707987)) (node (lf 175926223028272) (lf 8412679166894570913844) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 8412697199984778100822) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506497) (lf 16443326538) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 1035951069798908000) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535098593321028) (lf 9150593966940080570422) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638241481) (lf 1130496974085505032) (lf 15638241481) (lf 15638241481)) (node (lf 3539327) (lf 122054918258696) (lf 3539327) (lf 3539327)))) (node (node (node (lf 221195) (lf 105562444922938) (lf 909808494495481876) (lf 221195)) (node (lf 103915728511141) (lf 116556688949276) (lf 103915728511141) (lf 103915728511141)) (node (lf 941365585509941392) (lf 8412634137495366893632) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056413) (lf 1103486372645683226) (lf 2056413) (lf 2056413))) (node (node (lf 46732801187861) (lf 125353386295396) (lf 96767761055776) (lf 46732801187861)) (node (lf 12282290327) (lf 819754092120686644) (lf 12282290327) (lf 12282290327)) (node (lf 1558295504352788506) (lf 8265096220299510841420) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 1130525563401519142) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305586188) (lf 1245242) (lf 936853182003937342) (lf 1279039888305586188)) (node (lf 6644392003) (lf 1026919679543509044) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 14362329174) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 1130531063375659082) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565667) (lf 1116987273641295900) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 954868679756480570) (lf 58829979607107) (lf 58829979607107)) (node (lf 1639368545190641708) (lf 1130484879725854732) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 109961364430920) (lf 7010456379322219577356) (lf 109961364430920) (lf 109961364430920)))))) (node (node (node (node (node (lf 548869) (lf 119856969113690) (lf 87970325725196) (lf 548869)) (node (lf 15369281669) (lf 918833285130780700) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 105560230330426) (lf 113813212455107) (lf 113813212455107)) (node (lf 1648378493627318350) (lf 1130491476795719692) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1400971) (lf 119856096297018) (lf 7010456384819777716246) (lf 1400971)) (node (lf 792728653582860428) (lf 117656200593436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 918839885556187200) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 137999044771866) (lf 2007261) (lf 2007261))) (node (node (lf 117108257235091) (lf 15436177510) (lf 8560145022098342395936) (lf 117108257235091)) (node (lf 12953510041) (lf 8264961099116549947444) (lf 12953510041) (lf 12953510041)) (node (lf 9224371956933029675162) (lf 117661435084876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 1103478677137915946) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 981890282084319296) (lf 8560289153779092930622) (lf 6375612447)) (node (lf 15235375299) (lf 1116991672091082804) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1008926171754922074) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 1103509466014089296) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 116557292929052) (lf 111060070252556) (lf 1335435)) (node (lf 8486322024707295297670) (lf 12214255644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1117004865827602490) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 1130525561656688652) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 12886007872) (lf 107762206408726) (lf 1187979)) (node (lf 167130062790700) (lf 126452293746716) (lf 167130062790700) (lf 167130062790700)) (node (lf 48933972369429) (lf 1008911876761583680) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227907) (lf 1130514567882424352) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965458) (lf 117657945423900) (lf 96768029491236) (lf 10256777044239291965458)) (node (lf 1414164371814629418) (lf 7822284277342989189172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701855) (lf 13691240524) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 16845766704) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 1117002668952191048) (lf 1071978764487606360) (lf 14966841503)) (node (lf 117111747322053) (lf 7896071254737473241142) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099005867796758692) (lf 123153758896224) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457383) (lf 82472499068936) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 6493947549655459119124) (lf 4630814725)) (node (lf 1044931881714614408) (lf 1008911876090232860) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449747535) (lf 1117012562409111610) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 1103509461987557396) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 112159246762060) (lf 738675007189975066) (lf 10805715085)) (node (lf 3959840803) (lf 864785693569187884) (lf 3959840803) (lf 3959840803)) (node (lf 12618104422856315822162) (lf 7896125307828606435400) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3178765) (lf 1103489671851704356) (lf 3178765) (lf 3178765))) (node (node (lf 10268893321) (lf 864790094702706740) (lf 127554489745446) (lf 10268893321)) (node (lf 11732417495893935570974) (lf 8412634130898297126964) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1008928926708973726) (lf 1026937270387376212) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391803) (lf 1103503967247908926) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453079192) (lf 1008923974476496982) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 16644030584) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506553) (lf 792708307113869320) (lf 3506553) (lf 3506553)))) (node (node (node (lf 17716813828) (lf 864791193341919286) (lf 104463537258516) (lf 17716813828)) (node (lf 3288703019) (lf 1008918473160097820) (lf 3288703019) (lf 3288703019)) (node (lf 1513262256791076936) (lf 16643981370) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039929) (lf 134700241453078) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 14630871130) (lf 10335485978) (lf 10403094675)) (node (lf 12148056213) (lf 9150548925446248644652) (lf 12148056213) (lf 12148056213)) (node (lf 66526426865737) (lf 1008916274808094792) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 1103489671985922086) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 1008906382290452534) (lf 909823887658270768) (lf 981871590588432522)) (node (lf 12953575585) (lf 119858847760436) (lf 12953575585) (lf 12953575585)) (node (lf 141302345490593) (lf 123159664394326) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408201) (lf 2056280) (lf 3408201) (lf 3408201))) (node (node (lf 12013887651) (lf 15302066276) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 1026920779055136822) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 1103489669972656136) (lf 7449960491) (lf 7449960491)) (node (lf 1105931) (lf 8560226073697495678984) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 548883) (lf 1245319) (lf 91268860657676) (lf 548883)) (node (lf 8412526040113556504708) (lf 1026919677798285340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 954873077803057210) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130494775330652172) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9887652997285959254020) (lf 1138746) (lf 87970996813846) (lf 9887652997285959254020)) (node (lf 11879702699) (lf 119855223881756) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 954868681233039424) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 1103472079396962336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136283269) (lf 16644104312) (lf 114359947362336) (lf 117110136283269)) (node (lf 16711606425) (lf 819754096684089396) (lf 16711606425) (lf 16711606425)) (node (lf 14832853205) (lf 123158993305676) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 1130514568553513002) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 105563317682240) (lf 127556503011396) (lf 4228112407)) (node (lf 46734412161093) (lf 954863182198292534) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 14630600794) (lf 6778806309) (lf 6778806309)) (node (lf 3539291) (lf 134705744511064) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 119856096296988) (lf 127552744914956) (lf 1597603)) (node (lf 1450151) (lf 109955995090972) (lf 1450151) (lf 1450151)) (node (lf 121510062301381) (lf 1026937269984591930) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1130488178797658132) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 105562445430848) (lf 10067050518) (lf 1695889)) (node (lf 20401618993) (lf 1032220) (lf 20401618993) (lf 20401618993)) (node (lf 1531270608053633044) (lf 125357211287616) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 1130525562998865952) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 126454038577180) (lf 114360215797796) (lf 118209782145171)) (node (lf 12953559213) (lf 105565196386356) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 117661971955796) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 134701986283568) (lf 3309873) (lf 3309873))) (node (node (lf 53328528793629) (lf 1008918476918358092) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111478853765) (lf 864791191127326774) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 126459138850916) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309935) (lf 693629115311538184) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 6272613642368306118676) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 12885426204) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448523) (lf 1117015860944044090) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 1130491477466808342) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 6494019610548032061466) (lf 11879456905)) (node (lf 12148170899) (lf 109962706092076) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 7896161336625625464904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293453) (lf 1103496268921569316) (lf 3293453) (lf 3293453))) (node (node (lf 10805780617) (lf 963869286505037876) (lf 855777393594843178) (lf 10805780617)) (node (lf 105565935550638) (lf 8043735278220454035508) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 126458065109076) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 1103512763341062206) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 117657945751638) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 963870384271835190) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598311496) (lf 1130485978969063432) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3416479) (lf 8560145008904202862600) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10268778629) (lf 981884783385329718) (lf 8781505944386189901844) (lf 10268778629)) (node (lf 3288703013) (lf 1117004865827602460) (lf 3288703013) (lf 3288703013)) (node (lf 123709085573321) (lf 7896107289032050409536) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307046488) (lf 1130534358420930582) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013723795) (lf 15033491552) (lf 90170691190816) (lf 12013723795)) (node (lf 34638307581975) (lf 125355869110316) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601495457864) (lf 9150611991234194735176) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162395) (lf 1103492970520854566) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 100065759707190) (lf 8191237178713918963774) (lf 18143888236565)) (node (lf 106115557105825) (lf 8486511179185817124916) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714698912) (lf 1026938371241181270) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293515) (lf 16846225512) (lf 3293515) (lf 3293515))) (node (node (lf 55528894275619) (lf 10201579626) (lf 55528894275619) (lf 55528894275619)) (node (lf 127556839309448) (lf 1116992771199942710) (lf 127556839309448) (lf 127556839309448)) (node (lf 61030076604459) (lf 1130517864806744072) (lf 61030076604459) (lf 61030076604459)) (node (lf 98966248153140) (lf 6272559594774731063308) (lf 98966248153140) (lf 98966248153140))))) (node (node (node (node (lf 1138821) (lf 10201686142) (lf 7453250294686092181516) (lf 1138821)) (node (lf 161635054829607) (lf 100059450884124) (lf 161635054829607) (lf 161635054829607)) (node (lf 1679437) (lf 954875276826345530) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 1130500272888872972) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 918839886160166976) (lf 91269531746326) (lf 112711552868493)) (node (lf 11745452199) (lf 15033171996) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 117660629778496) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884026638398) (lf 1130496975696117792) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7822230218758660702340) (lf 1032203) (lf 909815091565248544) (lf 7822230218758660702340)) (node (lf 16711590041) (lf 954862082686664756) (lf 16711590041) (lf 16711590041)) (node (lf 14832804045) (lf 9150611993433217990732) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 1130525563669954602) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 918844285347528776) (lf 13959364688) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 1026920777309962294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1026943867457142880) (lf 6778560549) (lf 6778560549)) (node (lf 3342687) (lf 1103512766159634536) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 1105948) (lf 5903633724897170210836) (lf 1409359877)) (node (lf 15637733513) (lf 125351036928028) (lf 15637733513) (lf 15637733513)) (node (lf 990906280989769924) (lf 981902372551442490) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 1130494775867523092) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 13422911560) (lf 909809594007109654) (lf 1302663)) (node (lf 11879686289) (lf 819749697295401004) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364932) (lf 9150620994035402981440) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3547567) (lf 1103473179177041956) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 10201579548) (lf 765703202024013862) (lf 7896026202252887867526)) (node (lf 35738356244535) (lf 7896107282434980642868) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 119860995244116) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424565) (lf 1130531061630828592) (lf 3424565) (lf 3424565))) (node (node (lf 1297089471455674396) (lf 112160387612748) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 125907840311429) (lf 109963377180726) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365787996386) (lf 15301853284) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391859) (lf 6272631650169745866760) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 1008905279020367883) (lf 6272631656766815633428) (lf 11074183301)) (node (lf 783720904639398026) (lf 963880277192015900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 1117018059967332410) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 1130496975025029142) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1117009264881107028) (lf 792718202718519322) (lf 14027202705)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 9150539933640156676168) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 1130531060825522212) (lf 3260687) (lf 3260687))) (node (node (lf 50029725442067) (lf 98966247915572) (lf 1044928579018358826) (lf 50029725442067)) (node (lf 105015575691422) (lf 116560312827956) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332287299617) (lf 136353669906516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 134703328460868) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 1117012564556841050) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 8412724203990356328502) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 1103472077786349576) (lf 15638257865) (lf 15638257865)) (node (lf 3441023) (lf 111059801817096) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7379382255801213173892) (lf 1116992772206690358) (lf 9932832788) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 1008922871206674460) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085524113) (lf 9150485886046581620800) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410315284712) (lf 1130494776270176282) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004465171) (lf 15301640203) (lf 7674593220167616217120) (lf 29139004465171)) (node (lf 12282388631) (lf 94566456573996) (lf 12282388631) (lf 12282388631)) (node (lf 1558297154224275530) (lf 136352864600136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 134701315194918) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635348) (lf 116558433779770) (lf 127556100358206) (lf 1279039888305635348)) (node (lf 9445602264933595480224) (lf 1026919678201331764) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214430625952) (lf 1035945570495938646) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375445) (lf 138002265997386) (lf 3375445) (lf 3375445))) (node (node (lf 10773348923200854310916) (lf 864785690750451740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50032947060803) (lf 1116992771602710582) (lf 50032947060803) (lf 50032947060803)) (node (lf 827469) (lf 1103509461182251016) (lf 827469) (lf 827469)) (node (lf 10201686074) (lf 82472767504396) (lf 10201686074) (lf 10201686074))))) (node (node (node (node (lf 1204359) (lf 100064886702108) (lf 792710506137124876) (lf 1204359)) (node (lf 12282355879) (lf 981884780365135900) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 1026932871938015290) (lf 5167996997) (lf 5167996997)) (node (lf 2056437) (lf 16845471756) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 981890281211904064) (lf 104463671476246) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 15301640220) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 119859653066816) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 1130507970812559392) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 10201022492) (lf 91270471270436) (lf 47832447049751)) (node (lf 2039961) (lf 12080070708) (lf 2039961) (lf 2039961)) (node (lf 69825498701915) (lf 1035940072937799756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 1130507971886301232) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 1008916277895102536) (lf 15570108504) (lf 12819095707)) (node (lf 125907571876035) (lf 1116992771199549494) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 126458870415456) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 630578720528236552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 9060728860) (lf 675621313871790100) (lf 2483134469)) (node (lf 1908901) (lf 918839882200645660) (lf 1908901) (lf 1908901)) (node (lf 990906280989720716) (lf 1008926169741606970) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007269) (lf 1130507970007253012) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 13691314252) (lf 87971265249306) (lf 1695903)) (node (lf 3959857203) (lf 981879282807029804) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653250196) (lf 105561572851776) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 1103478676735262756) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 11543969836) (lf 107763280150566) (lf 84122774184073)) (node (lf 69823350956087) (lf 109963242962996) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162911) (lf 8486511196778003169364) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408183) (lf 16845881406) (lf 3408183) (lf 3408183))) (node (node (lf 123705863905425) (lf 1026937273474383956) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412634141899923931268) (lf 8043735279319965663286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996326) (lf 15436071014) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408249) (lf 747672310840082440) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 12080734260) (lf 7010528441314304147476) (lf 1122439)) (node (lf 95668988559498) (lf 13422362652) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750395977) (lf 126452293746746) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 16442900502) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 14362402902) (lf 8191210137324945391642) (lf 1812111379)) (node (lf 1387137825643986964) (lf 116559775957036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 117661166649416) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195157) (lf 1103478676869480486) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 100065759150134) (lf 114361021104176) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 117659824472116) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401054597152) (lf 119861129461846) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522881) (lf 16845979722) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 123155503726688) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485861384) (lf 1008906380545622070) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016073) (lf 1103478674856214536) (lf 16712016073) (lf 16712016073)) (node (lf 9059926027) (lf 127552476479496) (lf 9059926027) (lf 9059926027)))) (node (node (node (lf 352267) (lf 109960491499578) (lf 936830092259754004) (lf 352267)) (node (lf 97318390243469) (lf 981902372551442460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 8486421113790339317824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 1130507970409906202) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122309) (lf 125352782102539) (lf 792721501253402656) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 116561923440716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 1103509463195516966) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 136349643374650) (lf 8191291221909447508030) (lf 1302559)) (node (lf 13624713411) (lf 126455917625396) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1117010363788755030) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 1130534361910591562) (lf 3539285) (lf 3539285))) (node (node (lf 12148121765) (lf 819754091852234780) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 963875879145439290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1130485979237498892) (lf 1957999) (lf 1957999)) (node (lf 116558434197588) (lf 84671790792716) (lf 116558434197588) (lf 116558434197588)))))) (node (node (node (node (node (lf 155659) (lf 123155503964256) (lf 720652912099065868) (lf 155659)) (node (lf 99517413499013) (lf 954862082686615580) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 12885426234) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 1103472078054785036) (lf 16040902862) (lf 16040902862))) (node (node (lf 1663115) (lf 125353654517818) (lf 84672461881366) (lf 1663115)) (node (lf 846773498580123788) (lf 1008926169741606940) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107603027) (lf 7896161332227578953792) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 1130525562596212762) (lf 2007229) (lf 2007229))) (node (node (lf 117110136283283) (lf 1138794) (lf 107762877497376) (lf 117110136283283)) (node (lf 16711688375) (lf 819754095341912116) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956933029609626) (lf 119860458373196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277089) (lf 1130500274902138922) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 1008911879848591424) (lf 114362363281476) (lf 2080595991)) (node (lf 1017928978064244931) (lf 864791188308705334) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1035953273856082082) (lf 125358956118106) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 1103512764549021776) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 116557561364508) (lf 114358605185036) (lf 1597579)) (node (lf 11879637157) (lf 1116992771199516700) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301387) (lf 112158642372666) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 1103509461450686476) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1116998269764829248) (lf 882787996242837526) (lf 1187975)) (node (lf 167130062790700) (lf 868380) (lf 167130062790700) (lf 167130062790700)) (node (lf 48933972254741) (lf 123158187999296) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 1103496268653133856) (lf 3252619) (lf 3252619))) (node (node (lf 118207768879251) (lf 119856968712220) (lf 792723700276658212) (lf 118207768879251)) (node (lf 1414164371814629402) (lf 8043645206227906461748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 1117004866230616140) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 1130514568956166192) (lf 3211569) (lf 3211569))) (node (node (lf 8191210140627843104918) (lf 109961364357192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 8043645207327418089526) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 136354475212896) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 675614716802023432) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 11543085067) (lf 7010456383720266088468) (lf 9463472261)) (node (lf 1400875) (lf 1026926274868150300) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 119855223881786) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 1130531059751780372) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 963886877550231636) (lf 6272640667264605274138) (lf 11879456909)) (node (lf 3959840787) (lf 105564659515436) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788950) (lf 8265060189303468556360) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195149) (lf 16443015204) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 900818891721736244) (lf 1044926379995103270) (lf 88520954912905)) (node (lf 11732696719620923932702) (lf 112162266251316) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1008928926708908190) (lf 125358553464916) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 1130525565012131902) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453079184) (lf 1026938372986011734) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852101) (lf 954863185017077814) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 1103458883646619656) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539321) (lf 104462731952136) (lf 3539321) (lf 3539321)))) (node (node (node (lf 145140366778372) (lf 900819990092513334) (lf 7453340371076686266388) (lf 145140366778372)) (node (lf 24741897609229) (lf 1026932871938015260) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791060552) (lf 1032250) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1693419988264484952) (lf 1130525562327777302) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 127553684439066) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 119858310889516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 1130511269750145062) (lf 3277079) (lf 3277079))) (node (node (lf 119857371897994) (lf 1035927980054724662) (lf 1044931877553242160) (lf 119857371897994)) (node (lf 106115691323553) (lf 9150566944242804670516) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 9150593984532266614870) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457353) (lf 16443490398) (lf 3457353) (lf 3457353))) (node (node (lf 15235113123) (lf 125354527146084) (lf 15235113123) (lf 15235113123)) (node (lf 127557309112516) (lf 126456051843126) (lf 127557309112516) (lf 127557309112516)) (node (lf 7181459499) (lf 16442785800) (lf 7181459499) (lf 7181459499)) (node (lf 10201653276) (lf 1044909887320686600) (lf 10201653276) (lf 10201653276))))) (node (node (node (node (lf 548899) (lf 1245195) (lf 747674509863337996) (lf 548899)) (node (lf 1368103) (lf 12080021532) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 963880277192015930) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 1103475376589717516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9887797112474035109892) (lf 136348770959418) (lf 720658409657204758) (lf 9887797112474035109892)) (node (lf 11879702695) (lf 1026943867054456860) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 116561118134336) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 1130493677161185312) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810731505810817156) (lf 16643981323) (lf 10738139168) (lf 810731505810817156)) (node (lf 1581237) (lf 864790088797077556) (lf 1581237) (lf 1581237)) (node (lf 14832853197) (lf 9150593979034708475980) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 1103496269324222506) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 12886147136) (lf 130855037943876) (lf 6375596055)) (node (lf 55531042054213) (lf 963870381587251254) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 136354072559706) (lf 7047258181) (lf 7047258181)) (node (lf 3162463) (lf 138004279394392) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7158066364012550996100) (lf 123151744991243) (lf 936825694213242892) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 112155286781980) (lf 15637815463) (lf 15637815463)) (node (lf 114912724033677) (lf 14227767354) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 1130491477332590612) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 963880280480464968) (lf 122055857782806) (lf 1302667)) (node (lf 167130062790700) (lf 136347898544156) (lf 167130062790700) (lf 167130062790700)) (node (lf 1531272257522401300) (lf 9150611986836148224064) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3416479) (lf 1103509462792863776) (lf 3416479) (lf 3416479))) (node (node (lf 118209782210711) (lf 10201415708) (lf 11006574628) (lf 118209782210711)) (node (lf 12685058221) (lf 9150449850652492824628) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 9150548947436481200212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326257) (lf 138000521166896) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293663) (lf 1026932875427872844) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907571875973) (lf 105565330604086) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012188368994) (lf 15301689444) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342703) (lf 87970057289736) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000375941) (lf 819754097288069172) (lf 7010483405318030360596) (lf 10000375941)) (node (lf 10994736881380184383498) (lf 1116998268757737500) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14966989007) (lf 123153758814266) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 1130493676490096662) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 1008922871206674443) (lf 7010528444612839030810) (lf 14026940553)) (node (lf 12282388643) (lf 8043699245025388494892) (lf 12282388643) (lf 12282388643)) (node (lf 135254360342678) (lf 8265096218100487585864) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162383) (lf 134701180977188) (lf 3162383) (lf 3162383))) (node (node (lf 720660063086346376) (lf 981883685014552628) (lf 11409227818) (lf 720660063086346376)) (node (lf 105565935550622) (lf 8265096207105371308084) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018385) (lf 9150621005030519259220) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 1130534361105285182) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 1008926173499752538) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 119858981978166) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608659657) (lf 1130488177992351752) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359103) (lf 8781505937789120135176) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13490004101) (lf 981884783653765174) (lf 107762072190996) (lf 13490004101)) (node (lf 97318390292645) (lf 112158642372636) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 8043681241621995257920) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018103) (lf 1103469879971020826) (lf 17249018103) (lf 17249018103))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 7674584212968361459744) (lf 14161207443)) (node (lf 65424633159703) (lf 9150611975841031946284) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 126457259802696) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 1130514568285077542) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 105563317338170) (lf 114361960628286) (lf 18143888236557)) (node (lf 12953460897) (lf 123157382692916) (lf 12953460897) (lf 12953460897)) (node (lf 1153045214564941984) (lf 1035945569153761366) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178833) (lf 16443621486) (lf 3178833) (lf 3178833))) (node (node (lf 55528894341157) (lf 16644243576) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557309112456) (lf 100064014712886) (lf 127557309112456) (lf 127557309112456)) (node (lf 876645) (lf 134699301928968) (lf 876645) (lf 876645)) (node (lf 98966248185908) (lf 7010429357724455305228) (lf 98966248185908) (lf 98966248185908))))) (node (node (node (node (lf 1204357) (lf 98965106622492) (lf 765688908372852748) (lf 1204357)) (node (lf 1324114369164140578) (lf 864791188308672540) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 44535388921925) (lf 963882476215304250) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 1130507969470382092) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 954868683179196480) (lf 747680007421476886) (lf 112711552835717)) (node (lf 12819226795) (lf 123153758814236) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 963875881829974080) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 1103478676466827296) (lf 17249018081) (lf 17249018081))) (node (node (lf 954862087049461892) (lf 136348502573176) (lf 936836689329520672) (lf 954862087049461892)) (node (lf 1581209) (lf 981883680853540916) (lf 1581209) (lf 1581209)) (node (lf 1826911) (lf 1026932873683042380) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1103509463463952426) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 954873082366558280) (lf 122059750096976) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 1035927976698921014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134550210374361710628) (lf 125359358771296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408225) (lf 6051162634893771505672) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 229387) (lf 6272568606372032331796) (lf 2483101701)) (node (lf 1450149) (lf 475164) (lf 1450149) (lf 1450149)) (node (lf 936861435992506508) (lf 117654858416186) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 1103478675661520916) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 1117002667811340360) (lf 1044917583902081046) (lf 1433735)) (node (lf 864788446912544912) (lf 100067101294636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364884) (lf 1035933475868033088) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 1130494776941264932) (lf 3383707) (lf 3383707))) (node (node (lf 7896026205551489900678) (lf 963864888458526764) (lf 96768163708966) (lf 7896026205551489900678)) (node (lf 35738356244511) (lf 8043681235024925491252) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 9150566961834990714964) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 1130534360165761072) (lf 3506485) (lf 3506485))) (node (node (lf 10625756967207516225564) (lf 963886878691082324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377182341) (lf 8412634131997808754742) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394278) (lf 1117018060370149476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424627) (lf 90169080578056) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221666949) (lf 1026919677798285323) (lf 738671708655091732) (lf 13221666949)) (node (lf 783720904639398026) (lf 981894675969933340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 125352782102586) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 1103478675795738646) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 981902375571374166) (lf 7231979445490303877146) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 9150503889449974857772) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 954873080621727816) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 1103512761596231716) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 12080840756) (lf 104465416306736) (lf 50031738724379)) (node (lf 1581121) (lf 9150539922645040398388) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 14228111444) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 1130525565414785092) (lf 3408193) (lf 3408193))) (node (node (lf 3422871587) (lf 119856969007194) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 8486511180285328752694) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 1130493675550572552) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473791) (lf 114358336749576) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1138699) (lf 100064618856502) (lf 122055723565076) (lf 1138699)) (node (lf 95119232770189) (lf 14227767324) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 7822338327135587500096) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056411) (lf 1130496975293464602) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122323) (lf 15301959780) (lf 747685504979615776) (lf 46732801122323)) (node (lf 12819292327) (lf 136350985551916) (lf 12819292327) (lf 12819292327)) (node (lf 1558297154224275482) (lf 13422805064) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 137999850078246) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 123155503644730) (lf 130854635290686) (lf 1279039888305635340)) (node (lf 1597507) (lf 125356405981236) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 14362165334) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 1130525565817438282) (lf 3391829) (lf 3391829))) (node (node (lf 11611185315) (lf 94565113888796) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 900825483422728250) (lf 58829979623499) (lf 58829979623499)) (node (lf 827437) (lf 1130531058946473992) (lf 827437) (lf 827437)) (node (lf 105563317919808) (lf 675616915825278988) (lf 105563317919808) (lf 105563317919808))))) (node (node (node (node (lf 1335431) (lf 105562444922908) (lf 7453340366678639755276) (lf 1335431)) (node (lf 15503581351) (lf 1008906378532012060) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 1035940071326974010) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1130514566540247052) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401546) (lf 1026926277217255488) (lf 855766398478565398) (lf 918828891648401546)) (node (lf 16040583343) (lf 1117018059967332380) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 9150566950839874437184) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 1130511269347491872) (lf 3187075) (lf 3187075))) (node (node (lf 1252030385236402194) (lf 105563317338140) (lf 7010528450110397169700) (lf 1252030385236402194)) (node (lf 1116998272919437464) (lf 98964502691892) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332690001999) (lf 13691076684) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 1103489672657010736) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 1026930676404617288) (lf 15972810840) (lf 14966579355)) (node (lf 117111747289283) (lf 100064014319670) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099005867797004484) (lf 9150621011627589025888) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539297) (lf 7010429355525432049672) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630618117) (lf 810742499986800684) (lf 5903651739295679725588) (lf 4630618117)) (node (lf 1450121) (lf 954868679756480540) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 1026940568519524410) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 16442884116) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 13691347020) (lf 720660608680460314) (lf 1695919)) (node (lf 3557187619) (lf 94565114003500) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 136352327729216) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 1130500274499485732) (lf 3260681) (lf 3260681))) (node (node (lf 10268893333) (lf 94568201568300) (lf 114360350015526) (lf 10268893333)) (node (lf 34638576148511) (lf 9150485879449511854132) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099727) (lf 1008922871877861460) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424567) (lf 1130514569895690302) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454617) (lf 14228324436) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 8412670160794827784246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1117019159881777254) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424633) (lf 93467615510536) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 1116991672695062580) (lf 765693306419363860) (lf 1237127)) (node (lf 1417261) (lf 1117002666804314140) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292552) (lf 868410) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577781943) (lf 16845553686) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 1117010364392734806) (lf 107762474844186) (lf 1812127763)) (node (lf 169328347742228) (lf 9150539918246993887276) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882121) (lf 9150548940839411433544) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227925) (lf 1130500274633703462) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 864791194214334518) (lf 11811881008) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 8265123228703135580212) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 9150566962934502342742) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 16443375696) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 15033630816) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 1026920777712959542) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 1130500272620437512) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 100064618266635) (lf 130851011411976) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 614411) (lf 112159514787898) (lf 1044916484390453268) (lf 614411)) (node (lf 103915728511117) (lf 1008923970718318620) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 918839884214009920) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 16442933274) (lf 2105589) (lf 2105589))) (node (node (lf 10182836931262867980292) (lf 125353654730852) (lf 7674701306558673305632) (lf 10182836931262867980292)) (node (lf 1499317) (lf 7527091336166825705524) (lf 1499317) (lf 1499317)) (node (lf 122610245066907) (lf 9150539935839179931724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 1130531060959739942) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 10201579578) (lf 999903577189843006) (lf 2214846491)) (node (lf 14161584323) (lf 12080463924) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 8412724223781565628506) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 134704133767248) (lf 3359063) (lf 3359063))) (node (node (lf 11611185285) (lf 98959939239964) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 981890277923356730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1103466580496564236) (lf 69826438324327) (lf 69826438324327)) (node (lf 116558434230356) (lf 693631314334793740) (lf 116558434230356) (lf 116558434230356)))))))
set_option maxRecDepth 524288 in
private def p29876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c2f6867d0666394c7498365069a0c2418582ff0d5e08f41418eb704c224ea399d2350cd11abe31686250c3a16dc77f8db918be37045bf92c10b860af41ae8daf0eae168435781eb0e660b62729cf7105363c9430092df1db617b4729844900fe060405186cf0d3e1c941568357069a4b9618489eaa5bf394c224807f010a0a5c12c825d04be00a49418e75030e4b4a300c1a125be0a6c3008eea8d8f4b2404846a38f961b1a300c1a102d64b943518e811e164ae40ea8f251eba4bc41538f710c0217fc79286771b22319c0ac929ca5e33dc479282631c3a499c7b0844525e217fc1248c66a5e3075433b8d8d18be4bc40ac869f01461c9436982ad0d4e0d5c389834d25e70ba492d46a385363bac7b88f0b034205ac95c8f2504ca1a8a978c6cf0e32028c0ac82508d4707542f682a7849a1c6438d869f0d461c94388925b05d20d341ab82a6a5530ba495452ef8f961c6a95ed2bd0e254bae04080c9013149469288db8a5cb4bac14d86250c5a16fc0d0816b1e4a4b9473a92d50e1e1a7c39292dca5cb0a6c312862d0b7e4b92976c6cf0f921b12975c1a125be0a6c312862d0b7e06840b592e51ced4ba613582a8a5cf02040238098a5cb19dc6c58c5902ae2a8a933c44d24cd4b8e2248f5ca5c31b4c05152df852e49a296ecdb918b2092415452db8d5a0aa296cc21325af073412e52d583aa084a933c0810cee499a95dc21101be4aec38a5251849231620b5c08302d50a6e14d925102fa4a5a968caf125aa2bca955c9e913e217fc4f552519ee24aac92892d0a5ab17fc57c52d381461b3c34f872505514b4603e829b04520bdc118834d06aa0d5c0d292d125aa4b4c70492b11b914b5675f92b11bbd4b4e03e826324ad4b462258f68a5574944947926105363dc417b92ab06a94b3e0328001023d4b3604692cb854a4b2636392c78f961c9a928c22924a14b1695f80a2a5871ee437252c1998232e42ff8cb2a57f1b9495ec7b90da54aee8f3811e8d5b1ab439652b980f601f473b52b79cee061c72a52b58102494a959c7c90dc14ac601b92af80ca4ab60519255a4aa1ae2928c29b24a20184316862505ee089411985b4a55706740d2817d1e0e39dc78a807b0896028c367869f0e4a0bdc954c34d254f0d5c15652a58f561bca928c0190cfa0a6c04092a3050608649288098a547078c12e51eda3da0a92950c2e9253f0d8c1a6529d8146495c36983570d4e0d3438982e9042149c6938870ea537061c08f52998f921c3a94bc35506060d4294ac29125270d8c1a852918f961bba947c67d050e0a2c042829725154a36145928b83ba0972944c7cb0da10d9e0cb829106ce0d42943c70f006e1a7c35c8064a50b065c1b28350a4fb075493e5283833a492a940c051013149fe0718130a4fb047c93dc21124f31b9c3d58714a4ef047c93ac06524e71b84938c7c90d7149be381926d8f961b72935c4c9026d49860429260a4d30be41aa52678852103a8f1c08723c549963568716a4c71c5c05186ad0dad05ae33b816aa4c30a5c12c525f8cee49760418166a4b7075410852598cee059a0b5c0eb02d5495e15280a30e4a49563e486cea4a7013c04c52518152493e0558354a49b191434891b70ccd492e33b91bb810605aa1a7c64523750d361a780bb06991d0631f83a50a2a12d235ac6b50e81486690c8742a49312ac923c77b0cd61ace35987c4a48b488c35bc6b70f9d490e193861709ed4906211855aa47f191c2e38666a47b055c0ba523b8ef60af4359873705b548e6079814ea46f1914349520fa41e1d0a91ac2db24671ef4918c7cd0e6548be3de866a8d631efc358875906b51ade35b87bb0cd548b630b82daa457191433552298d6e1d52913c7790955489624384f6a447194434952218d6e1d541ae521f86ba0bcc3aa873b8fa21cea90ec1b106b91cd639a835d0d621d6290dc7cf24331f44398521785760b6a90ac07307dd484e287868a8f6f1edc30c52118df61de63e087788eeb1dd43c2c7d10f09483e3e887baa41b1ac439f82f2898b13143ba877f8fa21dfa905c6fb24131f0439a5207805200ac2c34255852e0952902c29504ad480e313861f0d2e19d2900c55709031efc3e0879888ef11dc0568480a3ff18f42cf51fd8ca20cf417851fb89ae47e624284a885c30b84073810ea3ef04ec8fac0e3021d47ce69185c31a3547c67ec91e91fad47be15491ed8e1e1f2439251eb865a1a2a8f4c3d31fb9051e02e80cb028e01d28f3c7ab0dcd47960cc854683c302cc05c802e83bf077c0f08638a3c7114c20951e1819606540a081c0a3bf115c06051dd81d212828edc51308711e3e3e4878ea3b3144c21e41cb814e02d40e341c5839602a40e251d78ac64756227847ea3a702ec0e3436d86da474606882b6a39f1f243b751cd85261832268c4d10c52132a8e5c5690ace1a2a8e4c5610abe1a2a8e3cdeb09e637ca8e0c641040616922a2c08706fa47022a1c545017a150a8e2c1990ac6113c2a351c380ba033c1f08074a3831094226840a8f431f343d051bf8c5e18848dec5130d1511b62368475018146ee33491b98d2246de3dd91b58fa21f3a0b2c0f102c946ce8d98d4109b235928d9c4dd09c634b28d8c64b0cd546be2498495005d46b68d685f304062dfa8d6c20104062ac28d5c2c3066a0c928d4c1e3052a08928d3c48909e9) (ReplayFast.packedGroup 6 0x97c930834304721d0c3e887310cee4a5c978817d033a069473b92b91d0e39246e789ed12d2274417f852912aa4ac4300422786860b1411c87430fa21d541138f1d046e3b0c1ad9314844f0d0c1628e7d02d6396c12f82c71e1208e43a187d10e62098497a8e3d01b6089c300c2bd05b10d0e162860106852c1e114822d1d86098478e460185d2180412f82c71e1201f4583826104ce3c7411f8de324be02f40be819f1e8e4ac4223844316571abc79f42c781060b1a583c08304be3b0c11b8f1d261a385c1318f0903ba096a300d309033a0d521a1c2c305d20b1411c87430fa21cc412f8e7d24c20d3473b92f1061e0d8c73c826105b22552162d31305890b1e12d8259005202ec92542c584721d0c3e887bb0e620b141638339160d0b1e300833304be242c163816b1cee0d0c0e6825a960f18743168b0706060c2c17f8cbd19762cac322866905b217040f585a119552c1e30e862d17de2eb4583831905b22fb40f581ef0c8a19a45ef85c10b410b163008333058a39ca11cc2390666180419582c5058639ce15e834302d60b1c19c8b0716560bfc5d6434384be19dc73b808504b6096401681e3017e0a642098e751d163a0c108807f08921c5c3c986d701460d0c6e14601a61e4c4c6e183391ce608a411b8e751cf2496c300870e9ce739cc1308e79262b187431682410b4232ac5d68bdf03de2c1a655c30305fe2cac0f78caaa61f4c3c989c3411b854c3e0b58083066619f433b86310c4a19e41638339261e08a411b82fd175a4c461ba81678326059a987c16b261e2eb418b8968a61f1874318862d0c4a0bf418182330b4217dc65542c78c3a18c4316862517de0bf411482330b4217dc6d84239864e0ca416382c3057a089e1138239256e373c724c23f047639e41308e728473097c6f182391c5a385a11cc26704c63b0c11c8f1c844f39241138e7ca617064c92f416b833605aa113d30b04be019435c87c90e1e496c771930d1c2e099c1318ec3044e3c72986c0830cee059c0b480a9002e026297ac0830cee4bd2985c0830cee00d471e92f581ca05a2724c07d26124adc5838351017a05f40d081a51c923a1c08f86e10dce1f243d586b90daa028c223844325ea3a0a583c303061e2c1a984c29f260f0a44153530585860d041935303818a4ad23e7c7d10f9e48da36ec6dd0f961aea8e3d1c71b9d4c0622b860aa4d3169c3045253834249a2716c0c325cd380605480af24a537ee9808e2d1bf605b47004e2d82e605bc71653019c5e39c40b88e04a5f74bec14f929725fb02f430552fb85460a9a928c2bd24a14b7e96f8e4902fe393297cc24d2513028c944871a9d771f2438c4e539d76394c70852f58d5e4b760198064a53b021414b825904ba097c0e6929ca5a319dc20786af082a00cc0475287a57a496a7b6c7b90e253aee13582631d753bfe3828ed58f721af2353c0a3257e0492153c29b054e3baa34fc0a30d9e180634f872505590a9e15386a70c023dc4792829b0c5a18949788ed5047a16dc77f8f7b0b5a27a277fc23b047a07ac33b83331eda3bfc96881fd1b7a240c6c58c5916fa180c96982bd02b2494616c9219064d3c663e887429dff3db478c8efe9edb16b47b64effa5e236f448192510c06376c72a92f51d2a065c94283650156070276ac6a71e4a0a6c7b8867d0c5a189477f85b7250e3b2c76a8f190b5a0a0c75d925125a14a1e33e8f5d1e320a0c96882611e153c660438677052e09740168413017a4a5a77fc2431d923dc497882a71dfe17fc4f84eff839e0a6c312862d0b7e084c387869f0e4a4a1c79282a925ba097c9308dda9cd700dc03242a785363bac14d86250c5a3dc479286a71dfe3c642df82a71cd53c667b88f191e1a3bbc042829704b209741a8825f039a05f40d2819d1eee3a0c225807b25393c6697e8677010e4be41a84eff8d4e180433b8eff1e32398472a808726013c6677f86a71e4a0a6c7b892fb1e314c0614b825d005a104c18192ff817a0d5297dc30325f64bf614b8f0aa5f719dc043835525f302f4941c413005a09747854f199e1a3bbc042829704b20974942825f00520734752928306060604741835500f6069494e844b1eed3bfe14d8f710c5a189415385b71dd639ae77f8f6c8d5f19dc043840f1c3a10a47b042a785363bac792823d00fa0a9c1308ec88d4f3dc478c85ed1cd61abc224807f1e4a0a6c353817d030e0a9c13092f9047a497c73952f98c5a18942db8db90b5a497c74442a783aa0a9a978c31725530c241a646a781461b3c369869f0d4e1c9438992a924b54a3e91986689e3339ac3578f71089201fc947926125e23a540c080a30da61a9c38992f51bb6090c11d8f191d7616b497bc1cf04254bd60c080a30da61a9c38986cf0d3e1ae49588ebb00ca08f40018f190b5a084a978c197250a0d94055834d0612070295bc19d24bd4a3e7b8844900fe1804792825f251e4b4c0be925f256d4a3e947808104be39ac3578f71089201fc792829704ba4a1401481cd25064a7496fc181030e39c2735c6af1ee2112403f86011e4a0a6c7358e55010a0a5c12c825d250a097c01481cd1c9a4a0c724817f253939ae03f85ed03aa39ac11e8e4f04c2093491ac71b258e0aa2735c62d0c4a16dc7358eff8b5a36e2729c2611c11051e0248146927700d403246af9ee20a6c792860125be)) (q (ReplayFast.packedGroup 6 0x1af40ab8a1692ab19dc7008b908dcf00243738e7d04ee3bac05d8e8512aa1cb47218eb71d3a3d3a75bc0091cfa01ec4f6811b02fa112c34f93211d6e3b9e93182129d6f16b41208f4a9d3b02f405d860a8dcf02ec13b8009250a39c437380bd01760d8c73a93309d0f097474a4e758bfa0a9a396c277001202ec3968e751cfa4a147384e858332069474e4e758e5a0d5c3738f3c8f6b1f343da86189c8727b40be92ba8dcf3bac13b80bb250a0d34174817d0dcd25567a392851d591cb6775827702360024318862506660bb417e932f12aa1cb471a807b1ce608547218b9e842b05f405e80bb1cea085438b87930dae028c30193249ceb02f405d85a70bfe183c7c946cd80f602ec057832102ae3c5412e82592626073412f8e25042200cc04686cd0e2d39ce176817d03321b9e37392808e2b0754190825f04951b9e37387ab0e2a49da71ace87033239c2396c2ed265e046c312862f0a2e39cc71a83390e5938d60048e3509863a1271ac517023618943178e349ce74cbc70083391c87055c5144e35899a2f32700c517023618943178b9f0e5b149c2668b8e8de319dc9978335067a311a35ec677174e32841a08bfe84ef3b9c13b86bd1dd51b8636a80a28d7b1bc435e87070f561cac1568f248d7b1bc40d2817d03721af437087c90d721c940328031006600e41568f310aa602a40578e151e423bdc79546bd82fa06cc0dc8e430de2069400480a9015e39d403d80df02de380409087290e5a38d43dc87931c4a3b4435e86d700a2026c032806b014600e422d8e731ead39d674385511d09390e378800902fa02ec0578e6b0d721af43e487b90dc21c1439481b90366380473c82a504be098412c8e769c0306940be80df02da05bc0908e351e62389472182a504be380271ac6770a32148497889d68de34a84967427782fa3adc0018eb70352046c00481a71dce05f405d8e751dc6037c94086f11c921b94706816d0f7238d43a78e0104ee3b6c1a2c32106893ade99c8eea84ef097c98982771dbe3adc99dc037054a019499bced50e511bc60048e7500f63b9c0be80bb015e05bc0d986f10e0e0c843d58edb0d96096412f803301191bc606f807b0de20572773c357266e0ba41a68ee726730bb479e49ed817602bc0e681d513d93bde217809a8de319dc37886ef0f721f2c3728703024206d425f854d0a853b9e1ab933705d20d347718335067a002473a81a9015202bc33d8679147205b40b781b11c6a3834627804f01363bdc2ba842f08de3b9c1e78c12a66f4b3c775532980664ca299ac5a70c1d4ca60b7808c9c5f4bd471753258c163e4a004c19f1ed24c940048eeaa64b02f405d93250896182c7b8532786b20ab2992d327052a3c2c03e9324a64f08a4764532582fa4ac296bc55308c900260049326a59f05f40015277817602bc92d821125ae3a52001d2cf0f261c5c108800b000649da004d325033e05f405d80af00124b3c3c9871724b6084496b8f14a59f1b0437492ce80134c940be80bd01764ca43d586d50e2a084410a80090b4e028c307933388963dc2994d32526514af695e8214a663182c759532f8cee2f4c19c8b90a6531b9c994532d81460d2436a87ab0ea14cae74a826f1d1d4ca60be80af0cee047c06c8168a64b4c94993c16b1cbd4c96176819d1e794c8e22380a2a6433c741768e58a63f037c0c3807d06420bb40ae9281263b4b0c378531b92aa301298cc6d704961c863c98720a5173afc783808525154c5e17c929ea62b4c54745426f83ba09ba98ac3211e351d8e3dc8762a62702041398258a6230a4c30552eda5da028a8e7c0a308ca473c367530f9e0e0c8478e4295810a0a52986cbad06bd09be042826f04b54bee77f81b2a56f2f9c1a08dbca54718b431285baa52f3b54364528181be047a92cc32104954956244851909ed48a628c8d9aa443067414883509d8701f4125496992d2028a741c33906b539ce2178f829cb71f4c3a2c7cd0e8939260c081b3023e4b0c3824e3d8f561c7a366c7930d9909f604080c704fa4a025d6c7bf0eb10a560f1829504b92bd63c986aa956b028c92a806692d31eac36a46b38d661dea240c4810ab1211632286688f0f1f343c34743a4421d0a3dfc7c10f7d1dde36b80a2844f1f343bb421d857a0b6a0b3c677044e25a455a88451d0205ac10e8f1d1cb6059c74e8181175a02ec05e819f1e8e2bd4784825d005a104c79f807f088e4b4a57acaf50c163d3a57ac44b15e92eb6422925895eb01f49694167908a19dc0b349ed84ba3c2210ec16b108a19f433b867913da08749888cbc843b211433e86310c4a0bf410e92a304520c0c1418af493db211433e86310c4a0d5c57a895505fa08744f6495586ae2eb44aa8c6295eb2afc57a8339158932f65d68c04908b19f40428081050e2112655c0c503812fb692d821125ae39da55ac969256e4bec73c49eda54608a41414969844e25a497889ea92d3317c4f68e7d12d20ce46e149ed98be18c4312816b045a0bf44f68bad05662bd41a08ab4975b2eb419a834119792eb65f78339175927b6316861d046e09042d0816b0c62189411682fd1d863d2c4b489ed0b222f7a4f6cc5f05460b0c4f6832692d325a465c49ed86b648a43a1496985662bca4aac33d1731089e1138c5e868748cc16c42c58b4e181a11cc64f0a421a4a113c2272612) (ReplayFast.packedGroup 6 0x1d3c06080c723b10dde73380870cee0a6c229841306fa00242a3840f082a0ddc1fa807b0312028c36787c90ede3d4c01c86d10f961a84362854d03aa00440aa92d11eca0f5422f4e679eba0fd4733832107f2317a73bc3330cfa19dc33c8f611e4a471475183751ce70d646024e7180d63bfc0dc4e6787ea062403d80a30da21f2c377871b0ed2399c0be8f5c9ccf0a6c3968f711c920a6c39683f500f6062477581d5058a3dc2353c18900f61a9a396c4571ee11b66002806882fb0c840c4807b02f91b1e22b8e4887eb062414d807b0cee0fd40438453081e104c20a802d06fa1b64785872d04ba096c146825f1ee23c947a9844500721abc36382a88db319dc2298087082600b4785825d051a399a1fac29b0db214b40c48f0b07ea062403d8e678146021436787c90e4a1ae479282a904be096c0ee8e6b1d910fd6042807b01460a341378e0904b2097412f81cd1eba1b443e586a10d9e1f24362807b1d92387401b83f48db3115c36c8e49853a182a36cc6d91c91397e17680028db33d7478584410db23d82724c4570312390e03d80a30da61ee43898f0b1c6a0a6499a4e359dd63c2c042829925b11a9e06f82ed0d4d0a6e14d8f689c3f10542304e178bda0c8462f4e09851a4c4a700c00925292c1e04292d304be096c0ee826d1da10fd6627808d07ea05540084463806e01a214dc29b08c6380458393071e79380614d8e011c120a9c79e4e099c020024631d2931e791d3e04386770e9d2c1e1908b071ee11d3e22680d50e9e104a455c2951e15118e7008f0b08c60a5c79e44639e160a6c4558677010e09740168411082a104c2269333031601ec05186cf0f921dbc631851d08c63d82700c29b1ee21a34631caad02ae319a627c03301212c1e3468c6693db2c1c125429b9ed227b414c829d017e062c14d807b1e163bac0ea86070b4e3b9c2948c6697db1dbc2304b2b83aa0b161628ee6960f17cc1284ab984c60d1a4f6c9ed115713cc7ae429b85363da23a7c02101810a6e3a7829b053e3cf214dc9ed0e9e13cc455815b02ae002414d8f3f053e0d541a882e906ae39249428ea491573da43a78f3d053e13cc45589ed88aa182a455c8ab1e7d255614f860a91570a7c929474f89e60c847858f5d0e5b021414c825d005a19dc22a84128db3114436bc2990c151b367b88ea30a5a11140b786ae88071b64051417d8bda003c0be429b9cce13cc73041258bda100a004c125045a0022127c553239d00260048f2482fb093c2fc83fe801f0c84006800f02c20fec1284009817a02ec3058f71024a002414d82951e7a05f42f28f0a82fb059c785832118c61a3475181991ed1002633c867d0352049405e80bb0c160a6c1ba8295001219dc0be86cd198232746038cb904923c6c73b8f090d1a056c0ab83411e2a068c7248e548d9b0a541ac8b071e1105f60928295017a02ec305829b0cf219f40d48375001205f436b83590d9a39f4044816f050e27e236bd2b924ae33046038cb90c064c547a746cd817a0d647a786cd088a112459546cd8012049414a92b902fa4b4a296d2e31ee10d2636780a2868f0d641908ab8824b02f405d860b024909de0ea8ee6834f02ec05781cd03aa3a1a092cf71034e3da40928195034219f433b867906920dd413b852d068e1b347498ee31dde3b7c34686d68d9b1b3433c867d034206541ba80bb015e19dc0e681cf13da0974945868d1d2a3c3436bc35909e63282366c44b02fa01ec05186d30f721c4c36787c90e4a19e433e81a1032a0dd410882e90e5a1a3436686d71d4a13cc378472d817602bc7848f1d04b21b9e12f82a88d9b1a3436b83590d9a1bc236bc07b089619dc650869f0d9b13cc793452d8cf219f409281a1032a0dd4225800902fa39f47388e790d1a0d64455869e84ef04940d081950692112c004817d00fa09dc73e8e711cf20d6434f434980123a042258125032a05f403d80a30d9e1f2435c8277069239ac9954349889605f403d80a304ee0d1c36a87ab0f221b3c3e486b90d8a04940d080bb015e14b4346834909e63c3412c931304be4ca470f452d80f602ec0578f0904b24c4c12f93291c2d0d260be85310aa23c4c05d8677262609bc546816f1cd638221a3c0bd017602bc33b928284ef112c0be807b01461b443e587690e361b3c3e486c5024a06540d080bd015e09dc1a3845924ce3a8c70e816f25a10d1e09281951d46069c09281950cf219ec2b880af017a0684225817d00f6028c36887cb0e361da436a87ab0ea209dc36787c90d8a3cf43468321068e313c0d8855325a109de03d844b06923b8c4f68f3f09e617b413b43498d1a0c842f28c62824b049472f4277849a17e42004215829204420d3c1250346397a092c6310c4a046c13b8eeb0e5a1b9c19982fd042a0bb45f680df00f60ccc08d800902fa38d40d386cd12aa073c10887170e261e4c3dc86d70dd21d3c05181250a5a0d22366c3330012069c798836f0d7a1b345c3421584ee3bac39686e705da046c318862506660bf45f68e9d1c0238d410a8f929c6b0bb47398bec842b01ec71a8f1506422e7c10a8b989c6b05f405e80bb015e19dc12e8259005a097c209925708923dda700c2ed1d3a2fb403d817d1ee21a34225932c97db00240be80bd017602bc71a8bed0e261ee43a783490d1a182c745495581762554190928b06de))) (q (q (ReplayFast.packedGroup 6 0x19f433d86770cf20dd4749835917fe13cc7248efa8edf2b0c6f48e010a5a1dbc60c8e1f81964b9a70ec5bb0c0d306633e8acf84760a0a3b7c4570cee152c25f85470a9a19f433d828708723c2c190876f1e5638841318abf157a0fdc55d476f9c3a110419080cb00ba062403d841b01461a9c55d86cf04c6099c3e48e591d7e1dbc0a0804b08be0f1403a452d83122b3c60c832103aa14b47c184411c3d14b633d86250cf218bc27984c90ad614b270fc0cb00f63a140514c19808e0204065805d031201ec33e8f151e22111c05186cf029a08ec3e4807505061dbc1e28e1f01392b3e33e867b0cee0a1c21c8acf06423a2c60c8f2b1f06098c2798abc9d1719f414386771c2a38942798e8b1579306633b841b1576306413184f31e612b3e33e82870cee3c1c7088f151e2213cc20d8acf1d1708ec7294e01958637a433e867b0cee19e41ba8e011c923a1e061818900f639d419081d51cf23a1636887cb0e36092c73ec25f25cd39e673b93231f0539de22080a29ceb19e433d85710cee3c1c74a8f151e22399e1ac84f30aa63262700c6790cfa2b0c1ba867b0cee10e4724867d050e19ec33b86790ae2399c1908e0109e628cc60c8c3d17fe2af404581b11c09399e33c867b0ae23c1c7088e951e2a3c4420d83590aa631e26f4c18900f600146ec8ded1bb6377c220832103aa028c36887cb0e36092c12f826304c237246eb808100a237a406280989bd30c8433d86770cf237a4724c4571c8715d42a34e3583d200ba52bc4f30d9a295a623c157188d38067128ead1f0605bc20d8a2e9bd319e433d8571000a19dc8e38df31bda374c2a98c3c87eb0c841fa4c638bfe2fca623ca29142a0ce450b4c3581aa307e22780c096574bb4048427d8cee1894317827c880318c431282fd000a19dc6ec8dcd1bc6471c2004a579f2619ec33c857114ae3e22561c23f13d9295e33b83210d9a30f42a98eb293db00146f449558e3600146ec8de303aa0c842f482508ed3092c00581d502c23bbc2798efa8de34a8c304440f847e378a1bbc363244106ce1ac81b280d301a473642f79e4e3c1c2f68f3684fb133c2a54009806a4aba002c00924be001474040698bda3952007c45126210016002800f054e003c13e843f12a9003e13e800500d219f433b8679001e0bdc9998f25081e0ddc1908c41188e180c7c991c506ea3acc1fec35917fd0dde13e82f726660ff41bb8f4685ef0bdc13e46d9838215ba35ec2631579115637886bc801f09f41fe800f26661b6220bc3590d79103e13e933307fa0ddc7c1425b887e1b5a092c08501461b3c3e48725024a3b9c17481cd0de2096c12f82a4801f0ff400786d71e150ff613e843f088a3dc44aa83fc88030c841768b9087fb11147b882f7887e182c14c8f0b00d219dc2008f3c84fb001413e82a705ee3cf414a840e85ef09f4034862d0c4a1da47b8427d801209f414f835505ee0014792895500120a7c1aa82e900f6115c7758f6903164a7405192871e1509f6034867704fa0a54724845507f909f620b827d00f627b477186d716563c224f6c0690cee1004721827d80f602fc22b827d01461b4c3dc871324d23bac96a8e348ed316fc396c6771b2236342ff8d8a8db30ddc7b446cd8cee0c843468c468a5b19dc6238c3d0a4230d220bc1891e79103e03486771e1610061908c4287fb3cf478583fd1eb909f60c4818b1e8d00161168e010009049695e80a2800b3cf40028069024a10fc13e931106ef19dc21f80090a8e01a42968f61010e103c2a291c508de3d4c3668f65079e295a13ec9ed087e4c42092c125000a0ddc0c4807b0012028c36787c90e021ae433b85470a9a3d848e28ea3036a39ac0b78ec904fa3872092cc1f024a2b0a1fec3210bd23102092c005001f11447b040059e7a001421f844526223dc2002c00f000a19dc004931100f6062405186d10f961da436787c90ede1ae42a3854d1ee23d941ea845f082a04947ae829b810e103a092c06900f61b6420d81251c3a38247854005801e3bac03d818901461b443e587690e361b3c3e486c508a602fc05980690e5a3d7414d840107fa17b40028416801f3cf40078c1f80d24c444f6400f9e7a01a40078ac380d227b633b8f691ee21c563468d90801f062421f80bf016601ec22a8f5d1dd6028c36786d10f921f2c36286ef0e361da414d83fd000a003c20bcf0b1c12096470e825f01210a6e05680b300f6105420b841b1ea6387470480531e161c5404e4069853601a473a8e0100d10a6e14d8f7112aa01a60348f3c8e9f028c95f81208e3319dc209c08708250a6e034829b08ae3cf41538009017e01a463146af9842309c2ff8c1e87eb17b45cc4377889e3d82147c061051e03020bec6ef0e361da40be40698536002433e867707ea091c1908e6708a6151c1bb80690e9e3c9438c86af1c9239dc04482631ee2180c1438ac28e3311147248f7080d3021c33b829b08a6104c1be8f53048e01ec33e8eeb1cf24c4479280690d5e3d840448263238a0a1c751816f13e501a60ea8039079601a435c87c90e3227b273cc67708a63dc42228f61238a1b3451b43778cee0a6c0048e6708a6151c2a6808708260df4207841507ea062403d80a30d9e1f24362876f1ea600e41bb8eeb0e9e3c9473c86af04c6024273cc3cb08bd1d3e043867708260df4010840f051e) (ReplayFast.packedGroup 6 0x2f3c1768e6d032a00146fc805d0c4a18bc935424b9db209ac92b4161958604940348161049601a456186771e1627b412cc3210bda14b42008c408497001433e86771bf23c6c98a8f93047613cc1418ed902fb098455e4161800a377c76f8f070d4e14b2034c1251586062403d867d0c62189433c837502fa02bc05d80691dde3c9c7be8ea506b2105c7bb81a305fa398465e82ed170e2ecc1908603068e3c32034c17d017602bc33c867d15860dd409286310c4a05840d182fd00d2096412d8e931c9a0bb4125425b84be18c431282fd08aa062403d825b06b232f41fc925684b718c431282fd1dbe4c84125cb9b188e1152034c6310c4a0bf433c867d06ea092c0348e931d2a3acc72682ed07e901a622a818900f60d6465e83f900d2028c36a87ab0ea2178c0c48f031e360bb41a2424b85ee4c3c98d41618cf219f45618375024a00140b0825b1bbe3cdc1258f3082fb19e433e8ac306ea04940c4807b0cee05f47938ea506b20ff420b8f77070e151c16287070f561cac9934387887e0e1a20bcea51efa062403d867726661a340518ca118161b3c0ab87c90e0206dc2a88f7487fb3c9c75283590cf219f41ba8f0d0642301a0becac3024a05f4792825b1d460d640c4807b0cee3dc422480a30d9e1f243808387058a151a1c3c085017e0d1e12c825f24ad0b162a681b884b719e433e8ac306ea049412d8347058a3c0c1258efa868f19dc7598ead09e61c52162c6790cfa0dd416286790cfa0dd41258449031201ec58342c5831201ec7c9933309e6028c20b86d305d21ee4389823b0422073c76c425b800a19dc6fc8dd3238e37cc1ac868d19410946042867d251a0962125c6770c621894279868d08aa0bf40a289d682fb19e433e8ac306ea04940c4807b0c5a18941508f2502c2096c02e824b0102030c060843f089e16fc16283211ec239dc36887cb0e3609440ea817d1e05094612885ed1d660d6460342c59e363a541ac92c084972b0c33c867d06ea3c9414382c5070e058433c867d15860dd433b824b089e151c2a5854d068d092e56181250cf219f41ba8f250cf60b140b086771c8607540c4807b087e092c3e586d11cee3d82125c32100f61c6c0be824b04c638a2162c67d050e3a54708835902de27d42f98a4a84b700146fc8ddb1ba617b41908e7282c32b0c09286790cfa0dd416285930ede0ff47438a571df50496092816105324bf2092c67d15860584042829904b209740ee828b0836031400f818900f6096c06084570de215c41218299000a37648e39269024915c600282431bbd106e0b08299010a096412f8ac3031201ec20d8f271d4a0d6412d925688372b0c0b0829925fa19f4042829904b209740ee828b039a007c12f818900f6001412d841b08ae0304061859f1bbd106e33c867d06ea062403d867b0cee106c2cf80c3018211442b886bd1de63a4c7338efa8d7b01ec0c48e790da61ee438992690425167e0028dd306b2495a20dc0050cf619dc33c8ddf1d323cc406184f3018211442b88f2b0aa6326461e83391b09058674e8160870f3a4c55c8e0c858b19e433e8ac306ea164c73a41619eba2b0c33b862d0c4a106c22882c5238a034c78586a70d7a058402e8047029a0e1a200c4f30cee47147b4416181a619dc8e2807b000a376420091c703aa25540a187cb0e221d340b092f308a9058602f80810642062403d80050c3a18b41ab834505d204c4014801701b2058437987ab0e3e092c12f8261013a375c217823d061e167c10646bd86422b0c0c4807b0cfa19dc14386bd1d16098c55e8abf09e60fe477d80a303aa4c6235ec0050cee471c35e8dc88d4f0c840698677238a001433e862f1bbe3cc402e84f3110a053411d82831d7e2af41338e15008e0274981807523861d0471c8f211e5e129c615438780ea0f9470e42c588361144561818900f619f433b867906ea0b1476d8edf1d260c841ac8c0517fe0fe427980a31df61b3c2a387c90a9a1c040dc42c58cf219f45618375083611440c4807b0cee164c2a3854b0a9a0d1c785832103aa1a9c4f683871d4611441ac8c0507f20b12353cac31e490e1e023805d010218c431686250c5e115417e812d0256470c1c3823b1c690d1e25f818900f619f414386ef064207543b48abb068e38141318abf04960fe4944434792d20c8455d867b06b20d1c6028a2b04c6394c1fb83f91bf6012c5fc86a7087637f409e91c292d300146e98ab91b911da619080051bbe3a6470a816f13e6099c11d8ebe8ddf062403d86771e0e384474a816f06b206dc5258a430e0e0fe44b445938cf219f45618375031201ec1fe876f1e160c84519859309e63ab41ac8c0507f2028c36887cb0dde1c6c3b4826104763b422c9c0470cf219f41ba861d0cee18c4316862508aa2ffc17e8359028a470c11d82430b463a7c74785931d6128ce023861d0cee18c431686251e6213cc22a82fd028a470c11d82431e42168c75f8f350b27164c61f476f8cfa0a1c3b7832114662aec2798ead1572389255dc67717fe2af41ac82631c0928ce33b8e991c2a3cc40b784f314651dbe33b8f071c223a5478a816f06b213cc52143fd800a19dc6ed8ddf1ba6471c19083fc88372b0c33e8de90ede3b6c1908c1908362b3c70f441b9dbe3b6c779867d0cf60a1c21c8e0d0836098c55d4c198ede3b6c1908ac31dbe)) (q (ReplayFast.packedGroup 6 0x1cc238ec70b0e391d7e01e826b0ea51c960e7826b04224a6439282a506ae47823aed1cb08fd0d1e02783468ea701e4966475180f22caa3a6c18125611d2e03e92588e7f110c96b47398b8247c2162c18105891cb60c081208e3f0604001471b80f2313a38bc005238d1c561ea91e882bb01ec0ae409180f20242049c0790125093603e824c82bf01ec0af408d80f202321ffc07f07fd023e03c808e858f18ec16347138f821eda387c7c10f451c363e0873e8df31f3437c469f8f721a7a385c7b90e191b7e3dc86de86931f241a4468d8f921a32383c75f0eb91bfe3af874a8dfb1d7c39c46f38ebe1bfa378c79d0f351bbe3ce878a8ddb1e743bd46e58f3a1bf236ac7b10f491b4e3d887668c331f4430c46d18ea61eba367c7530f4d1b363a987948d8f1d4c3c146bd8ea61dca355c7930f591aa63d587908d4f1eac383469d8f961a72352c7cb0ec11a863e5870a8c331ecc30c45fb8f5217ea008c6a900211a7e35280108d3b1a84008468d8d3a004233ac0df25350dde0bf83768c3b02149024255810a0952170c05505c1169606991d68817021c205409d810202722d0c63d0b410b9e32082e6881b021c2064411810e1042112c06104490976042825c84af021412b45a38c7619d225bc63f096d141633b85048a0f19dc28345098cee1422281c6770a0504c602f8130826f017c09b413980be04e203ac05d00e9026e040809a8133020404c409f8102027a09ac05f026904ce02f81328b3f18f42d245938c7a168a25ec63f097912e631f84b8896b18fc25a44bb8c7e12ea0b2c08302c9058e041816282d3020c0b4400f87e6003a2b8c061235114c60028df08a5b00146f54455800a377a21fc0051bb1106e0028dd6882f00146e9440f800a373a200c0051bed0ff602f8195028604c21fdd2fb00c90fd60ca805f027649fa1bbc07b01ba05b40ae43678aaa0f547384363885e11ea1a3c0c5010202640e08347065a0a0a1a3c0c50102026c04c81c303820a0434c91bc8283017c0ca814102610d161b9868a858f196433a42aba58e1c6a12cc1cf04d647bc108425183120bb494041a786b20aaa0b5c5470a92125c28441679c7a1bca051c0d308f5003e034837700d24a7c11f82e9001e01a4148836306a206940028677238e4bc44e8400f814601a4148836306a206941b3931725be01fc007826f1c12498412f823f000a373c6e991c71bae372406f803d02de02340af86c50f921bb2007c06905220d8c1a880af06ce4c5c96f823f000a37646ed85ed001e37e2051c069262e001411f8dcc80d301a498580a282c301e4135803d0119028e0348161014600146f582311dde08ec76581cf1e7e05ac73082ed04221c3c3e487250c62189417e8f2702a2059c33e867906ea3a941ac8b87054a092412f82c71e19028e051823104764c2c79e86790cfa0dd40b586310c4a0bf4051807f02a2059c22a83f907f60fdc1a2925f017602a41288e931d1e0bb40d392770e2e1e4c3558e2f01b60962128c18d02d6094497a834706b239f492b425184a20fd41ac8e5324ad0fd670a8ebf1e0e099c01e8b2a870f004457a8716868f3b7c71c8ebf2642073c93d82c4868b05ac7268e591c9e060c1ac925704be09841638e548147001433e86791bc64c2c1ba807f02d600146ef8dcd1ba606341ac92f51b96036c92f819f1be6111c05186cf0da61f243dc87010dca06e408f812105d2146422a42c581b6047a0b0c22d02c1096e01583c084b30104008416180d24c2c0028161081d092e2b7847e82c301a40b586310c4a0bf411f816082fb0394017416182a2059c0b58083000a19dc6ec8deb1ba6373403f818305da003c6fc84490bda376c163826f1c120a3412e825f1bae3724014803d1656492c1fb819f17a61a346f9400f80fe0014149800f1bda110405186d30f721c4c0b08217039a075412e8dda82c30a4c9344069800a01a40b082311b9d0586034800502c201a4118825b0642092c034829504b20b1411480051bbe19f433b8dd7050605f2162c0050d8e471a12cc0051bd609646fc425b915601a2125c22d00d105861188de280d301a47404125809a470a034cf3d00f62b0c0028677031204940348161033247141258deb1efa3dcc22280a30d9e1f24392825b254e3c9a125cac3024a01a40b0824b033227b412dc0cb029a0702125c18900f60d5c12584490d3e001430e862d0c4a377c76f823b04863afc2db85a11e6a16b42c88dac84b3001470b8dda84970d5c33b91c5000a37e479b8f89019608ec220824b24ae39f47144161824a00140b08deb1efa3ddc34682431efa3bbc31686250589058612d8069024a2b0c002834502c209646f982431df618b431285b71f2216b49608c59067236f212cc449031218c431284f30d1a115417e8195028601ec65582510156028c0e486d50a9a1eac3c8853082c32b0c092806904b60d1433b834702c23bec12c8f1482c30494034825b068a13cc36681611db50d1e0028ddb238e1b346f94345800a18c43128df91f2613cc22a91e105f9096e09280050c5a189412d8deb1dde3df47bb868d04860b162db8f7b0b5a36f212dc069024a0014316862504b60d146ec8efb048616dc162434584b618b431289ed04860c0c2db82c51f2216b417bd2b718b10b16279872c84b7001433b8df91e063e4c0a684f30606) (ReplayFast.packedGroup 6 0x1ef4918860099334024131912290cb02144328c9902de05c48264c9990ca02040428fed02da40021aac0b1015e021c1aa8068988f17042d048f7890e12aa416c0870106143441647ff91ee311c1b290388fdf1fa43f780fb0ffd311e8198fe902de40d247bd037064240ca471c4ab11970b6c446c6fd0ef90a1e0408085050d20b62488508904f0204042828880ef3cac4138077004602bc09880b1069620b418e883a90df0cbc437482d828620b2413c88d1e56209a43cc32d01020214465407780ee2122432c081010a020c7fc90b902e6410a413c82710f20ce4432407780ee02140408689051208dc14348338be620ca424c9070be62122465c2b3050d226647b85ef120d21be0fe8288905b04fc0408083103b32647894077815e008c09c8f1b111a02c46238077105a20741aa886e8d6b192c35a486f815e008c09c8f1b10de384409888e30102226464c81bf119641a40b8902099333c44827817120052266040808321b6411c7fd88cb02e606fc85d481d911a20b4437864b0586046c05880af01020d2c44e83351e2a0bcc78883270e8a1cf203bc0af004604e46238e11111a02c404080831e560d2c03b881d10ca055c43c8339208e3fec0b983fd217501de7938077104f0cd479240778236209c0ab82c3010e020403b808319320c9c8238ffb0e9200ec0b986ef1e2a42ec44c91e1090e13947d484f7115a019c223852b2559209e32582c3104e207c243833505e61cf43a287b52356179c4194f278c960b0c08d8f27103e0cd435a4f278046055c1fe8f269e5f48343ea4f139e2642ea795c0af00460c5c0984f278102020c793904a8d6b0bcc33586b50f8d3c9e85f81731ffd3c961a088ac9e4311fc21c4c47804602bc6234f1d8a3a13da78dc087010623ae24b850891c70d0447547618c960b0c16d876105e5232e46584e311c53c5632582c3066a487a789d04702e63fea788c16d02de3fba443c171200d21fe43f85f5110d3c3609581e7891e133a0f2c1e503ce18e23cbc7870f2e15623bbc07d0eed3c2e2a480a908f93c2606a847c8d1b073c3464f0781be1d3a781c07f088e0d2277fc5510aaa3f8a77dc19d02c53bde32686909de7065c0604eef81a206640604ebfa21e45c48af8ebf06de0d948ab432386461ed2025c04b00e93bae2e48cee9dc717dc6da4edf8b8e170c6754edb9b6617dc57b47cf8f9e1eea76cc05f09a13b466f491b09d971b1c3614ec9a16242cc2d690948e471b443914ebf832e3a8a75bc77b0d913ace94b808c9d63037c0c3927502413ab6220874e8f57010c3d54ea5810a0a5c06046dd879e129c36e80669d470a441a946dd8dba040274fc3790d3a1aea74cc059005d3a562c18e938cbe18e2747c0ad0156182a155c2a505563b0a745c19b01d604e2743c181258a048a742c19d052e0d2a740d2090eb139f629486030d1d39e61a092449cef121426a84aa9ce712147394e758de21f62739c4d5047212ac3bc87d49ce3144425a4e6d892e141208cc0e502c5044e08c80170225399e1c484a89cc312d472cc63323fd395624887409ca7124425a4e4f819211f21e1c5d90b450ee61dc801b07853936029842b06fa0eea724c5a30c4e1682721c6350b2538f628e85589c73143424884b69c6b121411384a89c5f124425d4e2986720ca2712c20905cd38861d884ba89a719842694e1f8756387624784b89c2f0eac25e4e1585760cf41794e11891e12da706c3b10b2538263a38e05a4120872700c4d9249137f63cb85569bf7198409584cc9bf30eac8ff4df78b0200ba1f8c07307e137ce91387888f331e5c3cc82270f7e12ac308866a9bdb37b416d4df18b0215fc0174ded8c2619aa6f5c63d0d1537a65d6835c9bc703ec0bc4ddf9e321bda6edc2bd065507760ee825680f301ec03c8dd9836205da6ebc7bf0cd5374e24384fa9b9f020406280c09b9b1a2421a4dcb8a1e14226e4c05301350a6e14d841306fa47626c2cdc9030e36126e4cdc9210a063c86e4dc9831a06240c8908a8f23034c3c84d85831606248504c1f8332034c60f4cbd807632f416292b30d8932f60b9808c993343648338171203d313e29f84970a0513fe0cd80eb02c5059627f81648ae715cc340856c910b023444281b4988f04fc09843fb86b2060c1fd4c41831a0bb408f4c3d892e142c29a8502985703940c981629833058c92e80f10a051dce1308772980b472c0e24bed8b0e18e2595c0bb03812c1e14882b684a30bb493d825095eb0bb406d927c959f123c25a4ac38986048255ec1cf1cd649c41084abb8ac6072255cc6bd08c9295e09f810e9467068c09849f585260ada4f9c0bf08f1274628a868a82bb0c840c4815c8fa306943e8471d83a2093438e81f492d306d4353801092ab123c3a048ab81c604e2442c6a30e051f4614f91de8f9b1b7c36447cb9dfe06d23e4c2bd06491f0628a84b68f7315540da47b7a3ce00423d9c1a9029d1ec601683bc8f5f048495986da8f5b0d245f647ab894e04023d4c1a50ecd1e9e090931d02bd1e960a481c08f470ba41a5479da4e2496a3cdced500cd1e56320863b063d1e4e12f80988f23158c0e3478b81d21d02028c051018a0a0404c47838b3a0efa3bdced500c90276064842f01391dce0e8923504991dbe1c0837f0c711da603292730ce91d9e14f8352868f05241a347618e76)))) (q (q (q (ReplayFast.packedGroup 6 0x59423d425184d64b4a0b2c05d1fb20d8c8458fe904ae0b940b285610abe09f402e8fd1079a1a2c02e80611f763edc0e782e304a201747ee82411f86029c00e8013021e02647cd826b107d0946171806100ba3eec02f8fa5016e02d400e80131e6e04640878fab061209441a58fc685cb01746f3416580ba379c2b1827d2392212c11e82e5016e02d400e8013003e045c0878e71061218cc0b291ff041a09d41408f7284af422c20a83631fd2158c13e83c5016a0074009801f085e42e48e482e304ae0da442081170762083413a81191f2d210600e8013021d0da61b1908b1fd2105421783c52172095c13e91c905c6158c05b80b5014e007400983690232210415b8271021e3e5e05b80b506123dce1a5806100be01747d28fbb1f5e3e6c7d58fbf1f8e05bc98f484180ba3f0a1b4c84100c201747b9425786d2212c12b427d817202d402f827c90970b9400e8013062e043a1b4c05d06d121061e290b9085e10548458fe900ba08f4822825706d321048e483691f85210602e800f08a9095e1ab825700ba21047db803d25960242420c05d1f35095e05b805d003e097c12b8fb51f2e09847cc483f907e0c74184884b108242ee325928f242d41161b183c52172422c7f484252176472417190449f6b098c1358fb4a08b02d408c80b9218212c41d88dcb0a963fbe8228fef0bbd430600e8013022d42ee05b80b506a201a285cc021002618fc31e83bea1670084009842d09660eea296c01d0026190431f8114801f02e4030805d00421c64007852c8fdf1fbc10e508ba08623b2842c0b5014e05240e150838f7a41de91892169fdb01848a08fed227d41ce89783d52259416e82d83d507ae467282dd19507b246621b1c05d1f420d8c828d07307aa41d2824c227095d0d8e02e8fa120ee017c1e280b9014e1dc42b19075029e0f3c83790831002135c3fe8e3920120d8c824905b20a1420e02e805f0ac6053c828802100260d5429a83bb201210bc824905ba0b63fc2830c0b9014e11ea819c16f2065416e0b787e6a0b318643dd47b380ba017c3d950438a9a410a82ac57d0b41413e3198627099d413641c81b1114d410e3f8904309ce2432821c007078a410a822c65d1fd5410e05c80a708fe4652820c311022d16f691882de8b7316f431385b8a06f14547084771878a1dc23c1c02100261e0a819c0331d6e023a3e6c1730f993ff67fe90bd02e240127fec17302da3ff2003c007017202d481983d50b3b15248cd4007a0660f2c1ea83c50042004c003880d206e16741df9188a06f02e402f805d2336053c71c91e48b3b16741e583d5231116761eb83d5233a1674030805f00ba42b48a09075029e44bc06d8e6b0d724acc620917106ca072a710c48f0a2a38823efc6450d1d001e81983cb07ae0f5422d83c5101a12fc0108013029246748c4910f000e1f7c1df400780be42b42ce912f1cd61ae4959872d000e1d323efc0612282017c85684bf016e02d47f586610fbe0c5c81ac35322e140ce22e87f100ba40cc27384e10aaa136c46088df11aa20447d7851502923842819c05d1fb1407e0c0874ea033073c7735011867248da804c0b5003a46ea743c0b7016a0d841a947df85da1f7c7435003a4620b62402c8050cd91f3604787cd0201400639a821c9fdf19647f54fed80c201741ea8fba916322c426a84e1115d22c645884d711b13f8e99b82a88fe33f8c3f84fa9817202d402f85491f52151a3fdc8070ff6136c4004feb80be079a3f8c7f100be42ba3f8c319063a0c2c05a8061228602dc3f882ed06a645ca7f4c05d1fb53f8e05c80b500be15242a386591f53125c2674f93803a004c0884f918cee02e4053921308f13e268a191a10b5a468a7c1c60b0b793df619e92231ef70d6c7bbc7070fb53dd691882da9ee70a8c122479b80c215f42dd47718172029c23f476d830e062490f476b8c6618dc0f4445f88be1e6c3b84047808e030c03a47638ec61daa355c3ff0c0a1aac3b64f71814e02941be8057005d04ee09d81329ed3015c1f783bc989f143c2038c4e8f4f061c06f816d0f4d3d961db80550b253d862f88bb89ebb15ac76c846c9eaf347c2fc8af29a3717c468d4f5381a615ba67ec5f119f93d3e2f889b09e8f3d1c3a44f4b92a624ac07d89bc8fdb1f9c3fe80fb0fd93d1e37784f69e7f123c79ec6610c713cde34c91ea91c7184430988e29e6b12442b18505185638e2798c6450ccd21962be88649e57198426443af859a041c173439d873a0ebc017425b802e096a792c33d06b93c86040808504120a2243cc3ab07d921962e791fe906702cc052808701023c82405c46f0ae920163de923104391fae0d48174868b0d1443c83170fd51ffe16d87ef8dfa1f1c3354345868a1fba3fac65d099d1fbe18b87f486ab14447084345861e0c5c1aa8077015e02940118015021e202c1b7836506d6070c41987ff100a3cac3f7863f0a220d12402c023002a043c0408157064220147f7826320c11ffe1b2836f0fe6008c00a810f01020214041886502ae3c944028fed04d61ffa402c7ef105a20123ffc7ff20ba4154176822920b121967fc9083219a433c176826b218e08a4860480b862e1fa40118317002a0c3c08788650492202a795c08101063fac1318267208a08dc8204f2786820d3a792c081010a40440b8905a9e37099c13090189e27) (ReplayFast.packedGroup 6 0x233427388d484af000c02e805f1f4a03cc1e280b5003a0c542968fd71fb21c5426184df09ae0f1c7ed8fd104ae15b42ba85610ece3f1c366805d00be3e9406d80611f763104371926d25de029c00987a51f36014404c82791f6e097c7df81cf0e951e9601d817102011d9e1b580b7016a0d423b2c0b5003a058a3a6c05d00be3e9405a801d030e1b360b18faa8ac3095c02e85608adb017c02e86730aca053c40842578042004c28882568ac3379c4f6868a8a5b000c02e805f1f4a0c542968faf01b603cc1e280b9014e11ec20a85131fb2053c26b87fd097a10bc7cd803b0f9914b602e805f1f4a158c7ed84c31fb10dc631984ba862b017402f8fa51fb20bbe26184db09be1fc4477427d8a2a123c25d424b8f96019210ac26b0121028629786cd0dd5003e0e78210800b09248d540038006028428b8ed9078a008400e8013000a144c28883bb001e41d408b8311022107ce324866a801f0074009800f022e044418a8eb7118e139446f400f80ba3e841e7906e800b001400180a10a2e3b641e280b9014e017c02e84790a2a003c83a87fb03e6053c18d81ca801f000c1e280050172029c23c86810d0a1a247c890090862145420a80a10a2e3b6400e8013210a3e4c08b8315001e07ce1e288b11d6e231a007c05d1fb2443c814903321c9001600180a10a2e3b6400e801304960014842827d001e465488783cb0aa6462440384b32081003e1e2805f11620f3c1ea9187215612cc26188c6800b007400985730a220852001c0a10006092c002805d0a2e3b6402f8fd71fb23e942a784c311b215b40a48800800b145c76c805f000a0f5485584c310020c740a488df0ae6139c46c4005a0b6145c02f9195215a110c11e9073000a421488785530fc61d32002c0b5014e15ac2b686990f49000e05085171db2018402f8003228214b484a40038142003c3b880050a2e0f1405c80a700be000c72e90ad20760f3c1ec8371214a42c411e91cb08f642448468425006e061485480651e061ae2001c00f0142063c3b885171db2000c72f82e905de0bac0f983d90986200418e831111be1ccc42941f3800a41d47b1917106e21a2c05b80b50d320d4a007c77100ba3f6405081f3001e15822b4c3cd1fa1158628b83711db2017c02e89ed1bce3f0c7d284c30d1602dc05a805d0d3215a444d8faf06b24114400455f8c66164a1b8c683108215ba172c6990d160dac2b7400f80ba003c7d0800f20ea0f641209078849741440f9c05d1f41003e050800f03e61a0c28b83c50172029c420824a801f07cc050800f06e202dc0538241046e0adc12f80a7078a02e423d85171db2017c02e82e51fb23e94296c4c311b90b9620a82e3085e14b41ec912f05ca40a2296d131205a0b9601b8e6b252e0242171c2e323120f648c642e3879e0f448ce400f8a2e0f1405c80a7001e14b485c814905ca15bc23f82e286d33d8c1b1c3cf1ea10b8e7af83cb1ea1003e007868a84fb145c76c805f00ba3ebc7ec8eff1f4a130c46c41f38546017412081f30e2a09f47eb41f384fa017439c8fe682cb00cc3f240a186c6422c0b280a1000a0f140f98369079e0f548c38f5f05c50da600283c5232a3d8c1e5918905c70da47b941f386c6422c0b285610142001405a806100be157c2b182e3215a45048878f63030207cc8ce868b0e3e397c174917106c21d9c2dc919f0b5a24020f9c16505c6422c1b18561208607cc8c4803900ca017c8568563221e06040309141016e02d435f86a703720d5c120915f0e3e0d64174903483e7170402f82e3215a422c1b181650ac2158c8878061228211641c4823d07b644bc3b28037039e39ac91886bb0d4209048af871f242e09b40f942e382ca0f6484583630ac2158c2af80a1000a0b8c8898f6b107e1a2c7cc8e8722e93e6602f90b10302018472f9144907f3dac002801d00260c2441f868a9e1b198478642e382ca0f3c84583630ac2158c2af80a105c6441c02f90a51ea2018489e80050e3e0ba417691691f320d843454f99816e02d41a542e3814e0f1405c847b21160d8c0b285610abe028400290b905c61a2a75bc4df09ae2352171c3c506c60b8c00e8013022e043c1d88fef063a237426f890c9227018488e900d109700dc13587e59d6e1c6a2b0c0a1000a0f148cd8f67079e0f548c591972166212c2b740a1814209f42b0919b22c20f6412091a084fb416c120915d07aa457a050c0610142450c2b08fec8143028413e87e5233644bc2b0823d20b51f961ec83d50fca22960c68e5e8fcb1a5c34c80b7016a244c1a987e51f2e0c2440847e58612204a050c27d0d3202dc05a80a10fca43041ea8abd05d20bb41a989128fcb1f943a6427d80be42b485783d50ac242aa050c699014209f47cc8fb511493e6634c80b7016a3fa472f8f98a183466c2b2910e9fd3017c8468565215d3ed634c80b7016a0d647ccc91306a60ba455e4913a2de15848b9427d8d2e1a641ea83d7233611142b28913114a24348878359069d05968458363078a01747f4827d02ca1ce47ec8fd71fba0f1c7e88fb50d321a5c2b282411f5e3f0c7cc90c106b22292860c05d016e02d4822cfc706120d4a7dac05d06d2379c7b94f998fee204c40883591f2f1f3c4224f738aea212e345884182920074009883f85c6043a1b4c021002612cc12bc513077505961e280b9014e)) (q (ReplayFast.packedGroup 6 0xf410a47718a223cd23b3c63f1e7d1d962e18eea84ab067c12a400986aa002218dc03b063504ee0ca813a8ebb0cf4911474d83321e420cec67702d200ac92e80bd08260674034474b865e3c8239cc07b00fa376a396c45705320302390cf2b07e90fee01a83fa813f032404f471584c2069a385c1a50a8d1b9e02a81168d9b1b246d785f51a3d1b262f885ef1a25131e26c8485098d1ade491892109ca24ca010c021110e42fa358c511096d194e32986490c9e36fa33ad05b0e71187682d8fe50e2a3f9a304cb3b19a203ec52d460799da3b7c674452d806614b22b6d2790245044602480e3027a04422b3c4910a0915960cf81188ac3161401741e383c61872296ceb300c9076e0ed82248a03181c05f8608895317e423044a18d421c421ddc1c31e6e07021b9c373119a1374463437389c6136446c436f88fa0fa21b6c5790b860da682c8668811b05cc04643618d921c2c0fa42ef8a2a12ea172c487095109c635b868e84af1ac433642558a0246ea125cec30e421dda0c5c0b7014e0c5c15b40938c7a3cda047c4a10c7100860b9816d1ffd002602f84d1017202d471c8546800f18a431b82fc8007001c0498003078a02e4053824b031600248af83d507b245748b1847b05de406c01a841500421aec032402180be42640309137006a0074351808f047a05c489290d3157a3bec176915680130f140c580070006024c01a80210026095412b82ef1fda24ec35c86bb0d824a6435086ad047a41cc0e782130b4e00241df8589013309b40fa4009801202d405380130762026412f82a506ae070418e85de84af029c0098257013509561b080db01e60f1405a806104aa416c172827107b245148c9893b0d724acc620917506ca1e441b491a084e302d4138919112760d9435c879106d2466a172c021002610942a28e39077509561b08035078a0b947f6893b0d721aec95986a30d4208f48398255204e0dae1ea902884ab073c010801304aa09ac20a81f50b120ef2172c0b9014e11ec2128415006a019435c86bb25661a8c11e891304aa16941b54255803e024410a825f04c60b9412a912086d740ac8128369831e3c0a1b0c035078a017c85683d507b242ac03290b10d761a8c1778ff520c21054048826b047a4242177c0a7002610bc04d408d84d60232172c05f212244a406d8c408317001c049800305de1dc42b1856700ba27b41b482e5031509c6030805f215a45044529170831702dc05a806100be062c856914101b624ec35c92b3188245c43b290e50f4619d20c5c3c50172029c02f83cf214a036c49d86b9256611fc02f90a50ac61d948c590df03162b0a125c2710482092a18ac31507960f448cc4315a30e0f5c8c642ef85de0f541e7918685df46241e5919484e309041b782a3035201744f683c5016e02d4053806100be007482d831503821e441b682710612058c1a582ef1b0a0f648a290b122a22bd48ba43158172029c3ae42ef80c2017c8568ebf114a450212bd05b085e0b8a125c3c521723dac1e88f508013029c009809a800f024c003800921f6092c1ec910e8497090488940098006001c04980b5003a002418a8003012624ec36086ad014e004c37380988013017c84680db00c243cc49d86b90d761a8493686a3006a0f1408084a300124434125910707a20e341c59113011e401411e90ed0d1a01fc3f084292215092e010801307761054217808f2009002603090f3078a029c010801307960f5c88391130f060eec1df90ed082a16240e7808f03ea1e4c80240078126017c12b8009000e060485583d52159001e0498003006a017c00390ab01b624ec35c824b2566153439682ef2329001e0498003006a092c2a680068013095c00180b5003a05b4004816321c5002600e80b50006024c1e5816302da029c02f80131ffa421c86f809b030210ac870807f0882002212bc0b7016a017c12b8181030642741b5836106a10dae12b818100be06148578e5d00ba27b48e4877084af0f1405c80a708fe024c001803504ae1dec38242578a9a024c00180b5003a06d412b831582c63ff212bc16d00ba27b407980b5014e017c00e8013013610bc2148257062a46ec61e836b1ea242948e4918b029e4624261880086d701744f683cf1ec6029c009809b085210bc289809901e6017c02e91c90a06053c25e86370fda1ff4173838f0412202218ad0df079e439212bc0a7002602640b68035016a018402f801d04f20a040b190e12186434486f90c9210e0de473580db062a1aea049c05d0006095c0498fd8800f154c003431b82e6023a18ac07d03aa1a72049c05d078a02d4053802100260c5425184e1094e13947e883bb06d6024c28981c703860c6c477436b80ba017c07980b5003a053c2b08801100e3eac26885352375024e02e8de713da024c34583730396159434b80ff9db2237a049c05d016a00741b5874d0d9a017402f8fa501b60484371926d0d46008400983bb082a01ec0498f9b1c9a10bc7ea8fd708823c1a049c0db007605c404980ff04be0b54198431580ba03cc05a801d062a14b48dd8faa8a5b017407983150a5a3e6c0538013013615b43a588d702ae220a3a5d0371192055c440456d905240dc412456180ba017c0798faf029e05b43f3452d80ba017c7d280db20123eac0c387af0f490c5602f8e39118e134428b85350fe2) (ReplayFast.packedGroup 6 0x32a622e855c98eb14846af48f1875e0b9c165802e91d323c4474851911c131c6330849b05a218e25c7c339067a2e3a599cb3318ea32442708ca896672ccc27284e318e147967c891e50d21303e2728c0ea3e30ce4192497f866a25fa8f5cbfb06822e8a8f4c33d23cb0ce45ce44d3825e134a8f0cc9f0a3a32a2073c0e701d218e28efc60106723cfa5c9c2bd05762e4a6bacf1310892b0e3238d74934b2b0c3ef4405934a270214dc439053610148f14c8789ca26da635cc6b09be321a4e5c2d7095926964d284d7139528ce2678a330991475e32291cf8c9235ea8e5c6450c962fca8e3c5c316f9471631484b49ae719346b951c3815602a41a951b98b8a36ea8d4c5170eb9468e19e835aa32f3ddc348518b815a152a235c47308d603028b1c4dd138d458626e8d2a8b07197431c85618b06158275bc5851d6d2c865918955164136fe3228dbea2bb197c11091578b0616ea8a8c07307d942b63c29224a107192c84149c589b22712354d0ad0e6114be37086a90a5d2bce57985f30bde2bb28a2c75d243641428a1c5ff15e13a0674082da88e311a4238513d8bba0b1a89bc5190ab144c60568548a25346e43354479817a11e2892c5d7058d448e07781348393034c0e49121817a11f288ec4990c7142b63c284f69e3b114c2064eb7843616ea749c64b248e0b926b3d2010cd534be31e857d1d2534a62438f1c95a32b448564ce7840a167a645c4e309ca26725b8cd510be62b7259cc2bb0c960bc21fac3f509952cce6738c8a8f4b1e9459f8b7109c22d5a3d2cb390f4a139c5994b39967213945a74ce789ce31aa66cc9e1134a13844e0480999b2202475b8d2e99b334a466c8ce69a5334a46a184df199d336626c84e519b1339e67384d71acd34be69784db19a943fe322864b0c8e2fa287dc58103f2164a6fed2550a3237f2879c5bb0b6a087c30550ed92a213744a650e389ba139c4cc50e1933a137c4e2454f8a9e45f42aa91028a9f15442a790fe8aa744048bd855322fd3ab603f8eaca1bf192c3248ba49fab3f5421d50d38bb647fa868c37d0819433e6e185f315f13d5e7ab85f10be62b526c6cd8d0be62b9a866cdc10be62bda864c5f3156d174632f82210afa17442db50c78c52168a7bdcf7b0d21430e29387de95a317cc2f88ad0a18303cc3ff50b98be62baa859c665154e42c68208dc09ca71434729441186fa1042775c48f1dd52bce6d785f715e53fa67f482dea15f06c42ac50ad9a1617e45744cdb89ba139c66d4d5b8a3a356a855c65f0b0a18e2854c5270a3a359a2abc45d0aad3a1e0d88e8687a70f4c1e69186a14b149c6b0509989be3582848c50d092212d471c837d211b015c1de508b81e6485a843c58103f2168268ec6450c8e34725dbc5f1176d42160d88f248d1f17fc326868ea1070aec3da922ea0f306c48134bd589c62f52839c61b0c3e16d2465c8cb095d41be290868ea0c3171c26f866b0f861b542d746558576195430c4b6d89c62db26fbc57b0bfe16ba1dac59f0b420ed46fb50598cbe40aa1a1c34323611fae37287eaa04b191c812505185760b62822c4d909c63582821cd9b2083138c81dc0fb1e1540d61518282a067138c785502d889a15aa815c2210b753c2e4718f0aa04f0cf47814d95a04e36542fa8d0aa04f17c42f78d08a04b170c3344b75968a17c45ba501ba45a12b277bc5ff1ded40362e08f96a0130804141500589b229fa1a1c2bb06853ff628a8425089a12d4249849108251c8639084d09feb113423f4fef843a0b6c15d8b949fdb06c44ec4ced865a33b2759ceb30cd53fa6919866c9fcb172459e4fdb8b9229727eac413089a10f27e1c0bd06a53efe3088692925f06c4497417d810e12d425b837d02f9356e2908d5a9baf1d1c3228dd6985730ac2b74d6389ce137c6b14cd199a237027dac3351da122de00188b69f570cf47684fa599ee36f42e28db49bfb1e1c6fe4fa18bde36d2238c47101813e6e0d4835c9f334c343354f93825613427c8c651067a1a427b9c65d09910da62bd864706d13cfe90c87c89e6b0874919884495872b0c3ea4f2b893600ba790c6330c4e132278dc3a710c93c2e33587cb8f7a48c411387ca9e0f034c23f4f038e6a485a77fc5d911dd3bee3768efa919b0acc4664efb89c212aa775c659099133be2ff8cee9dbf17fc6a64ebf81f624d275bc4dd09ce3332759c5bd0f7919d624d86388c3b19d430e4eab81f6247a743c35f175a19a264cc485193139e619c86909c03376c90c86009b7f1f3c3354c39867230e262ac33918a936161c791fa99db0acc1454c9981f63262674c3a70b25337e2e885a099a317bc6d94c998c92380259dd08323612bd6105859295871efc4224abd955603ec6aa4a5b832603024f6d209242d244e07d8928920308042c948ef8402167a46cc2010b412336100828a919306c40ba48b18baa16e2443c073029d220e3f28aa69103176c2cf48418ff632e241fc5ef1ad1204605580a904ba00a40b1480989c2138c26a8cde900f13744db47fb8bde32b23f6c2b505151f962f78a9c8fc717bc6cb47af8f5e153c2aa8eaa8fc317bc6a347cd96fa17fc5c147cba45a12aa3d7cea90aa63e2a3d2c4e109c62cfa3d1c4e312b11e4e5bb86ab8bde2dfa224c4490d551e463288e788f073c6c64c477b889e3c2a263c649098d1dde22c8314842b))) (q (q (ReplayFast.packedGroup 6 0x39bc0b98dfe82e305c40b68e0290d73fcc825816f20a50d8601e826b06c208520dbc1b710d31a9c39548678052043a431c0df02412186073810e90bf13bc8dd440f833a103a429c0e314ad04e605480bd08f503be077813890a311348684553802e154a427c2c3064d20e60cf81628557074413082aa8aa700ac1de42d3805a00ac169876e8a9f109423d419b8a9e154a075c0eb033520c602491f49053264c4f181b1126920962be8cde8173179c05c4823827e04d607181348343068409b48218a6e40b428148199fc6019a359d1f90d6607ca40bc697058d204e07986b0870b18cc2828509070a3c72401c6370c561332400c51508791f5e36a87d68ffb126c26747f7a3c613223f8c4291c9d1f9e34b85a28fbb1364941922a8e5f194479792228dbb064c0b1801d1b9d00461bc80450021118615484610d7a1cba2cec18f0986487a2b3c0dd02fe057a12ac0eb04a9102e01a86dc8723032422684290136006c205436f91761d5a0e5c50d0acd064610e888d1ced02e62c6871c816f41dc3e9400980124a3432c87f111da017c02e81cb016e053c40040b780120074009831d021d002605b928d11da02e405a819109ba138c27380091136225c4498ed912aa151c44a8e53075617d444f400991da02dc0c884dd06de4a340e588ed016e064427384e3017202d400e80130cc23b642a38391021e00243fe43919db2145c02f805d003a004c0a781171ca616741c8886712aa0eac434459d91722554462439180c2017419e875d1efa3e5c3ed82a30b821c1c122881703d645120c8d28d11da41340c84373a43608720c8c85f251a0dcc41c81cb032223b405c80b511f2152488841918cc221d448b9027116e03ec46a40ff9eee480205bc0b701fe02e425f80b50b3902de946819106e603fc3f880b7016a237c3308875122e0d4c3ee40ffa51a06441b988ed016e02d428b839101fe196c32c835310ee23843eec33d22e10e460c888ed097e23e418e88ed097e20021b9c8ed114e1fc432c837283234a340c887f70a2e23b476c83739136148445441918fee145c47686430c4e18a440c866b0f7a48c4113819107224a2c3ee8519109e41441b981eb118e0b941c485950b26236a3eec1910fee23b440c87dd0722190c946805f00ba422c43647dd9006147440943918cc2235a0c8c8190fee23b40c8850d0a1e190c33587bd044e0e4482088d08723000c28b862700be2094410882309a220a48fc83890722434c41847b3866a23ea0c8c19111da06c43f388ed0fee2064321819103621f7415d87ff01e61eca41ec05f00ba053a3eec8ed0a2e1f74290883c8fbb1f74427c05f09a221aa0c8c1910fed1f7633088288323190c476866b0f8e1c1c3e286f10aba0d740c884430c52145c3de86f90fba14140a880030f5a20d42118dd88fbb01e43ee48198fee20644304817a43a205a40cc51711da017c29084d110a51fde3fb83090c8619ac3dd91b510a22064430875d109d206642888ed0c8619ac3e286f1215e1fdc946805f00ba072c40c814f05764302428c7f7251a190c02f805d10a2218c845c2bb039648e43ff48e98cca0c7a3fbc8ed251a190c3fb866b0f8a1bc485787e691771d1447d48af81f6485a1b9c003115e1d0445d88e9211612e21b7c003115e18a405c80a700ba0dcc3a088bb06de23a600188af075623a247dc2bd064d23a62fa88da918b0eac46285f511f5235e47688e90a42147446b48019026148440048f9922e148446f487790d6148443b48c18e8a0c9245bc659017202d445b89551db223042a38e53075617d447c48718a2a12d2434c8690bea21c2949c117029d4a3618b880c80030004090528b8a2e3b62944c05f099d4a1e15e8618a50b143434552839c6a1ef2940c1e504b90e1e0e78387001d233619688cc811b00ec046515d8baa4572923c50b248d04ee071813a8edb05fc3b6527f8302487a93ec5110ae949ee1009054a4f3012403a5277a3fe421c1ce527581f60872937c32f0d15482e905821c9bd337a43344e819d024802865cdc10be2348a3e7c7cf1e6132f68789057201632f48494e5f9f5a436c8658e5f211149ae0408087087549a604180870a11499e1718fd8a4c704b48275261825a133a33ad1550ce9497e1d891fea4b315f482c52578afe0e8c8ff5253845a0bf2925d2910d7535ce3228d72a493145c2b752058672257288ec491092a46ea854c58103f6168208ac057022931d68548c751b0531b69028cc29587198488e46538ca62b0a14dc29b0ad531ae63584d909ca31b2923c5351cd949169378100a46b14d42b752338746124c25d51498bf217cc610511f8c261a4a809c5f90be631fa3c1c7832292404c135911ea443021c910522f86720c9a916c44f0a91489e31485ba9e7b125c79e416b82d6141a23cc0a908f1066e0cd8132a4430df4017521f81b60482909c29704b91c6638c80688e6b1cd416c518b8152462a278c7450f6a13c41934d738ca635ca8a3d0d506b242fa85bd11b1fce42dc38f91469c2b194470a520598d20cd45fa520186720d728fdc0df203d47a632f91550c71357e8f48d5ea1c70ce45c450e1a1c6438233ac6610ce90b2e16582cd005d45561679154813b014c04e515585a200ba4cec99709c62672894c645225143a68aa9181064243a2138c64504e1357e60483411761) (ReplayFast.packedGroup 6 0x3766361806a84230bb4108424f830a093a6e5c44525c1371e176800e88f3109423c4cdfa4e2019a127c443049d336603e92e099ab0844938806a999f1dbc74c41a3834604ca005c00b04211c8e13082a888a7093439186048707114c1c1427780fa09da428c42510a1322e70488fa98bb069c0dbc359030606da4ceccd9133a322c27389ba98ab248c49484e312652fa662a8cae912b225462e833517d12e5e5f28cb1066a315a4c9c99317520d046004993867a0ce45ca497f912a0cf419c8b9692db257c4bf899292bf257c4b64c6d9abe31b2666cddd06b23782594c4e31652138c07d8a44996f324452780fb165d2b5e2fa8ad695eb2bd44e14c97a3ce004261dc04f022d0f06029863d0c7e0f025d5c057022d0f061be83c0966b3ba42d68f6e92bf48144af4af59d7e256a52cc4871be613d20b5c54702d6030252ac0cf24f1294e19e90e2922f2f1c61983351925244661d8bcd066a325a483c3c9232924160d8923c860f226442485c1060e08042cf83a7117d0c1e45a83070b82171c93d890491f3080c41248bf917e17c44834889890a1364255486fa362483c8d5408b8492022a435c081010a21ba045c08701020214041808b202a3fe41fb815711110086010886a91c314541d8926a90ef0eac56748158a22385a3fcc8770eb910e60438081087105ae33b80b3015e021c041816a8fe70204042868305110c1e183831312210c1e488831d060d1fa615e8e80862b170418a4307860e02bc05281c10fd10c1e18383448fd30054011810f016202bc04080830fd2205418583190fe60d4c3fc833d103920e60b781b48f431a0416343718a2a0ec41b88e0c8e4b00ac24e8dcb1072140a2dbc3b715e9165e14480c7013514ee2c081fb1c190b0619c9197240103d616080f505b50dbe19c836f2401012e065804a88bf16fc2ef43978c3e186c815436da38e2dda1b1c7a1200618542cb428f851e16da0ebc1cf03ae0b6210bc1cf042d01de325928f20a101967998ed31c4e1c9477e400d801a01dc032421f8c3618842a0812f099901de10f800d11c201dc31f80fb137d01de31f86410c7a3d2c31d892312661adc48c84a7094a01dc49685790c8e19a41b687bd05ae1e842cb40778baa01da12ac6850cfe14ec06040658c82255a006c00d043e090c7b5400d801a379c03283970c7a18ec1b180670d724a6412a85df046608f42d3840b9dd24bdc7634255843e3daa032c39704aa102c0a185a500ca1ae49598e5d0b3a3d9a205c63f0c7a0ee4217841500ca1aec3518e1b06363a8212ac63f0c7a0ee420a8f5f07aa102c12a8e4d08be3a8212ac68504aa10e2205c61b0c7e19043108143099e333459a80fb14a9095607986850c3619fc31d863f0c8218840a785750f4a202448b840b0992138c12a817114a5102e66780fb14b10e5e01a8de6801b01cc47c8bab196e371c0068ea1072e15547af439780e623e45d58cb71b8e00341f483c519be1a1433f85750c7a3652021cd410f5e3354753400d878a0f7c7a88043094e379c03386bb08161a9400683930bea0e5a6e3c07301e623e40a78ea102da13fc73f4cdf9d4210542158de708bf00d47ad8f5f0aaa110422f4cd58aa215547c043c188560f0265bc07311db0fb41f788ed180710bc6e44bab843e3dac1e2821f00e623e4601803500ce1aec351823d04822eac70d81731d41300e3438df51ba2371c11e824102e637541458ddd04d627e25d5ce1b1d8e05847914b79831a487a47cc8f90c3618840a184ce95331a1433f8a5f837614f42b749178c7618fc3208cd5167e03ec52f45b58c9637a210fc21f122e18f431f8a990b6a2dce2e48d46953318f431f864109ca18243208fe501f629722dac63f19a5087e47c85c1043e01dc2da8130924b18ec31f8d548a7714ec7ae45b58c7a27942e189e8853b138c4ef41318c7627ba03bc9250c7a187c30d863f0c4216d42dd84cf0992088414e81a308ae04c403b80170056030403883ef07da11c41e0421f8b82187c30d8b791532087c2dd4a998c76300c6dd863d0c822eac65b8b7301f62a6265bcbab0c82471c07d8aa29807300c48b4c3985062bca4dbc63d0c7618fc32089b69807170c5d58c030c7a2a72601c63d0c8203ec5bb4b7991f22de448b4bab8c7a18fc6a385c31a992de62e08073124a186c31f8621099e13241f7812b025201dc236831716f22a542718a7696f3145c08d864116f2138c07d8b6e96f318fc3208bc3191e2d546ab82bb067a1cba52bc61b0c42132422783ee936f35245bc80fb153d249630d86212511245e31d8aab0c7618fc3208d5501f62e0247cc8f90c822d7407d8a8291f318fc69648ed8192030c1f741bd8d0a19fc23a81bd0ae9238631f8641129a249407d89b691bf197c17e44fd866a46ac1ad824720690e0e1c184fd0825236e2b285028f6300643d848d781e6384246ac515076212d233ac675005d231e1228073063d0afe15f82da8ebf0d643af48c58cc222ee09584ce8fbf18fc33b92848ec714743ef43ff92460c2450d439586f20ffc3b183948e331c641be80689173123c70884b500ae214a45bc48f1bf522a62718e92914f0d54288889f80ae12d2262d1f9090a131244dc34105860c9244bc26b23dd225665b8c0306822eaa449c515097921de7bb8f2490eb3d4c2b5486d992a30e46bd417182e2)) (q (ReplayFast.packedGroup 6 0xaf416d87e90e6206c48da8f19064e0c940a885050a2e288c616c5e50d292f663448bd9185714d473644cb865e0cb4344825f09952eee61688af1469132e2658b8b9f42370a265c8410996299e28b8e6c899712fc26587d30faa1f6c918870d0e0e1e4c20489dd85760cf470a8f7d06ba0b6c46dd27f0d574b6c37444cb8eba10265f085ef17d5007e24b8689065e309c533801e84a727ac06bc5ef13c9007e3558c4f0d12102424b9269065e0cb4341831f1c22277425a8c2b1172236c0a58149003e07dc2158425099615048cb80d7050a094c0604b45812e043a57fc25d050908be11782950509299e1978bba8d57125c3448b8b1c72236c079868318562b3c1cd8aff058e47bc62b832f065a30943558c1d0bde3082355cc570d560cb45a28c7b14ce345c3f481b11a112d1610e86fd0f8e315c24b85ef204a3c747b98d188d570cbc3558b44971747bc3449091092e236c595855309752bfe62b832f065a1a2434185c1092e38e461580f31776309c6128aff1715309e32c8bf99172133a5ddce39092e198478684cf01c631025c5cc8516463cd45fc4aff97162d2c5028aff16262d0c19c81b10b692e2e5dd8c2718362e2c83c8a2e97770af479a87330c962eea612cb4914da30946418d0f2086349a8f7c6891ca60ec48f78e10902320441424897839e225c108519785620ad40b549dd892e49a47088c2b20de00260048fea925f24bc4ee4c57a32e315c71c51f593be263c0d8893098af315c8cb841523df125c34484b50746236c19788b91e3a132a8ecc62b099d465e62b91970d060f0e32c83c2a32f17c48ec919723de317a8cbc32f17022d542718b6f248e14d48cb51efa3b217c419686890d0647bc5558d55197e03ec6e287e9035206c491a8da6a3df0cb46a884e3230e145c29a8ca7152a36a407d837386e640428f1c16d240147668ec91e30be2354481d8aa6a3c717c46e051df8712385a8ecc5f1065e2dfa8eac3391b7d46ee54e8b771a8e40ec6d9504383621fa25cbcd4b20862a824c9c993172d315e196832f0bea315c8c3853523732a746568b771b6a351c6cb81b1208203ec8138db317c20c344f24fa980123ea26efc8c91bbe32c28cbc4ff09a1315e34186891c7230ac8c3851718ad461e3448e6d892e39b427f84ca9857491c29a8c2a99630ce447d4c578bea0cbc1968e3901e6315c6cb8a9d1c7203cc197832d195a2ddc0d887e918a5315e2fa8cb118ae2a846cd8b7b0362087439b86e50de249040bd51578c56188c318863725013f6e7ed8a9c96572cac28445578a42155a871c3412445434e41f8d76979b192c3228bcc9b2731d46c9506f820a0424017483982fe20e21fac51107e9048e0c081228e4b193c83743978baa0e5a204c4090e492aee0cc8aba9043142c41048318c66489a103c32f040d04f609e8830a1a300cc0334c038cba455a3f8c44d0fe1159e0b685668ca7199432948a7891e229a312c6250c5a16ec28040c98192300a830c51109793cf63249060932f19dc79e46538c8a194a202c9970809202e289880aa1570b3c85540a18142487a7b6c0c51b913106087811300ae394a431c18710c529560a58a5480174b0c7b6800b1881153e02a810e86fb014c1be842b07790a66226854e83bb0a640ee43cb879643441e783c71fad43468c383d51fa10f2e1e59188a183144434b856a931b144c23783a7086924be497898ca1171c341784481890207ca83bd1d5089e02a42a448ab83621fe2077c0ef115612da673c5db19cd41361cd84b4a06b0e9c477c5db11dd40b62ed8e98a057080480cce0d0c66235280ac63d23794026288856aa0070cd4427816d1da10fd645b8355091e0fd27fccbad24010f2e1e591949fe70cb415990089fcb03ec0ba4fe39b22055c5564f819b26055c5574f779b7617fc6e0445188a211fa643cc9301f629424ccc58504b9265e4cb84df190d265e4cb84d9133130f603e92f890a30c2417f81128e4312441aa8535187a2144390857287eb0fd42b74f67899e038c5194f5d857a0b727adc2c30f69272e11389cb0f693d4e39787d30fb648c43a28707043a48043d3922e9e5f25545fc4f139e2648aa779cc91061a260a774c4e7245523062f288c084730ce411c41b7836e4c9a75fc9c50b0e481c00c810e9d330e9c2cf4e93a46e1f4c3a2878724852cae0b18169033e140a190c0ab16550aae1ac8321055536c62fa85f11b61236e46d88ea9d0337c410485929cff0cbc10488f09c87031404dc04f0135382610486891c12390c1734ba5971e2e923cbc51d0f2e13da73bcc751b55181e3038e770b92171c6d64e77a37236ca673d277210e37c41ce8ce685df0ecc1774e6f8d0210f2458c2211161297e341868914bd39763228d909c4b0cbc71249c58056006c08749b388de47624d6cd070bea361a403c9ef100e27144dd480789c6201a4d4c9a9135a138c4d943cb87963f62727c48f11a9385e07d923b095d38261d183b7096623c2701c64124dd0d4698483509bff0e944494df98c4e37e26b0cd030bea35826fdd21b244537ce80c827723bd37a617984c32445059e44d9305049a059c0af47dd87121f72103c207021a0b9a4b6c20110490a7e14f8ef2882310ac208495f92be25b419e834112dd1d7e0b9875e8ecb036c1c3c2ed070d181e303876519e9085e10b803719bd) (ReplayFast.packedGroup 6 0x45e48a6912b22d6218c1bc81d1006e1eda155c07b2296449c8b2915b2136074464b8862830f05fc1ac81b926761c1484992c310c50586196812b027e0d347f8906904f20a0413f82aa82bb018c19680f3029e04ac1a6910f02da061c381929106ee45c4044c39d16462942008c03b0ac622ec2a684bf0112057400891e710c60e1a0aec54d1176158c01d808901ba01ec00f84bf065a1c14381870125864a44431816102da14b40958145069a3e747e4827902ba3f02296cfa71fee0e4414080c9216a424c853837900821a3411890968023153445d856300760224008838782c2061e0bf816d036905867d98145211d004606e80f30076158c03d88bb0a9a007c196811b030e053c0b0852d07220a04064830904620d341c381b5222a43c400891088a5b05442964161830e03cc0a8854d02c214b6803802103690586079811b029e061c2a6832d072209e414080c9061208c41a6838702c206d4878416183a2073c89a4089803e12fc0b088632586479c38280890a5a052c7ce827905023f040e88fb88a5b3fc413c828120be074482b408982c2061c06f807b0a5a052c8298089036914b67ce8391050203247f08fb900223f4a044c07b02a200841c88281019241ec82b801120e100ee45d854d097e097c044816f02fe20e44428705007600cc961886302c3058409f814b1f4d058681e81451f4502262b184bf0a9a02240a8816110c6423c0a2813f1f66008429641618112054437189690d46052c11f823b004243f40b090f08acb22ec197868904be22e44d4868307ea158c1aa854d02961592591c341142d159606484bf0aca40a44b488631f4e423c0b7852c92d34b0c8f387050d7e20e496e8fb28acb159487248bb865a0cbc4b488ba94df06240c3909e92d31a241aa88a7021e038c2478968917724c400f832f022622ec29e907524ba0cbc2658a6102ae4392530c9b901f6253a265c4cb12850e1e03d816d01ba423c880911521e2442487b837900820e1a522d053209641a4155d05720be0aac831486590ca1b624d4c48f1ce126760ab89d6932f19840f34875891e309a36cc8750db125a661381e70cc20c7a45dc6830cfa1a1c34488750ade0eec432c19509a11f3e0d492488f370d743ab875924621efc6f64753a47623da37ac327064a05640e889688d971a24343867d0d0621d42b7819307751826587930515f910a690484288a7f404472d8cb089ff447c9174429996e087459743c3866a213a1cec339066a28a218dca3b09c2291217dd201122e0d72150c1b12401007e1e1830b230e14d428b83c3003e315c24b832f065a0c6c15082fb184a26a409587f51a3a10a41ce8c7709c631e21cec5c10cd21eec8da839d20222c8a214cc1509c6306a1cecb1320222d2a17dcc250b821f3c1ce82fb18ee305453081b118550e7663c84ff18350bee2e087cf20820bea150c31b0542461c29a85170786198400f8c57092e1a24934832f065a10a4854839d117626a417d8b491a3a19ac3e286f10a7e26021cec67d10ca34bc3cd82d1073914fe27f90af183513fe62d91d5164510a6366831b8542461c29a801f065e0cb481a831a85430f0c330849711760a8218dc793237217bc5538d5121623682150cc57054226c217dca2f147a28145378a6d057a3182150c2a105eb25b412942a18d12461c29a832f07863ea42a0853f232e0cb40e2801f0226145c3308c57092e49a4277868704be133c27f812d11d60c2c17a82f905f626744cb831b004209e41408e4d012a025c214816b1be20a842fe8609105209c46168b3e8c13414c87891090b2a182218dc99d124210a40e28113221e071483a831b0ace436c86a8fff228e00ec3a9431b8dea4a9435686cb063640840d3901c8853011c2148e4d079532161c78e1698c319148ea87ff182a03ec5174c5b962647545a54c4f8bde3482616cc2d189e087465b80fb1a9e350c6a98d590c9a17fc0d882c0989f31346048c6918c2316c8578e750d1d30b63988737236a1bc461690af196a32ec3478cc2985b367c6d1868f1b5530965368b4999fe2d2407d8c2498572ccc591cd1114de410468047cf96462c4c5a58b4906721f3a5eccdd719612f062f78c5e8143112c0504b339ff248aa533d20b1fc9288e2ec88d8915728e4619904118d1132e48e80fb12e90f0e00f832f065a0f0c2658c070d1230ac45589dd985e28dc07d8b1c9157312c6338a3720f22c72265c3c3065a1a2400f8c57065e22ac66084cb068231dc5918a3d1cda03ec28b8dfb0439132e1e1832d115633041a082c3092e132c313904f13ba1322265c4cb206a007c1968689099622ac1e1832f19820d0461582c3092e288c599820111b2164c2e0838914ce488c3e787d3196e41246484a238cb2132426789dd8a2e046c39748ab8d120f0c45584bf09de39b428b8a230a6a27746d44a23866a0b0c7a9875c93bb1a241e18335115639b428b801f097e097c511875d0fa61f543ed92310e1a1c1c4ee4a239aae2ab40d880fb1e0522ae19783c314461a245338b831156283a511c68918562dba1e1c32f1612007c2658bd90d06288c5c68a1520820f0c5ce4a23803e132c5ec868314462f1c514904107862fd2511c32d175e007c5ec8339057a125c3448a23144a06c407d836f06ba05443ab87550a0a1d148da8517178230b41924a238672))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c918874504960b0c982872f0eda218c37592c30d8e1c1427581b505ba49d45b2424b8eba1f4c918831d0996485c4a14153817200940a98339063a25720a9c0b9004a007c197824b02a60c74089424b82c2092c58189fd1602055c24384f70f1a1bbc37f87d909fd092e15e824b14362ef40ab922f07231d2437f86ef0fb63efc27b424b81f60c7448d415381720cb41a68025003e0cbc344868304be41ac29e925d208e11245c88afb142a2e340a984870d2a1cc43aa82bf06ba06a47888575072209e4833905d17320fe41254695a36a1e1434a84f50bc62e62224c0b9003e0cbc3818a1d13fa08743988737236a1e1437686950d26193450d848709ea12b42f18379083a1122381c0b9065a0d3400f906b0a7a49748238157063a258a380c53d09a51b2e4ce89348d530204142468d82ae34dc07d8b668c1f0d745d6884481730c2405c46099a7203ec5b443878be22d1a1bbc3390fd20d743ab87550df246d491b821996ce48f450840b9870e007c197832d0d121a0c2b282190c1202e428b893513ae270c1bb895a8c130cbc57a4219865e007c01283870616159410c89ef0c12145c19c92370fb61c1c900893114c205b47494609865a1a2434180b981721b6210cc387004a0ce4197832d003e0c2c2b281130cc20ba434486830c12145c2b78ed90d961b64057812f032e134c401904720720bf424d8499046208640178f9f00621da2304c3390c1e18244ac460f86e6270449989d502ae121c7a38cb08c1324640c3894e8acb229c1aa810f01c6265a296cc5f073b17c46114387861225ea1c0cdf10a590ae62478bf88287308c2fa8c52817304bc26840258cfa0cb405c8143004a0ae434186870d120cbc00f887506aa03cc453838105b61cc437e8f190f8e0e1c1ce8565149d0e7616d86fd0f8e1cdc37287310f0a21145288ca1247a055c0d4856f0a2e13dc3088732870f302c4228c0885730ae415d82bd0ece2e1a1c0c32d0d120cbc05c8875070230241c38c010b9217d47978bf687030cb400f80b906aa03cc33e86870d120cbc43a8143004a229c10e87311e320e041ce8565993e330c0ab88fb1abe14b66388f0d021d0e7605c835501e61a24196832f003e21d40a18025070208743988f19070e0e744aa8cad07eb17d4640439d98e617244c48c9b0612055c4c988fa870f170401288d8870317041968a4f0702236452343818b9217d451d8955147902ce72e8732804b0e1c05c86271fd626a41c086830cfa1a1c344832d065e007c1aa88a7091e009405985871d7e07940ef8a5f07ea079c8fb857501920a141588c348167189c7f58df101c6413a012c3810106009405880b3060e207c43d889d115a228445185870c1e055c2ff859921d50e1e196857d1081050e197832d16590366268856f0286065436c40b981721a24341856f065a0364432427b82ae03ec53340d981721a2434180d88173007c197832d0a2e02e413d8984855744f4637427b9306247c13d896e854b44f45fb427b890e0a9205cc32d19820cb400f8c9d017204ac330827b0906133a13dc27b065e02e41868517065a0aac6488b25147e191415e815709ee1e243c687130dfe376c2f38c8c855709ec197832d0a2e2934152cb2d02ae0aaa05cc01f0a2e0cbc19682a5063a02e21bbc157090e1aa410e42dd82ae121c14040b9865e0cb412f827b149a0b745d380b917450b761a082dd1922061c64442dd8ca20d0405c8b270d2603ec05b42ab89ee03ec70287888173121c0ab84f70f121e3490486f30dfe4c143048ddb17620af407d8de30c8a0b74389803d01710a965d98a5118162cc46508c93190e121c0ab84f713da1e22140cf47109d09fe5c388af161d09ee1968c06830f055c7494155812e0ea44d940639de62cbc64f8cb70ea500460088309117500ee19789dc802322ec3448683002215d40d4856b0a2e007c52f925d097e0cbc196834d0292050c0a683550076018c83a81550ff2058657d8a1501f62e320aacb1f147203ec61940638a2e12fc031815501120cd48b841558672480486d917b213e1d5403d80dd14de46d434a84450e9d02265868a2901f62f1a031d04b20d2022419c833502ae2f4a01dd25d00c600ec0aa8a1715fa2e9c5d180fb0ea505561a090db20d23f2401a834105863ac43974063a4ba2fec5158b0f17fe03ec825903d20fa29640aa81531d5900ee6508b311926321c3a9401191760c2400f88bb14be4974008803b04fe3ffc13d90c5007a1534196825f069a436c03190bf03062214010813f029608b472f406391760cb4031403b91760c2445d801f14be497400890d50a9a0cb41a690db0076451c031c74d00c500ee25f825f007642fc0a48143029a412c8448fad127649cc5bc403b830600ea0aec1f703fe00ba008c8bb0d061a2400880d98ade018e0a184d080770a9443481b8802300ec2b1807b0aca22ec2a6801f065e00440ae8063200e414c1c88279050230ec064911521f243c406c910903a200dc74f8e6a80c7153445d8563007600440ae84bf02fe05840318ff710c61ba496191e724ca1c1435f81b9030e407413d8e6b2015061e1968e6b06b2402c810827504520d3480b92f3201d018e2b188bb0022018c01d854d02ba05840a78565003e12fc197832d04be0e4413c828104fe30ec06480d90556061c954807b213e) (ReplayFast.packedGroup 6 0x2ab206ec82b150e2a3459991d50a462f640d780dd02be4a9437040fd92da3f6a07cc51d23a9036e2e485c7151e25b4548403b81e61a24708803a817338f458f40258d1203cc708832f004a2772050c0f314562c3c07d8e1117f50096008832d004a03cc1978689014238445948c8e8143007c19680250c960cbc05080b9148628042438343210619ac0f5858d0aee1ef452382271cce164a05cc0fb165902861968025191e022634488d6804b0b0c32584bf04be0cd4012808923623b4435a87bd0f761f1c06d927f0e8a1e1c39d87070dc61ba48d5884f05e20d6c977926d0d5a01f40b687a703aa407c12683f909ea121c39183430205022619a82c30c9603cc00884bf065e1a2412f8e1101121d148d5884f01420d7478a87590eaa218c38686e305e24bbc0ea824d0bce1864252801f14ee055c69a40a18586192c19a80890e8a213c3b680dd235648c4332816d18aa0284179870d0eb20d6c15487290e4e1cac36f92910d4e1eac2b381b51152281c080804120a102860b681a901ba01f491880f3023649fc3d3814f0dc649b435080730f561e94828804103a207d434e81010b1a12344e54089866a0b0c3258088804b0cd4161864b097e097c01280898e7a1d5c179835d11b60d6a012c01f01e61a2425f8e1101120cd4161864b065e097c3a291ab109e03743b6802506ba3c543ac88630e1a1b8c17892ef2522075412685e709e218240af4025866a1d14427801101e61a2425f80a11c22192c2a8816d14ea129401240a1866a0b0c8d88ed10d6a1ef40c280db24fe1d1496191ab109e1c1403e816d0f4e407c28d81b481130cd416184bf01122ccc8ea922b0d6a44a40c287bd24fe112c3a292c319b246aa044c335058612fc12f80890ff23df446d872e8113007c00880f30d12384419780a1016e02e469988cf14ea055c29585290f661d1404440b98a3a34d205bcb4f0a3a2d32050c2c30c96004400f832f09c612940508b5f141621540ab852b0a524c143a387bf0e1a1c4c42291fd03b216ac77340a1803e004432580fb150e20bc2958529004a022619a873d0f7a1f4c59c88451f2216b46f940258e8a3d6c8d585e71525004600f84bf065e0cb412f854d0022009405c8153011202dc1618335043203cc1aa80f90c960ae412580fd24621d1482891ab109e074406e876d01420a0453984a5094e272c2f3816685030cd407e8745109e0374918905123560744020864b05860b0416c87f9050213c216cc6890d0606a42b781010a2e1b6c39792b324fd0b0619a80fd246241443a291ab03a2192c3448683090e129c4e585e7050206a42b785170ee63df2140c5e70c960cd416085b50ff2112c2d4845284971a0c34480f306aa03e419a82d9151a29ec2438fe304960a0216cc4bf0d061a2407983550572192c19a834d0892132c07d86090e7a1d5c3de8a5f05f6055c59c835b0cd249740d49251041e0a8c2e08575103a07ac46380c919ae0f3486b42b9866a1a2434182b914262da45ac815705ba213c28b87450ade1d5c7cd42b98c960cd42a680fd0e8a46ac42780a1140e282424383230bce2dfa050c2c30c961db40ab816d05821fe40508f1481f303cc1aa83350d061a241a684bf13de297c92e82b9170a2d9c5088b5701f2055c16e84a70a2e14ac29490d70ad6151406490d91ff610843a842b98572356407d8aae85730cd41618651057248041b782c10ff21d5c3468a8b09e2178455442b9866a0b0c2a681a90ade145c3ae872f0fa6060493f87452586213c382868d036908660448025016e0cd416186830d1202e40a9801f097e0cbc15c821905b61cc48da873b1e32213c39c8f810ca21fa48f2875d1c2a112c8fd4219970a2d9c5088157260a1d2437f86e50fb608643e7875c8573022401280b7066a007c341868902a612fc197825f01be2e0c07e8745109e0ae40d483771e2a145c08d84d085730cd416184bf0ade145c7be872f02431aac43140fd8d121a0c3ab87d306ba1f3c80840df8c960cd4161876105b61cc49188f190eae213c1ad876d01be1aac09040d9a04e485c0d487310ade46d48d440b781fa009404480d90a2e0cbc6338b1d016e1d7206cc32d0d061a2406c40fd865e03cc1aa89dc8113009419780b9003e054c5cd86830d12022419c82b90a2e0b6407e8373144e2f440ab8391196103f619c82d90a9a03cc1aa80fc85b32c0c4fe8187161503f607e80fb064e2f140b6853e81fb0af419c8a1d1036289c50d86452022121c07b80fd0fa61f543ed871324621d143c3870705b213d4900837b0de90ae634186890ade06a415c80f306aa2c24512832781f62ef40ab836e85730ce43f48b0313fa2c2c0ab923d0c8a1bdc8da8f190d2238a42f28b7e81132f4c5148b0d0112055c10e87310e6e1e1478c86e51bb605d40d4856f0a2e13e42f48bee82a702e400f832f065a1a24341815305722e7c5e98a29161a055c044821d064e1cdc3f5856e811303cc1aa8088864f145c58682bd14522f4c0ab821d0e621e1478c84f7064e120c2438c27122d0ae60a98025003e0cbc15c831d12b60cd4265821d0e623c64365884e899703cc1aa8af488930b0c918874505b6213c079815706aa182215ccc6702a70cb4344868302a6092e28b80d882a7196419786890572009433280110a9a007c25f832f02a60cf43ae86510ff2)) (q (ReplayFast.packedGroup 6 0x21d4647406380220cb4012868300c6138405086590b460a9408d85dd0635046e0ab827b24ea154485687308143128c0048011003e0cbc1968c09149e055c08d922508521e22031c0250012007c197832d09461a240508121061a018c604412182421df437e8eab043a25ba090ceab11ed028625180a10ea6048465b40a19456028413f888d11ed048607d831d123d0096197832d0242009418e8944804b0cbc0908011003e050c58e8b6f16ca06c40ab8957061a0094584415f82ae00920a1c32f141d048619780091701046e8f08cc281fb2e7483c8c6881f3482c48240f19b06055c06f8bdb1e1a277a06fd21724320f0a06ec48711ee48946e984ad09c2146c2f4841d0b2a01141ca40db996223246d540b786de356203fce111a85009619a87430785002605b80f100fe002401280dd09ce20142e385c901b60cb465940db865a25b465640b781e201fc00482bd004a004400f821d0e621e1478c80db01f202dc79a87330c2239740ab8ddb09f617a46d240b7803e009403f800901e2036c07c825f097e037c00885c70b9202dc27280fd1a7a2f5c78689da81fb25b46cb40b781e2007c012807f0012036c07c821d0e623c6400887ef1cba055c05b40f9843a1bf43e387370dca3ba47f188c881b701fc012800901e2004407c80db1e6a2a5a07cc07f004a002410e86fd0f8e03c41e284e71dd219b491f80fd154903c603f8009004a007c25f868904be037407880df01f2046c09088770171048650c8f0d1241046e10e92310eae1cdc37282a1120a338c344887712aa26b207cc07f004a0024078821d0e6e1b9406e801f0236241407c411b804a01fc06e903314ed03e6819821d24621d5c53982a11a7103c606e807f004a0cb4078903318e6323c03f80250012007c1968955023603e41fa8f0d1311046e10e87370dca1cc43c282bd065a192c3ff83f5148e326c63d8157247a05e42a8842109f103e65d485f5174103c600f832d01ba01fc00480250d1203c443b8c7281e340cc10e87311e321e1415e8c89147e055c0af40dd80220cb4653807f004a002410e87311e32004400f8a95016e055c6c040b7996236a201ec21525924ba2004c011189602dc004802500fe00f42718c2e807b3c2c51881b1007902de004807f004a0cb48198bfa80130cb4603807f004a1a2400480b709ce28b44aa8877145e17d451a40b7923a02dc3de923105b60aec7868a148173255436640b7a45628e2004c07f004a06c4004803d807a0d7c7cc87570c263dd201ec03d016e3acc3228c66816f06c43cd8591016e19ac30982db0e6e1b94378817502f601e4857855d0312110c12840b78f7a1f1437c92310de205ec15f855d08460d8201ec1b10f36097c3368fe90f7a1f1437c86f102ea05ec857855d031200f422184230ea1002627380b90d12384419784e701ba04140088009091e12d402b807f004a1a1c33e80b7243a1d5c3ac92310f7e485c16d82df0c2619a42c880f117120e0460840f190ee3c347f740dd92e2255443b89730bea25e205cc68910fa255443b887e816f3c3405b8a53182502de344895510ee050a044c5f5184501fe0128011003e0cbc1968689011203c403f8b19161e2c5c05b8b150172139c588895510ee2c4c2fa8b1a817306c406e835d1da21d6c57d86f1017222da06ecf0d15f60cf458f40b98a2e42ba05bc1b109c61e6405c407f865e00445b780f10112007c197832d0cca009403f8b27036202dc06e851706ee2da206ec48f116e2c0c19a8f150b6a3b441ae811b0b82139c3ac84cd166e1efc32e8df916c640945b040b78112007c197832d00fe2c9c0d88011036a2ccc5b4407f81e20224008801f065e0cb4012815700fe06c405b80dd164a138c47b877524490376196832f004a004404480f1003e01fc05b81b101ba3c3457e834116610376196832f0112061c59840b7836203e203fc157247a1bec37b86f30dca1de43c2879f0eb6037403f8b25016e03e628e8b30816f156427c855b09ce1064590407f82ae0a841ae8335066e02dc28b90af09ce01fa05bc0b7116e2c3203fc4f90ab601fc20c84410f5903c60448011003e0cbc19680251286253c4a8894502ae2324372875b0542256a01dc03b207d037627188f68113004419786891416022427384e31406281c4aa887702cd022619789ff065a280425f825f011227f419a82c323621ad43de87c70e8a1c1c427812106b502261978309123100ee0b480f102fd009604480dd003e0cbc01280f90076298450440f9865e03740448025129500ee197801101ba00944a8803b0cca0cb43d1894501f2256a012c309004906d65af84e3169902de5ac8339016e061a012c0dd004a0cbc4fe80891602007c581832d00222bf458281b10076055c27184870f2e2c320bfd25d033e134a0b3ca0d0bea28120afc32b02ce057c27c41678bd232320afc51d1925037606e8025065a057c07d8a170612247a0afc089065a323c06ec0dd01e600943448e1101f62f0c06e80f30d12384407d8309137d054e2e7905482070ce4307410199fa354206ec0dd01e61a2470880250202138c1ff4101802203cc3448e11004a287c53a83091225037601d82bd0022007c12f80dd02022a5c19c86451666475491591290a523c4c5ec817f0f7a1d14278832503a6178461e41018076007c00880dd01f2) (ReplayFast.packedGroup 6 0xc448e38c590b8635c48eb866508c2362c24484ad0fa612346de44619caa12721c2c1f308ca170c6b884d9093107ce1848481060607ca0b4c0e502d107ce0f98309139107ce23285c90612268c230830905aa197c0f980f9070a263c4e9897b091211948eb84ad0fa627c4246c527202107ce24683090996119423091d703e61ef43dd9231093e25ea265c309193226fa256d231057a18042c587b4893f1fbc1fc849e893307cc3de82270931127e300858b250d12762fa91f288c30c244ef830913920c0c2468465061211c4230448185fe255a230c5c9131e19240d881f31f3212043e2851f0de215742fb85f508c112662c791f8891b0c24498447193be13744e4446d8bde35da235c12d031901be33083070b8208848ae905911623adc9318f21005e4c04037829307da0164122446586122792083c107005d114e15583950d610e1628586770c7e395471c8c4101ca0e140734449867244a2223c0e3004110a629084dd04e1108e54e8d4720822dda048c535012110862898574883f05b4444441d8bde33ca20cc341236a3c649118517109e05440e542f1854a33aa13bc3410586191405091b11f6a1ef43dd8791030a1d1439d844b113609dc17843ff8622268a1fcc48310250dce247837287eb0aac25b43cd85620ad406043b58156474a06fc0ad017a0702001c00301bd08460018210831b000c0c6417b800605ea0c3c003030d05fe001817e82bb000c0ae4395800641ba1c8c0031cfd0e060018e0886f7000c7404377800615821b9c0030b050dbe0018cce853f000c14f4255800609521afc00323d10cde0018df082d7000c0b5432b8006339a193c00324410b2e00182ca864b000c2354323800623c218dc00322a90c36001847085f7000c1da417d800605f2173c0031ddd0b760018ea485b3000c6e742c18006307a15fc0030fa1030600180c08573000c236402f800600ba155c003235d0a962f78cf083430be40d0418b9832141a063c0c7056d06260c981c0822f0e7c43840b59c86043c3c581128007203418b8002814f082414540618c6e4762009c01305cd017e2868e2e80bb1f9c31486b0802718dc25d4003901a0c240018013116500760c490a080270a9446882a50026007411e805d07da0e94155401d847a234402e88788027018402f805d003a004c05380b50622176c122818b11de0eac94940b58556029c02f805d062202d42e0814f00ba00740098117074a0fb205ac311063a21cc15c80f301690ae6053883c816b216485d890c814f02d40538149038e0ae46ff881505550ae615288d0855723cc2fa88bc854b0c4443982a50556192c15c85c10cd21ef4918921710b10ae62518013003a045c02e805f029e0fbc1f6874d0712134414088dc855720d407d8858854b0c74486428189b21aca13fc189213d09ee57685f91a2509468cc87771fb909362eb83ab0b461a04730424b950e29fc2938a968423020c52d41d9842240dc0ec421980220a2a108d055077d076682a83bc83ab23fc2f7890a83a736646b58d491ce636da0c6c661099e413c3178637031906d63248bcc831b2b0c33a4189a2e6130c8b84187a0de12e20bdc49f02f505fe3fa84991e5505ee24e802e82f3111423241758aea06642b54167896247720afc6e71756164a0a1c4df139104868d98da71af213546aa411b9aaa385c5c0400b85da069c005872881fb159c925893a81f313644df40f1831a0bb42b6821081bf021439640dd815202f423f40dba14a366a05bc63f13a102868d891b71f21024624b84cc80ff24c407d895680c73ddc6e2403f8986427201dc03b1a2a17e4577403b8bee2b5a012c5f70bea2b5200fc4951689004601d800915560044004801f0076018c012803f189a1a240488d4301e203cc03f40919b06055c07d92750e621cdc78c86e501b500fe00f803b0012363c01d8009007e055c632403f804a00fc07d84a300c606c4004801f00763f9437d86f724121de43c28f19012234a44558f5d01ba376a048d275188900fe03181b10012007c01d803f1a6e30c40ab80090076018c61880b7004900fe0318009003e00ec0128689007e02440d880a102ae2f44708833501e64002050ce1101e6377c06f8bf4812300fc0318009003e00ec01286891e1a275446b80f8807f00ec004897d0d123844079803b0012018c0128f0d01f900ee03180250022007c197832d0d1221d401f809101420c740e281130d060c7489e81b10236048407d814312e225840ab803a8287121c27084ab0efa1bcc482897a82430c744df411b83620aec08d815f12e9046e24380fb04f60b6c4b88efb0e6d028618e89308123007c048831d124d0246344832f10ea007c048831d13710246341801f227a0c744cd832f0d1221d418e8113004a03ec01f806303620cb400881c509c2414a01fc01f00220cbc031802504be00fc18e89ce807f1a2443a803f063a25da01fc03f063a24a201fc03f063a26ea01fc157097e121c07d827b24ea06ac39887370f0a3c6437286ed1ba613dc6588de3095a111c20f803f012214cc3c786c480c700441968ca7003e0cb40128009065e1a243418063193e290c5ff88751912028464d82ab09c23212050c063003e0cb43418689065e002464f887519122ffc5218025224a31bc27091df1dfd018e004832d197e1a24196832f00c6))) (q (q (ReplayFast.packedGroup 6 0xa0613b90350b920bec0fc85c30845002600482770d9a0eac47740098502002410d827700de19942e086cd0c7a080446c862d1e42127422791c91e110a0613b806f0d9a23bc1c4834d050213448b8428180de21b41408c2f122e0ce48f544d182021364216cd050be235da10dc42d04ee15f410d8395874a14543a08dff1caa124c24a8b451fa9086e23483071bfe1d04082849302ba0c1c1ca821b0ed61b5c268442d92da09dc216861188de1b32216c2770cca170434d857d08d21844004865d21e618b430f868b085a454414e896d0b9118464b691b30b9301bc33287932376163e2c885ef06862faa2bec96d0d99156e25b904d0729036e6ad80da85f70bec2e18b6b09c62d4224ec8c70ae20a0a214c97f11290ffe822849c85f72db45a942cd8c6e0b34519427785f60ffc13b82fb0b8e0c444f442fb84ee170417d842905e215f4100855b0b3d15f62f0842984ee171c2e48dad05f617042c782010b3e0ec40c642fb84ee170434a86b505e21844669820111b2167c1c48a5d04ee15f415d82f10d6613644d1842905f63374362c127209d1ad634a827700de17042e485c71b5a2df45f38d4d04020aec272859f07122a8c359c0fb11951a562f0858f8b8e09dc2c7457d80de2ed20fccd4d03f2367213bc57d12da09dc17844ff89fe38e2346c68d159217c4565468d8be617e4664427784ee172434a857d0d1a137c4b6825f00de472c6d78be111ea35a44f2835513520c4433a8db501e63f6c3908b77195a0cf490b90271b0e1cc491881ab236a1d5c73e92d306b51a362be896d0afa17240378675195a2f8447a825f0d1a36d22becf570b8209dc579857d24bd1a5634a896d0b821a5413b857d24be3d5a355c4e713bd1a562e4806f17c2365c5798695195a097c47a8a9d0abb139c8d887c70e0e1f14378864b243a06c419d8f990aba116c96946958b9219d21b9c63f06e516a60238244862b0c547e883c91fad160e2478515022e0e54708427784ee25b45b8858309ca17822c1c58303d609dc03791ad068643245f545838b0609de13b806f05e217242d48db517c223d4579825f0cea32b4346c33d0d2a36fa33ac31713c916a62e484df09ca34aa20ed03b153909de2d4841d0cea1a340378be10b4e314c187827719591a762e48db48d2b46c43e387070142112c7d591a3030a4b4a346c68d0cea2792346c68d083b10746da468d8d1a16a633a85a905e11a36579825f097e19d418b868d24561ef43dd87c7246246d439d8707195a1d74050844b1f56468c0c282a90e524b0c34a885725a51a5690b921f1c291a360378be08847108c6cb46758b920bc2302c5ef0c0916a62728d468ab70ec4214c429031b346c6dc41878936159a037c06f031a156c1d585a9030e0eac3464449963a2e0c2248b2c8c232cf42e38b7c8b53080c2d444298b8e10a22f4c8ef1ead10a633a8cf0830f184416a818d00de0c1c2e081870ab60eac2f489f113d627a44e485ff0852277c738859f0926173e24a85ce8bd30eac8a8455b8c220c242f44187831a01bc330848f0d2a0eac70f81870ab6133a34ac18d1e1a17a64f485c71345063617f806f031a17a45be85c7167a2dfc34683a7070d1a365bf88ef098918962fc8b468b6b2dfc262c5f315610fae2fc8d24831b18440c6806f0b8213142da8d4d0b8e334c1f581008b6b16d46bd8c99155916d631285b50b8201bc1f585c71eae0804184860887d740d41d3846f07d601cc2e845b58b8e33742da8cf08ceb17c466545b580de17042f985b5159918966b8806f0b82163c2dac2010fba167a262c611031a13146a08d571aa23b7c2da44c58c2201bc2e08625098a0c242e385d104021822312cdbd1b86171c67b90cf0be240d4692417b82f6140a262c18d2366475c03785c11ae23674290858f0402167c1c484c48c2301bc2f4c5c124b116d62148d2c831b01bc0c682010bd10636037818d0b6a17044f485c70c1327ac4d185f11d3226c22f4c18d0ba327ac2f9893c8ac315845a343f7936217c44f5429d853a26fa102cb4716fe0fdc5b241f9a0822a8a0c6c12b00de18f418385d1040a07e40c645e199e217cc56645d1825601bc2e0904f0b4116d631e85c10afa08842e88c030c4a31c42da45cf840a07e401745b5860e17044129087040a00ba2d5c49b24c1045607481148b5317042cf41078afe1604083458f9b7217cc578458b815602fc23e45838afa311a223c107072103ae07584468adb401453a45678cc249822b0c5f116fd156e071810f00aa156a0c3c5c124ae0c1c8ff86330b02061a2adc3070b82167c2d083b7066d0e861d88e5911a90bee18385c10b3e0e8417d453f8a4242ba299c0ad017a071a295c9d909c626f2285c50b0d1514a62908d6681b7036c6bf45239d7e218228dccdb19c913fe248850d09f72cac072850889f302a489844f78c7e18e433d84b689c318fc33b84910c7113462e085b88997120401744ad9c6a1f4a24fc38923f112768b08d3a852f0a5c4cc417d890205f2083c10d020d126628a849305560e541d984bc891b15240cf85088903227c25b446589ca251a230c6450a3a359a20ec5c9083907ce4e684d9138501be232806f0b860c244f4406f88ca17240378309134501be03781f2870b17bc6a841f3860611940f985c313d211940f985c31966199430383851a9a) (ReplayFast.packedGroup 6 0x343408e90af0362145c28f85191a0e072c3a88176837f122432a4079801201e417881bf0bde2d6c26c8b50837f192c33487bd246217bc3f088af037d0bc603c85ef083901e603c85ef0f26192c00486690f7a48c490b80f30d9a35a46ff84df05e101e62f7807904061e4c32580090cd21ef491882cb0bce21bc629407995e61e4c3258203001219a43de9231242e03cc12f86f90d9a37fc17887e300f21f9208ec33b023a0bca165d21707f2420a03cc0790ab9080e1b487fb00120b2c101896d093d080e32586690f761dfc3e186d50f7a48c4191820316590e56470853b09322352165c2cb093d0e0647083b111aa43ec24c42cb8ff6080480c8422821b0e043a58209021a389491983b705950da618880128647290451f82eb14910bd63e186d307b50b36596864b0cd21ef49188a4d040722bc647401393d6004c4b540d78bde2eda009c5d10c960024009832f01ae08244c786690f7a1f1c3a287070b61054e2c789a28027004c0048203059a054c4a585f10bde11944a4903512a5054e32586690f7a48c415d8077242e07ac2f78f4b02a622bc4df41538cca1adc4918153094a0da449642cd85ea17c44a48395128e137c4a68e4f05990bd632580090a220aec39980f306aa12f42f782f5102a0ec42f889ab09be265217ac9c709be17c44cf8395135d080e332864b0026002433487bd2462080c62a89bf115e0bd2101c2030a2a3d3a17ac4e312a1080e101895121da139c2478947096a0eac166c5ef12a5080e32586690f7a48c490b80f3097a384487085ef07561272083c1fb0b25004e009896a814f2e6c5f38bf306723bda009c01313d502865748ca915a5004e325800907520bd433387bb0f8e46d43838013014e17cc05090ce814f127c009c01307e20ea417a80090c96199c3de8227014e0c8c16682030b26041c2634323814e004c1f880090c960ea433387bd044e080c64781070b260b3631986350c4e3d9c7124107871212bc07982cd1c49029e1f883a910d6004c00880090c96199c3e387070f7646d43de874504061994083810d088e0edc1d183230966090412185311c06029c34d8f6d019215cc28b842309fa1d7463343a98ba2002432586670f7a48c41d4807f242e255a03fc07f137d0ea6004864b07e2199c4c7801312da1eec8da87bd24620e9c2f8921701e638844d840a18eba02841d48fab2346180c0c2890325a5131e6ab83a91a990e9e1d38f911705127e2f98ac687e323a417a83f10ff50b3631582cc802727ac00982f5098e127c5da8bcb12ce15ec6318f3c8027131c0098bcb1786289464c8940898f131c2e842eb890a192c17544c791d2138426391b10f8e1c1c19782030f7a1d142d8c4fd12f5138627088e8893f23a424f8f610812176c1018e98893f127c2f885ef0be626ac4e39035126d127e8d887bd044e004c47489bf04a6176c24f44e1898e0bd41f8c5ef07e1127e24f91c0898f2ebc33284c705ea0c7a263cc950026437c00486670f761dfc3e186d51306262c24282eb8af60da42d882eb098d0ebe2378e710d0637341c190088723094c103c5db07560fb411d859e82cf120c25b4013802623a2083ce0d11c2041a009c01302ce080c103437ba2922afa103c8491eae3834083c10706e1059e57980138cca0c7c12986b50cca004c0e291f5221d043619783af06f6164c31a820680270804223874b0c7e1444331801307460edc2cc8391059613840b38639048614c2009c32f075e0dec0868012888f1d2c92b90a90b3e0edc223417f8bb605fa2ebc5d520b10456258811486ff175c6fc416786fe059a36bc0d315751b2e33e82888d8f193c6f443918e960e421c0c74b07010dee3a5837a894312840fa46b585ea23a2359c92f0bde1a564958fed131115b62b684e309ba29c217ac31105e918de04a87ec8c23006c04b80571fa9182604b828985160a24158825c85eb0bd447c8af28b9313944e1458f89ca26fa2bec57d19c2136466b457d89be139469845298aea201a20ecd47083a2dda24ed16313b109de1008f56801309dc00444238be232020bfc46f02fd09de1888276881b36d42e18dbc87e336bc6d68db5075317fc05043a78f9a2dfa13bc2770012094c2e08203078a18221d0ce531caa124441084ff07361032002cadd000a30ba1ccca25154e27e45268005146d002600482770732094c81a85d0873300241fb41f98bde36e20dfc4d91501002600482770b8248520dac699037e202a07cc0f9139105fe1d383f082ef05440bb41278202138c0da4009824e05fc2e083a1024e09dc0bf85c11d3211bc004806f235a07e46a890b31b4107e60fc85f313f107e65b890b90be603ec2718b3b156d05fe0048f56824f002457940b995f24214575400984ee02e40938008817309dc308800904ee02e4093c8ef0192233205cc277024e02e40bf8009062e11c20dacd0d0be236820bfc277024e02e4093845904ee01bc0da839916ee2f8459d86cd01e637fa093c6cd024e46cc13b8423053a170c24e81f9238d049e1d486cd084609dc0bf91c70cba049c4ab449d8cba049a1d4c45900de108c0da839982fe2dbc5ae8529170505fe037858e824f0c1c2e091511d6e0e641d4802f024e05fa17dcd4709b235a2140cb6f09c62d5210dc6490c962f22004c21b001209dc2378281074a17041f680730729)) (q (ReplayFast.packedGroup 6 0x165c141446588660a22124c84d0492223a206c40d1b8911764f081b11321111e8bc914d0bda460a211c9b10bea279220ecbb91a4a0d0461144098cee142a1fcc5f517710336066828a87e302ec05482b6873b0e7449e43dba45236221e1c5f717c10ebe03191a484f7348c2fa8db2804b009413d43a98bee36ca1d3cc751cee364c28c8d7c873b17dc4f24399a1fe19a21c3c65d06ee16fa1b5c36b205d0cee8ac909b114a44e2171d26705c615a419d437b80560efa0f4c1e9000616fa166c2cd19e10da628a843a86bf3eec2d68fde862b3eec1ea913e838702ac0e141fd83fa0374927847e838702ec0e14251862a094219dc2e31fb90cd6227856e85e735e46c785271b890bae1d88476859b33bc67b42cb88ba348a0fec0bf25fd0246330812b0121059e19b831b0ecd049e8c58572821b37dc63e410582ea32aa080c4df138d02e6039846f07d1029e1d283ae81433a541bb835e802732c48f1821c800b00145f580130622001405080b90012029c5128bc3161204045da40a79ec23c6c87f86690f762ebc8da80a68203139481d40f791c20dc4706810502120cda050c005017243240098395014102e60028408814300147b0407997aa2efa002c0a101ee02e4002864b0026002408680790cd21ef43e387450e0e04040938c5f1b8646ac1328e82824f0b2c32580090cd21f1c38387bd044e1d144fb8adb157e0cd41e1835d02a2055c0b68d8d1112491c570410d81ee02e4002864b00122dfc15d810100ee19a439981eb0f7a03cc1b8923116e222bc553410181723d5a050c0b9000a028407b864b0026002408680790cd21ef43e387450e0e0b2c0938c4902022ba2093cb7109c62a9c0d88fb518bd043605c80050c96002403c86690f7a1f1c3a2870706f62b4419a91ab06ba0d6c0d8826513ed028600280b901ee2dfc32580090cd20aec39980f30f7a48c482881eb021a1f1437880a10bf209b40938371154e22bc7438d3e824f00245688e8714d1028657489f7208206c456d837105d61a3427380a0821b2b146528a4b208232341b8901282030cd48d5826506b503de57980b98c96001405c832f00f2002433487c70e0e1ef43a28c5f03fa13f205cc0b9000a192c009800916fe0aec07b839502021cca07bc00516fe0aec05c864b00121ccc07b8101954e03ec6a840f796fe36bc00480770a2a0aec325873301e619a43de858d02ce1ed205cc0050c9601e400486690f7a02e43668745065e1f1c3838209021902e632580090cd21ef4918800516fe03dc05c864b00f2002433487bd246200145bf921701e60d543668815154e002432586690f7a48c490b87451aee33c426f900318bd02e6004800516fe192c33487bd246202e407bc0f7115e040205cc6cd000a01e40048b7f00ee07ac32586690f7a48c490b80f305d602e4008864b00f2002433487bd0e8a00145bf807703d61f1c383810d89fa317a07bc005154d02e668f8aa71b42192c00486690f8a1bc40d88cdb195233c203cccb9000b01e409380f7059a043472780b9000a153432580090cd21eec8da87bd0f0e089c3a284bf073217cc42390cf067a183c7c8875d0356450c30185e31e3614bc56684871ba613940b684aa800b192c00486690f7a1d1400240b981ee192c09380090cd21f1c38387bd0e8a17cc05c839881ef004c188800900f2049c166810d1c9e192c33487bb236a0cec25f80f712da0e9a07bc64b0cd21eec39d91b50f7a48c490b88af01ee20dc556833d0c1e3e441798e14867712fc53b864b0cd21eec39d91b50f7a48c44698d5716aa0cf43078f911c2a03d4179c603203d0b363258127001219a43dd91b50f7a1d142f78b8b18a646ac2f28f90824f004c1888079021a00243fd8e4f059904367ab80790c96002400884230cd21ef43e387450e0e1b34086820909fa0e72086c64b001219a43de923100f20434093864b001219a43de923106d20d52093c5f105e60e1a086cf570676004c1d48127021a1b221d4c33b024e17c468680090c9619a43de9231067601e42f884e70d9a332c70f836981e6485c1c3433b884646c43e387070be23434535921d067a349217dc5ef05f50b2e08582038762224a086c10b021904762f88c1c80f30da40098079023a080c165838116aa13645ae42cb870e080e08e80790c96002433487bd2462004c03b81eb05964064101817f02ee22bc2728a5c8647303426f8c28840701dc0f582028597192c00486690f7a48c416585f105e704044578a6a8597002403c811d0596192c33487bd2462485c07988150be20bc621684df19950b2e32586690f7a48c490b80f300ee07ac165856d0be222bc67d84dd19f10b2e2f882cb05d70eac2af84b885970b2c27384df1a050b2e66284dd198d080e80c8665205a20220bbcd2d09be334a08ec203098a01e4101811d12da00240bb8b54840701e408e8203001201dc0f582cb16e2209481d82ea85970b2c81d896d05d7192c33487bb0efe1f0c36a8a8305d62a8a165c96d098d05de32586690f761dfc3e186d516ba0bac5be411d80f2004c08e8381070d047603c864b001219a43de923100ee485c0f580f306e20474165857b104a063208ec64b0406002433487bd2462485c079807900ee07ac1b8800900ee192c33487bd2462485c02087bb0e760aec3e286f10df217cc2f8842d14d6) (ReplayFast.packedGroup 6 0xa1412e8029039a058c0af829b22ae0014555808f038e2024010408f886602f405f828504ba00a400886890316023a14dc2e9017a02b417f84150536071c4048309026601fc65e8ff1064b0d84831429b817a02fc192818b0535053e05e80ad0402164c4b690350c7a1044120843300221a2470685d905fe10bc121814f061221441dd8529068f01fc83a414f885e10ac13c80bd015a02fc19680110d120c7c002834b15560d1c0e3880908ae053c74587131489115e4048689175603a427d8c651aaa363c65f8b810c1e369a1a3c005017a02fc1a584210ad60d1c22b8c6d00c641b4389cabd170110ce34584330515104631686770cfa25b410088d90a02164c153806908221bba153c241054d154e1008288853310942a282990f620ee42a98f711c7109fe7a5843713dd007600e827e8e1b0064433470580de10da381d10d1f5e0f548874315862a450237ecbf10bf310dc5f045e189de150a285c50b15650d3e004834e854b069416e415394ba1bf43818cf502a6157c66585f50bf233ac1008acc82a71c0c67a82a519a603ec2f086f502a642ec1848bb48bc31c0c0048cf4854b0a9467588b50556178229dcf3f04390aae29d82ab11a91c0e18e89a281ff03fc11c46fd85fe2cf22abc2272462155a37cd12f225a0f547db46f78ba61f9a375c7070dfa1bfc00943dba282130c84a405380b2014a1d3c3a7086e036e1ed80db1ad91ba688383d11f5d1b1e03e834887b7036c1ed4427884e1a2a01fc9e312ca0cf44c3401d807e00721bdc01706f51abe05589f28d531454012410da05a0432347c3b10b3d0dc61b8810c8c134a3c16f420d8052005c1064249849224221d7c543075d17a608382ab1ce1166e19b859b0c110ebe1d383ae8b6f14742f441078b02041a155c6330b6e0aaa229c15d05090e8e288845305560e8c25a46638c9e1a3c3eb8df68c1f03ec47b92111209173e08b90190b9e235229bcaa116f603ec6a5450b95be03ec4fd44b98a1611da203c2b31db5062e29b840703150ebe28083ae877b1f041de84b8895b12b43924369894a27d2165cda7059633d20f2c1e5090d05b628a860f06d101b60b6925480b701b402d4027802a009c1df926a8be31624420405b812e04241d9805a81730214354401f85fe0e943a08dff136602e400f455b8cc6270a24cc5150932156a21bc5f100090e0e2378513074a402473890610aea0e0c98184368d5716245c5468d8bee2ac22f8c5ef062e27aa2f4c52114f90b961c782e48af746d439d86c68ac31ef43e392310e8a1c1c009433180220cc22afc3350d99155e07d82df0b2a406a29fc2ff0a5b021c5bb437f896e120425a8553021d045e2498116849b0dfc126422f80821d9205ac04f016908ae115822e8a0f139437a43f78bea3492043c5f5168d020e04180870a0d0cd6086896d1ead0c8e19184d9181d0c9e3758ad882f70c9c0bd42f18276068c2b7418d866a15d2086c52d021a0bc4346818c85e314b4178810d0d1a14b41fb8f0d0d561ba42f889a085e3043429683f705fe15942af818d85e217c421684df19e10436296810d075617a2086c53f05fe1be4004852d0aae06346928d1d0cda1f1c38387c50de21eec8da87c30daa1ef43a2923102190636332869b0cda1eec8da8f57031a00443ef8d251a3e17fc68687631a0d155e29f83f70df2002433687c50de214b42b08f0d0be21bdc2168cf10aae36822b0c66d0f8a1bc42f88cf11b4224bc654453f8a5a14fc2afc3ab0abe39c229fc53f1a4a14fc17f83f70a5a15940c68d1f0af617fc2168f3d199514fe37b82ff0df2002433687bd0f8e1c1c3a292310ac217c465c8aa70026317a28dcd630a350436382810d0e0614fc357823900262992357cc1b0d5e1c92382cc7f14d2342c1508c208e071c0c5318013168104362f8810c8acb3c342b2453f968614fc5024703982e17c461b448989124a1a296c2ff00121c0c29644c7898e1394166470386120fda296c56100fe14b479a89f08df70edc1d181668acf123c70884810ace043a37cc30307ed1bde2f88dc28c4b189455846f581f6238c3e5866687ef001418b83f68287050c4d146f382ca3ee40e78fbc8ddf090414546eb8bf22be2374cccb09ce3432373cd070bf22b9a331c4e313c5023e331808e8b9317244d344098d321022172c4e505c91b968a48ac08dc702a489045698ede1b6a2aecedb0ad215742718d46861b0c341f746df8a2a37fc41982aa8db7077c5f646c9956e17e45dc42b9857215d235bcd99153e06c465746b583860dd2328c65115ed014e02982888d1b0eac44046398a2218e4804408b921220ec447884d1186022c47346558f621dbc2c346518bf2348a047c76f011d05de0bb84d909ca337231cd18b02e9183e97584348abb15742fb84e315b90c4662985f715810bfe17f831086270e94400431186260c3c002831113dd179e56385f7195916fe2fa89b48b6303e44f7445d88ba24ca2cbc831096d0dae1b58f9c8b1f135c53c456d809a01d22b4cd970abb17dc5754533832a03ba0bac175038215d2298d16922e20f3c7e3451f8a663c1a285cff50875138605f8fc2898f355c76f8d50895f16b489d44a5815602b430643d387a6244224fc6510d22422c3ea43d3974a0d045c78bfc878f127c1e983c72319127e8ce890723110f1e1e39198890f)))) (q (q (q (ReplayFast.packedGroup 6 0x27bc07c919c85f70eac05386cc818b0cb434181c5002218e204dc32d038a0bec062809a85f71a0c196832101be0b640cc81c5012e0bec064900885f71a0c33e86891c060d8204dc09b1b9241820bbc2110dba034440841438c5e1c6473840f982ee03e40a190d3070210b20a1c4df028605dc0a9801f04071b3445f83471ead007e1d2801e82ef080c26c8d510bde080c26c817705f63512101c17705f635da0bbc177028603e40bf84d0828746cc17f8009028603cc1018b7f1aee13743248733057a312a101c5ef040635a426e87e2840703e40a180f305fe00241a781eb072a17cc101439589ba19243048b6e840710b41ca8ae28287080c2028d951bfe050a101c405069e080c1008ad0880b139c26e8cdd1bfe10b2101cdff0406050e28d85ef080903e623889f101f2094c1a781eb0012199442287bd2462050c40a80f305be049e17f833a803f418400f8126880b42640a943fb843a312a1ddc2ff16dd0ebe28c8a8c8707123c7b343718c02312a036c06d226d0c7e17f831e86db01bc334436181d212f21a7d0190669039e02b89c5021e42342cc80e686971ba488941b3830606ca0e8c01703a10d1e1d585e882c70f3c0b1410d904a043219fc8e10b9d0cee0438b8083d316140f442f589b60bd2178c6df0f8105ee07182f08107020c0bd43378f423842194c03719be003a192c1eb01e620941b840218402008419a432380de2112182c5071a810bce5998c4a824f0e944aa846f1ce20e0c7378491256a4c0c09342cda0fe459c7f3903123020b3488d42d39b8a0ce465f42cd82e60fea08dc06f023636ea161c4150abd0aae676869a853f0b4c846429b81d218cc7b242818cae1bda102c33b1f8906ae3268f7a82073f1c1ec9174812b007466e4091822e132a043c5b5010e2e0c00488450f7646d40488b650ec6430c5b78b5d00220254081408796fe178c0434103970602441a7833300d2040c102808682071e4c31e8103237a1a64224409587e6021e5c18645163a02445b2808716aa283c0ab8dd30f121e343df86ff0cd24c1414d40918f26024404a833482071e4c0438b5509ca0a044c681528123021c5aa810309ca0a0426c815312ae2d740da80910009040e58e810316120b0c0048b7f17063cc41a087bd11824932081cb8302062dbc58e80090cda283c3e3870705422cb4182895682072dfc0438b1d001219b43de8a0f098a089c3a2850f0f2619dc277863d16aa216c2a68f37165a2e0c22491d502060ce430185e503560ca420f852e812b08043124087853e18940438b77053e0252043c087053f1e4c5bf84c510ba0aaa14dc06f16110a4e1b68b80851f055c9824279867a3dea115c8071f1907d63ce90d083a3008c014846a839b02ac149828e838f12342a1418b89de15120b1c03900cd057e0398806829f0f3c0a9411b93ca170c4f740e98226043c07484b481ef0bfc08740eb9c8e391434540b7801201da04ac2010669023e0378f9680430bfc1009035004223643138095016e168c34781130b3e0044202808f00fe41fa05bc021012a0c7400882010d1e40d42cf80b702ee058a05bc2ff233a023e1c48009011d025631e8411040200842cf90a908ca1a2a010d035040225b4208863d0bb2008404a80eb065a23343459015016e209c04b850f066e046c36289ee81d703ac04a85d912da36ec01085770b82104431e806301ee143c34580111b8a35cc0a786910faa1c3c2d7414f861231b207bc5d912da0084280809500c608046dd85990afe170412f858901ee1a240088fd51b8a09e46bc918f2266454c022871d05e6198a07bc20101d603dc04a80210b02176481a896d08224054413859b0d8a046e40483ae81d702542ec89ee812b00842c08201082202540089015104e166c0758187000903ae2c082b31fe6484c12e83170d690256100901912da40d42ec8411012a1404075832d202a20248cf40eb8a02001417f830910a2101403f9080812b09044b68021206a131c16685990b02189c31a820105fe097c04a8285051623343448005087610f4115921304ba113418482fd015602ec190824310a211fc03f813301d6443c298854d18ba418a04ac96d004240d426382cd0b320bfc208863d04860f2c218868b065a046c0024021a06a08044b684110c7a38342c98241086600441968021000a025426382ff02370c244288346812b170428086530cd21eec8da919f0afa31ac73c8322804308042c9811b085e0254215863d0822090421982791c1a40d401085d90b12053c0af8163802233d46bc84d71aa9057e05c825f232244bc8ca914f0882074412182331fb2450401b871d03ea17b4384919f1d764a64363829f1d86496c19f9170829f18f420882010b26090421985d91556046c217842b1c1a40d4008832d05fe053c2108456829f18f420882010b26090421985d9023610bc70690350022108417f88090e2641d208dc2410bb2046c12182010c7a10442c98433065a25b420a825f000a14041a68c6d00c6408c0b28fce82370804120863d0822164c21980111c1a176481a811b0612101208dc2011c1a0bfc20a825f0b12090c119830910a2046c03f8ff1064a415a08dc6f32016073c807408f9556046c63240218c7a10441008593048210cc19680110d1202e470685d9206a25b417f825f0b1202fc05680bd029e) (ReplayFast.packedGroup 6 0x97621b8d9684a32dbc1828a8e849f01843de9231010e1804188424b8476090c2d0416197760582076c2ff01da1892117cadd0bee351a053c4e5014d04ae0f5812a804f144c013846f0871088e17f8086811314b43008088842f157c0f592310a5a180462942038a5a0d0c06b41e98012157c0f5807701af035c5ef412b825618920f2c5f3154d07861af8fdc83ab00746b88197832e45da04dc09b049616dc54241d180c20e620d9c37116dd065e257917482bb46142a8910482ab060c0d986a7032d024e2898411012504ae30086e480c301bc4228061239e0db2030c061003601bc4228af9025601bc4228ee2825701847278061003601bc422832700de21141f540a789ce3502030c36d0c8e01bc4228dbd00de19b4422806106121722030d15d00de07a442281e503c2057403080a702aa0742053c1e102ba0044413836d0c8616ac1bb85d680c30044413836d0c8604ac7c980610ffa14f40ea802f0446029a0eac1550abd07462df89e682bb07a4037884503c20e5c0e881d502b907a64b681e083cb01bc33688450612156a0f0c06f108a433a0efc61f0c7a117a034c069045d076e0348dca83b301a412741c380d22ad20d6c0690805065e03486e0830f01a41a4417780d24b820bac0690d3d05a604082cc816703ec059416784020432096c0fb05be39749474115822a099c1358f04822b3ae41318ebc820719fc34383750f2903de4f7806f04fd03b61a186c8819b33a419a409183860b0203ec1ad0a4a156203dc1eb0abd01a617f80cd012203dc21b80ed012201a487f80090cd101a6048806900122112034c07b00fa23f44488069104903de076809106462452076c88b05fe1ef43a28739019b021c04840a1822618fc4304091921e0c74407406983d6380202cc957043a25ea02ac3fb16dd014e35b85f514da320c0d88d0e804300844aa88ef0d9900864aa83ab0d99006e247866100a6008400d8f0d00aa0164034862d022a13da034c02300a6008400d8f0d00aa0e6c02c8661091e18fc0ef85690fea04b41b781e10162182c4584055959e387433d80550ece01a424781670fe9008e1818f0d0c7e123c33080530042006c011830b012215a44d481c5047a181c359911281230bfc2b281c5047608f420b809100de1172048c23b0801008e00d81ff00a6033404880230141024606680910a2a014c7868373106603dc1aa40cd803618b43308229047a16ea00dcf0d00362554048c0210d9901a617f8ebe80370c0c076801b061609f42af90ca803701a400d85a700a603b41aa830b05d2123c31f80910cf6145474a81c50abe076422e804d044211dc165911722323ec487790f507b2085a048c48f01da12da034c0ed0042004424780910cf612ec37782e9019a0df403483511d3a0a9a066c25f06ae0acc141828b052a011c21f841b08aa47b4007409180220244120828281230044413801b00a61d9c2d9848f0c7e42ac010830b01da02441b982ef02050246330812d24260bf200dc0210616177c00d848f01da1f0200dc01100a603b41aa80210cc2123c31f80cd097619ec0a98767012205a400d86af2502121a066c0ed00420c2c02981750c0e03320bac6610c7e19543b340cd8022123c33d84010976013406641698042014c330863f0ece1954029876700421984008848f0c7e0944066801b012103b607689968143123c31f8187014103b607680210616394c0b381030a2a18420b3c12d01ed0086208830b0022123c1008167076e229c0108deb0976013c155402186161a0428a80212195059e0088201104e014c20887670afe061c0b3411585fe061c08740918b0e1b6c00c81e480a718d402989010121040e2af827a81230b2416782d100a61b3428a926b0206160c087827c80a7014c16782d101220204017839f0c621bec36640918592159416782d101221b3416780110aa5024624789550a2a20cc0484053859e004402941038022123c04b82ef00aa0a22066c047019a01d2076c2ff01a3044c2598566814f197400c81e91d1e0e1a04dc4bf049614841d74049897a01241b0402b891e28cc01584ce812b255c29d897a805703b424d802b002e387427b85990779014617181528097026c341832d038a1a2402586b1092612540288175014a0572028c32d038a1a0c34485630db202bc0ae404b8096026c341867d065a0c8406f81c50d12380c008813b00aa0d840288563024a1b640cb80a70d0619f43448e03138a104c0b486830d1219f4701805506c2080419686d9022a0b844e28275002218fc74e80d105020c2c36d81db047a0252068c23d068e08a42dc40a7814e080a028c6830d1219f4701809b00aa0d8419680df009627142098051038a476c10186830d1219f470189c50826476c100908c8097026c341832d038a0e843b8804b0d060e8411e80c58c3a054a04dc6830cfa0cb419080df038a1a247018177013620b40e5853905ce0b641428e3904ba00a4620409b8206031404d86830cfa0cb419081c50d12380c0ba836101a2006457f4103818a1a0c33e832d038a1a24701856306c2418436c8611040604e2062c32d038a03142b182fb0d061a2419686d902720ec412940958c560c7c18582811d3a10144af8103012910164bd90e9080a0e544c99170880b10a400e84471add0e562e28152863f0c7c46f83478c0e)) (q (ReplayFast.packedGroup 6 0x1a9c342863d0cfe18ec18b813f02923cb472b8e970aea22940c083670f7215541ad8d4116de1d5c2ab92310d6e485c03c40a5810238dc31d863f0c8202943898309086e18f431d863f0c820cec6a380fb1539029604080bd1c6d027e035808107aa3cb2029c22900a6097c0f1825f046618f431d806300123b6a031c0811e663b4c1308f1680a708cc029863d0c76018c2b8830902363daa031c2330452020434382831ed618ec0048af680a7014c6f385a7004e088403183c50452027c36786c308c63b1a046c3c5011a027e2e684370b9502363678dd880c7054c1eb8f5e804f009c2e0806307da023401385c111da018a046c08d015202fc76380810d0e0a2c31e863f04b618ec3208e1b04d62eac2af850b1c7d02366f380a900c60f140408415085e3c8c763803700ce1aec35182151c35011604081151c26381c1308e0e804f009c031863d08d21b32013cf631bce018c05480271ed60f7c0228053078a019c35c92990815014e1198f6a804f18ec31f80270242009c05d8621018e231418b8004804f02a401380630b4e11d402981a505ba18f404086871871009e03180270baa3daa045c3c500cd018e0548ec71ec6379c0a980810c7a18fc1e78f511e460ee421784151096386a013c02700a7140430d863b0c4213247b7806301f23d8a013c0a901021a1431e863b0c7e18842278053014a02bc0589269017205ac013855f0115014e22780a9010203c402280531eb237d47998ed3011a034c2d2856308fa0f1420a80670d761a8c35282151c4e1fc47bc837907261a14343867f0c823e3425380eb0123052405a408d8102014c6fa80a91da603c47ac80451d5e024436086ad011a0912048c06702c60302046c0811e663d2438a81a71e2e097c0f14053815203c4022863d0c76177c1e28091017e3d8c029846f1bce019c35f86c10d4e1ab404f80810d0e19fc1ba8f3b1d4218f431d863f0c82060c1ac81a70372323c27186b703de2cba029c0a9008a18f431d85df078a02fc7b1808d1c7e379c31d863d0bbe0f1403386c10d5a014c04fcec1264e3a32029c63d0c76177c1e280670d724a6404086870cfe0dd40298e9b04663a441948dc705d2392c09f879480a718f431d85df078a019c35f86a71e7618f431d863f03060d640dc8c8f0a9a138c029408d811a3b3c6f78f431d520d643af933b013e388a046c0810d0e19fc1ba80450c7e04bc0468de51ba2129c6668c8e825f0204343867f06ea18fc7628ec11d1a129c1ac8c8e811b0204343867f06ea3a8403386c10d5a1aec351863f011a04bc2538c8f06b23cea097cf391c32069c04fc25f013d02fe0408f22808b02fc6f280451ba902462b182c101220c5c1da40fd861210da078c63d0c763dac1ef85de815308f4114863b0c36187c2dd80a91b76140459a8f6a815308f40048f6a810b18ec31f85b0810308b405485c1010218f430f861b0c760212054c0a904823dac040815307b23d8a060cf5507a23e3205fc039006e3b12054c241047e37d2042c5bb0c0d020605480850d0e0c1c04083c50c7a18ec116823f048208dc77e8df51e2e389c76988270492099c0fa81f9108502a612080a8817b18fc320807e815302a411f82370c760f1406089ef017e37d405e806b0a9a1b0c35e82c30abe11bc2338f84817f18ec4f7863d00de1e54159839c817b18ec31f822a817718f431d8cd08153030403980a9017a02fc31d830d219603e40048f8c81530c5c0548309000902a605481bd062e18f433f863b01760f340dd880b04f502ee30f861b0c760fc415b8b0713ea0734031830918da3d32054c0a9079a18f457940a986120c5c0398237069a030431e863f015210dc1ff8f430c7a264a054c0a9018218fc31e863b017606640cf854318da13bc6f08f491d3639ec76080fd0b22074a05dc63b18da3d12054c0a901760304342863d0c76188428b80f10a0a08440028c6d1e923a6c76081298b221ada078c63d0c760e9a060c0c10c3e186c120822d0b75030612080c0818f18fc14e40c18c7a18ec0638407018e030431d850100c63e52060c0f10c76031c6dd827f054618f430d86210c0e1034060822d046e08fc3ca8a57239a04bc1e68129099a15043858d5f1dc216b47a6412f8c7636ec31e840d0c9a19041498af7025e16b475a81ef1b6504be76b81ef04f1030612a82b1056a03c413f861b0c46188413980c1025e087c269870b24a509ce31e863b0c0e08fc52b42558c7a18ec0638eda81e3031c13f863d0c7618840788607081a09cc3ca870104aa0da413e4255856a0ac412a427d8c8218f431d82930c0e2bdc13e82911eee08dc76b8f4d03de2fa213ec6850cfe474415c42738c76031c6dd863d01e2103432682a306123ddc6af8f7b197d03c625f86850d0e19fc13e822d1dfa073c139830915323e34751800d1e9203ac078813f1cd109ce25f86850d0e19fc13780eb001a3e32137c63f0c82044a0fcc2e9086d031e31e8641001214047ca828104de0a3476981f9051210dc17485f50bde2dfc0f7822d060608fc77e8df5001e1c44351871b1c4e09cc06342899b5e17fc6da41f98c7a07e46d64281801214047ca80091e2e179431e8daf25ca10da13fc63d113109f611b8ed284f318f431d8caf17c609e46db4275867a0aec24282db0e621cdc2bd86ed0955098e03b83252175) (ReplayFast.packedGroup 6 0x3274029c7c70e0e1ef43a28e830ee647c2026c2ff16ca2a2402680532056014c022855f041607ec47283a313a5014e373838113a5013601e80610f8e00cc64d8c3f0dd63642022cd8105fe2d9462182bd0066327454481b11b220a8419c80ff0fd21d5c39a8d5d01e603ec3a281eb066234d48f88e1d048e09a481b8ae7135a0edc2434033860600ca021d1bf0d6100ce18c80331b1e00f621b8d8680670c640198d8e806b157c0f580b7179d00ce0188bcf1512002415d8263016634d2018c2ff16c900b66d88c4f1a2d009e21b8db4801b0ba4002400b8da206b2001c0271ec6186c31f8621000612fc267800d022238fa001c027000601cc0428f628007000c31e863b001641cc3038f6a8017000c013861b0c7608d40ef40038c76000c4f78053004e00c40a58e3f00062494018802701520204343803505160c5c118824301860a1c12f8145005a054c00186850c7a19fc31d80331d523cb47678f8d1cca3bd40058f43057e15bc0944035804e38b40138031029605140168153000618ec31f8035008a00f40218e8d1c0e3b3c0b9858f0019010e0138031029600b400189b7028a00d40a9863b0c7e19040f78309062e2d5c5088b2f02e23a140198078807b02047188e3704d63fc201ac1530c3618ec31f86410c422b7c2858e4109ae133c5724031800604c2016c003004e18ec0a689ee8007009c016814d0062000c31e870513cd000e013802d029a00c412180030c7e186c3108f8d099207ca018c03500d600c401a8027005a08ec0a6863d0c7618fc3208705007a010c04880f71c81010e04086870516020431e8f2d1c4609ac49c403d804e08ec76740318bfa00d48948333004e00b411d814d0196054c0a38075008e005c018804d048608c40218141086e018c2e380671d9e020401e8f1f1cae38dc76e838b00d100f60328ee51c160e3401e4065839e084c38886a10131018e0408e271e663b4c77e88971cd1010e01380810c36188c174806f00ca0bf201ac003004e00b40a6861b0c7618fc31084c90b61000e2fe8517000600244d2400381021a1c013802d0476032c0cc80030506053431e89e70e0a24fc1218062805b18fc2fe8641005a145c01a8071134a2bd4029804280f302047a18f2d06b23aa2038c043005a009c040830700de01c415f80730205010e01a802d0a2e17f431e8153008601e4138869c80f300d40a9804300d7009c1218f8c8087137c0064035804e1a14343867f006a054c021814b1c821394033824301d5019e31e863f16e5010e0138081008e08ec16180791c6e3fc401e8e30806b00b428b863f0bfa009c34286870cfe01e47208035001203ac4d283e50aea156a01ac07900d6009a016c067004e186c310802d00f200d41f284c900863dac03c863f004e18f431d864101ee01ae0a288868087009c31d863f02be390201ac02d00ce18fc2fe80810c8200d403580431e5a3aa47c58f7f08861ebc6a08b6f01f62a5c0aa9128808718fc253804280d701e401380731c82186c31d863f0c421324403403580d600d203cc0270c7e19040a5811280d718fc013861b0c761884264815e806b009c31e8f7f1eaa1ebc1f18f8d00de0972016c0670c7e009c342863d0c3619043108153014e00d47c58f7f00d61ebc7aa8d4116de01341bd83bf175600b42648e41010603ec04d406b8c7e029c31e86411efe1ebc1e48d41071e094201ac035004d019e342867f0add014e0398026806b033c228403389ae0032013cde7013e01e40138357055a1ca476a806a804f01e40138053013e379c0578033006a1e54174832900ce023c046898e811f3a3411e8eaf00de04c2046c1d906b204c404789f080cf0ba431d8ea71d9a1c7c11e8e631f0a0be40378f4106b232fa01ac079004e027c6f380af061201ac3608ed50d5a0aa404680671d4e4c9c01a8ea704be06140bb844b1f0e09b476681dd04ca3c3a033c079013e379c03586c10d5a0aa436186bd00ce029422184a8814b0c2403586c10d5a0aa4046806b0d821ab415482ad0c7a1fe477140679bce01e404f806b0d821ab4154830903b24c9c033808d8c7a0f0a033cde700f2027c01ac06b0d821ab415480a50c76190419d80811bce01e4029809f00d61b0435682a9055a0c240a9863d006a07ac0f78245201a36d201ac63b0c820cec31e914500ee36d42e1808c80673bc4748803500ce00e40198ee51c160f040358ef51dda1b0c2aa84411571019e03386b90d821b0c95986ad0d7a4c9c39f8ee11df202c418487a91e0211140bc82ad035e070a058c63b0c820cec31f879505d20be47288181058a048c4f789bf023e136432480e10ffd00d61ab8317006902be6f3809f00f2014c31e863b01620d5c181831706ca1bf405a825f017200d615687291daa019c01a80ae817318f432082ad0e523b542318067006a09bc7188e3b041a0bb41fe8e2a816b0abc3948ed500ce00d41378e3e815f18fc32080ae816306a40408de7013e054c03c8053016209142e085d5016a20643208035006600dc71880911c0d02d605a80a50c76190419d863d03a217dc3de87c7195a36d4918870703ae3c9466a40b584da3ad2058c23d004e027c1f78152815f044c71940a58c7618f41d4409f9bce009c7af83d51ec501e60528027010237740298edd0c7e1904089830901e60204794809f0d7e))) (q (q (ReplayFast.packedGroup 6 0x116403087c30da600f401a808902020f7420a825f02c9005e0048065003e008c07c40158012014c03240078012045c042803d00ca007c01181530a2a009c17f80350032005400b805b0766025c2408101009210f421d84bd0d960b8c22680690096443c11982410d2a114c239817b0ade0a9400340858012019404782210cbe1fcc04283b3073e0c6c3418679007a01bc00f802302a60bfc01a80890202023442980a111be0ccc04d8027006a0a8c12b89888137088446f8297050502360048065003e008c3f9808507660e7c18d808f044202240468683007a01843de87450a2a0bfc1de83f50b2e12543b58241048e0a2c064809b11be0ccc4ab87c912f5026e0a98027006a068c09981950e0615cc34a408d8012019404283b30d06023400f809a811f002404283b30d06023401e8065003e023c04dc30900e9023e0448009003e0194011806f02a6105412f80350cca04042ef81530c3a3f9c064816520610226004830900c9021600480650a2a0bfc72984bd0c220c240744045892200c201ec33f001100b617f812b0abd009e18183450012009c01e802d0012176c70f8df90656038c0f3402d807a00b4004802701f204340f5806501d900b6181800d8012011403282ff0abe07ac016400981120214004816702a6003411189bf0a0e24c2044c00d006a2792006c085011e0c5c00680350111023e1848044810b433c00488450f7a48c45b88223010a07ac16f80fb011d02160048b71010a088c08681530a0e023e0f289f8810b08bc04d808f0109026e11180fb006a2a72047c0250cca15741ce84e502a600d40da800d01130c245f040859e16088a022c167008901ee01a80610f8a1bc434a807b0036127406d8559010901ee01a8695006214ac03d407d806a36d203dc9e71c7a0212032c01f004d017e01a8665153a0cec2b08cac805b002401a8b75005a35d408e8c50806b10dc17f80610f7a48c401a858900f6022201ac0650bde088c21b80610f7a00d402f801b0aae354202fc5ef1aee017c032c5891105017e21b80610f7a089c04d81531b0a088c91885ef1aa2017c079806480bf088c2f7843700c21ef4918805f00cb087462f405f886e01bc11186ab00c21ef4047805f07120d8c2c681ed03e217bc04d815309be48c407a86490f8a1bc43dd91b50f8e00d416b86190916317c37585f1065a01946d0807d0e4a0bd40ba81da811f088c21b80610f7a48c43dd80311782180404f858d011d027e04f8437006a006c236409f886e01843de8031044e026c0a982e50709026e07e809b003e10dc03087bd044616f4918821d05b6185430b86130b2a272c617409b803e088c16a807e806b00d418184368133140c0184091839600c201ac5f70b12179c01a8436811f1924244403580c2162417f85ef049e0c44346803515f1023631b855e810f0f1c0a9408599460bcc6cd40838486446a040c0fb191501e61e583e902a501de2fa89c680e704142ba400380063012038c0030a4501b6001829e80d7000c07340698006109a032c0030811018e001868a803f0bfc00f404f9916312a00fc01f063a013a00fc2ff00da018c4aa801f00d610dc10d8e5500d2127401883a50a2a0e9c33587bd0f0e0192036c069074a145425a829b1bfd01ae4f7806980da018c00f806b086e0e946ff810900d205b41f98515096a120c0798e550062255419f83a709ea1e249048fee80db01ac6ff810b010d01ae19f8edb00d314541d2926b0932041c6ff80f30216018c4aa8cd101f217e459d833a80cf0bfc3864065893a27646b38459086a0fcc8d389c680c70c2417f804f874a1454027801706c1013e17f8dff0a2a0e94087804f06263ff421d40538a2a0bfc1848360808b0804022402780a60cfc0134053808a09dc013404d88ee0f2c0a94045804e0d3c0228005062e26fa022c027104a00240a984e505fe43fc33387c30daa199419d86f5154e2a8c6fb8aac8087143c0184027886e009c0068be0804f009c18b839c807b10dc33a4027886e0c3c0a98043004e00f42738d96807b157c0f584370405009e187803d0086009c0a982b3014e199421b832d0dfa0d0c59d8b97245607ac3de828324621d14123889b02c1009e21b80431b2e145420a803d02a6009c0268045006101360138665086e1bf40a984e724561eec20c8c52808b139c91587c50de21eec8da87bd0f0e48c4322825f086e199428e8e3d08c21a4c22d8183153a1bf490b818701e601b42fd8e11107d010e34c832d007a10dc1878009008a2f9415d864b00ee1ccc0f580f30a6e010c2af40458006002434c832d007a10dc1878045009a46fc204803100a6211485d87bd24621d1414780f30d620582029c003007a0114196804d081200c42898f37033a10dc0048b9502ae103c1218e88809b10dc0f44045801210dc5108a9b057621143de87bb236a000c3a28645065a102451a80311e4e438c1a0889b0bd613c201ec437061e2dda01ac2bd00a500ce19e8731246246d43ab875d0f9e0d72018c0311b1e0c744e9403193a600c401a806100662a2401e87bd1b0e155c69a403d806a2a240198d3500de00c4022903b025a13940f581530abe03344c686330c4e15fc3fb80f8806b011401e8031006634d401a8a89207613940bf81528067310c018804d086e01843de92310c020af42f780331b22) (ReplayFast.packedGroup 6 0x3e2204cc099039100fe04c803e816b02641e940b38132037a02ec0990311000e02e8002816302648fa40afa182000a053c0990641029604c8992814302644af408f813220a2046c0990dad022e3f380028113205c0014087a18e000a042ceff000502062d1800280f319cc00140698d2e000a032c66f0005018632d800280b7195c001404d81320d32024c0990381010e04c8980807b02644c4403b8132263a01bc099038900d60458ecb00b500c604c80df0332023a016c01912ad00ae1858002804f177400140258bb2000a011c125019e12e2010c043011900568b48fc7029e45c2009c00f026a448c25b400f8a2a14440098015001e009200ac003002a004c28a8021018a0934012402180061a0400a85a30a2a189c12580130049005600185d90029006618e8002802f174c00140158d52004e0018515063a004c2ec84228027000c18e85150d02168c3138a23084500461218078801f000c1268476800b19c4001c0050142000a006c64f0d26145c29380908013024c8ce4007808a0182001c007000a049c0438037002e0024011815700060202004c009001a00442088087008637ac0118085006e005c001869b010202240184009804600240168049002e0bfc19d80690321002600785f3009200d400a80370046009c001864f00121a442f282ff067601a429d4009807a1f4c3ed92310e8a1c1c004801900260cea00cc32f041213f418080188037006c002801b004238840034021803600841d8800680432b3c01584b30a2a144401082ff027a0132015c03b0a2a00aa01dd04f09662402010c021003e00ae032801b863a00ec7088681227a0cdc32c801b005500ee18e86590706006e185801b1c9e00ea00dc01b00c900ee17f830b014a145401d40a59c222b3c78680d08077006c01d40a180120e04003409f812637f204cc319010f0c5c004407ba21a3ebc04f91128053170401980870cae1f9c0538029003e1b32014c029089e170404380330cae1f9c2d180dd05321a042a4807b02320cda014c5c1010e00cc32b87e700520c6428f40298052021c04c831d010d026618c85c1010e00cc32b87e723e900a60438eeb005202440c59111221613cc85e40298b82021c01986570fce11dc06e80990142217c01480e505e102862e080870066195c3f380dd223a0a6491680608133170404380330cae1f9c1d683b308ed021e00283b1006625b40324061810e0262019c0a10066029c030860681430c6401980af08ee145406e80a7014a0ba42e080b50162028491680ef003a02ca05ac033014e02bc05a80a5067a3e9205accb3072a32b2059cd71072a35a2058d1c309c211fa057c033014e029400f80af063a2792057c3190b820ba4371858b06a6028418e922d026e02a44c7833d07ed02a600e89c8814b00cc18580a7014a2f82053c3ab05d5029618580a5072a007c1fc40a586162f9a050c31d066e19641c1409d81e6025e0228087096d00ce04b83ab014200cc00f853e80671704030805d01e60c6434b82c70a2200cc65680d91b6900ce18c8033063a263a019c5c100ba03cc18c86970a22485c0198d7b1b7a15e418e80f3242e1cc48da8511037e02742b785170eba27c2050c097075602841858061803e0182050c01f07f2035a04bc0a1063a27a405083190b8201743f3865b24061a5c2888395014a04e404b85630db102961d889e4812f0e544f28a23012d02762b180d30312024204bc09d0b82205c4118a5505fe1a5c2a6818d08f6035425291c30b823924114854f03c2065c072809721ca443c814820502de06da050c60700120edc18385c1210e0e8a018c1510061017e1e2805e80b70f1402d409f87ae054a04dc3d502a5025e1ec81528127136c0a9408f89de152a018c505006102362848030811314d401840878a1a00c2042c4970061020e33b803080fb1354256407b8a9223ac2a3407780f601dc764407b9d92130c8cf407787b6130c2d6919c80eb0d2c0a9407387ce021a037c0771355013e0278b6e8007000c169406980061c4a032c0030ca10186001827a8077000c01d405f800613a202dc00309d9014e00184ea8093000c6bc403d800632fa01bc003155500d60018af6805b000c6d3402780063712011c00318c900660018bf0802f000c6aa40158006001c0498cd0801f000c6e0400d80064332004c00313dd001e00190ca800b3344001c027000a0024003833f004e018400182ff00fa017c188400780c21ef4918802d00070bfc01a80030abe08040068061042e1ef2001c0070402002400f815300ca008c01a8089020207fc0fb806f05d2145417f8229046e08f411d8003216e214c0d0816907e9000e004806500de001c100801f02a6008c01a8089020208ec11e8fe71f1e009c82d804b0005001e00b8009001e019400a80190612001a00cc00900ca0ba400f81530c3a1be41198241062a09648af4007801214540078007010a00f4032806f003e009c01a8075019615d434a8082802b003c004806500de007c0a98089002a0dac1219030802b0bfc00480070a2a0d840078085007a019400f802700e60df427f807a801f001c004803d00ca01843e186d300de0ba400f802302a6097c01a8459002a0e24064808902020f7400c9031201608cc01b900f039e128400740198012007c0a9806500de001c01180150712)) (q (ReplayFast.packedGroup 5 0x282000c04d001a000400180110946144405b80310ac6001404b84bd0d62062c010801722f245fc27990da8043064c88e401780a61e049599173213a16748324005804200ba001c001009a005c0088003005e00a40029174800701040014017808e004600d800d1ac9000600d800d040e007c0008011008e3582008c00f0046012425a862900220202000c00d009a009c00780230036128c0408629096e12d4411801700520f848c090a31f9a441402f81810f0200d49598000801b0134011801b001a00fc025800f003a208c25e84b707be021a00ec01f00361dec00e404b80960032027c44f245a11e40e3404b803600fc0268019002641dc00e403f809a00fc0149175008300640128252800b0f7c17f8005009a008c288818d028603cc00c8025048208f404a806d048e10bc3c18285127900fe026802320c239c43148081004e00be52a8014801b0134006802f0063012c001807300620082017c00d009a006c05b802f0092007404d84f9029a15b2017c00f003612d402285e10039003602383bb008e312c02684a305aa2e4c01f802f009e01440ab815902b636a4293800d22fe440c8be87d3246206cc02a8041248a1ee2028d0db21ba23ec29384c109861d1c9068bdc809f006c745801c805f011c048809702a203cc0174047804649f201fc01b0bc2145c16a8da90c9e1a4c3e99231013a0152011c02300320e42019c01f040e10742fa80a4805f066c02740238d0201a400c802f008e008c01780190462006c015801300f201a4039856d015602b427c860b017e01da017c02f00d2006402e8079016201ea017c0330032017403c806900ca3adc01780b100e900be034868108ee20cc08b801b01ba48b403c83b30052109401783f5000e039405c4033803600ac00c807900d2031422c81fd01ba11dc91680510066109400380b922ea054401f809f1391017600c80ba80af17fc00c89ea8097009c121809a8093006401b8031802e003c25b8629004e022a00bc149002e0f84065805d006202440cc8048802f008400f839b040e009c7b48149003e012c030808d00360bfc00b8501029204ec053870d044a01da025c08b0131008601083b1028e0bfc0a480b3014600c40628083000a01aa010c017028e0084062800505fe015c0a4804b010601c2025c021029200c600d8037006202ba010c0bd028e12c40a4800f01a61094014808d00ba008405c871700f2018c025839c817b0bfc2588149001e0dfa00bc017017902fe02d8f82817b006402d8081017701a401b40b9a326468427990e6816f003c00d853280ef013403b409ba2de45c404d8fc680ef075417b80b500ee) (q (ReplayFast.packedGroup 4 0x25ac4f289f100fe000a002c025003200ac0008005011227244df89f100760bfc4ab896b00fe09d2002c5d10002277c4df89f105fe255c01d8253005625ac042896d04020aec19e838913d24aac4f581ab00fa127c15189c91e9e083c10c90350b51000e90b8731236a1cec7c8875d1c2a015c225818f00161812000c02b00320004001854d006d000e0028033000a007c1038019000600f42fa804280070004001801b0a9a178404b8007003203cc4bd82ff00b21cc491891b50eae08e4047835c800f001400d801f040e00640374003800a00040268003004e0032001c003001e000400d80b50a320114048800702fa0064033809680070014000804d0006003c2a6801b0946066c8bf80091f9600341ef84bd22da208c01c801d006900360cd800f004602040068629005212d2004c00f00460f941f091c501010016000854d0046006c0078005010218a402d84b710460024062814b046249e405580ad09f2183403b400980460014040800f0c5212d4000854d009a006c0278029001a002405a400d82ba4602002c01b000215340268005000600342f080190036004c054400d801e00042a6804d0036011404b82430136013c048800708f20462002c00f00021534026801b096a011412185e1002a02d404985192335000600080038032) (ReplayFast.packedGroup 0 0x17f8001000a00ac00c802d0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29876 : (runProg 6 (evenMask 217) (s29876,get4 s29876 0) p29876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h23 h28 h30 h35 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s29876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4014 u12 12),Z6934,(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z4939 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1895,(R Z5515 u93 93),Z1895,Z1895⟩,⟨Z2837,Z6040,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4382 u93 93),(R Z7169 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z5023 u78 78),Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R (R Z5605 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z6268 u35 35) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4698 u56 56) u120 120),(R Z7457 u108 108),(R Z462 u12 12)⟩,⟨(R u92 Z1423 92),Z5317,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2336,(R Z5716 u127 127),Z2336,Z2336⟩,⟨Z3469,Z6446,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R Z4827 u12 12),(R Z7792 u108 108),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5415 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3725,Z6678,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4074 u78 78),(R Z7005 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R Z4960 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1934 54),(R (R Z5538 u93 93) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2952 121),Z6084,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4452,Z7262,(R u7 Z315 7)⟩,⟨Z1177,(R (R Z5046 u78 78) u127 127),Z1177,Z1177⟩,⟨Z2131,(R Z5631 u127 127),Z2131,Z2131⟩,⟨Z3319,(R (R Z6322 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4739 u12 12) u78 78),(R (R Z7505 u35 35) u99 99),(R (R Z515 u3 3) u12 12)⟩,⟨Z1461,Z5340,Z1461,Z1461⟩,⟨Z2407,(R (R Z5749 u117 117) u127 127),Z2407,Z2407⟩,⟨Z3524,Z6504,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4845 u12 12) u117 117),(R (R Z7830 u35 35) u99 99),(R u71 Z748 71)⟩,⟨Z1744,Z5432,Z1744,Z1744⟩,⟨(R Z2608 u118 118),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3776,(R (R Z6741 u35 35) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,Z7054,(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4982 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1981 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6154 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4546,Z7308,(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2195,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2195,Z2195⟩,⟨Z3357,Z6366,Z3357,Z3357⟩⟩,⟨⟨Z577,(R Z4784 u12 12),(R (R (R Z7614 u35 35) u99 99) u108 108),Z577⟩,⟨Z1566,Z5364,Z1566,Z1566⟩,⟨Z2440,(R (R Z5771 u56 56) u120 120),Z2440,Z2440⟩,⟨Z3579,Z6582,Z3579,Z3579⟩⟩,⟨⟨(R Z805 u78 78),(R Z4866 u12 12),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1763,(R Z5469 u117 117),Z1763,Z1763⟩,⟨Z2666,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2666,Z2666⟩,⟨Z3861,(R Z6825 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4310 u127 127),Z7119,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5002 u78 78),Z1077,Z1077⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5582 u93 93) u117 117),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u121 Z3060 121),Z6212,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4618 u127 127),(R (R Z7377 u35 35) u99 99),(R u1 Z401 1)⟩,⟨Z1322,(R Z5281 u117 117),Z1322,Z1322⟩,⟨Z2253,(R Z5679 u127 127),Z2253,Z2253⟩,⟨Z3422,Z6414,Z3422,Z3422⟩⟩,⟨⟨Z625,(R Z4801 u12 12),(R (R Z7715 u35 35) u99 99),Z625⟩,⟨(R u92 Z1633 92),Z5391,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2488,Z5796,Z2488,Z2488⟩,⟨Z3633,(R (R Z6636 u35 35) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R Z4887 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,(R (R Z5496 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u54 Z2720 54),Z5994,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3931,(R Z6870 u108 108),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4026 u12 12),Z6950,(R u1 Z13 1)⟩,⟨Z908,(R Z4944 u78 78),Z908,Z908⟩,⟨Z1902,(R Z5519 u93 93),Z1902,Z1902⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6048,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4408 u93 93) u117 117),(R Z7184 u108 108),Z247⟩,⟨(R Z1127 u118 118),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2095 57),Z5609,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z6288,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z481,(R Z4716 u117 117),(R Z7464 u108 108),Z481⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5324 u56 56) u120 120),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2346,Z5732,Z2346,Z2346⟩,⟨Z3488,Z6460,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),(R Z4832 u12 12),(R (R (R Z7799 u35 35) u99 99) u108 108),(R u7 Z719 7)⟩,⟨Z1712,(R Z5419 u93 93),Z1712,Z1712⟩,⟨Z2560,(R Z5827 u127 127),Z2560,Z2560⟩,⟨Z3737,Z6688,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4086 u78 78),(R (R (R Z7018 u35 35) u99 99) u108 108),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4965 u78 78) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1954,(R Z5542 u93 93),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6100,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4466 u127 127),(R (R Z7272 u35 35) u99 99),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R Z5052 u78 78) u117 117),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5636,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3323,(R Z6334 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z526,(R (R Z4744 u12 12) u78 78),(R (R Z7532 u35 35) u99 99),Z526⟩,⟨(R (R Z1471 u30 30) u61 61),Z5345,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2415,Z5754,Z2415,Z2415⟩,⟨Z3547,Z6514,Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z4849 u12 12),Z758,Z758⟩,⟨Z1751,Z5437,Z1751,Z1751⟩,⟨Z2614,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2614,Z2614⟩,⟨Z3810,Z6770,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4244 u56 56) u120 120),(R (R Z7061 u35 35) u99 99),(R u65 Z63 65)⟩,⟨Z1032,(R Z4986 u78 78),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6172,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4558,(R (R Z7325 u35 35) u99 99),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),Z5247,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5659 u117 117),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3375,(R (R Z6376 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u92 Z584 92),(R Z4788 u12 12),Z7634,(R u92 Z584 92)⟩,⟨(R Z1578 u23 23),Z5371,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R Z2452 u127 127),Z5777,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3595,Z6594,Z3595,Z3595⟩⟩,⟨⟨Z809,(R (R (R Z4873 u12 12) u56 56) u120 120),Z809,Z809⟩,⟨Z1830,Z5475,Z1830,Z1830⟩,⟨Z2680,Z5956,Z2680,Z2680⟩,⟨Z3866,(R Z6852 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4326,(R Z7141 u108 108),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u54 Z1083 54),(R (R Z5008 u78 78) u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2057,(R (R Z5586 u93 93) u127 127),Z2057,Z2057⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6226,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4646 u127 127),(R Z7393 u108 108),(R u65 Z422 65)⟩,⟨Z1341,(R Z5294 u117 117),Z1341,Z1341⟩,⟨Z2263,Z5693,Z2263,Z2263⟩,⟨Z3428,(R (R Z6422 u35 35) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4809 u12 12) u117 117),(R (R Z7769 u35 35) u99 99),(R (R Z650 u78 78) u93 93)⟩,⟨(R u92 Z1643 92),(R Z5396 u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2500,(R (R Z5804 u56 56) u120 120),Z2500,Z2500⟩,⟨Z3663,(R (R Z6644 u35 35) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z859,(R (R (R Z4895 u12 12) u56 56) u120 120),Z859,Z859⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5502 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u54 Z2729 54),(R (R Z6004 u35 35) u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R (R Z3976 u12 12) u78 78),Z6884,(R (R Z3976 u12 12) u78 78),(R (R Z3976 u12 12) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4042 u12 12),Z6971,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z4950 u78 78),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z1922 u117 117),(R Z5526 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2940 57),Z6056,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4419 u93 93) u127 127),(R (R Z7208 u35 35) u99 99),(R Z270 u8 8)⟩,⟨(R u71 Z1163 71),(R Z5037 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6298,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4724 u56 56) u120 120),(R (R Z7471 u35 35) u99 99),(R Z488 u78 78)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5328 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u126 Z2386 126),(R Z5737 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6476,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R Z4836 u12 12),(R (R (R Z7819 u35 35) u99 99) u108 108),(R u7 Z725 7)⟩,⟨Z1729,(R Z5423 u93 93),Z1729,Z1729⟩,⟨(R u54 Z2573 54),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3754,Z6704,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4098 u78 78),(R Z7032 u108 108),Z35⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4969 u78 78) u93 93),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1965,(R Z5549 u93 93),Z1965,Z1965⟩,⟨(R u121 Z2960 121),Z6114,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R (R Z7276 u35 35) u99 99),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R (R Z5205 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2171,(R Z5642 u127 127),Z2171,Z2171⟩,⟨Z3333,Z6344,Z3333,Z3333⟩⟩,⟨⟨Z540,(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),(R (R Z7550 u35 35) u99 99),Z540⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5351 u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2425,(R Z5760 u127 127),Z2425,Z2425⟩,⟨Z3563,Z6524,Z3563,Z3563⟩⟩,⟨⟨Z774,(R (R (R Z4856 u12 12) u56 56) u120 120),Z774,Z774⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨(R Z2637 u35 35),(R (R Z5859 u117 117) u127 127),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3830,Z6788,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4262,(R (R Z7075 u35 35) u99 99),(R u65 Z67 65)⟩,⟨(R Z1049 u23 23),(R (R Z4990 u78 78) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2013 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z6182,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4578 u56 56) u120 120),(R (R Z7336 u35 35) u99 99),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z5261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5666,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3384,Z6392,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4792 u12 12),(R (R Z7671 u35 35) u99 99),Z599⟩,⟨(R (R Z1603 u93 93) u127 127),Z5376,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2461,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2461,Z2461⟩,⟨Z3610,(R (R Z6602 u35 35) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4879 u12 12) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z5486,Z1834,Z1834⟩,⟨(R u84 Z2696 84),Z5970,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3881,(R (R Z6856 u35 35) u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4346,(R Z7148 u108 108),(R u84 Z186 84)⟩,⟨Z1104,(R Z5012 u78 78),Z1104,Z1104⟩,⟨Z2069,Z5591,Z2069,Z2069⟩,⟨(R u92 Z3106 92),Z6236,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4670 u127 127),(R Z7407 u108 108),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R (R Z5304 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2308,Z2308⟩,⟨Z3445,Z6430,Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R Z4814 u12 12) u93 93),(R (R (R Z7778 u35 35) u99 99) u108 108),Z657⟩,⟨(R u92 Z1650 92),Z5401,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2504,(R (R Z5808 u56 56) u120 120),Z2504,Z2504⟩,⟨Z3691,(R (R Z6652 u35 35) u99 99),Z3691,Z3691⟩⟩,⟨⟨Z884,(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),Z884,Z884⟩,⟨(R Z1870 u108 108),(R (R Z5506 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6016 u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z3990 u12 12),(R (R Z6894 u35 35) u99 99),(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4062 u78 78),Z6983,(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z4954 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u54 Z1927 54),(R Z5534 u93 93),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6070,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z294 u78 78),Z4432,(R (R Z7241 u35 35) u99 99),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5042 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5625,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),Z6308,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4735 u12 12) u78 78),Z7481,(R Z492 u78 78)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5333 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2402,(R Z5743 u117 117),Z2402,Z2402⟩,⟨Z3517,Z6488,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),(R Z4840 u12 12),(R (R Z7825 u35 35) u99 99),(R u71 Z740 71)⟩,⟨Z1739,(R (R Z5427 u93 93) u117 117),Z1739,Z1739⟩,⟨Z2589,Z5841,Z2589,Z2589⟩,⟨Z3760,Z6719,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4114 u78 78),Z7044,(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1974 u118 118),(R (R (R Z5556 u56 56) u93 93) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2964 121),Z6128,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4510 u127 127),Z7295,(R u71 Z329 71)⟩,⟨Z1235,(R Z5222 u93 93),Z1235,Z1235⟩,⟨(R Z2186 u108 108),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,Z6354,Z3351,Z3351⟩⟩,⟨⟨Z545,(R Z4778 u12 12),(R Z7584 u108 108),Z545⟩,⟨Z1557,Z5356,Z1557,Z1557⟩,⟨Z2431,(R Z5767 u127 127),Z2431,Z2431⟩,⟨Z3570,Z6570,Z3570,Z3570⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4860 u12 12),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1759,(R (R Z5461 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2662 u99 99),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3854,(R Z6802 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4302 u56 56) u120 120),Z7095,(R u65 Z71 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4995 u78 78),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2030,(R (R (R Z5578 u56 56) u93 93) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3047 121),Z6192,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,Z4594,Z7364,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5267 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2245,Z5673,Z2245,Z2245⟩,⟨Z3390,Z6400,Z3390,Z3390⟩⟩,⟨⟨Z615,(R Z4797 u12 12),(R Z7701 u108 108),Z615⟩,⟨Z1614,(R Z5381 u127 127),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5788 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3616,Z6622,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z827 1),(R Z4883 u12 12),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1838,(R (R Z5491 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u84 Z2707 84),Z5980,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3885,(R (R (R Z6865 u35 35) u99 99) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4368 u127 127),(R (R Z7156 u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R Z5019 u78 78),Z1110,Z1110⟩,⟨Z2078,Z5601,Z2078,Z2078⟩,⟨(R u126 Z3195 126),Z6252,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z458,Z4686,(R Z7430 u108 108),Z458⟩,⟨(R u92 Z1373 92),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5708,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3452,Z6438,Z3452,Z3452⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4820 u12 12) u93 93),(R Z7783 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5406,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R (R Z5814 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,Z6666,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1885,(R Z5510 u93 93),Z1885,Z1885⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6028,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4000 u12 12),Z6920,(R Z4000 u12 12),(R Z4000 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4018 u12 12),Z6937,(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R Z4940 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,(R Z5516 u93 93),Z1897,Z1897⟩,⟨Z2839,Z6042,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4386 u93 93),Z7176,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5026 u56 56) u78 78) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z6272,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4699 u56 56) u120 120),Z7458,(R Z463 u12 12)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5319,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2342,Z5718,Z2342,Z2342⟩,⟨Z3470,Z6448,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4828 u12 12),(R Z7793 u108 108),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z5821,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,Z6680,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4078 u78 78),Z7008,(R u65 Z28 65)⟩,⟨Z958,(R (R Z4962 u78 78) u117 117),Z958,Z958⟩,⟨(R u54 Z1940 54),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2953 121),(R Z6086 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R Z4456 u117 117),Z7263,(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23)⟩,⟨Z1182,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1182,Z1182⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨Z3320,(R (R Z6324 u35 35) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4741 u12 12) u78 78),Z7513,(R (R Z518 u3 3) u12 12)⟩,⟨Z1464,Z5341,Z1464,Z1464⟩,⟨Z2409,(R (R Z5750 u56 56) u120 120),Z2409,Z2409⟩,⟨Z3525,(R (R Z6506 u35 35) u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4846 u12 12) u56 56) u120 120),(R (R Z7831 u35 35) u99 99),(R u71 Z749 71)⟩,⟨Z1746,Z5433,Z1746,Z1746⟩,⟨(R Z2611 u118 118),(R Z5848 u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3787,(R Z6744 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,Z7056,(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4983 u78 78),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1986 7),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6160,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4548,(R (R Z7313 u35 35) u99 99),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z5652 u127 127),Z2196,Z2196⟩,⟨Z3359,Z6368,Z3359,Z3359⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4785 u12 12) u93 93),(R (R Z7615 u35 35) u99 99),(R u92 Z578 92)⟩,⟨Z1569,Z5366,Z1569,Z1569⟩,⟨(R Z2448 u127 127),Z5772,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3589,(R Z6586 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4867 u12 12) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1764,(R (R Z5470 u56 56) u120 120),Z1764,Z1764⟩,⟨Z2668,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2668,Z2668⟩,⟨Z3862,(R (R Z6832 u35 35) u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4318,(R Z7124 u108 108),Z141⟩,⟨Z1079,(R Z5003 u78 78),Z1079,Z1079⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R Z3069 u127 127),Z6214,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4624,(R (R Z7378 u35 35) u99 99),(R u65 Z415 65)⟩,⟨(R u92 Z1326 92),(R (R Z5282 u56 56) u120 120),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2254,(R Z5686 u127 127),Z2254,Z2254⟩,⟨Z3424,Z6416,Z3424,Z3424⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4805 u12 12),(R (R Z7716 u35 35) u99 99),(R (R Z646 u78 78) u93 93)⟩,⟨(R u92 Z1637 92),Z5392,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2489,(R Z5798 u117 117),Z2489,Z2489⟩,⟨Z3635,(R (R (R Z6638 u35 35) u99 99) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4888 u12 12) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,Z5497,Z1860,Z1860⟩,⟨(R u54 Z2722 54),Z5996,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3947,Z6875,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4036 u12 12) u117 117),(R Z6955 u108 108),(R u1 Z15 1)⟩,⟨Z909,(R Z4945 u78 78),Z909,Z909⟩,⟨Z1919,(R (R Z5520 u93 93) u127 127),Z1919,Z1919⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6050,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R (R (R Z4411 u56 56) u93 93) u120 120),Z7185,Z267⟩,⟨(R Z1128 u118 118),(R Z5034 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2097 57),Z5610,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6292,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z482,(R (R Z4720 u117 117) u127 127),(R (R Z7468 u35 35) u99 99),Z482⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5325,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u126 Z2377 126),(R Z5734 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R (R Z6468 u35 35) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R Z4833 u12 12),(R (R Z7800 u35 35) u99 99),(R u7 Z720 7)⟩,⟨Z1714,(R Z5420 u93 93),Z1714,Z1714⟩,⟨Z2564,(R (R Z5829 u56 56) u120 120),Z2564,Z2564⟩,⟨Z3739,(R Z6690 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4091 u78 78),(R (R Z7019 u35 35) u99 99),(R u65 Z32 65)⟩,⟨(R u84 Z1000 84),(R (R Z4966 u78 78) u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1957,(R Z5543 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6102,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4467 u127 127),(R (R Z7273 u35 35) u99 99),(R u71 Z321 71)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z5054 u56 56) u78 78) u120 120),(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5639 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3325,Z6338,Z3325,Z3325⟩⟩,⟨⟨Z529,(R (R Z4745 u12 12) u78 78),(R Z7535 u108 108),Z529⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5348 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2417,Z5755,Z2417,Z2417⟩,⟨Z3548,Z6516,Z3548,Z3548⟩⟩,⟨⟨Z761,(R Z4850 u12 12),Z761,Z761⟩,⟨Z1752,Z5438,Z1752,Z1752⟩,⟨Z2617,(R Z5852 u127 127),Z2617,Z2617⟩,⟨Z3823,(R (R Z6772 u35 35) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,(R Z7064 u108 108),(R u65 Z64 65)⟩,⟨(R Z1044 u23 23),(R (R Z4987 u78 78) u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1997 7),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6174,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4560,(R Z7328 u108 108),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R Z5254 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5660 u56 56) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3376,Z6380,Z3376,Z3376⟩⟩,⟨⟨(R u92 Z586 92),(R Z4789 u12 12),(R Z7639 u108 108),(R u92 Z586 92)⟩,⟨(R Z1600 u93 93),(R Z5372 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2453 u127 127),(R Z5778 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3596,Z6596,Z3596,Z3596⟩⟩,⟨⟨(R Z810 u78 78),(R Z4874 u12 12),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1831,(R (R Z5478 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2689 u20 20) u56 56),Z5960,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3868,Z6853,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z4334,Z7142,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1088,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨Z2058,Z5588,Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6228,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4648 u127 127),Z7397,(R u65 Z424 65)⟩,⟨Z1355,(R (R Z5295 u56 56) u120 120),Z1355,Z1355⟩,⟨(R Z2265 u12 12),(R (R Z5695 u56 56) u120 120),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3430,(R (R Z6424 u35 35) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4810 u12 12) u56 56) u120 120),(R Z7772 u108 108),(R Z651 u93 93)⟩,⟨(R u92 Z1644 92),Z5397,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2501 u108 108),Z5805,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3665,(R (R Z6646 u35 35) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z864,(R (R (R (R Z4898 u12 12) u56 56) u117 117) u120 120),Z864,Z864⟩,⟨(R Z1867 u99 99),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2732,Z6008,Z2732,Z2732⟩,⟨(R Z3984 u12 12),Z6885,(R Z3984 u12 12),(R Z3984 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4046 u12 12) u127 127),Z6973,(R u65 Z19 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z4951 u78 78) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1923 u117 117),(R (R Z5531 u93 93) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),Z6058,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z272,Z4422,(R Z7211 u108 108),Z272⟩,⟨(R u71 Z1165 71),(R (R Z5038 u78 78) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z5616 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6300,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R Z4726 u56 56) u120 120) u127 127),(R (R Z7472 u35 35) u99 99),(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5329 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u126 Z2388 126),(R (R Z5740 u56 56) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z6480 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4837 u12 12) u127 127),(R (R Z7821 u35 35) u99 99),(R u71 Z733 71)⟩,⟨Z1734,(R Z5424 u93 93),Z1734,Z1734⟩,⟨Z2576,(R Z5837 u127 127),Z2576,Z2576⟩,⟨Z3756,Z6708,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4108 u78 78) u117 117),Z7037,(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z4971 u78 78) u93 93),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1968,(R (R Z5550 u93 93) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6118,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4502 u56 56) u120 120),(R (R Z7277 u35 35) u99 99),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),Z5206,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2180,(R (R Z5644 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3337,Z6348,Z3337,Z3337⟩⟩,⟨⟨Z541,(R (R Z4749 u12 12) u78 78),(R (R Z7551 u35 35) u99 99),Z541⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨Z2426,Z5761,Z2426,Z2426⟩,⟨Z3564,Z6526,Z3564,Z3564⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z4857 u12 12),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1756,(R Z5442 u127 127),Z1756,Z1756⟩,⟨Z2643,(R (R Z5860 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3833,(R Z6789 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4278,(R Z7078 u108 108),(R u65 Z68 65)⟩,⟨Z1050,(R Z4992 u78 78),Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z6184,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4579 u56 56) u120 120),(R (R Z7346 u35 35) u99 99),(R u71 Z369 71)⟩,⟨(R Z1282 u93 93),(R Z5264 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2241 u99 99),(R (R Z5669 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3385,Z6394,Z3385,Z3385⟩⟩,⟨⟨Z603,(R Z4793 u12 12),(R (R Z7672 u35 35) u99 99),Z603⟩,⟨(R Z1604 u127 127),Z5377,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2463,(R Z5784 u117 117),Z2463,Z2463⟩,⟨Z3613,(R (R Z6604 u35 35) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4880 u12 12) u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1835,(R Z5487 u127 127),Z1835,Z1835⟩,⟨(R u84 Z2701 84),Z5972,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3882,(R Z6859 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4358 u56 56) u120 120),(R (R Z7153 u35 35) u99 99),(R u84 Z187 84)⟩,⟨Z1105,(R Z5013 u78 78),Z1105,Z1105⟩,⟨Z2071,(R (R Z5595 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u92 Z3115 92),Z6240,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z440,(R (R Z4682 u56 56) u120 120),(R (R Z7416 u35 35) u99 99),Z440⟩,⟨(R Z1364 u28 28),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R (R Z5704 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3446,Z6432,Z3446,Z3446⟩⟩,⟨⟨Z663,(R (R Z4815 u12 12) u93 93),(R (R Z7779 u35 35) u99 99),Z663⟩,⟨(R u92 Z1651 92),Z5403,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2505 u108 108),Z5809,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3696,Z6656,Z3696,Z3696⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4923 u78 78) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6020,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z3992 u12 12),(R Z6897 u108 108),(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4063 u78 78),(R (R Z6985 u35 35) u99 99),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z4956 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,(R Z5535 u93 93),Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R (R Z6074 u35 35) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4434,(R Z7244 u108 108),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),(R (R Z5043 u78 78) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5626,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6314,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4736 u12 12) u78 78),(R Z7484 u108 108),Z493⟩,⟨(R u92 Z1439 92),(R Z5334 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2403,(R (R Z5744 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3519,Z6492,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R Z4841 u12 12),(R (R (R Z7827 u35 35) u99 99) u108 108),(R u71 Z742 71)⟩,⟨Z1740,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1740,Z1740⟩,⟨Z2590,(R Z5842 u127 127),Z2590,Z2590⟩,⟨Z3762,(R (R Z6724 u35 35) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u78 78),(R (R Z7046 u35 35) u99 99),(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4979 u78 78),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1975 u118 118),(R (R Z5558 u93 93) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6134,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4518,Z7298,(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R Z5224 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z5648 u117 117),Z2187,Z2187⟩,⟨Z3352,Z6356,Z3352,Z3352⟩⟩,⟨⟨Z573,(R (R Z4780 u12 12) u117 117),(R (R Z7598 u35 35) u99 99),Z573⟩,⟨Z1559,Z5357,Z1559,Z1559⟩,⟨Z2432,Z5768,Z2432,Z2432⟩,⟨Z3572,(R (R Z6574 u35 35) u99 99),Z3572,Z3572⟩⟩,⟨⟨Z791,(R Z4861 u12 12),Z791,Z791⟩,⟨Z1760,(R Z5463 u127 127),Z1760,Z1760⟩,⟨(R Z2663 u99 99),(R (R Z5866 u56 56) u120 120),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3858,(R (R Z6811 u35 35) u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4303 u56 56) u120 120),Z7107,Z87⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4996 u78 78),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2035,(R Z5579 u93 93),Z2035,Z2035⟩,⟨(R u121 Z3048 121),Z6200,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4598,(R Z7366 u108 108),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5273 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z5676 u117 117),Z2247,Z2247⟩,⟨Z3412,Z6404,Z3412,Z3412⟩⟩,⟨⟨Z618,(R (R Z4798 u12 12) u127 127),(R Z7708 u108 108),Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5384,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5790,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3618,(R (R Z6630 u35 35) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R Z4884 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u35 35),Z5492,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u84 Z2708 84),Z5984,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3886,(R (R Z6866 u35 35) u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4372 u93 93),(R Z7159 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R (R Z5020 u78 78) u127 127),Z1113,Z1113⟩,⟨(R Z2079 u120 120),Z5602,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3198 126),Z6258,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z459,(R Z4690 u127 127),(R (R Z7437 u35 35) u99 99),Z459⟩,⟨(R u92 Z1375 92),(R Z5313 u93 93),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5710,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z6440,Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z4823 u12 12) u56 56) u93 93) u120 120),(R Z7787 u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5407 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z6668,Z3713,Z3713⟩⟩,⟨⟨Z897,(R Z4935 u78 78),Z897,Z897⟩,⟨Z1888,(R Z5511 u93 93),Z1888,Z1888⟩,⟨(R (R u54 Z2795 54) u56 56),Z6032,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨(R Z4002 u12 12),Z6923,(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4020 u12 12),(R (R Z6939 u35 35) u99 99),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R Z4941 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,(R (R Z5517 u93 93) u117 117),Z1898,Z1898⟩,⟨(R (R Z2848 u23 23) u56 56),Z6044,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4392 u93 93),Z7179,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5028 u78 78) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2086 57),(R Z5607 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),(R Z6280 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z470,(R (R Z4700 u56 56) u120 120),Z7459,Z470⟩,⟨(R u92 Z1426 92),Z5320,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2344,(R (R Z5722 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3471,Z6450,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4830 u12 12),Z7794,(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5417 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z5822 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z6682,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4082 u78 78),(R (R Z7016 u35 35) u99 99),(R u65 Z29 65)⟩,⟨Z969,(R (R (R Z4963 u56 56) u78 78) u120 120),Z969,Z969⟩,⟨Z1951,(R Z5540 u93 93),Z1951,Z1951⟩,⟨(R u121 Z2954 121),Z6092,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4458 u56 56) u120 120),(R (R Z7265 u35 35) u99 99),(R u71 Z318 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5050 u78 78) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2140,(R Z5634 u117 117),Z2140,Z2140⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4742 u12 12) u78 78),(R (R Z7515 u35 35) u99 99),(R Z519 u3 3)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5342,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2411,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2411,Z2411⟩,⟨Z3545,(R (R Z6508 u35 35) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z4847 u12 12),(R Z7850 u108 108),(R u71 Z751 71)⟩,⟨Z1749,Z5434,Z1749,Z1749⟩,⟨(R Z2612 u118 118),(R (R Z5849 u117 117) u127 127),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3789,(R (R Z6757 u35 35) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),Z7057,(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),(R Z4984 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1987 7),(R Z5564 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z6162,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4550 u127 127),(R Z7316 u108 108),(R u71 Z362 71)⟩,⟨(R u57 Z1253 57),(R Z5243 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2210 u35 35),Z5654,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3372,Z6370,Z3372,Z3372⟩⟩,⟨⟨(R u92 Z580 92),(R Z4786 u12 12),(R (R Z7616 u35 35) u99 99),(R u92 Z580 92)⟩,⟨(R Z1574 u23 23),Z5367,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2450 u127 127),(R Z5775 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3591,Z6590,Z3591,Z3591⟩⟩,⟨⟨(R Z807 u78 78),(R Z4869 u12 12),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨Z2669,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2669,Z2669⟩,⟨Z3863,(R Z6835 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z4320,(R (R Z7138 u35 35) u99 99),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u54 Z1080 54),(R Z5005 u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z5584 u56 56) u93 93) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3071,(R Z6218 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4640 u56 56) u120 120),(R (R (R Z7379 u35 35) u99 99) u108 108),(R u65 Z418 65)⟩,⟨(R u92 Z1328 92),Z5283,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2256,(R Z5689 u117 117),Z2256,Z2256⟩,⟨Z3425,Z6418,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u78 78),(R Z4806 u12 12),(R Z7719 u108 108),(R Z647 u78 78)⟩,⟨(R u92 Z1638 92),(R (R Z5394 u56 56) u120 120),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2490,(R (R Z5799 u56 56) u120 120),Z2490,Z2490⟩,⟨Z3653,(R (R (R Z6640 u35 35) u99 99) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4891 u12 12) u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,(R Z5498 u127 127),Z1863,Z1863⟩,⟨(R u54 Z2723 54),Z5998,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R (R Z3963 u56 56) u120 120),Z6876,(R (R Z3963 u56 56) u120 120),(R (R Z3963 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4038 u12 12) u56 56) u120 120),(R (R Z6964 u35 35) u99 99),(R u1 Z16 1)⟩,⟨Z915,(R Z4946 u78 78),Z915,Z915⟩,⟨(R Z1920 u117 117),(R Z5522 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6052,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R Z7195 u35 35) u99 99),(R Z268 u8 8)⟩,⟨(R u71 Z1158 71),(R (R Z5035 u78 78) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z5613 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z6294,Z3231,Z3231⟩⟩,⟨⟨Z486,(R (R Z4722 u56 56) u120 120),(R (R Z7469 u35 35) u99 99),Z486⟩,⟨(R u92 Z1430 92),(R Z5326 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u126 Z2380 126),(R (R Z5735 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,Z6472,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4834 u12 12) u117 117),(R (R Z7801 u35 35) u99 99),(R u7 Z722 7)⟩,⟨Z1723,(R Z5421 u93 93),Z1723,Z1723⟩,⟨(R u54 Z2567 54),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3741,(R Z6694 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4092 u78 78),(R (R Z7020 u35 35) u99 99),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4967 u78 78) u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1961,(R Z5545 u93 93),Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z6108,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4468 u127 127),(R (R (R Z7274 u35 35) u99 99) u108 108),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5640 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,Z6340,Z3326,Z3326⟩⟩,⟨⟨Z535,(R (R Z4746 u12 12) u78 78),(R (R Z7547 u35 35) u99 99),Z535⟩,⟨(R u126 Z1541 126),(R (R Z5349 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,(R (R Z5758 u56 56) u120 120),Z2418,Z2418⟩,⟨Z3550,(R Z6518 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z762,(R Z4852 u12 12),Z762,Z762⟩,⟨Z1753,(R Z5439 u117 117),Z1753,Z1753⟩,⟨Z2620,(R (R Z5854 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3824,(R Z6775 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,Z7070,(R u65 Z65 65)⟩,⟨(R Z1046 u23 23),(R (R (R Z4988 u56 56) u78 78) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2007 71),(R Z5570 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z6176,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,Z7332,(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R (R Z5255 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u108 108),Z5663,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3378,Z6382,Z3378,Z3378⟩⟩,⟨⟨(R u92 Z589 92),(R Z4790 u12 12),(R Z7656 u108 108),(R u92 Z589 92)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5374,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2454,(R (R Z5780 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3608,Z6598,Z3608,Z3608⟩⟩,⟨⟨Z811,(R (R Z4875 u12 12) u127 127),Z811,Z811⟩,⟨Z1832,(R Z5480 u127 127),Z1832,Z1832⟩,⟨(R (R Z2691 u20 20) u56 56),Z5964,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3875,Z6854,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4338,Z7144,(R u84 Z181 84)⟩,⟨(R u54 Z1089 54),(R Z5010 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2061,Z5589,Z2061,Z2061⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6232,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4662 u56 56) u120 120),(R (R Z7404 u35 35) u99 99),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5300 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2266 u12 12),Z5696,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3441,Z6426,Z3441,Z3441⟩⟩,⟨⟨Z653,(R (R Z4812 u12 12) u127 127),Z7773,Z653⟩,⟨Z1646,Z5398,Z1646,Z1646⟩,⟨(R Z2502 u108 108),(R Z5806 u127 127),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3668,(R (R Z6648 u35 35) u99 99),Z3668,Z3668⟩⟩,⟨⟨Z873,(R (R (R Z4900 u12 12) u117 117) u127 127),Z873,Z873⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5504 u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2735,Z6012,Z2735,Z2735⟩,⟨(R Z3986 u12 12),Z6889,(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4048 u12 12) u127 127),Z6976,(R u65 Z20 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z4952 u78 78) u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1924,(R Z5532 u93 93),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6060,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4426,(R (R Z7220 u35 35) u99 99),Z289⟩,⟨(R u71 Z1167 71),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R Z5622 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6304,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z490,(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7475 u108 108),Z490⟩,⟨(R u92 Z1436 92),(R Z5330 u93 93),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u126 Z2391 126),Z5741,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z6484,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),(R Z4838 u12 12),(R (R (R Z7823 u35 35) u99 99) u108 108),(R u71 Z736 71)⟩,⟨Z1735,(R Z5425 u93 93),Z1735,Z1735⟩,⟨(R u54 Z2579 54),(R Z5839 u117 117),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3757,Z6710,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4110 u56 56) u78 78) u120 120),Z7038,(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),(R (R Z4973 u78 78) u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1971 u118 118),(R Z5551 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),Z6120,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4504 u56 56) u120 120),(R Z7279 u108 108),(R u71 Z327 71)⟩,⟨(R u84 Z1220 84),(R Z5218 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2183 u108 108),Z5645,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3339,Z6350,Z3339,Z3339⟩⟩,⟨⟨Z543,(R (R (R Z4750 u12 12) u78 78) u127 127),(R Z7574 u108 108),Z543⟩,⟨Z1554,Z5354,Z1554,Z1554⟩,⟨Z2428,(R (R Z5765 u56 56) u120 120),Z2428,Z2428⟩,⟨Z3566,Z6528,Z3566,Z3566⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z4858 u12 12) u127 127),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1757,(R (R Z5451 u56 56) u120 120),Z1757,Z1757⟩,⟨(R Z2660 u99 99),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3835,Z6794,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4287,Z7083,(R u65 Z69 65)⟩,⟨(R Z1070 u93 93),(R Z4993 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R Z5575 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6188,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4582,(R Z7349 u108 108),(R u71 Z370 71)⟩,⟨Z1288,(R (R Z5265 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2243,Z5670,Z2243,Z2243⟩,⟨Z3386,Z6396,Z3386,Z3386⟩⟩,⟨⟨Z606,(R (R Z4795 u12 12) u117 117),(R Z7683 u108 108),Z606⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5379 u56 56) u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2472,(R (R Z5786 u56 56) u120 120),Z2472,Z2472⟩,⟨Z3614,(R Z6614 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R Z4881 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z5488,Z1836,Z1836⟩,⟨(R u84 Z2702 84),Z5974,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3883,(R (R Z6863 u35 35) u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z189,Z4362,(R (R (R Z7154 u35 35) u99 99) u108 108),Z189⟩,⟨Z1107,(R Z5014 u78 78),Z1107,Z1107⟩,⟨Z2074,Z5596,Z2074,Z2074⟩,⟨(R Z3118 u108 108),Z6244,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z446,(R (R Z4683 u56 56) u120 120),Z7418,Z446⟩,⟨(R u92 Z1370 92),(R (R Z5309 u117 117) u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5705 u56 56) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,(R Z6434 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4816 u12 12) u93 93),(R (R Z7780 u35 35) u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨Z1656,(R Z5404 u117 117),Z1656,Z1656⟩,⟨(R Z2506 u108 108),(R Z5810 u127 127),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3707,(R Z6660 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z887 u20 20),(R Z4924 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1876,(R Z5508 u127 127),Z1876,Z1876⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6022,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R (R Z3996 u12 12) u93 93),(R (R Z6910 u35 35) u99 99),(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u78 78),(R Z6988 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R Z4958 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1930 54),(R Z5536 u93 93),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2950 121),(R (R Z6076 u35 35) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,Z4440,(R (R Z7258 u35 35) u99 99),Z296⟩,⟨(R u71 Z1174 71),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R (R Z5629 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z6316,Z3317,Z3317⟩⟩,⟨⟨Z512,(R (R (R Z4737 u12 12) u78 78) u93 93),(R (R Z7494 u35 35) u99 99),Z512⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2404,(R Z5746 u127 127),Z2404,Z2404⟩,⟨Z3521,Z6500,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z4842 u12 12),(R (R (R Z7828 u35 35) u99 99) u108 108),(R u71 Z745 71)⟩,⟨Z1741,(R Z5429 u93 93),Z1741,Z1741⟩,⟨Z2602,(R (R Z5844 u56 56) u120 120),Z2602,Z2602⟩,⟨Z3763,(R Z6727 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4118 u78 78) u127 127),(R Z7049 u108 108),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4980 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1976 u118 118),(R Z5559 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6136,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4542 u56 56) u120 120),(R (R Z7300 u35 35) u99 99),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5227 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u108 108),(R (R Z5649 u117 117) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,Z6358,Z3353,Z3353⟩⟩,⟨⟨Z574,(R (R (R Z4781 u12 12) u56 56) u120 120),(R (R Z7605 u35 35) u99 99),Z574⟩,⟨Z1560,(R (R Z5360 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2434,Z5769,Z2434,Z2434⟩,⟨Z3574,(R (R Z6576 u35 35) u99 99),Z3574,Z3574⟩⟩,⟨⟨Z802,(R Z4862 u12 12),Z802,Z802⟩,⟨Z1761,Z5465,Z1761,Z1761⟩,⟨(R Z2664 u99 99),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3859,(R Z6814 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4304 u56 56) u120 120),Z7109,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4999 u56 56) u78 78) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2041,(R (R Z5580 u93 93) u127 127),Z2041,Z2041⟩,⟨(R u121 Z3058 121),(R (R Z6206 u35 35) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4610 u56 56) u120 120),Z7367,(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5274 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,(R (R Z5677 u56 56) u120 120),Z2248,Z2248⟩,⟨Z3413,Z6406,Z3413,Z3413⟩⟩,⟨⟨Z620,(R (R Z4799 u12 12) u93 93),(R (R Z7713 u35 35) u99 99),Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5387 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5793 u56 56) u120 120),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3619,(R (R Z6632 u35 35) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4885 u12 12) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1844,(R Z5493 u127 127),Z1844,Z1844⟩,⟨(R u84 Z2712 84),Z5986,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R Z3899 u78 78),(R (R Z6867 u35 35) u99 99),(R Z3899 u78 78),(R Z3899 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4376 u93 93),(R Z7163 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5021 u78 78),Z1114,Z1114⟩,⟨(R Z2080 u120 120),Z5603,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),Z6260,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z460,(R Z4691 u127 127),(R Z7440 u108 108),Z460⟩,⟨Z1393,Z5314,Z1393,Z1393⟩,⟨Z2332,(R (R Z5714 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3456,Z6442,Z3456,Z3456⟩⟩,⟨⟨Z705,(R (R Z4824 u12 12) u93 93),Z7788,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5409 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z5816 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,Z6672,Z3715,Z3715⟩⟩,⟨⟨(R u84 Z901 84),(R Z4937 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z5512 u93 93),Z1893,Z1893⟩,⟨Z2825,Z6036,Z2825,Z2825⟩,⟨(R Z4010 u12 12),(R (R Z6925 u35 35) u99 99),(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4022 u12 12),(R Z6942 u108 108),(R u1 Z12 1)⟩,⟨Z907,(R Z4942 u78 78),Z907,Z907⟩,⟨Z1899,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1899,Z1899⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6046,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4400 u93 93),(R (R Z7181 u35 35) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5029 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2089 57),Z5608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z6284,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z476,(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7461 u35 35) u99 99),Z476⟩,⟨(R u92 Z1427 92),(R Z5323 u117 117),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2345,(R (R Z5729 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3472,Z6452,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4831 u12 12),(R (R Z7798 u35 35) u99 99),(R u7 Z716 7)⟩,⟨(R Z1706 u99 99),(R Z5418 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2556 u117 117),(R (R Z5825 u56 56) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,Z6686,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4084 u78 78),(R (R Z7017 u35 35) u99 99),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),(R Z4964 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1952,(R (R Z5541 u93 93) u127 127),Z1952,Z1952⟩,⟨(R u121 Z2955 121),Z6094,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4462,(R Z7268 u108 108),(R u71 Z319 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨Z2151,(R (R Z5635 u56 56) u120 120),Z2151,Z2151⟩,⟨Z3322,Z6330,Z3322,Z3322⟩⟩,⟨⟨Z523,(R (R Z4743 u12 12) u78 78),(R Z7518 u108 108),Z523⟩,⟨(R (R Z1470 u30 30) u61 61),Z5344,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,(R Z5752 u127 127),Z2413,Z2413⟩,⟨Z3546,Z6512,Z3546,Z3546⟩⟩,⟨⟨Z754,(R (R Z4848 u12 12) u127 127),Z754,Z754⟩,⟨Z1750,Z5435,Z1750,Z1750⟩,⟨Z2613,(R (R Z5850 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3800,(R Z6760 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4243 u56 56) u120 120),Z7059,(R u65 Z62 65)⟩,⟨Z1023,(R Z4985 u78 78),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6164,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4554,Z7320,(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),(R (R Z5244 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2213 u35 35),Z5656,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3373,(R (R Z6374 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z583,(R Z4787 u12 12),(R Z7628 u108 108),Z583⟩,⟨(R Z1577 u23 23),(R (R Z5370 u56 56) u120 120),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R Z2451 u127 127),(R (R Z5776 u56 56) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,Z6592,Z3593,Z3593⟩⟩,⟨⟨(R Z808 u78 78),(R Z4870 u12 12),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1829,(R Z5472 u127 127),Z1829,Z1829⟩,⟨Z2674,Z5954,Z2674,Z2674⟩,⟨Z3864,(R (R Z6849 u35 35) u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4322,Z7139,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1082,(R Z5006 u78 78),Z1082,Z1082⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6224,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R (R Z7381 u35 35) u99 99),(R u65 Z421 65)⟩,⟨Z1339,(R (R Z5289 u56 56) u120 120),Z1339,Z1339⟩,⟨Z2259,Z5691,Z2259,Z2259⟩,⟨Z3427,Z6420,Z3427,Z3427⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4808 u12 12),(R Z7728 u108 108),(R (R Z649 u78 78) u93 93)⟩,⟨Z1640,Z5395,Z1640,Z1640⟩,⟨Z2495,Z5800,Z2495,Z2495⟩,⟨Z3656,(R (R Z6642 u35 35) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4893 u12 12) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5500 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u54 Z2726 54),(R (R Z6002 u35 35) u99 99),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨(R (R Z3974 u12 12) u78 78),(R Z6879 u108 108),(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4039 u12 12) u56 56) u120 120),(R Z6967 u108 108),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z4949 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨(R Z1921 u117 117),(R Z5523 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6054,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4416 u93 93),(R Z7198 u108 108),(R Z269 u8 8)⟩,⟨(R u71 Z1161 71),(R Z5036 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R (R Z5614 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6296,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4723 u56 56) u120 120),(R (R (R Z7470 u35 35) u99 99) u108 108),(R Z487 u78 78)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5327 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u126 Z2382 126),Z5736,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,Z6474,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4835 u12 12) u56 56) u120 120),(R (R Z7802 u35 35) u99 99),(R u7 Z723 7)⟩,⟨Z1726,(R Z5422 u93 93),Z1726,Z1726⟩,⟨(R u54 Z2572 54),(R (R Z5835 u56 56) u120 120),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3750,(R Z6696 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4095 u78 78),(R Z7027 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z1003 84),(R (R Z4968 u78 78) u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1963,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6112,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4478,(R (R Z7275 u35 35) u99 99),(R u71 Z324 71)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R Z5056 u78 78) u127 127),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5641,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3331,Z6342,Z3331,Z3331⟩⟩,⟨⟨Z538,(R (R (R Z4747 u12 12) u78 78) u117 117),(R (R (R Z7548 u35 35) u99 99) u108 108),Z538⟩,⟨(R u126 Z1544 126),Z5350,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,Z5759,Z2423,Z2423⟩,⟨Z3551,(R Z6520 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z768,(R Z4853 u12 12),Z768,Z768⟩,⟨Z1754,(R (R Z5440 u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2634 u35 35),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3825,(R (R Z6786 u35 35) u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4254,Z7073,(R u65 Z66 65)⟩,⟨(R Z1047 u23 23),(R Z4989 u78 78),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u71 Z2012 71),(R (R Z5571 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z6180,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4563,Z7334,(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z5260,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5665,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3382,(R Z6386 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z594 u108 108),(R Z4791 u12 12),(R (R (R Z7669 u35 35) u99 99) u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5375,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2459,Z5781,Z2459,Z2459⟩,⟨Z3609,Z6600,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R Z4876 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R (R Z5485 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2695,Z5968,Z2695,Z2695⟩,⟨Z3880,Z6855,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4340,(R (R Z7145 u35 35) u99 99),(R u84 Z183 84)⟩,⟨Z1103,(R (R Z5011 u78 78) u127 127),Z1103,Z1103⟩,⟨Z2067,Z5590,Z2067,Z2067⟩,⟨(R u92 Z3104 92),Z6234,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u65 Z428 65),Z4666,Z7406,(R u65 Z428 65)⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨Z2295,(R (R Z5699 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3443,Z6428,Z3443,Z3443⟩⟩,⟨⟨Z654,(R (R Z4813 u12 12) u93 93),(R (R Z7777 u35 35) u99 99),Z654⟩,⟨(R u92 Z1649 92),(R (R Z5400 u56 56) u120 120),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2503 u108 108),(R Z5807 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3689,(R (R Z6650 u35 35) u99 99),Z3689,Z3689⟩⟩,⟨⟨Z882,(R (R (R Z4901 u12 12) u56 56) u120 120),Z882,Z882⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5505 u117 117) u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6014 u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z3988 u12 12),Z6892,(R Z3988 u12 12),(R Z3988 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u78 78),(R Z6978 u108 108),(R u65 Z21 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z4953 u78 78),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1925,(R Z5533 u93 93),Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,Z4430,(R Z7223 u108 108),Z292⟩,⟨(R u71 Z1169 71),(R (R Z5041 u78 78) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R Z5624 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z6306,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4730 u127 127),(R Z7479 u108 108),(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5332 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2401,(R Z5742 u127 127),Z2401,Z2401⟩,⟨Z3505,Z6486,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R Z4839 u12 12),(R (R Z7824 u35 35) u99 99),(R u71 Z739 71)⟩,⟨Z1736,(R Z5426 u93 93),Z1736,Z1736⟩,⟨(R Z2584 u58 58),(R (R Z5840 u56 56) u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3759,Z6717,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4111 u56 56) u78 78) u120 120),Z7041,(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1973 u118 118),(R (R Z5555 u93 93) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),Z6126,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4506,(R Z7288 u108 108),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R (R Z5219 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2185 u108 108),(R Z5646 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3341,Z6352,Z3341,Z3341⟩⟩,⟨⟨Z544,(R Z4775 u12 12),(R (R Z7581 u35 35) u99 99),Z544⟩,⟨Z1556,Z5355,Z1556,Z1556⟩,⟨Z2429,Z5766,Z2429,Z2429⟩,⟨Z3569,Z6532,Z3569,Z3569⟩⟩,⟨⟨(R Z782 u8 8),(R Z4859 u12 12),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1758,Z5458,Z1758,Z1758⟩,⟨Z2661,(R Z5862 u127 127),Z2661,Z2661⟩,⟨Z3837,(R (R Z6799 u35 35) u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4291,(R Z7091 u108 108),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R Z4994 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6190,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,Z4590,Z7362,Z386⟩,⟨Z1296,Z5266,Z1296,Z1296⟩,⟨Z2244,(R Z5671 u127 127),Z2244,Z2244⟩,⟨Z3388,Z6398,Z3388,Z3388⟩⟩,⟨⟨Z609,(R (R (R Z4796 u12 12) u56 56) u120 120),(R (R Z7698 u35 35) u99 99),Z609⟩,⟨Z1606,Z5380,Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3615,Z6620,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4882 u12 12) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,Z5489,Z1837,Z1837⟩,⟨Z2706,Z5976,Z2706,Z2706⟩,⟨Z3884,(R (R Z6864 u35 35) u99 99),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z194,(R Z4366 u127 127),(R (R Z7155 u35 35) u99 99),Z194⟩,⟨Z1108,(R (R (R Z5018 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨(R Z2077 u120 120),Z5598,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6248,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4684 u56 56) u120 120),(R Z7419 u108 108),Z450⟩,⟨(R u92 Z1372 92),(R (R Z5310 u56 56) u120 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,(R Z6436 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4819 u12 12) u93 93),(R (R Z7781 u35 35) u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5405 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2507,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2507,Z2507⟩,⟨Z3708,Z6664,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4933 u78 78) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,(R Z5509 u93 93),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6024,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z3998 u12 12),(R Z6913 u108 108),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4072 u78 78),Z7003,(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z4959 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R Z5537 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6080,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4446,(R Z7261 u108 108),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5045 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z5630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z6320,Z3318,Z3318⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4738 u12 12) u78 78),Z7503,(R (R Z514 u3 3) u12 12)⟩,⟨(R u92 Z1443 92),(R (R Z5339 u93 93) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2406,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2406,Z2406⟩,⟨Z3522,Z6502,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R Z4843 u12 12),(R (R (R Z7829 u35 35) u99 99) u108 108),(R u71 Z746 71)⟩,⟨Z1743,(R (R Z5430 u93 93) u127 127),Z1743,Z1743⟩,⟨(R Z2607 u118 118),Z5845,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3764,Z6739,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4190,Z7053,(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4981 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1977,(R Z5560 u93 93),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6142 u35 35) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4544 u56 56) u120 120),(R Z7303 u108 108),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R (R Z5650 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3355,Z6360,Z3355,Z3355⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4783 u12 12) u127 127),(R (R Z7613 u35 35) u99 99),(R u92 Z575 92)⟩,⟨Z1565,Z5361,Z1565,Z1565⟩,⟨Z2438,(R Z5770 u117 117),Z2438,Z2438⟩,⟨Z3575,Z6580,Z3575,Z3575⟩⟩,⟨⟨Z803,(R (R (R Z4865 u12 12) u56 56) u120 120),Z803,Z803⟩,⟨Z1762,Z5467,Z1762,Z1762⟩,⟨(R Z2665 u99 99),(R Z5868 u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3860,(R (R Z6822 u35 35) u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4306,(R Z7114 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5000 u78 78),Z1076,Z1076⟩,⟨(R Z2052 u8 8),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z3059 121),(R (R Z6208 u35 35) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4614,(R (R Z7370 u35 35) u99 99),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5275,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2250,Z5678,Z2250,Z2250⟩,⟨Z3415,Z6408,Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z4800 u12 12),(R (R (R Z7714 u35 35) u99 99) u108 108),Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5390,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z5794,Z2482,Z2482⟩,⟨Z3620,(R (R Z6634 u35 35) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4886 u12 12) u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,(R Z5495 u117 117),Z1856,Z1856⟩,⟨(R Z2713 u120 120),Z5988,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3915,(R (R Z6868 u35 35) u99 99),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4380 u93 93),(R Z7168 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R Z5022 u78 78),Z1116,Z1116⟩,⟨(R Z2081 u120 120),(R Z5604 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3200 126),(R (R Z6266 u35 35) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4692 u127 127),Z7456,(R Z461 u12 12)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5316,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2334,Z5715,Z2334,Z2334⟩,⟨Z3458,Z6444,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4825 u12 12) u93 93) u127 127),(R Z7791 u108 108),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z5817,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R Z6674 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4938 u78 78) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,(R Z5513 u93 93),Z1894,Z1894⟩,⟨Z2836,Z6038,Z2836,Z2836⟩,⟨(R Z4012 u12 12),(R Z6928 u108 108),(R Z4012 u12 12),(R Z4012 u12 12)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29876 ok29876)
