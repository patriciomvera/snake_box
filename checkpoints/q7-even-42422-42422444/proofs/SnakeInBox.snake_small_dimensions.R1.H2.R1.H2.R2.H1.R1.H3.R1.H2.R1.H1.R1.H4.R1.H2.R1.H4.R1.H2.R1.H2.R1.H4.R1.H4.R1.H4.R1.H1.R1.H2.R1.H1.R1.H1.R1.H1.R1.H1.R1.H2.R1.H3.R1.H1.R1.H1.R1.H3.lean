import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36011 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228217940) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 92366091108392) (lf 1351717) (lf 1351717)) (node (lf 116561924366468) (lf 1080987063388242016) (lf 116561924366468) (lf 116561924366468)) (node (lf 202317723713616) (lf 7969885227341442498568) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 92368641532038) (lf 116559507521576) (lf 92368641532038) (lf 92368641532038)) (node (lf 58827831877675) (lf 819754094939258932) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1130522263121756172) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 7969687075554907602964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027202705) (lf 117661971955796) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 954863183272247350) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 792723702222815268) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 7969786161343779700768) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 7527109337371195686940) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 9150548943038434689100) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025212113) (lf 1130534361642156102) (lf 123710025212113) (lf 123710025212113)) (node (lf 3514795) (lf 7969876242132420296752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 963862688294420520) (lf 1138823) (lf 1138823)) (node (lf 810742502202319010) (lf 7822239236948668891180) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973352457) (lf 137998105485324) (lf 5973352457) (lf 5973352457)) (node (lf 1085497268139327664) (lf 6272559594774731063308) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 112710479126669) (lf 123156845821996) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 954862083760619572) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 1103490770289606676) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449862207) (lf 891794094777942036) (lf 7449862207) (lf 7449862207))) (node (node (lf 7748434236364146507923) (lf 819290) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1008906378800791606) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 1130522264866586662) (lf 8120901717) (lf 8120901717)) (node (lf 3522861) (lf 6494001601647080685604) (lf 3522861) (lf 3522861))) (node (node (lf 990879889489084564) (lf 963856089278496796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 499741) (lf 116555078385748) (lf 499741) (lf 499741)) (node (lf 1603345245797105732) (lf 130857453920366) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3539307) (lf 1071965570347876414) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409392645) (lf 1116994971498381370) (lf 1409392645) (lf 1409392645)) (node (lf 819747502366670982) (lf 918828888695078956) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112163810721930) (lf 1130491476527284232) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 7305604284502109274124) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 1008905279289163828) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 1130517865746268182) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 747680005676646422) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248516) (lf 16643981414) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134152566751380) (lf 918836585679126586) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224275482) (lf 138000520953904) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293511) (lf 8191147093527231856678) (lf 3293511) (lf 3293511))) (node (node (lf 10805829783) (lf 1116978477548732444) (lf 10805829783) (lf 10805829783)) (node (lf 499761) (lf 1080980466318524500) (lf 499761) (lf 499761)) (node (lf 16108036264) (lf 5903651732698609958920) (lf 16108036264) (lf 16108036264)) (node (lf 3449251) (lf 8191291225207982391364) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 94565114265644) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 1130484879725854732) (lf 130305886871693) (lf 130305886871693)) (node (lf 991351) (lf 7969786150348663422988) (lf 991351) (lf 991351))) (node (node (lf 5435957261) (lf 12482986042) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 7896044233139708969014) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 138004279803930) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 7674728322658879438870) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 6862999529118679597084) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107986125593821334) (lf 9150593969139103825978) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105784551419033653416149022) (lf 138003205521470) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3539285) (lf 1044957170481479718) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 819747497198403624) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1117010363385987158) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929895) (lf 7305703361494888349704) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473791) (lf 8191291228506517274698) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 6715425585324827770924) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661100425350) (lf 1080987063388291168) (lf 117661100425350) (lf 117661100425350)) (node (lf 132507192107241) (lf 7969930263337716285448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 352267) (lf 11275108392) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 7822257255745224917044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1103464382010146836) (lf 7449731143) (lf 7449731143)) (node (lf 136905574121688) (lf 7305631310497920057364) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1812111379) (lf 14227914836) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 9150539923744552026166) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 1130512369127571492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162407) (lf 999887084515213344) (lf 3162407) (lf 3162407))) (node (node (lf 33537051025429) (lf 8264979100320919928860) (lf 33537051025429) (lf 33537051025429)) (node (lf 11584825526706189451290) (lf 112157031956556) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890961617) (lf 1130525565817438282) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457381) (lf 1071984266475061296) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 94567328989228) (lf 1204363) (lf 1204363)) (node (lf 810742502202318980) (lf 7527109346167288709164) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1477229061658411016) (lf 138000521404464) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 974931) (lf 7305577262904345001996) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 131952938975276) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 9150539922645040398388) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422757008) (lf 1130525562193559572) (lf 131955422757008) (lf 131955422757008)) (node (lf 210014103650366) (lf 8781532965983954173972) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99516339626131) (lf 16643981402) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 100062672486454) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 1130500274902138922) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522869) (lf 7969786163542802956324) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 85768752807964) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 1008922871475208276) (lf 4228341815) (lf 4228341815)) (node (lf 1603345245796859940) (lf 5903588682303826657288) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3441009) (lf 127557308121150) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630814725) (lf 117654589980683) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 954857685043019820) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1130500272620437512) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 720652910354235404) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 98962892423220) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 1130534358420930582) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293449) (lf 8191102048734865047574) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044238822162438) (lf 6346436651858344083484) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309031) (lf 954865382698156090) (lf 4228309031) (lf 4228309031)) (node (lf 15101305037) (lf 1130514568956166192) (lf 15101305037) (lf 15101305037)) (node (lf 3195211) (lf 909818389160509478) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 9150666010240467468316) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 117654590013526) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 6493992579054663139336) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 8781623064364780814404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 117658213859356) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 1008900881376870444) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323533) (lf 1130491476795719692) (lf 130306155323533) (lf 130306155323533)) (node (lf 974951) (lf 972854491232059404) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 12483117114) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 837769593363054646) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1130496975696117792) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 8191327228716233981974) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 8264952078723155656732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450601) (lf 1116994970223149114) (lf 450601) (lf 450601)) (node (lf 123160269340830) (lf 1130512371275055172) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490135) (lf 909820588183765034) (lf 3490135) (lf 3490135))) (node (node (lf 3422871587) (lf 918826690074476584) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 6845923418) (lf 1613893) (lf 1613893)) (node (lf 61030076833871) (lf 909801896486092808) (lf 61030076833871) (lf 61030076833871)) (node (lf 11275395112) (lf 1071984269159415896) (lf 11275395112) (lf 11275395112))))) (node (node (node (node (lf 548883) (lf 1106022) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608580) (lf 7896017206044386557996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973270597) (lf 136347495743588) (lf 5973270597) (lf 5973270597)) (node (lf 132507057856721) (lf 1044953869933281288) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400971) (lf 136350717116456) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 918833286070501428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965261) (lf 1103473178103300116) (lf 7583965261) (lf 7583965261)) (node (lf 2056429) (lf 1044923084412551188) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 14362034262) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 963870382661222454) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1130534359360454692) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 7674728328156437577760) (lf 3309863) (lf 3309863))) (node (node (lf 10478020867438799912972) (lf 9150422815860589019164) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 137451504222362) (lf 1080976068272013388) (lf 137451504222362) (lf 137451504222362)) (node (lf 1013431976714698912) (lf 1130525566220091472) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408231) (lf 972885277557686334) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 100064618659894) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 837764095402262572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829040083011) (lf 138002668888144) (lf 58829040083011) (lf 58829040083011)) (node (lf 13651122103079349665842) (lf 8191020978444014092300) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046286980976582794) (lf 112162266251316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 963869283418030132) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1130493676490096662) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 8191327227616722354196) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 131956428636256) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187621) (lf 1080963973644075062) (lf 3557187621) (lf 3557187621)) (node (lf 1117015867454570708) (lf 1130512369530224682) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3473723) (lf 972867685371592740) (lf 3473723) (lf 3473723))) (node (node (lf 6375612447) (lf 1008892085149630492) (lf 6375612447) (lf 6375612447)) (node (lf 516151) (lf 9150593983432754987092) (lf 516151) (lf 516151)) (node (lf 61029808136231) (lf 5903624711100845686792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391859) (lf 1071975465952673854) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221568645) (lf 9060565082) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 954857686116761644) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 1130514566271811592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 991349) (lf 7969714092754625363980) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 12214632502) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 98963160875060) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 1130496975293464602) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260685) (lf 7453250300183650320406) (lf 3260685) (lf 3260685))) (node (node (lf 118209782210711) (lf 6641602571436743295004) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307680279) (lf 9150548933142830039098) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832738461) (lf 138004279984176) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 1071947978161766438) (lf 3457357) (lf 3457357))) (node (node (lf 10625756950164884652048) (lf 8264916056523206393896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5570650179) (lf 1008923971121053782) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545429098538) (lf 6494001586253917896712) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441021) (lf 8191291226307494019142) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2751537157) (lf 10469851164) (lf 2751537157) (lf 2751537157)) (node (lf 792726454291169416) (lf 1080958476085919788) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707800064226900869260) (lf 792710508083281932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798647) (lf 8191327223218675843084) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 117661435084876) (lf 10805715085) (lf 10805715085)) (node (lf 7583703081) (lf 918834385582129206) (lf 7583703081) (lf 7583703081)) (node (lf 103367511405016791359471638) (lf 1130512368859136032) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326235) (lf 7305631313796454940698) (lf 3326235) (lf 3326235))) (node (node (lf 102815008792731) (lf 8855247889082935050268) (lf 102815008792731) (lf 102815008792731)) (node (lf 991285) (lf 1080966172667363386) (lf 991285) (lf 991285)) (node (lf 53332690018337) (lf 1130525565414785092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473755) (lf 127554757836842) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 954855487093506088) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 7114375258) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927727) (lf 127552476135432) (lf 7449927727) (lf 7449927727)) (lf 12080021515)))) (node (node (node (node (lf 1138821) (lf 16107266160) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 810742497772208172) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973270537) (lf 131948912394342) (lf 5973270537) (lf 5973270537)) (node (lf 1085498367919587536) (lf 5682263784414951669772) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 42334217805837) (lf 112161729380396) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199679471754) (lf 9150503893848021368884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965201) (lf 134700107022356) (lf 7583965201) (lf 7583965201)) (node (lf 137455329968348) (lf 7231916391796985692180) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10403111059) (lf 14362165334) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 100062403969078) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 1130511269750145062) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309867) (lf 7969885240535582031904) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 954848889621086236) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 963886875201421396) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 1130534362850115672) (lf 6913040483) (lf 6913040483)) (node (lf 3391851) (lf 936857579513495614) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 102263910252602) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 9150422824656682041388) (lf 100616656707747) (lf 100616656707747)) (node (lf 99739700883462732043010058) (lf 1103463281693196296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7305586270103599759372) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 123157382692916) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 98962758123572) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 137998776123414) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 8191048005539336503318) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 16107044964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661720085) (lf 9150666024534118629430) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905947) (lf 1130525563669954602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473729) (lf 8191246171619522560036) (lf 3473729) (lf 3473729))) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 4228358193) (lf 1117009263874310228) (lf 4228358193) (lf 4228358193)) (node (lf 13208400242012120989734) (lf 7305586267904576503816) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 963864885371519020) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 127552476585992) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040053) (lf 1044926382410612748) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1116991671688314932) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 1130512368456482842) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 999881586957074454) (lf 3244303) (lf 3244303))) (node (node (lf 963870386419851398) (lf 774704904525938716) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100617260679318) (lf 102261695660090) (lf 100617260679318) (lf 100617260679318)) (node (lf 6510338135) (lf 138002265882686) (lf 6510338135) (lf 6510338135)) (node (lf 3391829) (lf 7674737338654227218470) (lf 3391829) (lf 3391829))) (node (node (lf 123156108132508) (lf 7896017203845363302440) (lf 123156108132508) (lf 123156108132508)) (node (lf 14161584323) (lf 117654858547286) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 8191102041038283653128) (lf 16175177901) (lf 16175177901)) (node (lf 3359103) (lf 8781623065464292442182) (lf 3359103) (lf 3359103)))) (node (node (node (lf 756683911430455428) (lf 98967321215016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915941000) (lf 1116987273641803820) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465227) (lf 1130511268005314572) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 693635710636474388) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456905) (lf 13691043916) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849705) (lf 9150503894947532996662) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415303) (lf 138004279853088) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522845) (lf 999883785980330010) (lf 3522845) (lf 3522845))) (node (node (lf 837756402579759242) (lf 819740900128636956) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638710399003) (lf 954875278302806092) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457315872) (lf 1130517868967493702) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375457) (lf 882802288551772208) (lf 3375457) (lf 3375457))) (node (node (lf 15235080355) (lf 92366091010088) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 136347495776346) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16108085422) (lf 7969876220142187741192) (lf 16108085422) (lf 16108085422)) (lf 12214951990))))) (node (node (node (node (node (lf 155653) (lf 14362402902) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1080956277062680616) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1117015860944076896) (lf 1630279) (lf 1630279)) (node (lf 202317723713584) (lf 8191246156226359771144) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 92368641532036) (lf 117659019165736) (lf 92368641532036) (lf 92368641532036)) (node (lf 90067113590792198824411146) (lf 819754095341912116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1130525561656688652) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437736) (lf 6051252713483388846100) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7674638256168252833928) (lf 14227816532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 797232803100295312) (lf 954863183406465078) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571270) (lf 1130500274499485732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178789) (lf 882793492458749984) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 7822257242551085383708) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455804051498) (lf 112157300310092) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025179345) (lf 1130517869235929162) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375461) (lf 7969885249331675054128) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204359) (lf 92368037265448) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 819749696892747820) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477229061658427460) (lf 137998776573974) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 974965) (lf 6493920523659648335884) (lf 974965) (lf 974965))) (node (node (lf 112711552868493) (lf 11543543852) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898341) (lf 954862083894837300) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353681) (lf 1130512368053829652) (lf 132506252353681) (lf 132506252353681)) (node (lf 210014640652382) (lf 7305793440084505690132) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220629) (lf 835674) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1008906378935009334) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 1130525563401519142) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 7305658340891777351716) (lf 3178801) (lf 3178801))) (node (node (lf 990879889489084556) (lf 9150548916650155622428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094074925) (lf 116555346821204) (lf 4094074925) (lf 4094074925)) (node (lf 1603345245797105700) (lf 138004683096174) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3285391) (lf 127556905418814) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 1117004867103031372) (lf 2483134469) (lf 2483134469)) (node (lf 819750800968704134) (lf 918828889097732140) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13691871370) (lf 1130493675550572552) (lf 13691871370) (lf 13691871370)) (node (lf 2056403) (lf 7674539165976971395084) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 136351522422836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 1008905279423381556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 1130522263792844822) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211529) (lf 7231871356900223533078) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 16107044970) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 8265096210403906191418) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224209946) (lf 1103489672657010736) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408201) (lf 1044931881713664038) (lf 3408201) (lf 3408201))) (node (node (lf 14966595743) (lf 85769021341724) (lf 14966595743) (lf 14966595743)) (node (lf 499745) (lf 1117009263874359380) (lf 499745) (lf 499745)) (node (lf 16644907176) (lf 693629113566707720) (lf 16644907176) (lf 16644907176)) (node (lf 3473785) (lf 1044949475913236548) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 1080958476085837868) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323589) (lf 1130485979237498892) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147495) (lf 882782497342472204) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 123157785346106) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 837769592289312822) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 1130534358689366042) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 7527082315773431414812) (lf 50031738724379) (lf 50031738724379)) (node (lf 450613) (lf 102261427306554) (lf 450613) (lf 450613)) (node (lf 15034212566) (lf 138003608223806) (lf 15034212566) (lf 15034212566)) (node (lf 3359063) (lf 1071984265803972646) (lf 3359063) (lf 3359063))) (node (node (lf 2617548835) (lf 819747497869492264) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9150666042126304673878) (lf 14161633475) (lf 14161633475)) (node (lf 7584211051) (lf 1044931879700398088) (lf 7584211051) (lf 7584211051)) (node (lf 3506559) (lf 8191327260602071187536) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286731) (lf 15033524320) (lf 286731) (lf 286731)) (node (lf 55528357404677) (lf 6862999537914772619308) (lf 55528357404677) (lf 55528357404677)) (node (lf 13356253318) (lf 1117015860944126048) (lf 13356253318) (lf 13356253318)) (node (lf 132507192074449) (lf 8191291192222633558024) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 614411) (lf 11275124776) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 837768493448773684) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1130485979774369812) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 7674566191972782178324) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 14227947604) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 963870381855916086) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061472918) (lf 1130514568150859812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211559) (lf 127554086748192) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 837755299309240348) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 112157300392012) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622460577) (lf 138004280197194) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506533) (lf 891820483057057854) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 837769590141796359) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7822257251347178405932) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 16845283390) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 7453151215494289850380) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 136350985551916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316686594672508964) (lf 963869282344288308) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 131956429430928) (lf 1130534358286712852) (lf 131956429430928) (lf 131956429430928)) (node (lf 3187075) (lf 7969930269934786052116) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 15033204832) (lf 117108525670547) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 1080963973644058678) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930389) (lf 93466340605994) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359035) (lf 882795691482005540) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 85769021243420) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 1008922871609426004) (lf 4228341807) (lf 4228341807)) (node (lf 61029808365607) (lf 630578718783406088) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457393) (lf 1071971067906097214) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9463472261) (lf 9060532314) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 8265096202707324796972) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 137997836599304) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 7231844329804901122060) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 98963160858676) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 1130491477735243802) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178765) (lf 1044926383081701398) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044239291965446) (lf 6641584557038233780252) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309015) (lf 8855392020763685584954) (lf 4228309015) (lf 4228309015)) (node (lf 15101304989) (lf 1130517867491098672) (lf 15101304989) (lf 15101304989)) (node (lf 3244363) (lf 972868784883220518) (lf 3244363) (lf 3244363))) (node (node (lf 999887088878043286) (lf 6641602578033813061672) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4765294659) (lf 117654858448982) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 738665109840494600) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 1044957172494745668) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 10469720092) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 1008900881645305900) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886822541) (lf 1130493675819008012) (lf 130305886822541) (lf 130305886822541)) (node (lf 974935) (lf 127552744570892) (lf 974935) (lf 974935))) (node (node (lf 5436088337) (lf 131953878499386) (lf 5436088337) (lf 5436088337)) (node (lf 3288719401) (lf 8855274924974350483510) (lf 3288719401) (lf 3288719401)) (node (lf 52232641372183) (lf 1130500274231050272) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 6051252716781923729434) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 810733701544968220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 991287) (lf 102261695758394) (lf 991287) (lf 991287)) (node (lf 14967029918) (lf 1130517868833275972) (lf 14967029918) (lf 14967029918)) (node (lf 3359067) (lf 936842186350641194) (lf 3359067) (lf 3359067))) (node (node (lf 6644097059) (lf 7896161319033439420456) (lf 6644097059) (lf 6644097059)) (node (lf 5704884293) (lf 7114358874) (lf 5704884293) (lf 5704884293)) (node (lf 7449960527) (lf 936823494652968968) (lf 7449960527) (lf 7449960527)) (node (lf 11274616843) (lf 1071984269562069086) (lf 11274616843) (lf 11274616843))))) (node (node (node (node (lf 548899) (lf 1138790) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 810742496966901804) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294601) (lf 131948912394340) (lf 4765294601) (lf 4765294601)) (node (lf 132507057856689) (lf 1044957168468213768) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1663115) (lf 98967589650476) (lf 1663115) (lf 1663115)) (node (lf 783720904639398026) (lf 918833286741590068) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448785) (lf 1130494775867523092) (lf 5436448785) (lf 5436448785)) (node (lf 2056413) (lf 8781370836397368541204) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 963870382929657910) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 1130496976098770982) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 7969876233336327274528) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 918820093004709916) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126002723126591642) (lf 1117004865827848268) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976446263456) (lf 138004280246352) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424615) (lf 999906875724562494) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 918836583665713159) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 837764095536480300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 138003608412254) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 1044916486805815308) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980775231620) (lf 116560312827956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 8855401024664405458996) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1130494776001740822) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 1044953870738587668) (lf 3260675) (lf 3260675))) (node (node (lf 117110136348821) (lf 136354475212896) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074917) (lf 1116992771199909942) (lf 4094074917) (lf 4094074917)) (node (lf 136354006221012) (lf 1130514568553513002) (lf 136354006221012) (lf 136354006221012)) (node (lf 3506491) (lf 1071946878650138660) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 1008892085283848220) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 116555078467668) (lf 4228341815) (lf 4228341815)) (node (lf 13208400242012121219142) (lf 666607515802435592) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424627) (lf 130857453862974) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 9329000538) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 8855392013067104190508) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 1130517864806744072) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958565) (lf 738667308863750156) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 12214648886) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1080962874132447284) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1130500273828397082) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 891795194289569814) (lf 3293453) (lf 3293453))) (node (node (lf 819742003734659206) (lf 6715389547731715719196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 1008908577555562554) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130534360165761072) (lf 1826911) (lf 1826911)) (node (lf 3490125) (lf 7305793449980110340134) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954589) (lf 774711501998358568) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644392003) (lf 1008923971389489238) (lf 6644392003) (lf 6644392003)) (node (lf 1630363545428901930) (lf 7231871349203642138632) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473789) (lf 1044949476047454278) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2751602697) (lf 131951865233436) (lf 2751602697) (lf 2751602697)) (node (lf 1044931881915957412) (lf 1116987273641754668) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132620) (lf 1130500272888872972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986667575) (lf 7231799298206673846292) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 13690945612) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 918834386253217846) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 1130514567882424352) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391773) (lf 7674566195271317061658) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 9150395794262824747036) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120606761) (lf 1116994970223198266) (lf 8120606761) (lf 8120606761)) (node (lf 53332689952801) (lf 138004280148036) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490139) (lf 1071950177185021994) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 963862685274521640) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 131948912361562) (lf 117111747289283) (lf 117111747289283)) (node (lf 1966319) (lf 1071931485487349768) (lf 1966319) (lf 1966319)) (lf 12080734260)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 810742498040643628) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352517) (lf 136347495776358) (lf 5973352517) (lf 5973352517)) (node (lf 1085498367919587504) (lf 5903624713299868942348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 80999653353768227677749252) (lf 116559775957036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7896161325630509187124) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 137998641905684) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986864223) (lf 7305703368091958116372) (lf 7986864223) (lf 7986864223))) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 100062672404534) (lf 12550840499) (lf 12550840499)) (node (lf 8120901719) (lf 1130512369261789222) (lf 8120901719) (lf 8120901719)) (node (lf 3375405) (lf 1044943975939096608) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682645) (lf 954848890023739420) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 963886875604074580) (lf 4094124061) (lf 4094124061)) (node (lf 7181475939) (lf 138004280361054) (lf 7181475939) (lf 7181475939)) (node (lf 3441003) (lf 972886377069330494) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 102263910350906) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 7822338316140471222316) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 1130484879457419272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 6051225687487578062860) (lf 2056439) (lf 2056439))) (node (node (lf 385035) (lf 12080414772) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 98963160776756) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 1130511268676403222) (lf 14430134467) (lf 14430134467)) (node (lf 3482023) (lf 1044923084546768918) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248530) (lf 16643981412) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93091568025196665124454420) (lf 7822338323837052616762) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 138004279935018) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 765703200279183398) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 85768752889884) (lf 6375596055) (lf 6375596055)) (node (lf 516145) (lf 116555346919508) (lf 516145) (lf 516145)) (node (lf 136905372803241) (lf 7674521149379438624776) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375481) (lf 1044943978355015748) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 136348770959466) (lf 13221666949) (lf 13221666949)) (node (lf 3288670217) (lf 9150548925446248644652) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 138004279656456) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 7969759128750899150860) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 112162668904506) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 9150666023434607001652) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 1130514567479771162) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 127553415659542) (lf 3260687) (lf 3260687))) (node (node (lf 7896026205551422750854) (lf 774704904660156444) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135252212596902) (lf 1080966172667232314) (lf 135252212596902) (lf 135252212596902)) (node (lf 6376087639) (lf 114357061681214) (lf 6376087639) (lf 6376087639)) (node (lf 3424597) (lf 8191246172719034187814) (lf 3424597) (lf 3424597))) (node (node (lf 1008894837821505680) (lf 810740298614734888) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 1080981565830119510) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 1044926382142177288) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 1044957172628963398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79174032212100) (lf 100066832859176) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130512367516958732) (lf 5436465223) (lf 5436465223)) (node (lf 136356019486902) (lf 7231817312605183361044) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14026940553) (lf 13691076684) (lf 14026940553) (lf 14026940553)) (node (lf 97318390276241) (lf 7896161326730020814902) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441649815) (lf 1130534359092019232) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178785) (lf 127553684095002) (lf 3178785) (lf 3178785))) (node (node (lf 837755303000948874) (lf 819740900933943324) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 33539064422427) (lf 9150539935839179931724) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401457250336) (lf 1130522267014070342) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408225) (lf 972874282441359408) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 1116985074618417192) (lf 12013887651) (lf 12013887651)) (node (lf 112163408068740) (lf 1117024657037197402) (lf 112163408068740) (lf 112163408068740)) (node (lf 1958062) (lf 1044942874816839688) (lf 1958062) (lf 1958062)) (lf 12483387450))))) (node (node (node (node (node (lf 286725) (lf 14362435670) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1116985074618515496) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912925767) (lf 123152416686176) (lf 6912925767) (lf 6912925767)) (node (lf 1657386792661942320) (lf 1044943974328483848) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 106507) (lf 11275026472) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8855256909476329340980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 127552745021452) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437720) (lf 720657308400746516) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 954863183674900534) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8191327264458147414166) (lf 137999715647524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227941) (lf 936836688792502304) (lf 3227941) (lf 3227941))) (node (node (lf 33537319477275) (lf 7896044218846057807900) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834534455804051482) (lf 1117004865827717196) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179297) (lf 1130522267282505802) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391845) (lf 1044953872617635888) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335431) (lf 810742500255236140) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 819749697295401004) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1477229060987322376) (lf 137999716098084) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 958547) (lf 666609714825691148) (lf 958547) (lf 958547))) (node (node (lf 95118293049477) (lf 11543560236) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 954862084163272756) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430988) (lf 1130514567077117972) (lf 131956429430988) (lf 131956429430988)) (node (lf 210014640652350) (lf 7969876226739257507860) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 46732801187861) (lf 868442) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 8855446061760190873654) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 138004279902246) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211569) (lf 7969759141945038684196) (lf 3211569) (lf 3211569))) (node (node (lf 990878240020267148) (lf 1008892084881145884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 1080980466318393428) (lf 4094074909) (lf 4094074909)) (node (lf 1603336999258325028) (lf 5460866824533992112136) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 972891874627551294) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630618117) (lf 1117009265149542484) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 9150503889449974857772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112163810721930) (lf 1130494775062216712) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056371) (lf 7969687071156861091852) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 102266795671606) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 1008905279691817012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623764) (lf 1130525562327777302) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227913) (lf 7453232285785140805654) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 16643981418) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566636692) (lf 954865382295502906) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558295504352788506) (lf 1130511270421233712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 882796790993633318) (lf 3457353) (lf 3457353))) (node (node (lf 10671579287) (lf 1080949679992946716) (lf 10671579287) (lf 10671579287)) (node (lf 401441) (lf 9150666041026793046100) (lf 401441) (lf 401441)) (node (lf 136355549880488) (lf 1044923083607244808) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506553) (lf 8191327254005001420868) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 1116987273641672748) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 1130488178260787212) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 891789696731430924) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 12483067962) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 837769592960401462) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1130493677161185312) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 8191246163922941165590) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 7822230220953321111580) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421737) (lf 102261695742010) (lf 3691421737) (lf 3691421737)) (node (lf 123160269340830) (lf 16846225470) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408215) (lf 7969786166841337839658) (lf 3408215) (lf 3408215))) (node (node (lf 2885984291) (lf 819747498272145448) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 123152013983834) (lf 15235375299) (lf 15235375299)) (node (lf 7584211047) (lf 882780298319216648) (lf 7584211047) (lf 7584211047)) (node (lf 3539327) (lf 1044953874765119568) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548875) (lf 1106020) (lf 548875) (lf 548875)) (node (lf 55528894275589) (lf 7527082324569524437036) (lf 55528894275589) (lf 55528894275589)) (node (lf 14362927238) (lf 7114375268) (lf 14362927238) (lf 14362927238)) (node (lf 132507192074417) (lf 1044949471886704648) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155211) (lf 11275157544) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 837768493851426868) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 1130488178797658132) (lf 1712209) (lf 1712209)) (node (lf 958525) (lf 7969714097152671875092) (lf 958525) (lf 958525))) (node (node (lf 3422773267) (lf 131955623329876) (lf 3422773267) (lf 3422773267)) (node (lf 1080961228892078224) (lf 8265105215404137693238) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798001593970114710) (lf 1130525563267301412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 1071944679626883104) (lf 3227943) (lf 3227943))) (node (node (lf 33537319477269) (lf 837755299711893532) (lf 33537319477269) (lf 33537319477269)) (node (lf 137451504287914) (lf 1117004865827799116) (lf 137451504287914) (lf 137451504287914)) (node (lf 1013431976714764496) (lf 1130534361910591562) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3539301) (lf 909834881834975294) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 837769595577647158) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 837764094731173932) (lf 30239321546787) (lf 30239321546787)) (node (lf 50033081294923) (lf 138001997799494) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 100067638165556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316684945203691532) (lf 963869283015376948) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 8191291198819703324692) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283283) (lf 15033221216) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 1116992771199893558) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 138000118300714) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391803) (lf 891802890870964260) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 1080949679992815644) (lf 2214846487) (lf 2214846487)) (node (lf 516155) (lf 1008922871877861460) (lf 516155) (lf 516155)) (node (lf 56631493189671) (lf 1044912088490803208) (lf 56631493189671) (lf 56631493189671)) (node (lf 3482023) (lf 999917870841004094) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 9328967770) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 954857685714108460) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1130511267736879112) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 7305631306099873546252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 12214550582) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1080962874132430900) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 1130493676758532122) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 8781397859094644441110) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 756690506016423964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691307031) (lf 9150539925943575281722) (lf 3691307031) (lf 3691307031)) (node (lf 14832804045) (lf 1130522265537675312) (lf 14832804045) (lf 14832804045)) (node (lf 3293515) (lf 999890383050096678) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 7822194198753371848744) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1080981565830021206) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 7305649318299359805448) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391869) (lf 1044946177512521798) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 10469802012) (lf 1630343) (lf 1630343)) (node (lf 128104447385737) (lf 9150593961442522431532) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 1130494775330652172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974903) (lf 1071933684510605324) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 136351925076026) (lf 5436219409) (lf 5436219409)) (node (lf 3288703017) (lf 9150422830154240180278) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151174) (lf 137999447212064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244315) (lf 720660606935629850) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 810733701679185948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623145) (lf 1080966172667330618) (lf 8120623145) (lf 8120623145)) (node (lf 1843297) (lf 1103500669115629636) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 972870983906476074) (lf 3391835) (lf 3391835))) (node (node (lf 3422904355) (lf 954855486019764264) (lf 3422904355) (lf 3422904355)) (node (lf 6778626117) (lf 131948912345178) (lf 6778626117) (lf 6778626117)) (node (lf 7449960495) (lf 972852292208803848) (lf 7449960495) (lf 7449960495)) (lf 11275427880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106026) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 8264952087519248678956) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352519) (lf 136347495776356) (lf 5973352519) (lf 5973352519)) (node (lf 132507057660081) (lf 1071984263790706696) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (node (lf 837765199746654346) (lf 918833286875807796) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192781) (lf 1130496974890811412) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007261) (lf 7231862348601457147924) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 14362116182) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8855401025763917086774) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1130500274633703462) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244331) (lf 8191237162221244547104) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397517) (lf 954848888949997596) (lf 88521223397517) (lf 88521223397517)) (node (lf 499771) (lf 963886874530332756) (lf 499771) (lf 499771)) (node (lf 1013430876934635680) (lf 1130534362313244752) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457383) (lf 127556502716478) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 102260621656071) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 837764095804915756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 138004682154094) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 8781316788803793485836) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 117659824472116) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 9150548929844295155764) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1130496975025029142) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 8781650059574266019860) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283269) (lf 835684) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074901) (lf 1080963973644107830) (lf 4094074901) (lf 4094074901)) (node (lf 136354476007638) (lf 1130517867088445482) (lf 136354476007638) (lf 136354476007638)) (node (lf 3522875) (lf 7305793448880598712356) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 1008892085552283676) (lf 4228112411) (lf 4228112411)) (node (lf 4228341791) (lf 116555346903124) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 675614715057192968) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473779) (lf 7674737355146901635140) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074117765) (lf 136348502523994) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 9150539918246993887276) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1130522262853320712) (lf 114912724082885) (lf 114912724082885)) (node (lf 958549) (lf 7969732107153134878732) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 12214681654) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1116991671688282164) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 137999044558874) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 909809593067487254) (lf 3162383) (lf 3162383))) (node (node (lf 963857191810515078) (lf 6862963500321660567580) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65425170161703) (lf 102261293006906) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332690034775) (lf 138001863180350) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178833) (lf 7674728331454972461094) (lf 3178833) (lf 3178833))) (node (node (lf 123705863938193) (lf 9150359772062875484200) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 9150593984532266614870) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 7305658325498614562824) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506557) (lf 8191327255104513048646) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740061023700435124228) (lf 136349911810076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044928033423917192) (lf 94565114363948) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 76973666189324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130775) (lf 7305586274501646270484) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940557) (lf 123158993305676) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 918834386387435574) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 1130517866417356832) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440925) (lf 7969714100451206758426) (lf 3440925) (lf 3440925))) (node (node (lf 6862900449933387776138) (lf 6863008536317934354460) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 991273) (lf 9150666026733141884986) (lf 991273) (lf 991273)) (node (lf 53332287299617) (lf 1130534361507938372) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277151) (lf 1044943976610185258) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 963862686079828008) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 136347495743578) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085422) (lf 7305793433487435923464) (lf 16108085422) (lf 16108085422)) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 16644137080) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 9150395803058917769260) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436383241) (lf 1117024657037197414) (lf 5436383241) (lf 5436383241)) (node (lf 1085498367919390896) (lf 6051198665889813790732) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000833945388945089052676) (lf 117659287601196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 954862083089530932) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 1103489670777962516) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986864191) (lf 7674638249566820237332) (lf 7986864191) (lf 7986864191))) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1080963973643976758) (lf 12148170915) (lf 12148170915)) (node (lf 6510288981) (lf 1130514568285077542) (lf 6510288981) (lf 6510288981)) (node (lf 3391789) (lf 1044949473497317408) (lf 3391789) (lf 3391789))) (node (node (lf 121506572181645) (lf 8855392004271011168284) (lf 121506572181645) (lf 121506572181645)) (node (lf 499765) (lf 8855401042256591503444) (lf 499765) (lf 499765)) (node (lf 7181492323) (lf 1103512765488545886) (lf 7181492323) (lf 7181492323)) (node (lf 3457387) (lf 999907975236206654) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 102261695397895) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 7896125292435443646508) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385855918090) (lf 1130485978969063432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 693631312589963276) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 12080431156) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 1080962874132348980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1130512368188047382) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 7231862349700968775702) (lf 3514795) (lf 3514795))) (node (node (lf 954862087049461892) (lf 868454) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 918836584605384762) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 1071950177655177258) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 7453250308979743342630) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 85769021325340) (lf 6375858207) (lf 6375858207)) (node (lf 516129) (lf 1080980466318491732) (lf 516129) (lf 516129)) (node (lf 16644964585) (lf 8191029983444245594120) (lf 16644964585) (lf 16644964585)) (node (lf 3408249) (lf 8781541999571487998020) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 94564711612460) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 792710504392294412) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 116560715481146) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 7527109351664846848054) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 1130517866014703642) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 1071939182068744214) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 774704904928591900) (lf 1269787) (lf 1269787)) (node (lf 135252212596886) (lf 1008908577824047162) (lf 135252212596886) (lf 135252212596886)) (node (lf 6376054863) (lf 138002668585022) (lf 6376054863) (lf 6376054863)) (node (lf 3473749) (lf 1044946175365038118) (lf 3473749) (lf 3473749))) (node (node (lf 123156108132496) (lf 6863008542915004121128) (lf 123156108132496) (lf 123156108132496)) (node (lf 13624729795) (lf 1117010363385954390) (lf 13624729795) (lf 13624729795)) (node (lf 131957301805228) (lf 1044928581165465608) (lf 131957301805228) (lf 131957301805228)) (node (lf 3408255) (lf 8781650087062056714310) (lf 3408255) (lf 3408255)))) (node (node (node (lf 756683911430455428) (lf 102265856147496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747504683) (lf 7822239241346715402292) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 1130514566540247052) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 131955086458956) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 954863182601158710) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631495) (lf 1130494776941264932) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 8191327230915257237530) (lf 3211553) (lf 3211553))) (node (node (lf 837756402512576650) (lf 819740901202378780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115739) (lf 963882476483821644) (lf 34638576115739) (lf 34638576115739)) (node (lf 12986944728738332016672) (lf 1130525565549002822) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440993) (lf 1071953475719905328) (lf 3440993) (lf 3440993))) (node (node (lf 15235113123) (lf 1008898682219397160) (lf 15235113123) (lf 15235113123)) (node (lf 116561454579844) (lf 123152148234336) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974385) (lf 8781532959386884407304) (lf 1974385) (lf 1974385)) (lf 13691314252))))) (node (node (node (node (node (lf 548869) (lf 1138778) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 9150666016837537234984) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 1080987063388258400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723467824) (lf 1044946173351772168) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 221195) (lf 123156577386536) (lf 221195) (lf 221195)) (node (lf 90068884532267570048622602) (lf 9150404814656219037748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 1130534357749841932) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521933528) (lf 7231844334202947633172) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1543675923) (lf 14227898452) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 8855392018564662329398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571222) (lf 1130511269615927332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309861) (lf 972865486348337184) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 837755298638151708) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834534455803985946) (lf 9150593979034708475980) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123710025113761) (lf 999910175803162698) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424613) (lf 8781650074967428808752) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597575) (lf 837764092583575559) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 9150404810258172526636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061658427400) (lf 138000118751274) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 11543593004) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538393350181) (lf 8855392017465150701620) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159329734800) (lf 1103503964429336596) (lf 123159329734800) (lf 123159329734800)) (node (lf 210014640521278) (lf 8191237155624174780436) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10182836931262867980292) (lf 16107044954) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824099) (lf 100062404050998) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043093) (lf 1130534359494672422) (lf 136903762043093) (lf 136903762043093)) (node (lf 3424565) (lf 792723698531827748) (lf 3424565) (lf 3424565))) (node (node (lf 990879889489035404) (lf 85768618590236) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094009373) (lf 1117009263874228308) (lf 4094009373) (lf 4094009373)) (node (lf 13134604253569890156580) (lf 5682227753418909384712) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408241) (lf 999913472794427454) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483200005) (lf 1008923970718318603) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 7896161321232462676012) (lf 1384489) (lf 1384489)) (node (lf 13624688778) (lf 1130496974085505032) (lf 13624688778) (lf 13624688778)) (node (lf 1859795) (lf 6051252709085342334988) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 112162400469046) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 138004279771158) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260681) (lf 7969741119849947774998) (lf 3260681) (lf 3260681))) (node (node (lf 10256777031044682629126) (lf 136355548954736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 954865382429720634) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1130512369932877872) (lf 15101305045) (lf 15101305045)) (node (lf 3490121) (lf 891803990382592038) (lf 3490121) (lf 3490121))) (node (node (lf 14966579355) (lf 1116978477548781596) (lf 14966579355) (lf 14966579355)) (node (lf 1441185969645944864) (lf 117654455795798) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 61030076801099) (lf 6125057697579801018376) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 1044953873959813188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 116558702215196) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 1008900881242652716) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301325) (lf 720652914045222924) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 936825693676224524) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 12483084346) (lf 5435957257) (lf 5435957257)) (node (lf 1071953480082866342) (lf 837769593094619190) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48934106488855) (lf 1130494776672829472) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 8191291199919214952470) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 810733700873879580) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120623157) (lf 1080966172667314234) (lf 8120623157) (lf 8120623157)) (node (lf 15034212510) (lf 138004682096702) (lf 15034212510) (lf 15034212510)) (node (lf 3424599) (lf 882798990016888874) (lf 3424599) (lf 3424599))) (node (node (lf 2886000675) (lf 837761896781660200) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 123152148201562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960551) (lf 891787497708175368) (lf 7449960551) (lf 7449960551)) (node (lf 10470121500) (lf 8781650092559614853200) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 286739) (lf 1138788) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 7822230229749414133804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436399685) (lf 131948912361572) (lf 5436399685) (lf 5436399685)) (node (lf 132507191877809) (lf 8191327221019652587528) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269899) (lf 131952670539816) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 7822338320538517733428) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223437) (lf 1130491477332590612) (lf 6510223437) (lf 6510223437)) (node (lf 25502318652) (lf 8191075026037589147668) (lf 25502318652) (lf 25502318652))) (node (node (lf 5570256915) (lf 136353669906516) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 963870382527004726) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 138004279885860) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 7305793446681575456800) (lf 3260711) (lf 3260711))) (node (node (lf 10478020867438799962132) (lf 8855274910680699322396) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 137451504287898) (lf 1117004865827815500) (lf 137451504287898) (lf 137451504287898)) (node (lf 1013431976714764448) (lf 1130522267685158992) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359079) (lf 936856480001851454) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 963870384875814966) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 8264979109117012951084) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 138002266234954) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 7969660049559096819724) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 102266661453876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068316686594672459788) (lf 963869283149594676) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839167571) (lf 1130491477466808342) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 8781587009179482718228) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626117) (lf 15033253984) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074931) (lf 100062672502838) (lf 4094074931) (lf 4094074931)) (node (lf 123159866687700) (lf 1130511270018580522) (lf 123159866687700) (lf 123159866687700)) (node (lf 3440955) (lf 936838887815757860) (lf 3440955) (lf 3440955))) (node (node (lf 4228128799) (lf 1116978477548650524) (lf 4228128799) (lf 4228128799)) (node (lf 4228309039) (lf 8855446078252865290324) (lf 4228309039) (lf 4228309039)) (node (lf 65428391780391) (lf 5682263782215928414216) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359091) (lf 127557845057598) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 7114276871) (lf 11074084997) (lf 11074084997)) (node (lf 3288670247) (lf 954857685848326188) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 1130512367248523272) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007157) (lf 7674566187574735667212) (lf 2007157) (lf 2007157))) (node (node (lf 1433739) (lf 123157516910646) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1116991671688265780) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785989) (lf 1130494776270176282) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244301) (lf 765694404186161174) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 756690506419077148) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307680295) (lf 963872580879171642) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 1130525564072607792) (lf 14832803997) (lf 14832803997)) (node (lf 3342667) (lf 127554489401382) (lf 3342667) (lf 3342667))) (node (node (lf 6509830173) (lf 7895981175048344272936) (lf 6509830173) (lf 6509830173)) (node (lf 5033746499) (lf 1117010363385856086) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 1044925282630533128) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 10469818396) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 94565114347564) (lf 128104984289417) (lf 128104984289417)) (node (lf 8117504253868195217548) (lf 1130496974353940492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798679) (lf 1044949472155140108) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 116561923440716) (lf 9731940489) (lf 9731940489)) (node (lf 7583703085) (lf 7822338321638029361206) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 1130511269347491872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277083) (lf 7231844337501482516506) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 810733701947621404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434217) (lf 1116994970223165498) (lf 434217) (lf 434217)) (node (lf 53332690018385) (lf 1130522266879852612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440987) (lf 999892582073352234) (lf 3440987) (lf 3440987))) (node (node (lf 6644129827) (lf 954855486690852904) (lf 6644129827) (lf 6644129827)) (node (lf 6778691653) (lf 136347495727194) (lf 6778691653) (lf 6778691653)) (node (lf 7449927759) (lf 999873890375680008) (lf 7449927759) (lf 7449927759)) (lf 12080701492)))) (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 810742497637990444) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436399625) (lf 1117024657037197412) (lf 5436399625) (lf 5436399625)) (node (lf 132506789224625) (lf 5534689831825006821388) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 24740152582149) (lf 102266124582956) (lf 24740152582149) (lf 24740152582149)) (node (lf 837764100167843978) (lf 918833287144243252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7584096337) (lf 1130500273425743892) (lf 7584096337) (lf 7584096337)) (node (lf 1941725) (lf 7305649324896429572116) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 14362132566) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 9150548930943806783542) (lf 3959840787) (lf 3959840787)) (node (lf 6510288983) (lf 137999849865254) (lf 6510288983) (lf 6510288983)) (node (lf 3260715) (lf 1044942876427452448) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 8265096193911231774748) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 8265105231896812109908) (lf 4094124085) (lf 4094124085)) (node (lf 1859683) (lf 138004280311896) (lf 1859683) (lf 1859683)) (node (lf 3359083) (lf 1071964470836232254) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 102263641817146) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 8855274919476792344620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1130480481410842632) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 675616914080448524) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 12080332852) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 1008905279020679220) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 1130500273559961622) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 693636810148102166) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 868452) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557072917) (lf 1116992771199942710) (lf 3557072917) (lf 3557072917)) (node (lf 136354476007636) (lf 1130522265135022122) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 8191237164420267802660) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8855446047466539712540) (lf 6375596059) (lf 6375596059)) (node (lf 516157) (lf 1080980466318475348) (lf 516157) (lf 516157)) (node (lf 13208400238163494748198) (lf 7231799291609604079624) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506547) (lf 7969885260326791331908) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 136348770959450) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 963864884297777196) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 1130525561388253192) (lf 121510062301387) (lf 121510062301387)) (node (lf 958517) (lf 1044925282898968588) (lf 958517) (lf 958517))) (node (node (lf 783713206245867654) (lf 131953610063926) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 7449468967) (lf 1080962874132480052) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 1130511268944838682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 972859988790198294) (lf 3211535) (lf 3211535))) (node (node (lf 963870385950048390) (lf 774704903854850076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65425170161687) (lf 102261427224634) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510338139) (lf 138001997414462) (lf 6510338139) (lf 6510338139)) (node (lf 3375445) (lf 7969876236634862157862) (lf 3375445) (lf 3375445))) (node (node (lf 88521290514576) (lf 7822230227550390878248) (lf 88521290514576) (lf 88521290514576)) (node (lf 13624713411) (lf 1080981565830103126) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 7674593206973476683784) (lf 16175177933) (lf 16175177933)) (node (lf 3539325) (lf 1044953874094030918) (lf 3539325) (lf 3539325)))) (node (node (node (lf 92918464454789) (lf 94569274638376) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915957384) (lf 1116987273641771052) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854109071898083468) (lf 137998105034764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130743) (lf 6051225691885624573972) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 13691027532) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 918834386655871030) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1130525562998865952) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490077) (lf 972862187813453850) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 7527091322972686172188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1531963) (lf 954875278034370636) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315920) (lf 1130514570432561222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 1071984266072408106) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 963862686348263464) (lf 12013854883) (lf 12013854883)) (node (lf 116561924366530) (lf 131948912394330) (lf 116561924366530) (lf 116561924366530)) (node (lf 16108085422) (lf 7674728314962298044424) (lf 16108085422) (lf 16108085422)) (lf 12214255627)))) (node (node (node (node (lf 1597573) (lf 819747500218302504) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 6863008545114027376684) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973254153) (lf 1117024657037197418) (lf 5973254153) (lf 5973254153)) (node (lf 1085498367650955440) (lf 6124985642184786214924) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 81000834017446539126980612) (lf 11543461932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350187) (lf 8265096207105371308084) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085556881) (lf 1130511268542185492) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986733119) (lf 882786895388983316) (lf 7986733119) (lf 7986733119))) (node (node (lf 12013756563) (lf 15033172058) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1116992771199811638) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1130517866820010022) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457325) (lf 1044953871543894048) (lf 3457325) (lf 3457325))) (node (node (lf 720662262378037388) (lf 9150539909450900865052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 499757) (lf 9150548947436481200212) (lf 499757) (lf 499757)) (node (lf 15235301538) (lf 1130534363252768862) (lf 15235301538) (lf 15235301538)) (node (lf 3506539) (lf 127556636950590) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 102263910383674) (lf 4630585349) (lf 4630585349)) (node (lf 783718705347707014) (lf 918828888023990316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 99740291233317385788735498) (lf 1130488177992351752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 7231817308207136849932) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 12080463924) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 1116991671688183860) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 1130514567211335702) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 6272640665065582018582) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957683957892) (lf 16107044966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 918836585410691130) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558297154224275530) (lf 1130534359763107882) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 1044928583178731558) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 1080949679992897564) (lf 10805829787) (lf 10805829787)) (node (lf 4228259873) (lf 1117009263874326612) (lf 4228259873) (lf 4228259873)) (node (lf 136355549880488) (lf 1044917586049024008) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424633) (lf 7969930296323065118788) (lf 3424633) (lf 3424633)))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 94564845830188) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 1103463281961631756) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 7305703363693911605260) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 117660227125306) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 7822257256844736544822) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 1130525562596212762) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178773) (lf 7305793441184017317910) (lf 3178773) (lf 3178773))) (node (node (lf 32437539397651) (lf 9150359765465805717532) (lf 32437539397651) (lf 32437539397651)) (node (lf 135252212498582) (lf 1008908578226700346) (lf 135252212498582) (lf 135252212498582)) (node (lf 6376054815) (lf 118755108257854) (lf 6376054815) (lf 6376054815)) (node (lf 3490133) (lf 8191291208715307974694) (lf 3490133) (lf 3490133))) (node (node (lf 123156108116112) (lf 7527091329569755938856) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161600707) (lf 1080981565830152278) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 7231916385199915925512) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 1071984267951456326) (lf 3441023) (lf 3441023)))) (node (node (node (lf 92368171745412) (lf 112161460944936) (lf 92368171745412) (lf 92368171745412)) (node (lf 58827026571307) (lf 819754094268170292) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 1130517865075179532) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583256) (lf 7674539170375017906196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027071633) (lf 136353133035596) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 8265096208204882935862) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 1130496975964553252) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244321) (lf 792721499508572192) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 8855256896282189807644) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 963882477154910284) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401054597152) (lf 138004280164422) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490145) (lf 7305793455477668479024) (lf 3490145) (lf 3490145))) (node (node (lf 8338730055520019054755) (lf 92366091092008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 123152416669792) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856716849) (lf 7674737322161552801800) (lf 62129856716849) (lf 62129856716849)) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p36011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2437090ab1a2e049c63b82a50542341412e8d40824f023c34591971936049c0bf817902f6032400d80aaa32f023c3459196a333023c3458039007631dc64d91978226065c0bd50e1862a0ecc1c2472b81e2438235fc6bf0e55465666885cb19b5464e0279098a047408c61f5191809e01ea8c7c2c90596344a8c6c4171a69462e0269098a2d7121c241916aa313095c67e518781de44c2850c0c9019a42828bad175230e31840c08c64a30f062c0c18c8ca2eb323c665818718d117be03186db0e1e030c2f78236a2a745d48a98c6ea0ab013c82a51858b0614228c1cd3320a634c28c0c44322b611248bfc039013945f60f385b1046d45ee03190ab046a16c469851798f721c328bbc0e501be30da8bac2a9054233fa8b9c7b90d8945c66289053189d434e031825121a545be2e58d1ca2db1214244916b9a3a414c68d516980c2030c877814ca2cf1384275856b1a45459607680c2a2c71f6c39551618b6235fa8afc3d708ed45761a68b2ea2b7024c829844318f6116c6bc515981d20394620515783c608ca87dc71321f60bca8aac4e51795454e14e8c6a966b2cd42f28b2ea2a334742d88d76a1fb43f404f514f8f921b32853d0a705e5453685a861ca01f105c68f47af8c621a3c80787aea2971a9c3ecc68f201e1f628a4cffd0f05451e6bc91111b21451663d9111190542e631890b90f05450e82385a28fa31f44347514181ea44fe02a80aaa27b012c899513b8f921c4a876d0ed0e1944e6031911ca26f06ac0c180c3013a44d636a87c70d9544ce077807aa263023402580aaa25f1a2c2f18b6aa25b01a4895c07b22531a4c025804d0349449e24284891aed449636c80c2a2471ee439f512180c6019468d511f83c20a6288ec1e70465446e6a385b1079e101a85ac08d21694466118810b21d343a43875117879e13ac2035115805e0a62889d0d519d54446280856aa21f1214244910d9a92414c6a3510b8b960f3c29d843e8453023c11451098072036c8525107809a40da882d0531af9440e22588fca1d7018487550ff99b2414c66d46b181ee43fa355c06101ca096c06186d50db21aac35886c10dca440603a8003028940ae027902aa1ff013c03e50fd8d9a43ee3e48724a1f31b940a250f7a1de030a875d0eb018543d63dc86e4a1e7178c44750f180d601f2877c6e521db1ee436c50eb8db643a68268144a1cf096c61f50e58b9632fa871c08701123342870c08d0332428286fc7c70dc54376030803d01c6429603a80c3214a1b0286dc5eb01851bbe3d186ee9a0f341c62184131a1143660f2808908ca116c6ba8d8d00920f3400a50d78366051286ac1952185434e01d8074a1a31f1c38450cf80ce01e2866c7c90dd5432e0f98298a193030c37587c90dad431e37d81d0a16342c436e50c5809601f2861c68b011e05e2851d0a30306023464350c18222054a85fc6e70f461c3a85ec14500ea42ee37187c70d8142e63ed87aea16f012c03d50b588b6110a859c061028942c611886b78d6e1c42857c7dd0f331f3c3cc50a98e22030c35b86dc84531a2c85442218442007411450ad811e42a2855c1e7046142a608c817ca14f030c39190a58f8e1b52851c17f0302060c6558c872143014c055509f890e120c84ecd8120a6363284dc1f104794266033807ea12f1f843d5c6030d771aec3d550958cc21a947ffcfff0cfd424e077807ca12303dc03c508f8d164236047817c8d0b196c293868483f307dc0fc864c8d7b1af43e2508b8cb61a62844c6630cfd421e0b1818ea10b198435350838cfe1944840c6b90f7941f632e907c8d7f1afc3e5c7cb0d1d41fe24b87cd0aed13b6337840509d941f618c8340a0f719dc83650798af21f363bd86b98d721f3434750758cb212d42939074a0ef19b4353507582661362839c57720e31d643e7877aa0df145c2028fd8a0db196434247b38f6618c237ac6f50eb71f043ad506b8ee61e0439950698eae1dae3ed876a8f771dac3ed87baa0cf13b43ab87638fb61d8a832c68b071e0e4419382928e4f1f043935063805e00c42cf50618aa202840ea81a2a0bf0b84149505d8d46180482dc7d90fb61e9282cc6550a2612bc26150578a0213f4090505580ce09b403f505381260f7422350518cba0cfa1c9c68b0725413e20a8e04a09b1e8c373504b86360cfa824c6530b52411e34787870f821f42282c505208b01b4205504380da1022820c093088d40fe03380ff00f540f607b81c103ad40ee2a48472a073070c2b2449b88f2126a2bdc5570af540de07b903580ce01ea819c1110271077e2a4847683b3077c06481d8a063176c34c46898cb21a22817c587095540b603380f904d201f2815c06704da01f2814c0fd0611409e16f85f88a17142c31f8504a04b160434c502398a214ec62b444181260f5c220502180da407e1ea840aa03b019c07d807ca037070c2c38566a033019c205501780ce03ec03d444188aa110280ac5510d31404e219853f20231a3c3b5900f8fb61f2a806c1f50521402e3de87858f9e1e12804c2ab200f1a3c38f87ad0fa518de3218637200b176c801c5490d31400621985449fff1eec7fec7db0fb13fee1cf8a529ff312dc25c80349fef0bbc3034ff5862a0ea41ca83829fe707d417082449fe31554259853e9fdb145c2478fec9fdf0bbc155467f8ca219fa7f6c4050845) (ReplayFast.packedGroup 6 0x183468852058c1a1a8469f52018192035407180db01ce339467c8c6919ea0ae48ffc617060d08b667c86a123da33ea05dc15d008e08b41a980bb048e09441268d41236b34146b291df1a5a032406a80cd0d261a4418591cd0c1a185c6b385cb1ab210c6221915f088d08b60df8229195e32e411683bf23f908b611491b518c600e40e38cc523fe32e416a81bf195e038c0d4805f01aa480406186d70f921ab436a87c70d821b2c0ae8047019203343458075048e08b4218817b02fe026c901c29b060510c611481bf195e033401881050226111c00a8c8b197e10c40c5809ca36b08a40e38cc523fe32e416a81bf195e038c0d4805f01aa480406186d50f8e1b048cb8c8b007601d4123824d196246d489f52018112021465a91ef18c547fe2418487197e414c65e40bb837e0354066805f0d160d4c8cc8ced01c601d436086c30f8e1f2436a86e30d9a47fc05d82cb059e3504696838723de0a6414d8c77005e026c0bf817aa3ff06fc67680e3038e358c0d4805f23fe326c083814709d6355c8298d590116120c06151ff837e33b407181c71ac606a4066805f0d16465c0898c7702f602140bf80c3090611f424391811ab147f66a08353196d46d611491b5196147e616781e701121b6c38780c3046e17a42fd91f8a3f706b4861868b011e05f40898693039a069c079810502fe0b3c0f38089028a1b8c37387c70f461bec36d870f03a2030c11b856d0d16023c0be80230bd2035c2b382df23f3427c6cf50f5821606cc044837f06a605a48ed90f50dd91b7636e828323ef1ddc38c50cb8d16340c6948091219547ce8f98ce2a3bf07cc8ef51f580d2072427b8154a3e70dfc69f51f183e60b028f7c08d0d160acc14a51ed8c1a17da89ad135018547ae3e491e98dae030a8f3c2df0c310c5e07180db19ce0c5c63651e59a52478e1bf8d40a3c3024440a51df8d1602441588296a3bb0dfc0b451db821605128ecc37f0505474e25985550a8147265f484331711471e044828282f3023c349868b05ba0c0c06480f302f2423c08981a6a3531a4434582c50586439e16d8298902b1a2c8e4472d8f9e1cb2023c047045246a48d84047808e471c66990e7102a323402382472315471e40a8c8d008e091c8e38067009a03e403e51c7987e46c4322863b06ba46c4322863b23a601a4023824723b209648e38ccca3b346c48ebc64523ab18ec1ad51d385ba0d6a8e8c7190da71ddc36951cf999a473607982b9060544fe04680f3057244fa8e5c0670d2606948949092a39307d41708298a387242c0928870902b048c8e18047048e18d431d88bf06e60cdc40a8945199a1a0c82a8c3f04a6096c6678cd305ba471e0f8823ea38b104c66b51c38c6a19141a046b58e3200543bb86b4a38333148dfc6a1199146f616e823ca377006c02581a702f546e616f91b78c1e17da35ec6bd0ebd426e16e909aa36b1a4c06a80c9037e0c0c15c81a6a3671f743b6c7cf0ed946c6023836911a91efe3e087bea35f1b7406151a199aa08a465c47598ed21e043f147258f9e1d62023c88d008e1c2439291a0a34f17ec6b34725a34e1c94414c82919d946b62238d5890530f146a047259052469c1148cb900c2350434581bf02fa05e486a802f0062044c0bf8c771936021406f804101361b343e486d70e4a46b414c82c705c6111c1798d671ab217fc2428d5d0186406c0dd8d62a35b18d4322863b0d220b041ae8341144a0d8c50d51ab853234b28d3c229234d46a6322863b06b9469e322863b06ba468e34583ad234520a63488091011a0b0441451a18e12467666983bb19a91c268d08709045246728d2c2651ac946768d083ad0c8a18ec1ae8cb911aa18d4322863b069a0d8c1b58d1704ba099419f919ca34318d4322863b0d164684114835d15d20ec465c834d06c6345c546825d067d46868d08cd4a3470ec457451a18c6a191431d868b07622ba41ad825d04ca0cfc3418a8d233f0dc45b94047808e052213ec3b12155052634588e8824f19ac2ac86a6808f049c1d68cd5045232e4030829b070e34b413e919f1a2e42ac38887770dd2191431d83611636011c84781a9038e358c2ad814a808f0eb40938cd5045232e4030829b070e34b413e919f1a2e42ac38887770dd2011c39a873b0fca04140a28149037619ac353519f85360e1c69682290c8a18ec1ae919f1a820a8463b83c5062e33b28cfc6350c8a0974682833f150608245944127875a1c240938229069a32e2370cd59090a359a1c3c08f0d160e1a093c22919720184047829b0d16345c8cf8d0504be07c412e8c4b052e35048cc8d2d01ca0a8403a8c770d86465c3e48c9b0dc2041c1b18126a33f023c14d86350c8a1a2c100833f233e423c06a82951a5a0a9463b919719360cdc45f519f8c8a18d4100833f011e0a6c31d868b005e044c14b8c9b1a5a0cdc14e8d4106d609948cec68315b11c261d68cd4870f0a5c14a802f01aa423a023c3ad008d0c5e0df90d4808f0e641c28387062e0c54189827d0e12011a36fc04b01de40d2023c29b19aa312c8cd8c77045232e40779131032a33b40d69197193601840a286e30dce1f1c3d186df0e1e049c85580471a2e097c682519b854a0a8468282691a811c2666a919b19da06fc86a8c7701b61c228cdc0e30e1108a60e282288e13466402f829b00ea1b0436187c70f92)) (q (ReplayFast.packedGroup 6 0x17bc13f80e300be021c8ed86e30dce1f1c3d186c10db60c5c63983af0072093403a45ef81c6094416590bc862f017c0d491db0dce1e8c37187c70d821b2c13f80e301aa0c5c2f790bd00ea0b5c01e85fb0bd117be07180c901aa091c126830306160a6c38085ef05ae17a43068d3b23be343a380c08701aa033434581e1000a0a6463786c58306026a2f7c087035203542fd85ef0bd334fc8ef8d10862f017c0d491db0dce1e8c38b870f0db6021c07180c901aa079c16780c3217a08dc12383030bf60a6c14282830bd20dfc6b3427f81c606a406480d500be09fc04391db0dc61b9c3e387a30d821b6c3878717062e091c128824d075e47bc181830b239a0a6c67f8d0f03ce0b3c3068285018608dc2f48d10875f06a406a90cb059e030c1d5d10f0bf6354a05dc1cd00061a4c0d180bb04fe021c34981cd0006068c02f81a904fe476c37187c70d820c5c1268251048e1b943dc86ed021605fc06a81690756478c86543ab81aa47bc8e68cff21ea341218bc0e30352035402f90bd00ea0b2c16782d7007a432c8f78c8e84ff038c00181a901aa09fc85e82cb059e334c8f78cd084ff000c06a824704a209348e78cd281771a4c0e68003034605fc07181430352017c66780870216476c37386e50f461ee436d86ed02d205ac05d8d1d20a642d48078d1a8177021c0d486450c760d8468b91a3075610d4061400381aa0334322863b0d1608a40e381bf017643a41d7800306c20c5c68b8d2319ce324c9038d13070e0a6414d802f006605ec223817f1a3a022c1df920b1a2a1c048f787a318da1b4404d4003a1d206fc0e3822901aa478490a827f2402000a13fc6930c76190c0448085011633a46378d332306414c85a84eb0a1a164469a8573108d000e8f083af21d206fc0d4805f04fe34b467480e321ee030c36c86c50f72000c87c50f7a3c2035416c8c8f8bf634fa362d0e9037e478467480e31a5a48541d781a901920354066805f0d161b5436c87c70f721b2c36086e500ea05141238105077e05ec694817f0606323c14d809a84ff1b141d790e90352017c13f80032332051416890f684ff1b141d790e90352035406880cd00be1a2c13f817b005e04140a286e30f8e1b0403a8247047d1b160df806f01c6456406d91bf19d509fe0df806f04fe1b1413f921902fe48541d790e9037e06a402f80c30daa1b6464787c70f72485c37d86e50542052c8cb8ceaa4330b441648d4084ff05fc90a81a901aa017c13f91bf191e030c8d3c2d105a6469a647c3af21d206fc0d4805f0daa1b643e387b90df61b940a2814b020e323c8cbc55903a1323e6349197191d46fe0ae8047037e035407180e719ea31a485a91bf19e509fe0bf815d008e06fc0d4805f01b6485c14d827f01861b543e386c100ea091c0bc521781b648541d790e90352034402f809b0d9e1b343dc87c90dca1b5c0a580c309c213ac168840d1aad48560df81c71ac6484e1de8cf6a4233624907d053088e35f41eb84131ae10ebe87481c7075e0d2c6b1516b81aa12142fd8d9ea1bb172c6c443af817606fc0d480d5019a017c34590dd062e345c673916b1926481c689838705320a6c017803302f6111c0bf8d1d01160ebc3e486cd013631b48f783bf1a290ebe36b83af0185481e05d815d008e03549038d1d0b9648362fd8d26992700e401d8c6d232e324a903c0bb019a414c2238d1b07ae48162098d18a1bb035490090dca3f30b6469f51bf8b9646dc67d50dd868e43a486e834b223d341e066806f1a16414c22383d71a0d447e06a80d1019a35642238033048943768f090e902ba011c86e85cb22030d2c69650dd868e440486e911ea2bf0d2c6b3511f81aa034412285fb03e2344286ec08b23c243a40df81a901aa17ec6b38cfb1a7e0b4486e510181aa03441238242a1d302ec0ae8047045232cc8f08cb521d232fc2e5822d199143a60669053088e32f41eb8413197508b606a85fa8177071c11480d5017632e466285fb237d02ee0df806f045a02ec362c0e322b233aa05dc22d017608a4322863b04560d840ae8047037e071c0d480d500be1b14128824d1a82353c67590cb23f21e8c380920a8d8b02ec0d486c505aa42f602f91010eee1c44118800f000a42f2116c0bb038e06a406a80cd00be1a2c8af86c505aa43a411691010eee1c448558231223e34e2880c05f0d921ba488050e9a2be1b1416a80bb037e06a406a805f01c6036c634919723de323c674810721d242aa116d15f0d8a0b5405d81a901aa017c11687a30db61c3c118800b018648062fd91b58916427a116d15f0d8a02ec8da8701045943b68768234845b06fc06a822ca36b457c36280bb0452191431d822b06c2482a362c0bb037e071c0d480cd00be1a2c8cc8ced1ac6038c03a86c10d8a1f1c3dc86e30dfe05140a581050ab2481a8afc15d008e091c12691b501aa0324123830b037e093490080bb0452191431d822b06c2057402381c70352017c90291f90f46482c906915f0d424734686520d837e071c90687011b3e18346cd520d99f2183467d520b8d160eb4571515f848e09340ae804701aa071c064830b240a033434986910b961a846c48d9b0886111c30b915ea41333cc8298cf08e031c0437381a9019a017c3458145029604142aa920782f605fc0e85205a40e477c69c92051a75481e6868d0f0d42) (q (ReplayFast.packedGroup 6 0x1ee43729221238948b6116840300e2478400181a900be1224243847b224e338c69f8d9f1b2a42d46b381c30392321c1bf8cfb1992060c13f522b89c248a60858146a447111c69943d1a1ee358a1d5c3d11a820f4406a83ab2445489e1d387aea44b0b441bf8011002605bc21b8288a447000c03891e121c60f4469482d10352017c06186d90f721b9400183d119a606a402f822d1aa61a846a781c9196e4886085834b0289487e3508d4e87a303542fd83d086af12141ab43d180be000c03883c523c246fc1dd83d0a42303349084357a232122c90f435186ae0d443d7521f8912070c86543d3a0a636221e8d1e121c606a487b8ced19aa30ac6b38d2d1ac6070484f8cb90186042c36b87c90dd61d2488f85cb0a7610fc1e8816b02de0f4c1d0869b07021eba88fc1a9213e356488f9053068e355c2759168a43b01c48f08d2d0006438c066805f007a079400a82850792486e2e591aca24f449c6c084811b19485e6b181c91971485636a80c2a40f42d46ac51bfa4320b34696407181aa17ec03850ff8906121c87f517f81ca039c675860f19e944161bf8b52a13f120c2438d59191f414c6ab407180e202ee05d82d705b2345a05dcd2705aa359a038d1bf017607048bf800303520354066805f0d1601c46938ce319f6359c6cf909f010e030c36a87c70d82323c69f829903e6211c6884c8f8006338c04381a900be427c06186d70f921c4c37580c9019a0dfc0f382830536428c0b6853b1b1a414c2238d8107ae0ebe2098d7480e346fc8bf800300e2348c6b18cdf075e34e41bf8c8f090a1224865d1051b11323e1d78d3903ce000c66f80870352033402f80c30dae1f2438982890b9648421d7c00319be021c0d480d501a2033402f868b053200cc0f081f3088e34346c4824d090a42a42d8840b1af901c68df83af00e2481c64780d5242e4854128824d2195485e3508700a42b122c0d4805f010e030c36a87c70e4642a435080d5019a1a2c6968d41052a0a6c2f282f2a40f000c3508cd480e302ec0e083af000601c466a8ccb077e334a1d7c48b237e000c06683af008e333c903919520a6111c66c920b87ae4712903c0030352035406880cd00be1a2c14c91ef23be00cc0f08c65199a021412690a90b62102c66c43af817607041d786a119d90ebe24591bf0352017c04380c300e21b543e386cb0d42021c06a80cd0d1634b414a91ef05360ebc63b4d198d4234b2038c48b237e06a402f808701861b643dc870d0dae1f243a486d50f8e1b2c05d81c1019a481c8298443088e112490583d7091a42d490a8d1900e231ec0c191809a33021c68c8c6d007e060c04e4071810e017c2d8911d00e2104c89b8c78a42b33c4906c41319dd482e24581a900be021c06186d70f921d2490390530d423574904c4171aad481e043848b0d161a846158d590a7648062e58b59087e0dee1bd838123571a6c8d551e386aa0d3e1a787aea2b31a2c8ac8ceca39f172c5ac51bf817607048bf800301aa1a2c07180e501b6039c6658ced19ee33ec6758c6919ea47bc85a8ce922b333cc1bf85cb0a762d62854d0a9046502ee05d80d522b202ec8bf8cc50d4232e28d5c3d107a61eba8cbc0d523d945fe05d81c91972070c1de8caea2b317ec6645119890a1224904500f8b9634b205dc003201e02ec66a50f7838633b205dc0bb04a6050c80780bb0c8a18ec1b0834d21ed43e63e787b18f6218c287bc7010352017c88c80d5019a1a4c348868b05960b3c16b8d411a5a359c14c829523de17dc0198c770c1e0bf42238d5d08e6356422589dea01f02ec0a186450c760d8480746d381361b4c38850f5875a2772874c29b0505403e1a983ad0d16231205dc0bb0286000c06a80cd0c8a18ec3458643199e339c0e183611a2e348c69d853b1a3a414c2238d1b0a1a00cc27582991a260dfc570c3b115c134ee1d8920a991f1a8468b484780be0934218c03d00e909fe0858087062e05a205dc0bb04fe0d4c21886c48e030354066868b03c2079c8d546c5839a050c00181cb0e0235743628d550826107c6ab8d6109ea160c2b14701882e10844238d5709ea3582362c00319aa042c04381cd0286072c07181a90192017c36281470dc61f1c36586fb0e0207442b684a7089211948bf8c768e03032406681810306326c63b80530dff119405646c581a213842b185831ac2139c3628d568863000c1a98cd5021607340a181cb01c606a4068805f02fe10c40e886ff0f721b940a384e10ac6211c6ae85831ac2139c20f8700908f034420b841d0e03355c6aa86c587aa1022218c693039a000c0d183530286072c064856d0ac610c46b084f51aae104c20b8d551aba119425344318ada03242ba8d5d083e129c2328d54862f1bb437587b90f921b9437e814705d70744270856d0ac509fe05d834b1a2d02ee07180030352017c05d827f199e021c8ed86e30dce1f1c3d186cb0d821b6c18b80c305d633f401e825900e90bae07180c9019a017c1758075006e00e4636913f0156345415a918e85d7000c667808701c6032406a824705d6345489f830318da0a6c1d7c0390d890c5e06a916d241909fe07180030352032406a80cd0d261a4413f85ef062e334c02383af199a477c66882cf217a091c1858ce10c2e1834671843123290ebe07180030352035412690bd05ae17ec67143178352) (ReplayFast.packedGroup 6 0x1c40af910b23c2072c00190e30352017c618837f05a2030c68786d70f921bac389822d02d2003c1448d071afa367c82990dc9a0f057c683510b81aa17ec8da8d7d22d60f4a687c17f00e247840af81cb18620b441bf800321c606a402f80c30dae1f24389822d1a1e35f46cf8cf720a606040c18d891952320c2e590a105360a1a687cc311a0f14ec350909c9863355c6b19053086314ec6ac41cba30614ec69c415f986210c4116807123c21a2c885815f03962d646968d671a0e13a62e58d588397442c0af8d0f086206a402f84e9039643dc13f8cb88397442c0e5518d821632d2274d10b02c213a2885cd0f086208b4201807123c218ec32181cd03860f446968d671a0e32e428684eb1ab2172c29d8bca82bf057c218922d045a000c03891e121c606a402f910b231a343c218800300e2478487181a90dae1f24375816b021632e2885c15f086248b4116800300e2478487181a900be059c885918d8186447e69682d31acd442e21881a90daa1b643e387b90df61b940e5855321ee0bae90b82eb2479072e68780030395343e218922d045a000c03891e121c606a402f8143242e34b46b382d301861b5c3e487491a0e442c6ac4d07886203342238cbb88260f5c6aa415f886208b4201800300e24784871863b0c86058c0af84e9039a07040e183d1197214346968d6709d60b4c5e585cb223d31e6275814689d305fc218922d045a0eac001807123c2438c0d4805f1a5a359c67682d30302060c0618c9b18ee1b5c89f90a10f92341414d86ad0e264872218d22d045a0eac001807123c2438c0d480d100be47e406186d70f921bac3898431186213a40e081c3197631e468381691ae2003c084810b0506322c14d8d0f0e5632c41528c629a0f01c48f0837f231932ee8718cbb02de042c8e04cbba3e60dfc9064c7982fe000c03891e121c648b40d4805f045a47e40618c3109d2070c0e084310dae1f2438986eb0756058c6b88c79197648bc90592370536341a91bc0c9019a1a4c34880ab0162007c02b844708d948be89f920ba46e1a846434cbb812a061c91b86a1195531e606881a900e2000c8f090e3075648b411691f900be030c61884e90382070c6b8841308621b5c3e48713019a1a4c3488d0f241648bc91c8d070536428463c8cbb08e5341e001807123c2438c141828703ca34442e58d06a417034406a8071075608b48f08c3109d20704687843101921a4404a82c306060c2413286189ae3483469f4d0f8c8a18ec64fc25d06ba426a618c22d00060334919920b088d13a661884e9000601c48f090e3245a06a402f822d23f2030c36b87c90e261bac36a87c70d820eac06480d506fe05a400782830536343a37fc449088513a6001807123c2438c91681a900be08b48fc80c30dae1f2438986eb019203340bf84e90dfe45d46b8837f082605bc00781090506327c14d8057015535c6674818119291bfe274817f0862000c03891e121c648b40d4805f045a47e406186d70f921c4c37583ab01920334618837f0dfe05bc91d800f245e0a0c14d80ab082e31fa618c43100e247848c644e988621a4c6b88591039213a49228161000601c48f090e3245a06a402f822d23f2030c36c87b90dca06049218c8b096630c2274c4310d2635c42c881c900e2478400190e3045a47e491681a900be030c36b87c90e26058c1d586d90f721bfc91d816102fe1b9491f924109d230c4922c41719e930c6218800300e24784871922d0352017c11691f901861b643dc86e5030a476c1a384172346365469a8c310b920d426b8c07123c2000c871822d23f248b40d4805f01861b5c3e4871302c60eac36c87b90dfe48ec0b0817f0dca35c40e4856309c249049218147195d490e0c0923d19154906001807123c2438c0d4923d247f32d46318cb1214243a60f290e8a47b017c0a3523b830633a467281e5054a0a0a6b8c3ab045a000c37f817f039635c40c08183247632ac3508ca8a47718d43228111245e0cfc09b52398192033422180ad18fa14ec641522f80b6014c2098c789ae301c48f0822d019a33ec6748cf7082645646778cbb87ae111a37fc07101aa03440f8825d047d10c6001807123c2438c91681a900be08b48fc80c30db21ee43728cbb246610c469f921119d248bc37f922124191bfe03891e102fe060464a80530dfe35c2218c22d197648cc001807123c2438c91681a900be47e406186d70f921c4c1bf843105060a6c91c4431845a000c03891e121c648b40d4805f23f2030c36a87c70d820eac06a80d103c210c411f5239845a000c03891e121c648b40d4805f23f2030c36a87c70d820eac06480d51a1f0c0c218c05f048e097413284311a1d48de6628ca91906042c0c38168a46b07bc0f687aea46701c48f080032463011c8ca8ce2887f172c21f46ff8192033437f5221800601c48f08cd10352017c910522f80e24784674800319a206a402f8c6f03061a8469c9221839232d48ed83a904fd48460e1920d8d4234e28fcc2d123f132ee03891e1019a10ac2218455216a112465d8d71882634ba65dc22d1976104c3508d74997732ec0e1921099774834168922d000601c48f090e300be32ec0e48cdf1ae248bc6414cbb85a248b4001807123c2438c02f92211976318c656922f807e44da910c00300e24784871922d0352017c16880c30db2)))) (q (q (ReplayFast.packedGroup 6 0xb1c16683810bed059e17185fa82bf14ec34986910d1601c40498443088e00cc1eb8477012a105c1d582e3053101c620b8d8280070354001815f01ca036c073807119a6319466e90b5236e48ca038c15f01ce036c06a868b02ce070c13f915b0d6a17ec64f80711ac636246cf837f239d01c664f86b502be036c073827f22b61a2c2838b5900e21a8427440718d6a1a2c28380d502be039c2fd8167038233246ca8071169e13942ac8d990b162d4a038c1a9000601c48f090e30d6a059c0e08c9f01aa17ec18b86ed0f721b94664810b00be339627081468a0f327c06a815f01ce09fc2fd86b501b6456c0b381c3038218ec321837f1972359c6ac85cb19ca141c8aa8d6099cb059c038815f01ca039c64f837f1aba47848f280c90b1612ac30b8d64993f035403885fb23c234fc0b392111a591ad60af80db01ce09fc8ad81670386035461885fb06ae439413f81670386035403885fb06ae47840e58c3106fe1a2c2e588e884ff059c0e181c102be039c06d807123c218ec345864308061434116827f2202327c1bf8b59169e328c2e586b508c9328e6cf84eb1991327e321863b080614346b18cb91ace357463b84eb216a13a45e5427f845a059c0e1815f01ce036c07286af0d6a119429d827f1a9d1ad635a86a1190642d46c846b5990e42d46ca4465a1ca363213fc07123c2057c06d80e702ce070c1d586af06fe0704232810b045a02dc00190e301aa0f3c29d8d9f1906172c13f8d0d04ba4732357cd631aba31dc29d920688cb341c63190b519810eae69c8c6f1a6a14ec85a8d32870334a43078d3482cf057c07180db18d2039c67a90b519e601c48f08ce902ce33ec2e5868b19da0e041bf83cd16b233bc217846516810e060af80e301b631a40738cf5216a33cc03891e119d2059c67d85cb01ca33ac05b800321c60344322863b19da45641bf8cf7039232bc085827f193e339213fc05f007a079435a828882cf057c07180d522fe17da0afc00301aa057c0b38cd920a617ec919416782be000c03891e121c606a406a805f02ce09fc0e081c305d6442c06186d70f921bac38987490bf60e040b58ca323190e061d5905322020c5c8d3810b02de0e6c1bf83811856358c6ac91ab087d0c5e66483171acd0eae65e8d311aae0c5e085837f02dd09fe0b3800300e2478487181a901aa017c345911f03920bac11683ab062e414c3578ca30dd61f2436b80c3085a1b841bf8b5904fe17ac67d4ca382d605b4085837f19711abe06a807102be0bac00191e121c606a402f85c90d5e030a1d5c22d223e07240b3815f000601c48f090e30352017c3458d0f07561b14829842d0dc2042c1bf8b5902de17ac37687b90dca457c8ed46c59b0233c4893847f0306456a1d5c17f1a1e08b406a807102be447c17581c902ce0eac00191e121c606a4064805f01861b5c3e486eb0e261d248518ca320a6469c085816f06fe1b1467651a7997232fc8b5d225087d328e6ab837f1945343e11680d500e2057c88f82eb039247842e48d0ea23f01c406a82eb045a01c41d5815f2216059c00191e121c606a402f80c30dae1f243a487130dd6438c0d4911f02da05ac008910106fe355c6b39053087e356288fc1a9019203340bf91012146447c6ab8ced20a606040c18d59193631dc2e58053087a1124056511f8d160dfc6518b5920a6437635090dca14733ec6b390a306fe0a6c0b7800f050544066b88d2c82cf057c001807123c2438c0d480d500be059c0e081c318620bac0e5910b06fe030c36b87c90dd61c4c116818520a60d5c6839101021605a2880d0a121cb1a846c450a186fe172c29d853d050e0a24619869d074e48d2683ccc50a7632fa1abcd9f0a7642720c2cd810d4235f20b3c15f00e206a406a8d07039206141758167194a0c5c82985fb0dc20dfc216827f06ad10b66648485197d09fe02f827e862f07240af800300e2478487181a900be33c465e842d02160c5a652d1e10bf61722175d1a723c234b42fd91f882cf061468381c902be000c03891e121c606a406a805f01861b5c3e486eb0e2610b482985fb0d5e059c0b4800f02160a248728cc882cf341c0c286af0db21ee437286d50f8e1bec2a981a902ce0dfc1758cec8d5f1b643dc86e500e24784696922119d110b665e8d311aae042c8ee41859a0e07240c2822d085a0d5e1ab8cfa885b01c48f0815f0b9203040b0816302fe0eac00190e303520324068805f0302060c216847f090a456c65f8ca518fa35dc89f90a11a160a6c01e81e505061c543dc86af0dca005491e83c921b31384204442d830603040b081630d1642748518c8708f210d4216829b057236545a082871a22436438a90e98f721aba2e4d183090a34fa0c2c07123c208b40c28351a3f2447a0c2cd07039208b40b1817f02be0eac001807123c2438c0d480c9019a017c06186d70db21f243dc86eb0e261d243728d0f1946414c0c28cfb21ee33cc91285cb08760a1c2248099053602c4634418582c2058c0bf81c902be0eac001807123c2438c0d4805f030a06040c190e9247a476c2598347220245ac2e485cb1ab230bc1a8516ba3461b12880c347186a359c84e91a30b9a0d42874cc8b18c644fc91f4ca382fe33c40c08183194631ec89f90a121d23422687c00300e2478487181a900be030c36c87b90dca32d488091da9a0f) (ReplayFast.packedGroup 6 0x159c20c841709d101c688f82d9010e06d402f80c30db21ee43728021000645fc1aa8d2103d601c46bb911122aa32fa038c021036a0b64043805f01861b643dc86e503d614f403841eb8006017c68d9111196607a6915856a80e3024416c805f01861b643dc870d0dca1b543e387230006191431d868b00e2034c2b584e1185a44441b0915f04a2463414b829b05e60ee48d185e1215208d40f48353184607aa8c6c0330815457e02f91fd029632da616c0910db21ee438686d50f8e1c8c16c800300be1a2c6a382510e060a6c14b802f03c208c41a3835302a632f2381c2d905e60efc2ff8cf1203635e2038c09100061a4c348868b052a0a6414d802503c207cc16280710ad6159c06b815f09ea03c42ca40718db21ee438686d50f8e1c0c16c805f185a351c6848251007a083c119823106220e740384d2181220b6404381b500be030c36c87b90e1a1cfc001868b0806348468e91511a920944119823503c2004c1a383530532101c65f80d309c20562690c087000631ac2b38419082e342e69085831a3d31ae1e7805f01861b643dc873f0006457a1aac091010e017c061802100061a2c16d91df085e0a5414c829b004a07846358cbb06aa35da65dc6930ad6159c06b84f5020203f42ca43558dae1f2435686d50f8e1b2c043805f1a1231ec01e835498d7021c02f80c30dae1f2435686d50f8e1b2c635803d1a16347463683cf1975342e02f85b1049a42a2635c6d70f921ab436a87c70d96021c02f8d0b18d60f3c01c8cbb9976026a8bfc2d9010e06d402f80c30db21ee439f80031a66344c8bf8d312222455465a517f8006017c1e7915f8b62456620384e10ad5447e01087150006191431d8d3f1b1a024440a911f224e10d488883612345447e69f8091102a349c05d81b5010e000c88f8d81222233248aac56b02160d4c2709168a23f000c885c419082e36646ca90b18b06159a851c6d90f721c3469f8091102a349c05d800300be1a2c2f482db049a078c14c8231004a00bc1a3835302a6332238ac7151ae70b942fd4715800606d415c8d7f0e2a35cc88881671a2634a465a90a184a2366e1a990bc9ae735cc1a7c481069d35fe16682d51a291c5600187151a1e35ce0b38d309a1f15ac27081b5010e44440b38d13016e32d238ac0030ace106420b85fb05c613a669a85831a6d0d3e0b38d3285730b7c2fd40b782160d4c8b4402189d2072c01084e91b3e021c6c4834f01b2039406d80e71a9e320c6c88d63085e34e42e5837f016e366c16e868b04ca185c4f3830704b20ae468640b78d1603946a780db190610bc69c80e71b2202dc6cf8d2303ce0a2438a87b90e1a343c2f28b710c2e366a687c0b700be01cc88e45af9a46367c3458d7d0b5716c45b5442f85b647ba1a7c4e91b12358c01084e91b3e1214043805f036a0b6406186d70f921bac389834f23c234e42e5837f21420a240078168869f00842748d9f090a021c0da805f05b2030c36b87c90e26348c1a78d390b960dfc0f38288869f13a469180211b3e121404381b500be0b64061853d085e353c128834f0bfa17fc6c885ab019612a422485ae99df171c3d745af890a030c36b87c90e92178c2f2843b002642a22d5c00302bd0d3e04882d901861b643dc870d18661a2c85383b905360a5c0f090a9046216bc2d5834e885f024436b87c90d5a1b543e386cb09d2021c02f868b05b647bc14a829919060a6c0f0803906ab0d5404d842f1977058400a46ff85421bfc1aa4c9f8b6248125a7c093169d30be1eb80f308ed2d3e0808539969e111a274c53909d2024c2238cbb18611ad62f185e5225e058c4e14539804213a48298093088e0f5c35083af875e36021aac039013d07ae06186d90f721c34854823503d60d543d744e9804214ec6c686a11ab101c62d785ab0f5d008603880210397024c907402180e200842f9860b1b3500860388d890a7a30cc010808700be364407384790bf60b1c16f82e505c6353c6918d631a7209440f381b501861b5c36c85f30f921ee42fe87130e1a429c14490ab053e17348f1407180e217ec067853b0396414c22184550be6182c6bf84131ae510c607280db18e5072e2f9860b1b1501c621885fb05ca0b7c16380cf0a7214ec0db8021010e01c42749053088e0f5c0e584170d5f10746b441cb839635e2283c251215113a602f8c2f1b06352468e80e708fa079c12880c321521b5436b86d90f8e1f243dc85f30e461c4c38685fd05e60a24118829f0b3a478a038c5fb05c6034c29d80708397104c6b5415f8d16024414c80250d221a2c04882950532035c0f984e880e3460c038815e80431ad40b18165010e017c0108507091a072c16382df05c61abc696909f1a82036c01c82a1226a026a0e5c507000617dc0e580930886111c2508b4f804e035a283c0210863141c61841cb8862008629d868b06fe072c0128021004e034c14c92228d6b358c1bf81671a71141e20b8d5c84ff42c406141cb86fe09fc0b381ca89d303d416243ab8d160e0604882e3053200cc223427f86fe14ec0b18165010e000c02f848702be01c424680ff02ce34cc1d580930886036c01c80d708920274163913480e314ec00186930d2201c40498443088e0f5c23b80f1082e035c1718d3482bf121c29d808700be057c24681671a6633a41d580930886038c01c8449226e)) (q (ReplayFast.packedGroup 6 0x1ee43a486e522da0f2400884210812358427084fb028e32e288fc47d08f2432a885c417057202ec0c29053010e06d402f80c30dae1f243a48021084246ac885911f036a021c01086d70f921bac1bf816f020a01b400183171b3213ec0aa510b8dae1f243a48021010e442c85151ab80da0f24205518f869208da8c6c2db23031a2c048829505fe035a8b6c43f087234b4225842f18ed447e21f90e4a2171a846c48d39087210bc2258c82a20b348c3508d269b27344c2178c6c9ad71234349859100421a2c6cf8cfb214615cc882407198ee10bc6964021804201c46b580e301ce2dc26b5cd93223e47846b580711aae35048298d73237e1b848854d93a23e364c6b580210006159c2b5807102ba1a4c3458b6d22da04046b7808d0ff6068c0b187e6a2db1a4c6bc84f50b294556085923ca23f45542ef8d6b00e2355c88f90530dc145560388d67004201c4001856b0ace364c15c8d6b0ada13840438d171aae35045b890532222059c8c781ab1ab232e4696910b086a042c0f3923d0dc61b9c3e387a30df61c5c0e881630511447e05d910b9ad60084001856b09c201c4043805f21fb355c8888cb9021606cc877c0c321de051a6c9cd6b0042000c2b580711aae13d42108d609b1f0b7c2fb860d1ac935ae20b80210006159c03884191aba160c6b04d0b835633b2307c5f70c1e18346c94b7199da2db680d8d5c9683000c2b38b4107920f3c82081ee96831224001856b09c2159c02f8407083216c46854a038bfa179422e4a019402178c5014b3f88ba17945b8445d8d1644bc5b641498d261a4404a844b08e61a2c5a085e7167d01c601080030c8a18ec345807101b2038c07280db01ce348464f837f1ad602340a48d6f22b6117480d8cf319e2339c88882b906c232bc67d8d8586a617262e58ae888bb154c322863b0d16360c8a38c251a3e0d841a982b915d2172c6ca4149804201c407180db01ce35ac04680e51a42327c1bf80d90006159c6b78149216a110c67a845d0b0a17226b7c06b05ba035a6b5cc7f203631a20a4c68b0572052480d8cf319f6339c2e585aa8293360c6ca85cb02913486675901b1a95327e35a901b19d210bc63446b598fe10bc69a41ed9a7e10bc64341618dd61c4c3a481ec82931a2c2d58d1e80e301c41bf814902c2327c35a498f88fe1b166b9909c8d6b024c010844707ae414c6b480030ace09ec0ae86930d221a2c35a82b91a8e10748ad8d79012a0a8480d82c119e2068c0c189548d6b024c221905308560574349868b213a11fc8ad8d79012a406c24e86c503461ad44c74c9f82c200840a4847b03d3024c22383d7000607a42b34c7d8b06172620c84131add058601080030292159c049844707ae110c224905300e20b440da808700be030c36a86d90f8e1ee436586e50b9235a401f816103d630b46a3841d22b60a8404f4c2d8126111c1eb802708861a4416e8b4f01ae03cc0ef41618292024c010844707ae414c0018567079215ac270807105a2021c0da805f01861b543e385c91ad200fc36b87c90d5a1b2c0f380b7002a32f40b084f72302308e2108d7a8b93105c0f4c419082635bc2c18d6a829301c41bf81b50042021c001805f03d215ac270849b029235dc0369111197e042c0a386e70dca1e8c3dc87170dda05a42e48d731b1a11fc6c1901b19e6060c1df8c7d1a92023416e8cba8b9332fc1688d1d03ce0d4c14490bd0bd609446c682b91a91052603881e906fe10d40a4449b8006159c24081ee83d301c416881b50042021c001805f01861b5c36c87c90f721bac38987490dca172424d81ed1aee44440f48cbe8937172403882d1010e06d402f80c30db21ee43728021000615ac2708c211ae607ac24d80b71aee444465f4c21800615ac270805f2452308a3aac2dd0bf5126e01080030ace15b42b584e100e20b4404381b500be030c36c87b90e1a1b9436b87c90e261b543e3875506fe154c0f581e7051210cc05b8c23184217cc2fe849b184a182c1d890ab04a23542612d1471981308616f8c20984736048888cc8816f06d404380b69843000c322863b0d1617ec6c0806d222232ec1b08cc906a620b22e4c07105a2021c0da805f01861b5c3e487490e261bac01080030b9207b4381c56703df106420b8d850b06360a0f6c37f05a206d4043868b0a7a48942e5843b051220fc1438449001e07940f781ed05361a740b4817f074e02643d78c21184a015405945c98b920084001870305ca442a2e4c5c900e209ec0108003082e10b42b382e7083217cc61185830c16365a611cd4b1b1e16141df8cf48e07008420b842c8b9300840018417085a159c16f8d9509d3160c20c8d98885b000c2b384190bf636542c18d9880e306d401080870d1601c4215809320a6110c223844900660f5c2168355102a0eac14c829705b60a6c274909d1a36351c6b4847f04a200fc8ad90fd0e0513a68298489075d10b6001856b09c2024c22383d70792009c019905300be1a2c1aa881507560a6405d82db01861b643dc873f075e10b46168d1a885b017c64f840686ab10ac1aa918280e306d401080030e2a447c0388489224e11fc24285c900da44446c18091102a10b480d916d06a633cc2f78d4905b632ea038d11f05b206d401080870006017c06186d90f721b9403891e1077234c488881e919690ee68f083558006) (q (ReplayFast.packedGroup 6 0x6ac348810d0c3a105c01080870006017c34585cd06f647841a88b6d036a030c36c87b90dca10242ff86a116b630ac1bf8c8f0ad51026086837b23c20d44043805f0042105c24681ab0d2218742e68b6d036a030c36b87c90e921c4c375815d0d1620521bdc10d0b9a12340d586910c3a0084204837b1acd102608685cd091a06ac348861d00421a2c20485ff075a2d6a204c10d0176008420b848d03561a4430e85cd0f6201b46938421083a36646ba83d50812342627084fb016e33225b6cd671aae34b42ff905316d932963508d2296ab021c02f80c30db21ee4386802104a208c4429c3471a75205684e8d3f23e648945ad849108711ec61bd8d808b9b12340d58691021a187420b8021010e017c6a08d471aa6214c0da82d9012220540618d150db21ee437285a5a43e043e001856b0a0213848af410d9ae6105c001810d036a06cc4268d57222232e2086c417021a0084043805f021e355c68b905302ce09441658d591a5a030c36b87c90bf617cc3758749019e032c2fe90a705360a8414e8c771a0a015405780ab089205fc21e828102d9043e20b810d0bbe0084043805f0d160b3406186d70f921bac389810f06fe2d640b7841d001e0a0c14e8b570b3a19a42d9878f0fb61e0c2d28b54821f105c0b38d3100da107420583d51a5d04362ef81ab0042021c02f868b1a82351c61481b520a6059c6a48d731a5247946bf8b59018617345ab86d70cd21f242d986eb0f2205bc3e7810f021a1ec2616c5e317e10dee2ff837a9843350490f8d5296db35642e58bf690a71a2c8f28d5316b21b162f18b5a8c1f353c2758cb686f72fdc2f38bf285d735043508d528357008400181ab00d6478416e82eb06f61b1465285fb236a2db46b384850c1e040406b85eb10a52db68da802100061a2c615837f186a20e465d46c586f60b742018481090e183c5a791b9224d183e6c88d83185a159a1bdc47b08fe11e436242eb86f60bac1dcc1b51a162db442642eb87720dec0d582dd23c201ac01080870006017c2fd82eb01861b643dc86e51a12308468c860e9a1335746b38101169e342406b4d198d1635ea307cd191a7d10b63508c2a87730dec0d582dd23c20084043800300be183c1a880c30dae1f243a48d6b1ad2072c2b38c2d077207bc63e842c9ad3021c02f81ab23c20b741bd860f06a2030c035802100061a2c6b48d7b86fe20e435080d7020236526b5cd2d1aba359c5a78c7d1ab135a635090a286f7000c1bd81b50366213465c856b0a0248221bdc1ab05ba01ac01080870006017c20b82eb01861b643dc86e506f635cc6108d671ac6355c8298cbb1a1313a46ac4c2185ba4784035802100061a2c615856b0ace30846168c8f06fe2d6441c85cb197635da647c4e100be34c42809229196930ae3458d7d1a72367c829837f239e36221bdc08700be06ac16e841705d6030c36b87c90e924784010868b1a12323c6158d2d1ace355c829837b1ab134263aa81aa839700840438d9f1a72072c63e8d88991f06ac16e91e100d600840ae80030d16323c07e80d710721a848f94c8f8aa61a846b54c7d879e10fa1bdc5cb22da0dec5ac4c2386fe2d642f38b56909b06d40db8d628df743b406143d3859e42aa0d5c0210006308c1e98d5d020206ac8dc86e105ee323a0d5cc2307a635740808021010e000c02f86fb1ac62dc40d591b90ad602ec17b84e10186355c36c91110f7232e437291548df7308c1e98d5d020230ac01080870006017c34581b7237202ec6b380c30dae1f243a482f71aae01b48298d5909d2035c16d92011a5913a6048900f10a50bde6b38d170d1616c4425884d17e22d5c06b85e305b62fcc69682f70502297a1e9cc230042000c322863b09d20f4c15c86fb19e230d60018567224e35e422085831ad2107c6bd46fb8006159c2018489224e36542d6c44118f90f4e15c91b51b3e122424283d3030913a60da8c23010e017c2d682b90176030c36c87b90e7e1b942748b4103d616b461181b5010e017c0018021057202ec06186d90f721cfc37284e916821b543e386fb0d82159c2b6856b09c2154c322863b016e309480d8c3519e344441b08d3a986b33c40e8884702fe060c684913f18f513a600185671b2a13a461045ad857244140da808700be308c15c80bb0186008434585ad0806414c61a910b06fe43745ac510b80da000c87ec6a11b2234e408091b6986b06d4043805f01861b5c3e487490e261bac010868b1b2a428c84e810106fe079c9128439107205b41418449013205fc14d80b1190d16b605d802100061a2c0c285ad0b62212c5f88b5706fe1a842f18d39231a2fca2d6c6d70f921c4c37581b50042021c3458d9f186a428c1bf81e702da05bc1418b570d3e043c08683a70b5a1eba6c7c1e716b205b40b782830b9a1a7c087810d244d308e61190fd08f611fc23c8d8f213943f6611910b010e000c02f856b1b1e138405d841721f9308e611847b08fe11e415c909c984706d4885848d0042021c001805f0d2615ac2b384e1057202ec06186d70db21f243dc86eb0e261d243728417184630840f5806d20a6444427a80b7234e16548bf80fd236f024416d80d69847000c2b584e1082e346c05b8cbd09ee308a8d5c0930885442e010808700be105c88f910b1ac6355c0db806d20a635646c780bb1ace030c36b86d90f92) (ReplayFast.packedGroup 6 0x39c08780e3030a06ae6908c20830b004406d80e7021e038c0f68c9f00e206148f0920c830b004406d8d9301c6039c64f810f03da000c01081ab030a01b487e41ab8b62212c87e415f8d16352c6ae8d9518461ad2087c15f2372004407280211a8234ec001815f2372004407380e5021e35041bf868b00420364218808d106e035c17291d682bf004407380db01ca00843458d4b1aba1ad41bf88e080e701cc008410d9a92120c6a74011802206ac010868b02be07a48da816d039604341bf8b590bd60baa086c01103d246d408686e11ace358c8298489186907a66b98355002202fc001805f03d2173484f8d171ac6355c128856b0a02138465c810b247a1b8c3e386c100ea00fc18b41e986f60d540af80110006120424381e91ac635642d6856683d300442438481021a06ac010837f075e07a424d43af84f61a443458d89216a0b0464182a114590dee0af8011021a008400186450c761a2c6ae8d7306fe347c1bd8d7920a6360c2418c25228e0d4c1b08ae286f700440868481090e360c0f48d9086ab35cc0d58d410022008400186450c760d546a3910d090633c46a74355802204340d58481090e35240f48d4e82bf004408681ab02be46d40b681cb069e122424290cb203630d488c9053077e35621a7cd6705d7367c0f5d01b077e33ea0e5c011236a04346ca8d910912121461a90531b0505b68878d5282bf00440b38d2d02be460c21584830e2a34e20afc487069e0d5469c410f9a9634a4171815e8023043c08681ab0042021c001805f077207ac8f091bf01861b5c3e486eb0e261d24175837b039605b46ae8d671aae414c6ac84e90b9610fc21e8011002611240b5828502fe0a6c1508c7701ea02c20b6d1bf0772021c345837f16b220e40b7816d075e003c084810b02fe0a0c14d82a1053a456c1e691a70d42172c61591111aed072e1bd82eb021a0ee4043805f021e06ac0f591e1237e030c36b87c90e921b543e386cb0042072c6ae8d6718fa356404990b50dfe31da0e5c37b05d604341dc808700be043c0d581eb23c246fc06186d90f721cfc36b87c90e921c4c375802100061a2c1bf8b59107205bc0b68011001e04240bf828305360a8414e83af079a1a842f3915903950f366558c871a22016440a43af8d162d64348861d0d8a36521bdc10f03d647841dd8d2c85d735cc0f5c10d0772043c010808700be169405d80c30dae1b643e487b90dd61c4c3a4870d06f607ac1758d571ace414c6ac843f079a0c5e8108d5485d7008408680bb0772021c345837f16b205bc00782830542456c175916f1a4d0bae08683b9010e00841bf816f020a1a2c41b800300be0944855911d068e214c0a9831683d70dec08683b9010e017c2d280bb01861b6c3d187750dae1f243a481ab0042000c0f58d5d1aae34b4036905302be356406590211aaa0f3421c841f089210346b084a709c213d42b685611ac507ae1bd810d0772021c02f85a50176030c36c87b90dca0bac69381eb19490bae1bd810d0772021c02f85a50176043c0108251085a0bac1d780d30f62214e34585e7075a2d623d8cd81204235d420f840d1a123662216c37b0b4a008469f9183085645fc21643af90a61bea175c091021e1a2c175437b821a0ee4043805f0b4a02ec06186d90f721c3436b87c90e261bac08781ab0042100c3d8837b075e0dfc68b8d6704a216c488e43af8042021c3458b59107205bc0b68b57001e04240bf85e7050632ac1d7829b0542016c643881581ea02aa1bdc5a5017604341dc810f0042021c02f868b06f6345c6968d6704a202442d88bf1215207842f186af852e0a6c853437b821a16941dc808700be02ec06186d90f721cfc1bd8d27168232921bdc021035604342d287b10772021c02f80bb01861b643dc870d021e000c3458251102a02440af80cb06f617f4853829b1a760a5c1a381e104610dee01086af004206ac08687b10806021c02f80c30dae1f243a483af088236341e7837a902b100c3458d3f22f616c41d98b5685d70bac14c47b18d22347c30e8d950d5f16c46168bf28b4b04341dc81ab0d5e48642d287b084fb017c06186d90f721c34128827c8f6304341dc808700be06ac357921901861b643dc870d021e008468f8d5d04a2214c85546af8b9a059c69645cd80421026322863b081116960878021010e017c34580c30dae1f2437587130b4a345c1bf883902de05b4007817f05060a6c150829d18da450467e45a58db21ee4386805f04a242ac1a385f30c1634ec6b2440986b634ea1bdc439089212a2175c1e116a9043e0d58021010e017c6a081b5021e354c16c80c30dae1b643e487b90dd61c4c3a486e505d6351c886837b23c245ac694437b9a82354c0da85a51a290bae0d58d41036a021c02f810f1aa60b6406186d90f721cfc36b87c90e9204346a5800306f647841758419039642c46a6437b9aa62d04610410f9ae606ac6a081b518520084043805f0d1635fc68a80c30dae1b643e487b90dd61c4c372837b1a8e44340b3810f1a5247946c78d4e86f706ac6a081b50042021c0b391e502de05b420c8413020a04240bf8d4d1a8a325c02d84d30271043601080030c8a18ec345810d08f611fc23c911f213a263c20490532222356468e837b0e29102623d84791aee024c22383d70d5d0dee1b08cbf06fe0d4c571410d891a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c41148005088e4432002c10d017601cc0af803f0452191431d8361028a00140b68483090a11e41a78d94800b0e1c14d808b0d16023c001817d020a430c0bf84310452017c06186d50db21f1c3dc86cb0d821b941d781ef000a324c04d8c6d00ea0ad48c440058116017c06186d90f721c3436a87c70e461b2c14d8011008e094417985e11a7642a411a8433000a078c1a9809f19620ad463141ef80be32dc1758d14828b1a2c047800302fa00c40118145093500fe008800319c610f46698cdb19b2333c0458485007e06e40109111195900fe12880e501220044023805f0d16030c36a86d90f8e1ee4360870d007e32b41a986fb046217840f086ae807f09440728011007e04448698c8c807f01b4048801100be211c03a8ccd006e00fc0f9803507aa335a0afc10d00e60044023815f23c210f4114843106aa10f400191f90806449c0f787030d16023c001817d020a08a48fc8011008e017c045827d01861b643dc86e519ca15aa0f7c43d0d16023c001817d020a08a420191270022011c02f81ef0116030c36c87b90dca09f418b85cb1946051a18bc05f18f234e213ec317199107be02f8d33197e362404484eb21dd07a66a48d290b96354a0afc403021a01cc05d815f045210fc039810d0176057c001863b045210c420191270c8607a42b585670a12160c20b81ef1b2a347c0458c6a83d3043405d807302be023c11484310d16000c0be81050806449c02f83cd01861b643dc86e50886043403980bb02be08a41e6868b011e000c0be81050862100c89381e904fa0e1c14d83b4879b190c31d84030a1a022c6c68cbf1b1245442758848876b094402f8561214e16c489783a90df509f66a491fd196e183c045916883d3057c2188403224e017c1e68d7103d2352404481e722a2141a0afc403224e00443488ce319b6333c2d8815f035e0084665901b0c3a0ed422e415f8b62022c0088cd304a2039402f83490df504366b9815f00e60044001827d045204340dc81bd035e008421f8caf0ad613d480d8cc308423092086c07302be09f40478229000610c4345817d0bf60b8c0828d7f00be04342b584e10b4a344c6598d1d0112051c37387a30db616b406145a5800601cc0af827d011e08a4218868b02fa008c0188d7f0b4a102c6a345ad8c8a18ec1b08011008e10d469d410d80e6057c13e808f00061a2c0be8023006204342058d1a821b01cc0af827d011e08a400184310d1605f40118105006235fc08685a584a2102c6cd8cbc821b01cc6a48d4723fa32dc086808b21b245a213ecd7f0022000c6698cdb19b2333c072825104fa15ac2808cad0372366a13ec01102ce33440458cd301ca008466f90ff04f9057e6b9840302be08a421f8073086235fc2fd82e3079a3524223cd1d214232fa21fc011000618ec32181b9035e0084657856b0ace161428444318006038c072911308610f361e78481011635fc345808f000605f4082822900be030c36a86d70db21f1c3e487b90d821ab4372870d079a10fc221ccb322ce051a21fc68b011e000c0be8113020a08a402f81e7002a00ec64b8c8b04a20d4c85543cd8d16023c001817d022634a464a90d31a25057e0088ce10be6182c20b8cdc821f48648df8d2880e7004402380030d160ae40878cd51ace023c0be80312436043c03982db1a59043e15c80030d261a440af91e105ba043c1e6843d091a024c2218447185e35ba0afc01100061a2c0af843f0126414c2238cd9006205f221fc15f057202ec008804700061a2c21f808f02fa043c011803105b6126c2d285cb081635da2d2c2291a6632d40dc81448937102c6c041458d16023c001817d020a08a4008804700be022c24285cb1a2632d41a981450dce1e8c36d80c301c6036c67490d518dd07a600880210d16023c001817d020a08a402f8d3f1b3e0ebc04491b50dce1e8c36d81e9018510fe008800319b2338c21e806d01220b6c65d843e82bf004400185a50006126c2b584e10ace100c15c80bb0022011c31d86430b5a08a4087850905b6160c2c2815f0b9a105c0f785cb1a69173600182290022011c02f8cc91a7e349c67d835323f516b620191270022017c6718ccf19b610f42d883cf23be101c666874103c609343bb87110465126e008800309361696049844700620f5c84791c489370ae420180bb0022011c00191270936043c16d8d71011243742b0c68b011e000c0be8105045200440108cc91946349c1a9916903d3038c06d81e889370044671843f8d42337a087c6930d16043a21ec011246110b60449168879b0044023800319ba338c5a7919487731a8486543af80be33241758d2686f70d748de43558372332465f83178b9632d2175c353028907a667d90d5190d06ae69f85b11a25061616a8d12821f023c861817d0046044c08780d682bf004400180e301b6039c67a8c7f21aa3372087c0f301fa069a039c01100061a2c66a8d2d011e44540be4021837206f4662822919bd004600880e701ca038c08781ab030a000c010801101ca036c073810f02be07a416e8b4f05d6359c6ac85cb00e646944fc42eb8006008400881e9030a0364345837f107235ba0f4c1850006008400880e501b6039c087815f01b2173463b8d67011a42d46ac85cb10a2035c03989f905f22fdc2f28bf08397345c6b38d570b622fc20c2c01101ca) (ReplayFast.packedGroup 6 0x112c5784037800631440018c5d090a3114031803688870d4c6608c630766052221ec42f04f610dc21f8d93087a347a21bc437163110fe2d88d7918f610f622585e715ed10de597843315e9027e0438cc91b2a07b42f48d810216027a218c68b0022024416d8299004a477c217829505360c5c04381b508620df607c80d6812f0df404b8d3a86fb3494321863b0a1a0de458c8b0b22c2328c6c043798d1614ec29e8d9f186645845978ae70b8e0df41bc869d0f5d10c689391210006314401b83cd8202035a0b2c68b0022024416d816505310ed60018c5d06ab1a8462b431780221a2c04882db053200948c085f6813f0f3c021844b01c2027c00a82eba1d21b3a0ccc6910d2611cc3458d071982318c2258b3d07662bc20b2c02f004a191431d82ea806f000c6228c53188630dc16a804308960384010d135013d00463458011057248c40da81b3109a356468b8d2d1ace32e488885cb1aae072c2d8816516d5004600890e30006191431d802106c20ae4918819906aa00dc6258d591a2e359c65c80f90b960d3418b43af8006312c201806d186201f4026804b225245d44d543178216018c0018c4b080601b43458ae91636058c618897d0ad644a4270814d0dce1e8c38790ab048e01f201bc6450c760d84008868b06fe00dc68e8cbf1b1a018c0f3810b06a62ba435085e71b1208dc2b5871109c21ddc374814c806f191431d836100220dfc0d580f9006e0bde1a482f684fb025c61586a1062d025e29d8d0706a6348a01bc37f0d1620ac4168ae315d210d429d827d0b9610dc0858d271b3e079c2b584e1016e053437386e50f461ee435987170dda00541418169006e025c14d817f0156321a1aac1990572191431d802106c20d546ac8d171aae359c65c85b10b9645721aac63b05720664918864500420d84345837f06aa347465f8d8d22a20d4c573435583320ae4918837f0c8a18ec010836100e606ac07c80670c761a2c32185670ad614242c2807b009a012c8949175069f0ec44ba42f7869632ca11ac68b06a632f4664827d0b5507be137807c8357000c3458c45187a361462e407386fe01cc29d81ef1b3d066615c92310c8a18ec01083610022000c6238d2d1a66344c65a8d3f00ce03e4031810b06a612140af920d0ad6138405b814d0dce1e8c3878199203633a406e8c6f009601f4816824719fe078c11841998ad613d42b38003188e019c34986911a6a16540708c6f011a32ec0cc901f08d90666025808d01f202bc05682f50332472a0afcd3f184e1a2c69881ab15ce2c64597814586fa0de429e869d19dd01ce34588e08043008415c923102be03e40a28021057248c411a91110806057c07c806900220bdc6ac8ced1862359c27485cb01ae44b403989ab030631da17bd111080648c487182f707720dfc88880f900d21a2c24285cb107a2d6441f853b02c2035c67b87c90dae030c06e807319050bde1bf9111080603e4034868b19f60d5c41c80d7225a01cc4c382f38306321a11ac15f01f205140af80f90d1608d46ac8d171aae359c17b85b10b960bca11ac0f900d21a2c1bf82351a3a35dc6c685b108ba20ec06b82f9010108d61bf86930d1607ac2b3856b09ee16540c28da30b962dac8b08d2483d70dfc0f585cb0d4216ba0f5c6931b3e14ec0f581850b2208d46ca43178692349a179cb6b02c644b44e142eb86b6054a15ad1eb02c108d6345837f0d422d4c2b98cfa83df172c2d741eb8d42368a0c2c26f0c2e17020afc0030d1631146258c5118ba0dfc2e58b59204644442d58c4e828b44b481e410d809640da041cd8301d633ca023c003188203ac629402180d200448718003188e34cc6898063004234fc2428083008e030c8809111203615ac6988d3509c20f3c0d580e1080e31bc3a0804b21261ddc81682470e22455c67f4047808e34ca041cd33004234fc2428d1300c6000c62380f900d200448718ce9008e030c06e8c6f011a035c039c04b01f201a4896807d05ea44c2023cd3f090a344c03186d90f721cfc88091110ad634c427083cf0356101a01fc05104de020a010c003188e03e403482df01ae006403d401180220b441678d1680230614696400584de3592001c01100061a2c0028cd5011e05f401891ad0022001402380211a2e478469685cb1ae6359a010c08b002200148d08cd50d16023c001817d0226326c861817f00e610c48cc8d4121a61b0c3e486cd004206ec0d68d6319da2dc486a8c7708960272010c073000a350400891a119aa1a2c047800302fa044c64d843121a61b043e386e30daa0b2c045810500be030c0a3848309c215ac6b14005800a414c0088003208200c41eb908f19ae104c66c40058022011c086800523c210f41148355021a00148f0843d0d16023c001817d020a00c403984310452004402391f902be017c01f909d1aee32fc699808921b601ac02f86d90f721b94010403f821a00148f0843d0d16023c001817d020a00c403984310452004402381e923f2057c02f808b007e030c241848508f2367c0f58d94807f004402391e104fa01ac02f86d90f721b9401f85cb004234c201fc6d90f721b94035805f1b02008686c8146800b057c08680730022000c3498691017600fc1148005037206bc0108cb7199232fc657901b21aa1874660847318c617fc881400580e604340af80bb007e)) (q (ReplayFast.packedGroup 6 0x5220e5c3bb002204361de8cea82131b6c06140738022025c0398408812f057c6a740738a760efc67b4015800600546244071802201cc04b8d1306fe01c40868d151a26347c34986910d160b042398c6d08960a845144097802201cc0388097021a04220ccc47922c904262b584e10ace16142a98d7f0d261a4434582c108e604241bf81991a9631fc1508a35145a10cc514419988f206646398c8101da02dc6318415228906661bf80f700ce1a2c2258a2905420a948c88d02821335fc6948c6f1a6a34dc06f84791a1e1054698409780c635fc0da809702920dfc0f3815f1b2211e407b80871a9e03b406186d70f921bac3898283053644c4395817f195204240b4414982be34e204bc6930d221a2c1608473012e0dfc0b281491a963644150853b14590596641815f8a7610220a4c68b089628a459e82a10a76353a04bc6450c761a2c6378d391a6a14ec2258b3d07660d6c5784071802201cc033913d00221a4c322863b0d2211cc0d180970ace15ac2ca84f706c201c204bc69105821a4c345859101760dfc04b853b130e2cf45a98a2d0132073c63440bb9a520efc67440739afe06d40438003188a314c6238c4900c603b423c837f03ce030c36b87c90dd61c4c141829b05420a7461b8c43011a0154039872b01e230ec055810902fe05a2039c003002b0efc620401180061a2c00880cd01aa03240d4801519aa336c61f8ccf0116018c16a822d2462338c8ef842f052a0a642428ccd18ca0a6c00e804300e6008407080dd19ba40fc6654073800630fc224844b19ba407417e84a8802b004406a80cd00061a2c0398c4b002a34b40b28298802b01cc05d8d670022345c6ac80031896005420180c901a2191431d85cb02920d8465c815f038643dc0cc804b03de35920ccc69318ee068c0c1834d12f906166ae8d590d261a4463b84730346112c0c1899282bf32e4618834d163505260018c4b019207040e48005075d051600e807c80e7004406a80cd0006191431d868b017605146288d1d00e60d8465f8353029234cc14c845d1b1505266c6868b06fe2ba42f38ae680e702ec0a28d8d00e600420a2c68b002203540668145053200cc00a80d10815051600881490386191431d815f06c202ec06480d1033242dc322863b06c21a4c0d1814506fe06142e591a2830b1a2c6938cfb190e33241a9818312e905163458d3f184e344c6378cb519d20d4c0c1897912ea05144be41498c8a18ec0af836101760054201801101aa03343458149053200cc80c83b4829335c41bf827d0291057e05d80150806004406480d5019a1a2c0e081c9076a44b40c2801d00960a640af41858192034403d415f8d1635c41bf815f18561a844c382f319f5057e345853b06ae33dc64185cb030626320a4c68b15d22b8c2e58356817708b400840718d261a443458473034602ec1bf803702920d4c68f8ce700e231b20a4c68b195e33040388c62817734d46748d1318de32d4225818306a625da04bc68b190633dc6c880718306112c4c040378d162ba4571843315b9005604380110352448415c9127017600dc6ac8d171ace355c38083cf0b62025c65c810b0292172c696807123be341402180150d5a1f2436b873d0186445c06e83d08293025c65c86450c760d8468b82b91ace355c2d8915c812f345c15c8d671aae16c434981430382485c676853b0396172c6968071085e060c0d189a8806f18ec00882b90c8a1a2c0a4803700220ae431d9121010e035406686930c8a1a2c0f68361012e070c11a815f04f6477c21782950532068c14d81e103d6061468d8cb319ce364c67e83cf0216060c02180dd002a0bac04d418580060d4c61e8185198d07ae00181eb188a061469241eb856a07ac0c29160856b1a2c5738b1902c625ea0f5c003189e30dc62085b1030625ea0afc19902be06140f58d24846b000c62e81851b45025e322863b03da0d8401b82b9076a061404b41ed806e18ec00882b90c8a07241da818506b634ec29d8d2306920de201bc63b00220ae4322868b006e052668e8d8d22a201cc1b08cbf06a6027e1d68ae680e70724872403780220ae405d863b224e448404381a90c8a1a2c01b836100e6070c04f8095085e05240af81eb1b26347c673837f0b9603ac15a8b5883d70d4c11a837f1969057e345815f03570dfc2e441998006311c1bf81aa8293449c043868b1a4e33246ca8d8119f647cc1a9810b01d62b9c2029168813f449c89086930d2211cc0d1809f0332347c6368ce7089605240c183b312ed0666348869308e6110c21f8436813f1a2c6938cc91b2a321c0f6835308960dfc56e40738c8a18ec01b836100220ae489080d5019a1a4c348868b00e644042178295053211cc0cc829b03c2027c1a5843c806f004415c80bb224e448404386450c7607040e483b503d644048ef835b1a7614ec6868d9119ee10bc01b8c8283db021c6ca81ed0bd233ec01bc44b01c2010c89b40118022024434582db05320094001803706fa30fa01bc68b0022024416d8299000600dc625816588ba359201bc087062e1a2c008809105b60a640128295053610bc8ef827b0c8a18ec0da8431080632ec1e6803702ca0d8422e844707723632223c6910c321a4c2398199088e126c1a98d24893710dc2f38b34888f349c1a9844688bb03e4012801d03dd111e6ca81ed06ae) (q (ReplayFast.packedGroup 6 0x44322863b04520d74002807f00e606fc86a86930d220bdc03e803680ff001441480050776043203ec47303d611d203cc6930d2240742394073811606fc861819302fe43541148003189230f48bb8c3718760b3403081b9008201cc04d86cd0f921b5c0cc80c318a6120c80d8c5680e7000c14d82a1070e311a002c01102ba001403c870904c601ca03cc00500d60044114808f0c8a18ec3458079037e05f4017837a80f300148f0806b002208a40ae86450c761a441ae81792362426c8de82c300e60074079807c80e700148f0800318a2311c03f85cb18b9005604781c707990016008822902ba023c00186350c8a18ec3458361000a06fc86a90c302fa064c017807900e600548d08c4b1a2e31dc64d8d2d04d2466c1a08d0523520d3405d407b8062006c1fe4015845205748d881bf21aa023c345817d005e01e400a801b004603f403d40bb866e282203cc68b21cd01ce3458011011e00140df817d0036008c07e82290c8a18ec1b0800300e601e462540738d16023c0df817d0036008c07e90d502ba46c4114807d002b000c3498691188a314461e8c4706a6172c62e88cd237210cc23988c6800b004400180151896001400180bb1895005600882290c8a18ec1b0801501f201cc81a40bb80e603e48674073809a023c349868b237501c61a58036808f013c816401582ba46c404780030d16314400a8c5d0b96311c16d8299005e423c0e38354802b0b7c00185f50c1a316a008c015233a005400891e1246201cc6704015802201c40238071002200540878d4123c234b46ac8003189601ac322863b0d2207841ae81451ace172c05d8d05057e0a7412a89d28177000c05d8c4a828b000c62580f700d60b940a2823c821f000c0e58c4a80e300440388161021e099c1dd8d5082c301c400a801123c201ac322863b021e07841ae8161077605b20f0d03d225242420b0c2e500d6191431d835d0485043e038800307763122038c011002a07848f0835100e2072c1bf82dd036a4784871806b00061a443458c5118ba12140af85cb0386406c5ac883f02c232ec3e48c4f0dae0f3c11a810f04ca186459f410f8006314c62e85cb090a03f416e830305360a1c38c87770e9a124c21d4071802a03f400891e100d6000c6238263218a00448f08c6f0006311c69980150d2618d43228691021e33fc19f8071009a44a40288c951a5e11d40c38337089a258a0f0c011002a01fc0e5c26305ba01ac038801d047d061601983fe821f098c05dc06b0d6101fe0018c5b00e70b748f6407184c603f487840478006312c1338d64802b00540238828802b011c0e58011008e0054039807f06fe01c407d806b00f5020e0f8822280ff478405d407383de0044023801523c201ac05d837f00e201fc899807280ff11e42428d9480e700448f0804701760dfc34986910d1611cc0398835107a10cc419407380224784023801500fe097c133824703de02ec1bf81b5021e438c6d18a0300e501fe0088047002a478405d837f00e201ac03f407380e6020c67580df18d1020e07480dd18e501ce06186d50f8e1b2c0398ceb1a0631cc0c18043054a026a039d153214d01c634986910d160134025912900a245d423a8987131a10cc4c04047802201ac00182dd008e312c1318073008e356400891e11a5a07bc6b385cb0006312c07c826319da01ac8628184808f004416e806b0006011c628826300e201ce11f801d203901c6038804700e6000c628801104c607bc6c691e11a6606d41a882dd21c6360c041847f0186078413e407380c2019465f80731aed09f607c826305ba1b5c3e48713240647620f0c06b03c1011e00891e121c607bc02380f904c60b740358145047d08d634591270186019441e85cb1b0107860f0823e845b0b741854047836a47841a880030d16317462384850b960dfc5ac883d02c21f2436b80c3008e08b400191e1188e0dfc2e5868b167d08b630b8c5a83df35cc00841ab8006316a038c01123c2438c0358003109a01c46258d591a5a33b46b1826301f2120c29d8d731ace0d442e5884f075e355c63e87490f921b5c06180dd218a31da038c07124261a841de8cfa80e31d54008c07100224672039c1c9222101c60018071189635640d581ef038601ca0f7c003189603dc31a86451ac614ec6b2902b220e341419f8c9b066e22da0f5c051202d06ae03880111051025e33687ae80e703dc033912b03ad01c6038801100e6025c0d583bb0d22406c30e86450c761a2c68a835b0692468c1d681ea806f0eb401b41ab8776354a0b2c53d0f5d025e03884650022025a0afc00306a901ce00881cb02be032406a80cd002201c43458073039206ac14c8165077633aa0f5c5e315d505961df81648357191431d83610d1605b41df8ce719d233ec6578353035505b60f491a282bf00440e5801100e20eec6bf800318923454675816d1aa6057c6a786df03d507b6031918e83d7018c0da808718e6037406186d90f721cfc2b584e1016e32dc888911a812f0eec04b41cb9a920efc679407182ce01c20b2c025003a000c03d8c4880e308b4008807102930eec6a44071802201c40e5901b029207ac0b281ed009640fa0f6d01b0006408c204416586fe00446bf81b5010e1a4434582c102ca0a8406f8a2d104e28d429d84351a46030c0f386dc83d7406c04b4149a036) (ReplayFast.packedGroup 6 0x18fc83647d58b421f4e2f4879a8803080482843f787ee007c20047cf887e1aec30347a18f42169431847c981ea02ba3e3c4e908851f0633a906c8f73155c2bc47b786360e4a3dac7250f0a168431584c28f670c6c1a147b186360d022e9c7cb08ba174a3d6c67906b91e8e25a83908f3b10fc3cbc4d90ba91e5625a83b48f27197434c478f8a1e16323c4c5e30ba51e1e1c786390d311e063bd85768eff155c2a1477789621dd63b787738eb613122b0c56108891da610c86fa8ecf11743e5475f8a3e1314261812307d2069c23b81cd091a15fa3aac6330d311d4e0ea81d301ad1d4609983428e9f1f2c189916307111d2618d83548e8f0c4c1c4474583e60a4a39fc13306891c4e3df879a80e71c4c039834d1e911cf625180d68e77166c2ea473782660ed239ac4b10a891ca6031874122461adc892800b04651c8e04680f101ad10de2da84d7086d1c868d5904107ae077a38fc72103661c7a390c7211d6e06ec77c4721837206d40de8eb88b0f03fc2c3471f836e06d476c471d83861c6607f80d68e2f152c0d34715809602b2389c0731da91c462ed84748e1f09ac8ff470d869642ca384c11f063605d201fc0f9007d1b1614e81e50d891b2e02d86ca84ff021c03182d5036a09fa383c54d21151c162a786988e070f841ef864c8e03152423646ff827a153c0d146fd896a0e3237dc31920a11be60e481528def0d3485946f3a1be431a376c01920690c0e16f83028dd70d241e946e78c2a1a622c3c58703b51b9630b84aa8dc7153434c416986fe06d40b446e18272050408a90508dbb03e481a403b807601d20e8c1d1013a453c37e46db87b60ff21c1c6bf07051b6618983828c23184434c446781ea067423380ac8daf00cc1fd46d58cb21a62369c4eb02991b362d790c68137474404d46cb89a60ff2362c2c921f60a12361c02f02360d0411346b589ee10f21edc3db07b21932359c075217610d2358c7d90d451abe29e8576809f013c81a46ad82aa1a7633c835a86b30d64320835e80430214010468f80c642a2343c0630df51a160269034816f0b5405b468380ca45f22f7c1ad0bdd18d6210904e80eb017c03a45a78ca6169a0b4c08702d108c60318230850b0224142416b810e05aa0b7c08702dd026e042809a8877022c21d440780ca101a11bc063046d08ce0318232829b01840a6414780c2051a0a5c061029510e60458438813b021404e433b8cae0cea263c655098d132e32a84ca8993195426444c58caa1312144c0890511130e32a84c28c630e7c7f745a98ca616a22d0c6530b41168e32985a28c1f1f043d945f58f821e4a2f5c7c10ecd17a63e087868b9b1f3c38e45c98f9e1bca2e3c7b90e0916be3e392148b5b1cec39a45ab8e761ca22d2c73b0e41158639d86f88a7b1e043bf45078f021dca27bc7810ed113a63c0875e89bf1e043a944dd8f021d1a26dc7810ded13663d6879c89af1eb43ca449b8f5a1d42249c7ad0e8911963d6878888bb1f6c3cb444d8fb61e3a223c7770e0d11163eb868e88871f54347443f8fa61a3a21ec7b70c6110de3da863087a7018c1e944358216018486b443181de012c867442f80d646f2206c54f20e9102e33a86848813024482f43ff81f612aa1e8c0ff205d02ce04680b2815f023405743438cba0d0a11ec06b04790f3e0498444848b01ac122424180d6090211fc06b047d090e03582428533024414c429181220a42149c09105250a56048829487730244806429781220a5a1c7c68b071d0ed632d84d882a701a40a9415980d205620adc06902b502060338080815b023405640ab811a02aa058c08d0161055e034815682ab01a40aa43af8cb6137a1c8c65b09b50e3632d84d6870f196c26e43418cba0d021a2c65d06890dee32c868286f3196434343578d160e421aac68b071905de047817682eb023c0ba417b811e05ea1a8c06d08190cfe21580048007000c8b843178cba412a17bc3dd20850bce07d902a85d7014481b42b980d63fca15ac00318b90a1e0018c568507000c62a427d8006314a134c00318a1098e0018c4e846b000c6264229800631220f7c003188d07a60018c4483c3000c62141cb800631020ccc003186d05f60018c3e82f3000c625416d8382058603490c082931eb438f4145809e40da087c5db08d904360da806306a6476a06fc0230062102a05dc58503b101fe0e1856a80fb03fc2544079869a42f2039c34906963b12038c003187a0d3462240378ab2295a008c7370e9d0016002801102923562008c01102ba191431d822906ba46c4047868b00fe06fc0be802f004600dc03891e11a5a172c6b382e5048901c6008807f037e435401b8c772186064c64d804102ba468403080051a82000c625868b011e05f4017817f0116345c1a6824f00e201cc6968387235209b46b240738596037c85582a10da501c601b80051a82093c008815d23420d340018c4b0d16023c03f81bf02fa006c86a86450c7608a41ae91b100f2278421989de806f01fc00881bf21aa191431d822906ba00143488073006e4784160807d017601c412f915306961a2c061c3ad143d01c60088229000a01fc0df90d50c8a18ec1ae807d00e61a2c047817d003601e403840bb802208a4002807f037e0574322863b06ba46c401b91e100e603dc345808f02fa008c0f482e501ad01f61dd8cb6806f)))) (q (q (ReplayFast.packedGroup 6 0x1d24a5c94b129a25441038958929b080c102896a929725244a68209129520c62a5883099e307c41224cef80ae02aa676c051206932f607c8cbc99d7426400f904299d315440d34ce78a9a0e1a0e8c4b10985010602081d08f9b1f342bf4ce58b061592671c1ad01d225f2670c18b0302391266fc3ef0a263eda66ecfbb083a3f4a66dc54f0f2907460c581d099b3103c6dd45ef86a617ba66bc2811fe933562f285b299a717941d88a2c8d7b1af433f4cd18c821432667cfbb083e3f5a666c41308323f1a664c419082e3f92661c2cf227132fe70284111bf520c62ec8698903f019c013904104d30cfc134480d9fa610847eb48098cba40523ffc2d51b351ff63fe8ef1030e39323fec18b030239023f7d0df21651fa62ed80a908ed1b963728db11b4a060c6d746e58dca36a40c38dc08dcb062c0c08da686bf08242d4402586d21fa200bc6e506be01b40358067002e00943ff85271012123c66187fd0a9a207c41887e91992203413187930fde08941038f2304a6373240fc81f06bd1ffe1af87ff103f0dec40f8cbe998b16642d047ff8ffe0d7c41887e904a63312418c5bb106133161af806d00d6009c00b8417083a0ff47a947ff86be01b40358067004e005c3ff88310b761fa440883fd101a0fbc6fa8dd3049e16c46ef860d1bf9330e4048831091e175c3fe4cbf80da019c7ed84171c2520c64048497102d1b96372835f00da019c6618e0f1047105c7ea4821895e130a372c35f198641b4034806d0a1619dc41084210dc9208641784151999207e06886750ad11b96036806900ce383c6de84e71c050d7e1af806d00d601a40338cc30a161b947078dbd1bb2380c1a684e720f620ba372c35f20da0d7c661806900da142c06386770d121b9440f85bb0956333c65f8830903f208440f8823080a3332372c0c700d6094c12d8f5f0dca3d02661c0d10f8215a2401c237217e0532357cfdb0b623faa1afc8110d5e1a04287806b00d2009c00b88030a4e20243ff86690aee1de47fe86a70d4617941af88170fea16ec3f4880d07fa08bc1f7834b1d85200e40886af01a201b403580670ad2333c2dd88031ebe37647ad86171e82096c66248038d5e20440688569199e16ec66886171006330c3f44cd180da019c7058fd104a63312667c0d3018e01b403584ab0bf23d7c7e885b11fcd32fe0358069197d3336036806b00d23b941a68f5a8d5f332c3fa88090a1e0ec483b86af0fc5332e33b837a99932044401c4051005331e2a88138998b10144104cc380da019c12782531bc1330663987808d6b19bc35a84ec997f3d7c1a68ee6997b09bc0404cbb83ea2cd417e829299730a6465bc321071d32d60f182d7046532ce2a7838c9963014484c4caf803e009c01680331ff20e42656c87506e22182655c0cb0bf505be29d816e995306cc085814c994b12ec651c3e50c99327e1678236993719748184c7b8ea631ea64bc43f09b2173a64ac7330a0e1502649c4d90ee1323e0aa8360991b22ec4368125120d322e035823f0056035a643c68b0d31320e25a86790c99320625b83fa98ff0fbc63ec59b0b4131ee2a5859098f30fb42d0484d8aae213431586290b9e42bc351484d8aae21346344c778cc219fa639c51d07de1ed225fc62b097e169a637c3a708a7026421f849b08a531b633c850298d7178c3eac59b0faa173a634c5570a7d31962ed80a90581318e02b80b298bb179c2da4c5b8b820dea62bc5e90f513156325905098a73b741a48ecc98a30d347a84c478caa0c546234437845e10da627ced9069a3d32626c5290f81312e7fe86a498930ecc4254c4787662fca622c3f10b4110f621e8c4389d2130a620c55108e530fe09181a4987b151c292879498773a0c0c18e1c986f0a9414e8e5c986b394c1508f269867166c2d14c3181260012617c4b1098930b614084331ed23b441a98f3c9857166c14084330ba91d862d587608dff02340148019011e1bfc0cf4c29887e1aec3004c2785020e242e884d90e61309621f8c2388ca1682610c7d90d492fce1cc81fc968308641614b3f967e2d025b8c4b10aae404a59fcb3f1d0a061c7244b4196823bb25b6c5570a812d6e77b8f07030639a25abc18b0302390a5aac4b116a71dcc3e84b4f8f8e130a5a0ce79031638f259fc1810306389259ec1871ca12cd617081f5047d2c6685d90b296170b740f8825d047d2bd602b80ae95e3179c35c87dd145907f6140838283f707ec0fe864c95d73fc428c85550eda1dec2bc4ae983e2098411f4ae78b0a15a2571c2d5037a449256ecadd0ade15d478a4add9f8a15cc7894a2d8cd21a92501ca031bc6094c7a14a03849e096c6ed49f987de412239bc54b0a4a12d439b49e18b36169a4efd1b30a8126a607f80f11c591b162e586c49327016409e498f823e42324bec06121dd25ee02e803492f3079415291c692ef032c2fb42c98592079414e828492c7071408c815a90a713d41a848518ba2213e13d8354909b141c3f1877109b2178c2e7830d8c4e1a8a182c30d01960c12425c2810bc63dca424c32106a920fe7fe86a2907b0e844c1483b86963b1a41cc5990b4520de2578511098920d62cc85e50b4616d4419c44d0f0520b62bc882b8a7a1f8a414c5470d31209e2a3838c8283044c0ba413b8282006c09d48158bc61a922e4c5c90ef51f6e26c87888faf) (ReplayFast.packedGroup 6 0x2c02296c39d23862f946e08d7089830a341458cb90982195c13d842b073a34d41b1836f13c513061b7836313c910de17e828d051609ec2158d4109820a34145827b071e32e4187857d0caa276c55c8ac9150212c42ce86690bce10da260c42b04f6350455d8ac50962155c6348cb90a0e2a0c3f18d2682cf00840b343738516035c0e08cd1071d059e6dd878680930d8c5824045839e41e2010d0410062007c09f83d707ca0f8c345905304f610ac224829b02ba0e2c0bb80c9035207140df857105660ac417e8dbd02ce14b432b802108ae1b9c8678cbb008a470c6a98c8c8043195c13d844908ee1a5432680490042351c4f740218092197c32b8031003e04fc13d839d1a6a00844fe83731805008601087791a650086260839d0c1a00844d389c10eea1cd2024c031003e04fc6b3804919aa1de46bb4049873a183466a8d770043049426081cf0b921bd470d8e891d1e3a4c7428e8301c20124032848705b200823bcc125039e3a42296c031003e04fc1eb83e507c6414c215877908ae185c2968aa51a9e2b123bccd7f08ee1a54326865f0f762bac4b3896512d21de44b947bb954a2aec5628ad90ef31cd426087758f7619fa0b3d0410062007c09f83d707ca0f8c829827b0856196436a864d08ae19d40b386190d021dd432b87791a8e2f9469a890697cb195c8e18bad173234ea3bcc657073a1de46b88d731a6a337448a477989823704644886f10d234fc8e147759a8222fc45d857d8b3617543cd857b8bd231fa2b8c15d051a1a2c6d882c50af615f432b8dbd2082007c13d842b044a1de41ce8d350ae212346b48d5917ca300c4d887350962148409287749ab30e7428e8d589b83130469d47798b761b5422b86208afb15ec0ae868b1b7a10ac2b8848d08ae1b546e08ba313362eb45e181cf0aae1dfc291857d0ed61de26e0cd77073a14742e48cd49adb155c1f78ea68af736f4820803102ee06fc0e2838b02ba0f5c1f283e30d16414c13d842b0af615c422b86d50a5b35fc296864d0c222bac4b3896912d6155c7e583ef12c92bae1d08aeb1a6a19e455c8ac11502155c0e783b11e1114b66bf86330a1a14b4575896912d6259428e83ef1ad92bae1d08d3515722b045678aad039e2baa6a0cd471a8115ee6de904107ae10ac5528abb12de2b1439a876d0ef615ea6dec49d0e4115ee0e7857b1b77115c2b8457b88ee12342bd4db188b615c26d7c59b0f2f1e5c3b847878d161e1a6d4c36f13fd369e06a81dc9b03360468e4d9f880a16ca6c4c3ad16d1174e69a8d890ba5366e1f7905897b326845ef8bd317b204942f284971d5d3666287906c8707263418983829b2b1ae46a64d938bc642526c8cd350ece305a6c7cd350ece2eda6c6cd350ece2f5a6c5c363166d36262f18acc9b0b049c5584d8389b21f84352474f8cae1d3c5a44d818c1e1e6a6bfc6510caa2aa26bec5e5145935ee0df80d69af30ba416247db9a6a10fc3ed8c009aef0dc46054d75958225a456286530b360e843ce4989872e0e944c44d738a26244a6b8c9b517fe2f4c09283ef0a263a926b5c1cf0f9935a61b88bb89acf0dc45e14d65872e0e944c64d638d7235763de8c768713111421f85ad09b20e224f7cd3513de0dcc5dc47d38fa6168a6acc5c91a65354e1ce8d349aa30fbc4f04d4f92de2b2c0e783ef1e2d35363de867e9a971c943cc84c30c5617526a4c3a112d5351e1ce8d45874225926a0caa1154a329e3298d3499430e844b746f5824a328437a84ca9943073c0c74c9d892e1f3a5cccc991a6a145c5cc4c998a2e2e6a2e4c125039e15fc2e4818e992307d41708298991304940e78e8c808b317c6448061008930e648785191201076e0df81da837b166c2ea879b0bd20fbc2d34045994e326464e8c91194230e40de804505aa121c06d80209a7f179c8374983872e0e944c14a89954225945448aa50ca6166c1cd879c9a773a3475585731d6134e64618d3786d622b269ac59b0f3934ce1b889c099ab0dc44e34add85c617da2b8c1670c3915be3c489708983143c2b8856f0aea2b742608e8e8ae333547e085711e210e262ea862d0b360e2454545118a3e144455a496187420e544b04d31951a0e6c4b747678ece1e22389cc770b361c4c2ea4cd589823ab42b88e8a8d870444361404181ba010261bc66919a901e61298078986b30dc61a4c278732309a571c06315c534be07d8684901b12344064ccf8736421a65dc2e1197533366668cce909b178c426416f836e05ba641c65b19052b9e0e18ae68e1f0404387470d83721c32341c2d30d0533f602e8cfc9a5b071c2b347e98aa21fa2694c2e50489349e1d890768b0f070c2c34d258d1605ec0188d23a0820012233c05308cd0ee617083b89a43175c8d54d1f80aa089a68ec59d0ba9346e32083549a330c841ad4d17840e168a68ac3330b45344e295906c9a230fb42d44d0f83e20902686c31b071d08c607a80b083c7078c1258230993f079c64f483d872a20f2685c371115d33861f889e0967b338459e8ef49a13151c1da4cdd991a24842ad8eb0999323f41f8890c901b105c66e4635901a383431a8e10901b33244064d07977e0fc45c74d058b52340e62b860299ff078c16a82308e2b03bc38a4cfd84d60ac467dc1f3044533de3308fff0d4510260fa840899eb0b541a4868699e703dc040494d81c6)) (q (ReplayFast.packedGroup 6 0xe5c4c383830b36262a1c1c4b1072e0e9434685d50f361e7c283853f0dea156c4c489850c6e136c4c886610c1e3374188850f18da25d21c0c5490da907366b28d30831f008413d842b0712063c0e683810cae34d43b38bb7137e193c5b343818cae09ec2158d350ece2fb20e6c021071209ec21581cd0702266c258898d0626195c4de83830f961dac29f869f0f5e16644e1438184f610ac1c044db8a5219d428143818702195c5a48aeb16c90e060b187470e66141c39a874e839b00841c4827b16b2195c3e59163075a1b620c7c65704f610ac0c78d35124207345a2899902c61d1c39884d91a3a2eca0e6c18f085609ec32b8d35124212c40e6898b062626ec2ce86691b010736215827b0cae34d4092864f096209ec2158b630b3a19a42f389f91a39063e13d842b124a0e045a4899b02c61d1c39984db0a0e1dfc5d68549093a16440e691c3031d0e06492827b07023354215864f233d0e06258865704f610ac1c085bb0c8e253c4de898d1386081c1f783130b3219a485c85a68c8f12c409286470c9f058c39a906b0e8d191e3238b6487030e0430d82db0add191e2dd89e716d6081c2cc83ef0b4e13242e9c4e90f150e26010827b08562a2432a87cb0ed6174c69a838915162ae40b1896a8ba72a3455d896f02c61cd22b7c299006641021c5c51f125d0ce6323863d0a050cbe0e2811902ed06261d88a82804f03fc2554021804e00841459053085617dc0c441bd874225ca0c4c27b065e1524146828b0d1618dc34c864f0c7218cc0c4838b0ade06f46c783a513321e242cd879b0bd234520dec6330c9e06f419c87670a4233442588cf70f110ce61d281250ba61e743b987d0837b18cc3278d91074a26bc4e084b10f12178c3cd8d9d0eb6156c4d185030a1e131419c81bc8adf09ec2b787771b1e0e944ce477784f61ddc4df89ad0cc2166c25885d50f361e7c307850706221cd44bf815d19711dde1d281251a6a174c5f684b1098a1d7426c8d1d181d174e28785150a0636322b7c9c9074a36421c5c90b0c6e15bc1c589bd0ba61c4e21b8c768ba7143c28a850313410e2e31b83a50ba60e2c3e545d39ac6143c28a8503179515be5fc89c709620e9409287d10f961d6c3b584c50a7e143c2ad850317c10e2e3b5877483130cbc31b838b0ba6351431b8777031225cc2b785e30cc213643f083b70d49062631b81890e261e243cf85070eeb2f4439a471395721c4c28785150a062aaa0c4cabf09621e243cd879f0eb6141c39a853f0312156c262877515691dde55e8971159a12c42cd85d50f361e7c3ad85070e6a14fc0c4855b098a2acc3bac50f0a050e2e56c8abb12de2a9433084b10716365433f87bd0e4a1db464e438b8a1e14542818ab0865f1de432b8c070eea195c1c587db074a26e44d889b7134a1e24330859b09621e6c197860e87170e2c3bb8c890a3e21346684cf78f3633763ad83350989334638989a6991321344d747778cae0e940928d910f3a1f4428f87738c561dca1c5c777071626fa3bbc657074a04946c88d350a3e1ddc5f64c078cae301c5d68bc31746266c1d287cb1ac61dac287851918d22e6c1b384ad18da2c12603c92f180e26ac15989c6980f195c1d28bd90a3e358a5eccadd17f11de65ec87791172301c644851f0e26213455c4cbb8baa1e6c3df8c76993b1cd40c484c49913213455f4c07957a2b345fbcdaf0de92f6656c8abb158a0acc5524bd182ba0e3a0c8c56103212ef62cc8c24973314743bbc7770de92bae1f7812509621f1c2644adda0221bd256bc30f071d27e63cd875b0bea132426284110b65278e64986f493b71e644e2c7a70c01265e24b8600932b156c5e847878cd217943514779953a2a9c4268a9e8eeb363c1d28995132d14b62cd8d168717195c2cd8d350baa0e943cf877513590dce1008d7883b7143c83d4045977a2f02013c0210cb21a2c34c854908be115c4fe90410062007c09f83d715ba09ec21580450ef20e7401382e903b630145ff8bad136a30241f785e5024a3aa20edc657193a0e2a013c42b04f62b748208031003e04fc02282c50402009a022c0450cae0e743ed86571a6a363c3b38bed181e26fc2ab85e7024a3ad2022cd751a82195456b83a10ba5009e8208031003e04fc56e90530ef20e740228363004e03240bb89db071e14b41908b04804f0e74022904107ae0f941f1842b03b6009a022cbff13f22eb2013c65720820f5c1f1802715ba414c13d809308560e2c1b9852d13362e644f180448a5b2f6428e85590a5a195c022452d93f226f21b9c6570cea0dcc281850f23861e1c57583c50bfe1f321c5cc1317822fdc4e28d6c83b71964345827b0716076c32686750d0214b25f2c39d1b1d2f462028fdc977b17945dd49c5938a04945e04aeb9d263ad42b98eae95af259c42689708673195c64683391a692a0616a807893fb0dec34486750a5d26564ca884d133927be2f185e7180d27962f185e71779278e2ab85591729276e1f180310cb21a2c33a850d194a0c840a947bb8bc6179c56947879d323a742078e9a8ef32b5c5688abb158a17942ab84971fcd1dd628386f5896231a2159c4b118d2147c1594695897a1932306c4b10e6a41a426145c98ab62f42260c5e719ed10de1f787b50f790ace330877482cf01741fe40218042059c1598dbd05fa130421b457186c6) (q (ReplayFast.packedGroup 6 0x1a2c80a409b813616ac4c48775235615242c6850f0caa0dc43ce84b1130e114449d498794e60fbc4bcc39d15f1255e4ab8451134d1e76532845117dd1dd64c4809b085646ac2a4849d0b1a143c32a8775143a2b3c1cf89bf0e9d1dd645b868b18ee1ef434c876d0c721dd20b3c3d702cd1cee3f186f48e6b2854561839f13391bd62f386690d451a6e2588af88c6f0fc43da445187462662159c9a50eba130a04dc09b08560acc31b84508c9f0e8c56e4637896219541ce8371180e166c3a78ca70f9609ec3b5853f0e6a1a6c5f24511874626da228c42b073a19541b88c070e9e179c5fa42b388a219541598a1d158e0e7c56e42b38962195433082b3158228542cd839f0f3a1f2c3d7827b0ed60c3c32744518caa2adc55f8a130a3e0e7c6b14377873e110a04dc57d08a2008414d837708560dc42888c0301362e1a288c29b0caa144431b86f50a0e0e74221463781362e12288c65517de2e341ce8b7081370e7404d44518042414c21583cf07c61cec5678a99157e2b1c258863708a209ec28789870a211cee45c851f12f2166c4c5873b178e2a424c5c51f0caa358a4bccab912f21cee37a85570a0e1f8c1db908488a30fc4261875d08ca126c26c8ce108a21cec100809504f60b0a316c7d10e4e17a419d862d0b4517b63b586f48b5712748d5457d82fe16ac2be89890d16262c2f69041006600c400f8227027e41041eb867d024a414c21589c3135a27e432a82090fa23a5c74a87270eb60cec3178411098927e60928a61173229aa4e1c381235526b654589ac8bdb049432a842b138629e460a8bf90bda12c43e88bd917261d6c60584c50a9227e24c5c17f0afa19542158abb13161f2c3b586f5158a0e044e18ad8931300848d5429385260d522d5cbf7235600844c483a5024a195434585ab0a9212742c6850f070215ec32a8b5517dd16ae1d281250caa10ac5f4874f0bce16ac2158a691732297a5f4c65508561f2c22e899317d22e645fe4c2594ca1bd45364c078caa300c56e8bee8b5708241f785aa97ef26241d289c2969f2d3c2fd49c98a922722327c64f07252f963d7815d061e0e4a5e3c3f11305262632a8989074215ea4c4c17f1a9210ac4bcc6550f9611744c98ac892eb09ec39d45ed874a26222d5c1250b562782106c9750f15026e1f886550e9e10fc69a85ed08ca126c6708451089e08344bc80e101352dae19088490cee10241ad4b658ab21a8a5b1c59d0bce367a5acc52317512d3e8f38620961303540eb496d932625b257cc655169d26ce2cd85a313661e0c22e899295d7195421f84651aa12a364dd884893a729e44f389d2951730544f38da895130d9c46a4a7d893a16424fcc49d0f1d279e33b899a938719544e149c9893a16324e1c5211ac526fe2f38ad4937b127430c49bb881234624dcc1cf117126de32a857b8af61f424c4c099131126be1b18af6935b0d8c59449a588ca31f24d1c0550165253e4a787d0812f0c4404b44df87e2195422187d11a6a137c2f48451054a33824c4c65507e226224d0c3e31945267621f84d91325266e2dd837a933308243b349938b3a179c2e745c78b363092107c5c7041d26362f48ce09317286c1d3865514362b2c54b83f10132262622184df08a1261602a80ac88bf117c55445ab8f161e342d584e9130a0cea4c3cd1b0a05261631784c8930716844bfd00b18ed25d627484ca92e71ed46ae49718bce1d3a4b0c36315f1253e2f48c788f8f1f1c26547db895e2d4a3c4c3f110411de62ac90788ebf3e947cd840f1f21117e1b18b0887130d8c58f402180421d7c22f82c105860bf41aa8327071208923afc0210ebd1dde0ae83568ee7155c8a547678b36450a3afc68b0d3218e41aa474f8b36325a3a3c1cf12551cce30e82fd0b851cc60498ff9071a0ed41eb812b00691b66335855b22951a7e291892a8c8f073c438457d873a32822b7c559178d0e2600f9040831f1e6c2f48c7c804300842a880a9031e0e242b7908d034a264c09e82c5003a0b6c14c456f806241021c4c0d50add0a2e2f38be8831f00840c7838906e20a2a1c4c57d0516195c13d842b17ca15f413d868b0aa21b542158647071217542cd8789182d191e34585510daa10ac5f7864717f515f614583710af91a3625d8034831f0084145827b031e1a341b885510d161b5432b842b0d3e354c5dc469f8d1610ac1c4873b0aa21b5449d468d873a195c13d842b1a6a24820c7c0210aa21a2c36a828b124a359c0548dbd031d193e0ae8734831f154434586d5015210ac2be818f1aed15f62a8868b0daa2512145c27b08560a2c45f864f0d1a1e641c487a7154215f4553468d8baa166c3c48acc8c9f2ae455e86478f1215f422e87a4871302a42a8842b0f3e141c39a815d071115f62f18c6b0c020fa424687e889b719b41d886a485170a34145827b085622fc26d8aa1153a166c2ea879b0f3e13642f485070fc215f454f849d0fd20fa463e457d8aae1dfc693815d197229f226dc5510d161b5421584db093a1fa42c683e90a1e352c3de8c770afa2b3a26dc5510d161b54054842b09b618dc0c788b88c6f2b3c5fb8ac689b7154434586d508562ae455f8ab70b36147c65d4389a08206941c1c031003e04f20e6c4ab01fe068a0c7c4b10aa21bd43b7876d0eb61dec3af4021a0a609ec2158021031e07344b08983074a) (ReplayFast.packedGroup 6 0x178c5b58a249bbf194c0c4815d0d1615444d8839f0d721f2c3ee876b1aca377c693892723a62dac58a4ddf8aae15645e64d65873e1f2c3b586b90fba1c9c6938d1f23a6150431486a30bc62dac5894d1f873e1ae43ee8911124a19ac2f186a2941335944ba863086af40448e943278ca6171a01bc557006d05261048148831306241c783210aa20c6c45d86ff064e0d5a0c4c38f06360c842a886ff064e06241abc35720ca102416d80cb01aa07740d18d1f1bbd1f6612282708e4f155c2ac891083130e3c18d86ff0642158c345855113623224393835720ca0b6c1718189076228246f08a848e4f0e3c18d86530fb232243458551136223042f186a90fba1e643938d849bc3178c1778f869bbf1b7c1388dda9b07360c6c24ddb86c60dbc43d4d858b3617423eccd8518861f623c6c5a50f19376610288789b9b0fbc0e84dc198ae181a6dec3ef0d35330624b8cc09b7712342374db181ee069a6d7c49718e627126d4c51d05670fbc25882b29b3b0d8c4654d9586c623326c8c363119129761cf8a5c9b1f324c2e74d8d8992174c63e498d931a1f426c0c65311e60fc463e84651ace10fa4bac201062d183621983f103a218343ae815d09b225d41c94ca787b60fea55ccab915562a446538d7f87e22ec26bcc36315f535de5658c4307e21a6a506c39d141935d632987669ae30fc40e88d6d8ba616a26b4c65507e233843c5846509d210fc26184af12d51ce635d87389acf0e7c44f411d823a055a6b2c27b0e912b162748ac49abb12ec3264d5982ba2db26a7cd4f0fa1354e258831b0a3e353c3b78b6d1aa305746864d4f8eb62b126a5c42b07d211b26a4c661073e41e46a3c3bd22952b1639a84c4956f1dac2a04a9f8a2e24024b5c39f14ad1cd60918340889f113c5628a9f156e10cc32a8734889f22dc2278aa5086625aa227c51d089d35161f5848f0a3a41cc0e84d419a66015c0d24d3f87d62be239dc5070e7534ee177860293db0dbc4f648518f4e1e943cc8ffd0d46189c4284d398bc619b43514d3587d6416265dc7c309ae16d265ccacf14192a3e5478cb9141d1e061b388cc889f12c41f5848f089e0744219872519761e0224dc4b108661474227c3eb091e130c227849b0eb934ce0d081a501e202ba0c2c01d030934c63148af896db12c45b64d21873e1f4268ec39d073e287268dcabb18861a6a68bc32706a93456499851d121d30e61b7889097ab2e6469c49f9819a27e25d8c4af15f12e5e5cb851d18712e5e5cb852117a92e5e5cb851b176133de047838e97ab144c5ea4cdd86ce225266accb702e233460aa83589977155c55d4cb9873e30fa506c39f1419329e1cf8a12994716742f085d099430c6c64ec1330681325e28b88b4991315642ab8aaa98870e7c50d4c3f886626ea4e5c39f1395301e45c851911692fde1c7835701220ca25f4c08f01220d5a37fc0c5019a077437f417382e60e3a5f2c51b12252f6653291d314b50ca6193832900692f1e047808d03492ece0ee81a297330dc41b188d8970f125c7fb45458f961dac8e98545123210cc4784b71a08211d25aac363119d2c6e3e5876b20012b761b388ce959f10cc4264ac38b3a179c4284ac18c5217442a0877784f61dda545c5e520b929a625a8527071928562f2860093f3035483249e386c62bf24ddc7cb0ed610fc26c877f18d2057431585d50e4f09ec1ab42ad909219e44dd41498cae1f4421f872702920cec1568095187d27361af8c571fed270e79a84eb1d7926fe2028c36936b0f5c1e7483f8f9619a42f28559107d26ce0a9850c9363175c36a49ad8bb2321a4d5c2f904e118663458618934f194c22849a587460824296456f8aae15ba4cec3b1024d186e16e861a93330ec458f499380a603cc0554021804246aa4b8c3711175259629185a30f1f402c33f474f8c5e026a30cc3211905008601085718cb6175c2a68c868a5b1f4404dc7270bd20cec04d85a688af19446b1409b87d2048c1c3402181360084552852d20820f8c1f284568a5b026c0108bc3013600841b88aa488af25b4024402192ca00848d585d70f1e19643ba809b1a8e41041f183e512da10ac22b85df0cae1d3c2b844578d16175c22b842b0a5a1862010d1ab0bae00824b2c09b0f1e46ac2eb86590eea25940108a0f074e2a845518653085625c2296c5bb0cae26644c9879b09b217a421f83a30a59266632b8bb308a2293a4c4c5e7132642bc516496d8cb21a2c19086770c9925ae4b58a9c8a5b293429689cc92d72a7c2ab896a8f1f25b404d878f073a262432b842b0e9e262e2f38bbe93130dc43c7498785fa0b124b6c09b1ad21e3e04d8aa1013625b42d58aa91afe10ac3c78aa292df0fb44c1478f8bce264c3a7879b1a8e1efc2a5878f211125b604d8a9f153a155c215896b954625a64c990af0de9259e1b18b1a92bb310c3c54957896225462578bce8c9f0e841cf89508137348404d457d87460824824409b8136255c34589c28137026c4ab86590afa10ac4c4864f0eea46aa327c655136a26ac4b7864f12b9255e04d894512970dc445f479d87de2be22f6c3f115f1026e04d857d0d1626244e186590d1646ac3ba85ed08af115c36a45ed88561e744b385ed169e18622f6c59b0caa16ec4a589b30b461e0c2f6895692cf25a44b389e312d91e7632a896b1362269c32789588eeb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c494499787e20834670498d8aae24a24b6c84908122a3433c8cd492d3178c69c90af0ba11d9e00b893a8c630fc442886310995171e4ba882c853f194c14f86b90f961d9c3d3845d0c060a746c242a3843a0d0a14fc29f0f4e1e143cc8c33054636120c7c18f1b090d5e32985c70b3629e41ab8bf88b8f171c1d18bd912d2289a2e3c7d10886171c28391d3163d25a62e3876e91e7005c48748518ca62632416c67f201630ca412c01712651f4e2eb87748f4b174c4f0477798961e9200bc777002e24aa3bbc777002e24ba3bbc0170eee005c18d86a98ca61aa23bbc8a10eee22e41048d748f2b194c8a14777874622e239ac52706f117361788d03186502562cd87dd0fc21e142e687990d76278415785cf012a1812354c8a1073e414410087668c4b171c3e84539812614e204dc4ad0135171e18886730c1d16962a9914a8a8b147466044958aae22da227c4dd0f150f9641686a6861b07cc1aa42a7a29230ca0b2c5511361052655e83a314c500866c290af0d51005e00b81490042059449082a70aae23dc1868acb14de195c35c87dd1a4e2ca4190835504f60f9460989e713fe080c176900887cb1e1c606430d8aae10cc61f89690cae2b22153c1651242103447b82a70caa241a153cc3f126d05961ce8a5d073e285c5208a6f081a126c5264021802e05242b1816512420a9c2b7830d07ca195c5658433159e361c0108acc87cb1ae461f87dd1a4e36ea186cb7f152619ac32b914b07622dac57942a7802e05242b18921063615bc47b82a70caa0c3464e8bb4861b1894219896918d2361c28383cf07c60f943f1896d1a4e2c9a153c01702920594490877711ed05961868149802e19f432981490a8a113c0b282a70d7210fc3ee84650aae349c2d28c3f128622fc24a8a2513a60fb410385a88b4b194c22285a50b8e2e4454b8a43135e0c844f3835513d209ec39a45c79132194c2e384510ca61e5454742a78fa628320b2c653054e155c3e98c3f0d7211143ee85a51a4e05945588b1317be0c841aa89e704f627dc52c873584121cd20b2c6530f961dac7f8816516d6166459747d38aae0e741cf8c43086625a450c473585da0aaa153c653141a1ae43ee85571a4e0a9c2cd89bb02ca28f43298a0d0d721f7469382a70dea114454a41658f961dac33591d302ca057456b444f913e005c2a287350ca60e7c21f8465089e2aec24ac2091a21113e00b8545092a0e7c39a844f0b8f194c2a78a6907d2171a227c653073e10fc232890319c208242274735970628fc4d38a908a8b194c00b87350a8a10342ab87d3104a10cc61f8969073e2292412cd4512151f4e44c88ef073e1e56258851d0f39137e21984de8a8b194c2ab85450eee0e7c453843312d222923bbc5570d7230fc3ee8d2716d623522a2c8f1113212cc1cf8d510a891cd649280170ca6125420688f306361cd41cf843f120611942008ce08e6b125400b840d1b022922318c12304020d0a24ac6530e4e12545b588cc8c4709841bd4495876219b46b3914a831301640414149802e05240c48495114e155c329839f0d7211143ee85a51a4e188c104863104f62b041aa46238aae0e7c35c87dd0f0e2b4224ace3d073a32e2153cb6b15ed062600b81490ca60a9c5098a61073a0622153c65305de0e7c1538b83092a1f3a153c653073e062635c87a70bc6265a0a4c653002e06242068d59054e052445342a78636194c1cf8e3d0fa21d6c47d890b09620fc439a84c88313005c0c482a7114e21342198898854f0c6c5e88d648313227c3938d1e8293155c18d8dde802f1a2c2a889b1029224e431181491242005c5658657073a378a00bc1490c46062437f88a30aa224842f18557002e0e7c15389070a4e29a43ca813107e60ca44288b868c4705240c4840d1242241c49b85e3054e0c361cf88a2854f155c32a86b90eee1f7418641498aa21a2c4d882a71286154434589b103120a9c49386230fa622a42cd85570ca60e7c1bb86b913761ddc28387dd0b962db4693815d071e0c3c190814915091f4e3458551136222a42ab86530d1615444d8839f0d7210fc3ee84650dea243453483e913c2082456946238aa21a2c4d882a711521a2c2a889b10312103418d82a7124e194c1bb850717da2432153c6530c460a9c2ab8dfd0fa6286c1ce8de08fa737f41538557002e188c0c485e31c7a0e744128daf0fa538f632986b90f961f743b5845d14111f4e2f18551073a1f4c5074dfd854e194c1cf86b90f961f743b5845d1412378e2ab8de18d721f743c3893c95830c8446a4a098aae166c2f18ac10d450a9e44f8189054e24941cf89b6854f24942a8890314d20fa41538b868c4728244538189081a35642ab8a090c460c6c6ef8a509413194c1cf84450b4a28226accd591492188c5304d598ca60e7c481843f08ca31fc4924bed9ab20e3a3bbc7cb0ed611745b687770ba11f4e2938a690f2a04c41f9832917d90a9e62b8c7c853f166c301829f054e1f4c6c24ddf8bc62fb642889968c47178c6d741898312057434585511362377c2b7862317da2f5c8e985070fc6349c5b58b2a8c47377c0c4815d0ade24846f08d650c4618942a085070fc6349c35185e31b772dac5944095812a0fa42158dba86af0e8c1ab4ddf8312057434585511362377c4548de1806e227c44e866b23a6141c3f18d270d46) (ReplayFast.packedGroup 6 0xddc48780951a3a36f44878abf17f6082417785e30a830fbc6824095812a0dde1598a64812b0254246839f1b7a2fec17785e318fe315c30240958ca602541bb84b10f350dde33c865d02e633dc00b854b0d1621545fd85e306ee27ec1a09051071e25b40cb8ca507b611ba04ac0170a960e7c6de839f13322c7c5fd866d0129141e1f789791a351006626801686ef08142e6414982920ddc20085070ece194c2a0860d0bda29e22a0ca4513be2e02283c9d3109d10063298b9f14aa0e7c3548ba686ef0ddc1c7815d0802242c1f781d10eae1dac28389af14b1141e259855b0a8110065e58a61134a2e8a1bbc0170a961a2c36a85dd06ee141c20085c70c1a28346de45c795360d8c57d89e706de27aa200c38f02ba12cc2ad876f16d6156c25986530801141e2838b9514ae2df455582091ad1141e00b854b0d161b542ee8507095e0fbc4bc88488a0f2a744f189e713d90dde1c7815d16d60ddc28389010c1a26bc51e45078ca6156c259876f0966156c200c5410a0e1f8c693896514410dde3298401172a295c4b58b7d06ee13a43184401920612bc3ce8a3f080235a20a4c1490b8d27de0b889f88c4b2adc3e545c7928a005c2e38625093a152c1c78171032a15ac2c8478d8f1a0aba2e3c6530f42171c53d89df17c5171e2f189f70cd6171a4fbc29f14b51e865328bfb0bc627dc55f820906aa09ec3d08d8493ef2f3c3358a6513a605cc00b854b012a2664204c38f06aa05c42048cd0812b178c17786a5080202524f4c66b0cda2c5a312c5d7093a1c8481d41498292189432989f709620e3c0ae89af13d229624fbca5113be2e6a4f4c55b0edd1896312814893bf0e7c35449af873e36f2312c2b30d16005c2a589b10ca626bc7fd86a91739171e2ad86250d4605743ee85c7072526be1c7815d0bc6189414f8a468c4b19ac2ad84b313be1a8a0a4c68b002e152c4d88b6b124a227c2cd8653135e1dc458e8bcd095e27a40a48625157927a61a0812307de36324d7cba50e9e2e824d2c4af0f3b0e7c3ce4969895e1e723b7c5410ede1d6c6e645ed97862e4c1cf85ec92cb15042838376909f2f3c6bf8b8490932ae454e4767896212cc5cf474f8bc20a7a2b7c49f01ad14462a783b4806f324c8004017802e24ac00b8511006e0c8418d856e8a23144415688250a23144401b80170add144664e85108a5b146448a45118a5a0ab401b80170a2215be4688367117514b60b9852d002e00dc288856f0ca2248445d836714462c3c1d1874e8a23005c01b89211aa6241a01bc767002f00dc2888849002e0c8454440178a22005c4a24849806e14443d7c31b117d144628880370642005c5cc8321063634da2a1c5cf1926150a288c0171156005c3298037061e0c6c2cd85110c96230c2a789a48d53156c3a7403790920ab43d7803715ba1aa2424c7af0d5200dc56e8825909210240b98cd48f5f00dc412479f82e60d541c7840902e2323a3a7c4b30886141c3a746a9806e24bc354803711711aa601b86a88f372b141bb479787e60e1a04dc033044500de04d8523006d1e0631785408eff0dac44a457182461e6a01bc037013615c445386530746358a2b8c0370136005c2b882ad173115c60b985710a5a33722b8c59b0cc215c23b8c5e3053d1d3e5e885408b8f09ec3cc8d848a5b21242048cd4806f026c29185c7112600dc04d86530aae352201bc037055a14b43c0809a8e7731dc3de878518fd00de04d85c7116e27a401b8a6117e20824260c5992112402c2d140378cc220b410480370982297a2b8c20912c914b62e388b68137171c00b8511135e026c15684b50a9e194c2ab852d071e05742b8820907461f4422185070e9e15022b8ca79144e166c427855712d229ec2b88a4508661e5c3bf452d871e05744278ad90b362a1c2ab896913ee2b6c3cf85710a0e2a64219877e86af2e64461409b935e14442a780170b8e194c04d8849196e10240ae8d190c7e155c1ab873b0a0e2f642a08209074618ac317852c8e771f8c22183a314f21bd453b43578aae2b6455a8ad50e76474a04dc9af0a22153c00b85c70ca60e3c0ae877106ae2f8458b8a5b0b360c44336820907461f4404d87ae8ee3155c55a91d30ee20d5426c827b13ef2b64543859b0baa25a421989f715b50d5e259835693ef15c454c474f8c561d3a3cdc3e9075d171e64e85110f36354c2e3892493d3146448849d3873e29924b6c215043a00d22e3c51f0b8d23ce1c7819306811e6e28886610ca21e6c5d18a510aae0e7c8a587cb07621dac6868b0502ba474c1568b9a8f37144429185c78cc2171a288c0171276005c2888a6d12da2b1c10483a318162bac479451192da005c47986530a22287453c859b13a618e41908a2714ca12c4307876f0f361f7c6128a09086629ec3e98a4493a7005c53c8a65071e05745b6877109b22b0c53b460f862219b4307451191e625b44e983210c720c3c00b89e90a2225124f4c0170ca62b64543859b0cda2afc25885570c1e1dbc3cd87df0a7e28242198adb0fa62a624e9c8f312da005c32989d315b22fe41d187cb0ed62fb24e9c511002e2afc1c7815d16da1dc426c8ac315a925b64b688249377175c23b496d93760c6c0b9896c9377005c4a2801711e60c6c32e89af0aae0c5c100838f02ba2db43b785070bd21f8c67088d91a7223fc3e98946935f)) (q (ReplayFast.packedGroup 6 0x283e0658da6941b06fc8464a0b80b604f225dc4bb07cd0346047908d01a200d23d0c6791ab91e7e3d083710f3d28265f98be085570a0415549ff872a282a4c4c433131127ee345884e8c3f32ac30f42a9818a03345d941478126051a14ec29d1eca39841528f28853b27ec14e82a91cb527ee72a82a11e49030e1d880c293f316742f38c26860732ac18149f783e60a5a4f5c1c50232054a40fc81f0346069c04789eb0226016c002814787ae00d2083c107028d27b62e5828493d700cc69149e9870e278e325834093bf03242b549d386321ab24a8c37f10f91ab635683588ecf1d9c4a88ba68ba311742e849c5876243d24d7c52317c926961d68b4c8d2b19e434a4999825200d24bcc31d063e00d2191c32312f1025e035809692f30c9401a496b8bf6187a4b3cdbf09d638124b2c2e5047d25865b985e716dd247e33c84bd064a1932276c4b30ab613b2095c54f1ff200d409583b491e702a462048a78a36232a42acc6d0cf2192c1ad4849875a2b82412c3bb077a3c02393c727123e156c48947af8a3a2a7a3d0cc3911851e7e1ba88788f3b23641b488908eff0dac1ba887a8ee30ec41d68aec8e23280c6ed887888bf19dc22f46a98a961b5208ac115022e193231cc66113d1117e192835a88a3154438842ad83ba067a0edc3ad1af906562ab8d44812f01a41ac40958092143c00b854b012e0c8404a85d7093a06542ca4095812e02540ed82ad08a2252a156c0490a1e025c0ed907b1289076e0248097012a0ab40ed84510d52146c1b88a1083b701242878097055a0c84329845f03b641ec31c46a98ee20dc428d8ab283b7025c3b8894703b6012222fc095012e11461908c9c812b012404a845108bd0256024845f012a1dfa22fc04908be025a31ccd1d0f421aa452d44018802242a22fc50f20f60ab42ea40978092143c00b854b012e175c24e87d30b2a18e40cac38f032a1c842394097812e117c650876e8eff148444d445f88be1dfc04b445f812e012404a84518a42242a04ac52101290d5e28d852112010ace6bc8a9a83a7148428d8a468293148428d8b9a812f0acc1ab80490a1e005c2a5868b0daa025c6cc854b0c7e19041da838d10921eba04bc149056601244538017189a166c329879d141e291c5108a49073a12cc04b4149802e152c34586d50092143c0a48c4d03a6005c2a5868b0daa313422f41d38c960e3423181d28293005c62682b30092052420081490ca611443cdc51311691006289891885670124650879b0802243c3cf8a7914f60acc513479f80921e6c200894500921e6c2008771128d1e6e2878507002e0c6c2a5838f0f36163a2eac5d5121d1e76289889c8bab144c48e4507863623ca0e9c595002e152c0e985038ad61632256cee11b6e105c76f41738a121be42814049809205cc2838371064234da024c04906e205ca024c5d502e6141c02484ad117e166c00b854b0f3a12d41c683e913051e7600b854b18ee1ef43c28c7d07d20e3431f879e8edf0dc469b45d5802e01242928825095b05cc33e850717a9102613d85d482e7141c0b984090c820c843b744098092196c00b879d0fa605cc2a5868b081230f425a8131071a12b433c8ca6895b141c34580490cb61e7400b87d3081230f4098854b02e612d41c683570cea329a204c0490cb6005c3ce87d302e6141c3298855095a34741ab88491a120e3c0ae8408895b005c0b98049095a212442ac0170a96163c4fb856a909f152c34c479d8f3a25143ce89470ee222aa424c193071d1e760b9873b002e152c34586d50bba05cc024838f0f3a30f453481930f5f118c2ca479d802e01242a5868b0daa05cc2ee845f871e117c3cdc1710ad512b63eb8d0888130c843ce84ad12522c6c47f41738f360c840b98049002e149420447a58cd619a45ee45d5885617523cecbf90d522f823cdc049002e14ac28383568edf41b41ab445f8a96117c0c9858e8e771904836471387aa410a319c59b0b9d183613b804f04e5141e650804888bf0ebc231858c871312bc4f9404980920e2418d83210c1a141a1c4c0490c1a242c22f838906e22aec6bb8a9687130e24024860d1216117c3e98633151a141a22fc8a70ca60e7c22f89248c1b012439d83890c1a0124318c3711165183644d839f0cba1f4c2cd8653087e119463c88ee8a0f0dac1b88a8287130124389838889bf25b4828445f8962353a1c4c90b0ca602545298d63076e364a04ac7711219012604a8049071218e43e983210636194c68e845f09be362c2cd860d0962141c04b8a268c1b29943188b8489bf347426f45078412171c1f8896087130254024838889bf2a6456c8a1d09be2afa1c4c3210636347422f85071b7a0e22283cad915b61dc450e4049802e313402442b38bc631fc8a484da80930acc190831b00921ebc4b384b10a0d01260248aa485670c8418d830f0c1a0acc6ca859b0ca62aac53f84af0ce642e463f460d86420c6c0a445ed8bc2367a0a4cd91116502560a48401128a17b404a814908021832318c20910a11836318860d135e29123b5c5dd0d3118c632989d314ca2e143e888510eb608243188abe8bdb0524200890e812b0524200809486ef1e144e24095921e025453c89af17f1025648780950bae1a2c40483771a3a36f22e3c7a503a10dde5328abf04120fbc4f0878308ba2b0c5fa4095921e) (q (ReplayFast.packedGroup 6 0x36941798e1d0296387c03181a9235e1adc0a58e1f1c4a0d240f146f78296387c0d486f6856338941588e1703821c3e1de8e1a886b0efc70d42b18296387c1a982d503520ac421a8e1b01c601e2158c14b1c3e1ba435b82530296387c1a98e33035203543ff8cff07a6039470e8e211c460ac43874c9d83f60a62363c4870906200c714414b82962ba43634c93819212aa5c2c0e901ca2c6670d82371b492ba61dd8e2492a3098471946c79c461ace1328e32886b07040df84351c2d052e0a581c11c360ef471242d983e208fa0a5ce17196e329c70b8c93035203546d2895101c60b64359814b209a1b1c03a803d1c662ba470e4951996a386c71281bf1c32324c0fb81f512a2388216cc2d91c6a38941df8ca885b336945c282d9007a327470e42d99926329c07181a905b201d40048b1885b3017c64981a901c60b6485246b39b4a324c06a8e2f09ca38c40e381c31c32386c71980e315d2329c359803d1c39324e6498247196f03240404c9381aa36947198ae9192532d606a823e92a30e4c4a84ca99c66465c7114b858912122c2428e291c622e14715470d8d82437c3864ca78696389264ece3301aa2ba216cc2d91c49324e12c8e1c991f105c7144c89a04231b620e8e2698d7099c7194c698696385a11bce3319e608dc7124c4f83c63872401d0531c5508de13783bb1c45003e0dc806106a6002c892916922f2003c11b400b8012002c4014c4b858e0b7470f8e2503ce0d4c621c237217e32a2167c1af1c4909360f282cf049a08ca620c4171c5913f66308c5f08f211ec23e8e2b1c5238c427e82f68e831384275874086fb01e470f406780ce0df261fc417083238b42c18e2e85a30224168912492f70f6c4bd4c3b881e33b4713474182b6385a1e5c0332089092612483cb0b621d0435b8cb4987332f47114c27882e103c6d282eb1c4d309620b8da4886b10d470c4c0b849209447198e1d1b4a302c1798e2c981738cc20b90551b49300e1e28e1a879716c41e58489080d2fee28086a11c612fde5fb8df9082e3efa5fbc40f082638225facd15172b14845ca4ba3a0a241f4572c059027107f61cc831503f913fe2ec82fd174513e61d883ad15c9027e1d8809e89e713e4279864c89fb13f427f81f88487090c678827897e315442364bed872a0e744574be591fe0dc44584be39a0e304217fc2fd05fe02025f0c3d707f92f7e1d08d6a94b32964627445387da114a5eec887039e21725ecc417081e37ea5e8cfa9077a3c725e7c01d00660ff25e3c1330a9e2f1a5a0c4af0a2a131259ec08d01222d02568cb3d15a115862b08cce979b05541ae453f8866363c29f471b8bb640522e8c3ad18410aae15582810ba21c6a5e5cc3b1ced2b367238eeb030e3a0a3fec7fd15991bb606286ec8f6f024404787b69767176436a478f8f1e31f25d3c47708e60fa42158c6a974b0b0c07980ac9747086415f4b9f874e1ae25ced00b0b4d2e6e45688c9024a218a5ccc431008e0b0222dc45b01ea12a25cac52312092e4685c85a096b32ee428e8c02902b14845ac45438866150a153c2a710292e1e17d82c494930ba452447058cb61c125c2c4f505ed2e0e329904685570e6415547b58f6a353236bc01d0dad2dfe02980b296fb0c7482846958d2a00d25b6c25904b637042d4497387d625ca032c05f00c201946dc4b6b8d2e068a58fc54b02ed285e34b82c08097012c50b4b1d9a460f5c0024b1b98fe14843c74b17987a151c2928b0580b60e3257dc821095e419a57bc54f070d2bce2f2866920b91c0624e870095db21d4575c36b10c52b86171829895bb15341d74adb8b761a2256cc6550d712b5e56b81870302392a56bce3f03163bba566cacd1c512b467178e8103063a32567ce7b03063a1a566ce89030639f2565c03d159520a632d88289597095c03a4ac99a4a05f2563c69908c61b9c08084a8958b03242544abf80362afa561c31507092b060e48158957f00c41fd432b806600c419583da957b3cec2e58f5094c70d345314abb81f6020255ccc8911712ade026813c8d1f03dc0ee42218442020c18c80590681003600680130d1d2ad60e7886895631b7c1384aab8222055a552c05d044d2a7e32990830c4e450a54ec13320f92a6e10086fa83a7074c4554a9989220fb454bc60118ae168254ac64120a12a4e1f7852115231e3c2d44a8f8bca340c41c4a89906a0d245414a8784560d6a542c4d70fc12a0e6be9149107129fe15c82729493166c23284d91492168a53cd1630709276e4ed85ce94df01740a34a6d80d22fdc08c80348da706ec36946e38e4a1d0a06dc5d70dc500e606d80390d6529a61b587f494cb0c4c1cb838494c70d2c7a34a6188263f0a52fc06d00d601a476e8ec10b623b4a52cc34b06923b2252bc7850f3220e4524cd85040209ec15f41bd873a06f241ac6691069193e33a8a4888a302a42284471873a193a237c4710d2e11ba083c1ad020d294632986b8949314a41bc4a4784324142521c31f0681290610085a8878f0e7c17783c6947f086418b4a3d839e15e21c5c38b1215289e2ab9076944b015c02d819e8bef03542fb42a9811e02341544a21811a024c23a4a1d999a384250dc14f208a142234ac3230d29286631f864102411fce1b887f2942f03bc0574825904a3dec1e28f069427148c40547a58cc21e92508c3ad1189) (ReplayFast.packedGroup 6 0x182c813400f9b4a02e405f80c100260054074800f05be0f3200ac02d012638ac24081e2802701ac1be400f9c363694711800f01d2004c39e85f8802703a42b3400f85ca387c2f78e24801703a401480230062004c70b80df1c52018470c800b0912121c240847b1c6a38c47158e2d079e406c6968e1b0ade0b9416f8e1f1c46389401f85ef1b49002e0308e190026385c1e98105004600a4074800b1c62019c007810901ae018c71689a9002a386c6718e2280c7003c084811b00ce004c70b83d3020a018c70d81ad12f9018e06f8c271c51003e03380631c3e037c71480131c2e0f4c05a8087001e38d205ac06700c6387c06f8e290026385c08280b501d62e147168e2302de0b7c16d814d1c6a388437485b10219021e03380631c3e004c70b83d3020a0b8c7128e2103720d4c216400f8b62003a033c00b1c62037c71480131c2e03a427084e71c5e0c9406f8e290026385c2738e2f09c2002c7188067035a2b9c70d40678026385c0318e1f069a004c70b83d3020a0424875406380c60b747118e25086a004c70b800b1c62037c714806709c2139c5738e2e80cf018c16e8e23170a004c70b8e2503720b847108089016d018e0318da5005e31ac11f406381be38a420b800b1c62046c06f8e290026385c011802901d238b438e8e1b01ae06b407d8da500c61384273828880c7037c71480131c2e0f4c082897d0116104c71584411c4d002e0058e1f005e021c71280df1c5204140098e1700c606ec27583d3021245a2005c1ed00ce388c06f8e29017638d42d881190026385c0dd84eb07a6041408d800b22d1046606f8e290026385c08282db1c4238941a981190da502ee05d81098062022c28040bb80ce388c16f811b0026385c0dd80df1c5213ac05bc3d3020a25f2033c06703923692033cb850026385c1e981bb00f10036394800d080d01867128061016e388a030c1091c6a018470f80131c2e06cc1e9802901d20b7c08d806700f2369205bc0bb170a018470f80131c2e037c7148023005203a409080b709c213ac71889df01ad048606f8e290026385c011802901d211ec06b8e2d01f626a46d285ef1c3502ee5c281091c6a018470f801302ba286470b80df1c5203a41718e251c420d4c05d848708f638c4716856b0ace12f48c2410980c2387c0098e170212388c5c28120821305a406f8e2900c2387c2d880131c2e03a416d8e211c4a079c6258353060e138427381091c6238bc192c0eb19ca38b20b4c11b0026385c0308e1f02430d34084c0df1c5212240b44061805e0184043cb851c460b74359823e80c3057409080131c2e018417082dd1c423894711834b0175018604380131c2e06cc1e9806102ba0484084904d01be38a4082802f01d2091411f83470d8e45a43698e2d09c2139c718828999ca38ba090c0df1c52004c0118029005e03a424484871c6a38c4172824501ae0c9409084bd13bd05a60098e170366021c1e9810521d502ee06f8e290026385c04381b3020a0f4c8b484e71c5e13ac718806123d243340b4817f077e02ec70d41ed80260d3470b41b584a6387a0b7c0131c2e00a407481011c4a35bc1a98e1e823342fc64f406398d2004e1e981050062046470c8087002606d41448e3505be0b8c1728e231c4a388470f8b8506fe018c3418e2903da38c48208e2b02de120c864468380260a2471a82df1c460b9470f824f1c4a0b8c71086eb00260a2471a82e51c3e018c08c8e1905be388c5c281b5010e0f4c0189179224a1204280428985121c2c0098ae91c460b7470f8e2505b6388406f8e2906921a0a144c1191c32004c5748e231c4a0b6c710837f05ba387c0f383d3006244ec14485cb0a0106d608c8e19036a38922d7c2531b49004e71285fb002514068208e2a83db140482141e3a08a38a208dc023005203a408d4013804600a407480130237036406b40139c6a046470c81b50b5e387c031808707a6046c8d791250d6e448c0f184e117f638a42d88407002607b20f1c5af1c3e018c08c8e19010e0f4c0da811b235e1adc01890431c5216c41a48cf503c6302c1298e1d1c46011c6d2411b823604642458489090a38c47148e2b20ae0bda37bc38f053116be2d78e291c4a1bdc71683bd184e386a37bce25004600a407487190e1d1b1e6358c248b5f16bc0a7803120850f4e1e982c7005e08fc3598e23059a38922d7c02f04890f4e70f82d585aa3892183c2d709d616c462142cb837245cc03080eb05a2388436080090b5e0b541668e1f1c461acc59a42b1807a09fe5858e1c846f018c0f3808901d6094c1a4827f07a638648bc8ae305a238c40dc8e17023247d40d4c4211c5d052e16989ec807f03ec01f8e2f0b0612ac71986170392388a01fce33029638a40e48e23007e06a20e4c237180506a62088e268297411400f901707aa389c7168853083638ba086c6b7193d03a60748da5021a38a40649035003e4112074c0e91c5a04346448e28801f003c71240eb81ce03ac58c410d81d238b461280e91c5a032461d40e99c660ac46d282371c36052c70f8c6118be06a471182cb01d204320d4c0c901aa09bc30b830709564014562410d8296387c0868e310d8e06a404380091c32071470b8e250dee0d4c627410d821a072470b410d838e3864712814b1c3e0d4c0868c4fa17e052c70f82b11b4a0bcc62741a98562)))) (q (q (ReplayFast.packedGroup 6 0xdbc45d411f823e05ea06dc65b01b515be330878e85a319a416845618cd62d9229dcbc70dfd14062a687968327175c380416f832605ba27ec4b5162d07160e290ac89f7355c8298004887b195421e44bd8cae183a244c54f0e61121e00d86c289071fcc40e435786ae1752240c77f0f3911f62a485948117022c5fb8419082a10446fb408b811611f420f841b1bfd11f67da84211be9022e0458fb688f7151c295858c88f30fc428f87b488ab0ba42468606889f113c7f64447880608ac42a44418ca61f3a21cc6750e6910d62ec8704880f101c00b442d905628f2203c5db0ee90f4e1f78afa879b198c84143c78bca0ac21c2c65516a50c1e1838d9a8707058c312437d87761eaa107c20f0d9d0dde2ed8c8686a7194c2cc894e864b12bc69f43078ba61682171c54914f90b862cc85b285af14844b9408b81163f3a16ac2b906a902160428c1d0bce307a042c5e30bca306a02fc08500be4422168c59d18b90abe1d38099200e0aba167c5990f0e0b365428c368597178c1bb8c7c85631ddc30040678bca019a155c7af1ae6241214dc54d071907e626981f885171424088817285131cec828427f8a561a2212bc3ad024d094605e859f20c6007409b424d8fba1cb43b68781070908de1cf839512a908ce1d3839b147108b632a87c683f3016c1c183fc83e30074017813883db032c58441e780b61b6a0f1c86f1212049445e41c98346014c0d041b98502328a0dac3f11b1906ce7f28fc7083a38420d6c1170d1906a61cd85608323044c0bb416f822606fc0bb416b8e06410a0b4c65d12f2348c326414d80660a5a0a5c02f0036088a090c78d0b45046e2a689b08233175c801410985162faa081c5d90436261a075c979068503a61fa8ce681bf0c6482887ad043e053c01a40d98bb60b12063c3d7208103062a38594817f0bbc1e387390c0502f6018801f026d02ee5e4855917cd02de31f864b06b902d620285b881172fdc20e8e008113319c0c840878bb2176c25440678b322a5a031c101095501861f4842b08a100fe1f48a40804714d41da4013873e2942008c21f026a0d0a007c0f5015500362ed88f2801717842ce82aa80130ec4508400788fa0384225853b02d61bc437780110da210e4003809c8003019c70b8ca7007e389400681011c5a002c70f800900ce385c05b8da50002030405e80d9056201d436082cb0fdd002e16a8000801302dc6d281b5000202dc6d28e25059a018c7114001801a0004004800f1351002600080b70026003408180091c56002c011400980ce385c05b848509060022009c001001a0404716800f801638a405b8da508fa004a005c0671c2e003405b847b0912121c71689a9001338d40078e308003003405b8da50002388c08080b51c59000600580b71b4a000412b8251011638740f88e1e8003003406c80b71b4a019c70b8e25037200043ff8e1e8003002c05b8da5000200f470e81f1001a032c4a8823c8003019c70b8e25037202dc6d2805f001a0364852800b1c4a019c70b80890002002471080611c3a07cc045870d010d022e00680cb016e36941238251047a387a043c00d01b202dc03a8da480c3389405b8da50012019c70b81b9001a03641a580de801738940438e1f017602fc713800b011238840fa808b1c5600340638a6f1c3a00241a380671c2e06e406c80b71b4a018471180dfa16642ec56540bf801a02dc6d280bf1c46040420e8e2c817f003405f89a9086902fe05b841d1b4902ee0338e17037202dc6d2834700c21aac7114061801a02dc0308da4816b10747138417204238a2043c06704560d62033c00d007e040471680b5016e36942108e2f09f6323a011d0531c51004e0338e30801b38941dd8e23001a004c70f82dd010d004e0098e2d1c46003403680b71b4a03a40118e1d0176388405f8e2b0126035c16f8e351c4a11fc11b40bf8046387405d8e21002638b405b8da508f208dc71240bb802638b47118e33016e369467e8c6c8047004c7168e23001a01b406f80b71b4a03a401186c121a209348db8e20804702dc6d280eb108d004e711800d00da037c71980b71b4a03a46308c5f0026185c71a91b7002a12ac71082d30176387c0f380bf048e09ac1198e1d21a200f4360894d1c36162c717841f004502fe0748e33001a02ec70f806d236e38840f38617002638d406f8305053602fc385913b0296200a05fc0b70232369205dc265017d003671980bb0c2e003470f82650459003671980bb0c2e38a405b8da5001a38ac08484131c4d042622a84a8801b38a405d8e330c2e02dc6d2800d01c6386c05b8da5083212ac2c58e2e801b022c05d80131c6a0b5c71484891c66185c06f80b71b4a002c0748109083212ac7178c3f0b1638c470d81b10d0e00341a387408233094c66140bb817638b2086c54707ed042605b85ae81bf02dc6d280df1c3e042471485b11c6a004c62041099c660424716861706a212ac62685bc821302dc6448da4820b111c36440df9c66099407480bf85ba322a05dce29016e309205cc1f9047d02de71981c9187102d600580e902a9021e7198265079608fa033c8530351018e12c827e80c32c2c70e803d01fa386c0808e2d00be036406582cf04b238cc03a826522e608fc59a84fd1c420b447124013802600fe5748e2280472b1c71340158952152425540139c66) (ReplayFast.packedGroup 6 0x2c0260ec4b709bd302e1d686c493970e744e5497d92fa0d52604c39d1181300e00b8a368a5b14b449545618bc61582529cbc114a6335c5a546eb896643e221ac6eb12350e6e1cd843482070ec446840a5814a040a5a9c24304ed28ce1cf839514652c465a28b01176a335c52645c98cc62c4205dc0bb0aae17224adc3a1073e256a02ac05516a505060a0834097f72fac10e82150ffd2fde5fb8343025e06b41454bf78c960c7c0b94beba0a20d1409789788fff25e43ff8340943f0e7c1ca8a1e93ff0e741cf89fe8e8b0c6c18b874506a92b96828834102962b9253fc4ff04320bf453f4b118cca199c5884985930a0afa5f3c5db0e0d2f7e4ef859087571e4c27f83ab00092f664bc8a63068128de1ca839f146d0cee1d2833a94630e541cf8a3097970b1436f827896cf311c5b34bc98a42241a5c4c7c916d52e1616f827696ef25cc1c642118a422432082c105042125962ad8afa80731c9c7388e0f1dd200e477e461b847e259430d4b6586ea21725a9c0ab227e187a50dc67914352d3e43781cf125926164c282c0947b156451e4b198942035a530ca61122925661cf83a112b12c5e43688f70132228a584cb091211215634588549613145448b4b05937a175c24e8b4e95d347246064ae78a32245a48fc3191746418c48f4ae386e222f2557c371155d15e61de857895b300cc00f8222817324dc490898911ed02de05b80b884431bec110835a959b03242b34acb819215a2563ca91006928be1cf8a2e94c704d45314ac3826e0ed211bc3a1046d26f62eb89bc952f1ffc83e468389fa1a0a548cb05076929f627e85250d070fec3414a6f9166145445a4a69822605ea531c12d0069298628a8906870712cc2ad838294bf0804069433b895e049419d84c4949308e410a8274948325b437d4167893a034c00681670fd128661d08ad894230c6c828821d141b0e3c3d88113027109364b9880282c70e6c1d98a270aae058c126460f8bae183a503c5250d0527b624e847c93c7175c404482f8502360a35fc5e3105d10d60b186bf21c10d862a48c9a83f707ec14b432f864210d41aa838f166a0cbc1b04089839e0264044403782c612cc01b49d5886a005a01bc037185526c634b82c485f70bd417d80d6902307040ac47519022069239ec54f02661d4439e8d0900ba320222ac4550fd11b7613a86dd04e526a60648af4933304cc4f1498785d61b7c38b473993061d4c06b80f50e2d02c607980b08243166404c8120804b009439c4695804a1a52102c02504091a36012868c81d7009407540df804a037a0d6c0250359260e0128c7a82d300940b4497b804a25ea0a3c025028d04ae012812a92f300944bc4323804a0c8a4b6c02512d90ca6012832889130094244497d804a46da391c0250e451d4e012875281af009406b4035804a00d24b9c0251ff1259e7518ea709d639ca4aec7990f2102561bb809492ab14bc83d4951804a2b1463d494f8bb61b5223cc3f108f2189c314895d0b41253631b8d4c91e7196408c48558cba0462423c5db01520b0a417c6bb1492180a40dca9b1ae910ce21987d487330e643c748178402048c3d944df804a137a3c4cc450ba61e22408ca0d034d20362eb81de90070fcc14d47ff804a04bc4cc4111822205522f6c4131ea916762ce85ec8feb16644c1475182661d4432583b48fe70e6c35547ef8502063a183c3ef0b320c1a3edc64b1a111f1e0998af689cf179c6c140d989ce3b62069c0a901b1025e3ae8599184501ae09989e315ed01a632a87da804b01ac0348359004a29a440d4025812e0092036c599095e19bc1f78b90804b01b43fa80d30b760092069c0d30fea17e440b83b1102201ac2f28c5114bd1ebe2cc84050b4220cc61b47a194c63b4a036c37b0cea204403687af0fe901b603687a11f3e101441747b5849e37223c9c5d90f251ebe03580690f570d2c1a48eca8f4301ac03486e98dd23d3a3cec5e10c011e5e2738ed68f1f194c5de478d87320e6c4af47818ec238345308fd28eef02147d947759e7e094c6ee476d87da2a423b0c80d17b238123a0c3a720911cf62a783ae8d8b3ecc7d185cb1ee1061e3628bca830306040c381831d15060600081811c9d1ce60478d7a8d8b2b340c581811c7503b607686c488ff11fc24584851fc10bc67e38fd7081e3f9212fc25f23250bb617682f114f51cd6329865517711a563d0869489cf139c27584e51f35139e7ce84e71f591cc634891e105811ca650382ef13a91c7612c894c838716540e1858c8e330804541470f86e22302386c4a30c391c2e20287fc8e03259c70946ff8b061292378c21906891bbe4f78c0887730ee41ad46eb8a2a24320ddcb7707de2e220d8c1b103763aea374c34d1db51b8e5398a7b150629da357c6af1ec11b4e4398125118107160e2819e840b192c25b84b912da1d42090c39f05da081409046d187e2083462244e389c6139476946cf88e633bc23646c98a26416437184228d6b166463c45558a2e12cc2aa86b48d8f19a42ab86a68d8722e428e88b28d8341c43dc46b7892e2f7a359cd0b11d91aae0b184b1192a2b0a1a7c3ad069d1a36109821b00691a1e4818125116d1a0e25a88268c8f3ff45164625911e0dbc460460f893a1882216c42d1a4d09961328c91057917be323892e8bab24c40e7887286771d8419d45af9112)) (q (ReplayFast.packedGroup 6 0xa9e3f783ef15fe2eb45d58671054d108e59d85a90f061e2c8b184dd0846125c52988d7128623ac62388a894cf2c845ae8bff1892299a535ca71163a2caa51dc3ed07de28ea4f7cbb507d62e2a3f7cc0107de2eba1ccc7ef14d630141cc8b5e8fdf27bc5a187ee963b2edc5b38c128d07149450383db0d0526465a387ac8f1b1a4c3488005163a31b2119c78d046626424e3c9c7166d310609c8113071d290e0b68a4302a5263e6208bf50505067e4c7819e991324e41f7890c99033e9420e8f90943b313c50e4c5f98be2dce5b98413083a3e6262fcf8f18bb379420b8f8a98971ff4372841315ae000462581831cf5312e74384131d1119b63368c4a836706cc62e841f0836383262ecdfb08423f0a629c14518a506a65e381330351310e57b827883ff0a540ff41cd992600c422d908d039930b62a7855107ed16ae17b85ab0f01036e06d83fa97f322ac4a288d911fe23b46168928832704640c9849d05ee098a5b9cde7081e37aa3a0c87512761d0445548fd98ba024c1eb8bd891eb23f4498849111e9271e60a89c716e6310c5fc44ad869a12b462f8c80990f24742ad8928990333646dc4c7d86a211641f34c438ca60e6a47ec48f092e23f2549c9af1885199e436887510c6219c3338a9298a7441c1a24abd80b60ff21a5cabd0696314c2e58ebe907720ec1a683491dad20ee41d8f4a98c32f0c1f58b928bdb17b46304969880224644858969126d31ee48c855b124923ee4858937124a35c447d4c6d88ee46aa04dc05d07ee0ff41b0809a98d700c400f813898d31b841a24c518cfa16f23bacc5104a61dd47b185cb1eb9319e12d825904a63c82630cdd71ba6103c6ea45ed8bda107420b8f528bdb17b47ac4c5f883a104c7714c5d80b601741a2427d84fa105c7374c519c0e37742e58e14989f333465f427d9fbe3f342e58f7484c709f411a840f04c518e631c8c4b8bc60ac2622c4d303530fcc0d44c439266145c48e40e981d2137a60cd18b23260d125edcfe91f0a17fc7f24ba98c920f9a2cec5e313ca179c2898bda837316744518935037223924aecb45050229320dcc95d03712d0e1f7820d18fd292e3358b6293830a0452a47f393822da459687f317dd1fbe5258ba90fde2d0a5e9cd75176e2ec45eb4b47a0a20d0402c903296372a0c5dd4afd95fa14742898bd295fb32645d64a3f87de35b46cd4a2f98860d12511c655087e11941f785a10c562be2402c51b1009287e8208192943315244e4849d12a7070c2b548a78a362452319c7850f3231f46a586328b3b24e42ce89348c070eec30147e98bc6179c59847a3893e16521d9c3b31af90c2e04680c5019e0c2c160476f8f0a1c94314c5a10c5613220a0c7090281147e515851f0b930e5451740eb842e03aa0d4c0e90681008e2e4802306d606a429088c883530dac011850f11a21fa4314886307421dbc0d488a7140d06a643183a10ca2233c0e783271aea0fa410087a3062e233409181a91189229e1f483268fd30dac45380228c5314443b7456f873a0e7c449403f807e1cfa011c0230efd11e64868a1910e5115604086df231636c21e6c7e9028e0032011c36b00462352024c45501a5008e1b5856f0046194402489532101012684488d280470dac2b780230ede11e41e6873706360124511839f0c5115be3b7836b0cc228fc4628395210511e61b58479002e0f3650f83cc88f315bc1b5876f147e232405388d1119e11e446343cd879a234a3e3caff16061b1c57e456f86d61dbc3e383e90ade2342584cc1319a63032369c6d312191e7624b879c94530e541cf8a288f7f293c66b8b468047008c2e4c36b11a9008e3b785c90cfe1f0c26b87bd0f0a1efc1b580230ca22c245d188c918fe34845114b098b922c2458d88c8974708642ec82fd15612bde16e82448def1bdc1c94aeb8cba213a4a9c3a1073e254a3e3c2050f8d26e64dc886080471dbc1b58aeb0b9219fc3e184d70f7a1e1433e8651040a04cc57b83e911aa31f4584802314460e7c35c495181aa2542558c2bf058a0ae455840238a9e081409983ab00452bae2e4867f0f7a2bac32883a10d712c9e60c82ef14e90eae2ec821905fa0b142a38829000a0eac8a64b0996562c9c594859d161d1d1e3a3886c93ab410c1ef838c81d3192c074480d8d16275223cc51f08f102562a880948e3b1274406403d807a1c72102cbc70409207e349881e8e6b194439a4501896e14020dbc3191745001e0db800694db2c244a0484797d229b22cec66f0b391026423840908a1310e02d86e0988304cc66d4c3f873e0e5444b4a2b873e0e545154999873e2932288c1331332144251ac39f072a28d261dc39f0742217a61cc8dd0a2a237a615c3a1072a21925a4c39516912d2e1ca8b4a970f146c48c498187420e544c042c38bb220a2051c5db01462e1a14ccf9f1be2104c7ca426580a601341328270814f176c10c86f1148e0c7417a86e1014e0b1414c82c285eb211c069829985ea0a62613cfbf1f0217fc7e44c238ea6068259dc3ef07da23ba25cc64b097212dc4b6834285470fbc1f68b3a83cf19740f382a30db500fe01f806a94a7294c5834979978e2fec1f9806a81d30c7453180e912f118a684186290cce308a612c6510fa217a435c87bd0cfe189c3338c25119231144634c258cce2342611d051068208040918a9f070a) (q (ReplayFast.packedGroup 6 0x2cc148c341022b0c3c23640b3822a029c05982910b762c12148c0a7022a3134287803704cb08dc4b48199122a06e449c41fd80120a62059c115014e313411b850f006e060c0598053032606663298a2312022374481838310cd02ce09182370dc202cc10081930ca62e0c3ca8443107218ac27484c51211064e58b891510da23944908c750705060e27c809f170605b62cc85a10d6a0fbc15183a915dd045601b81230a1e008c4a2890f168624ea074c0091e1639ac77d81830ccd00de0538037148e086437883ab063a04d4074828915fd03a6053852b0a4a008c615893b10ea23b448e8653070624a201bc0a7022a00dc3ed8340806f04540538547025a04d40fe838d01d20fec36b83d7032600140b680370daa2b6c2ee416d83da0a440b68c4d048a008c5fc4193814e151c08a812d03fa0e3409a80e90326066456d8036833302cc0cc80370bba1b520fec64b1839064e0968115014e151c6268a0707d203a42ca8023091a24ec455887511fe194c63741699be23e7c20c8fae81d30fcc0744115814e151c287852b022a0d144f4820107d205a201bc023006d05a611b84570e810456053852b0a4a134c08a858b0e56008c3b8802318be0bdc2378036822b134c053852b0a4a151c08a80a70cba008c43a88ab046e064c0b1848d127623fc329845282c72ce44298590822b029c29284d3099a04b42958237022a080419e896d02c6123401189c7128e18e46ba84f882c7197459c83dd07c2001433d864c822b029c2958b2a814f029c3db87f910161fec3f38163100d02fe046808f00122cfc3f340a7817e1bc410c81150dc2291c18d8ba3014e12940ec8baf04ca0ba40048c2b11ea3c146ad87cf0ba9045605f8a470c8a0864325831b0c822eb45d186f1026a04548368b1c822b02fc3788a47026a191410c864b063619045d68ba309a6045429381690ac61c9c0048fa71f2610746f7416984322e8c25280630bb62ac208aca47063a086457f40bf817e284405f8169022a0d0418781fd15b611b20fec641180104560ec81150fde013469780f90dc209b40fe8adb17ea20920fec02312ee27f45fa8bdb113d0456011811515b600240fe41158046076432e800903fa05e42f98289043a04e483181150cea0aac7838fb10bde178c2ea41fd97ea22ac47688d9128a357c0fe4169817e05a41a28341043a08045d5850f046e076408f84a1015644fc4bb80f500121104268ca231aea242a250c1d90012217c59f886710e22194623886288831d1c59b8a6a82d302fc29b8169009a2d6c3704169817e07c429785370cea110410e8139035a00c4831816888832eac0f88297145e1b840298441178a018c62184aa88832eac252800911ea3cbc7338f6b1f1e2c5c1528a3a839707c45a38161067a046e06a80c90fb102fe22080bf02362b6c01181ca823702fc08d8341061e19044cd846d8046002445588ed127625143298bf2823715a410e80bf09a6134408d9187016602ac2eb84a1176e11b208dc4d30ad2085410e8bd912e602fc0ec84f31a5e066427385350236266c31e88a186a22282273c0230816072e00488ab11da24ec4a289410502139a0ccc1791592072c0cc8183069d13ce2b48215043a2f6405f84f30fde011c136861e89e7134c19e865d16720f741f0800509e60d422b4c0bf00464144320899b0ad21fbc36f80f90ee222ac49d8945128230d4273c66909cd15a6828864113360d14269831d0c8a134409a865d0ad2264c11b8023137623fc49d8353128115a630886e704f102fe05f844186361ec43a2812d01aa21ca05fc0bf159609b41008b4e817f2b2c10a821d17b2110410a821d12e6002460080bf0cea2d9c1f9856896cf0a6c2b4c5630e4e12945b344419596085410e8bd9006211045658215043a2f644b9865d09a613442b4863b0c7a02fc29386990bba31f4602456989a62b2c19e8215043a2f6410082370cba02fc2938c6d02f21c0c59c8c930ad21c9c6f78f9308263e72636c4f9013e31262cc8794959741443208acb180341b405fc009004625144558875128e24cc2f181cf017d2b2e8288345026a30043f786df0c8a1974325864103f603e418e80cb048a1b742de85271596002442f8727186a3dba4c9c9930156310e1388c1381960912600c34520a2134c18e8135180209c457f82450a4e032c2558c0586a22ce2600c4d3063a04d40318b3915fe149c1a84bff990237b25e2c46f176f414c59c4baf894a002447a8fa8975b19743f786df01f2032c3384bab8a5e14dc33a899a851719d41454ba18b7627f239dc73b06812d6e13689fc95db2d6c576469f8d3e24ea5c5c93b06d623425b3c8f51f4d2d7e06a80c9061121ce0bb838e8a0327ac1c744418a0202cc004823703b205ec42f8b3f10e621b447a82ef08812d3e0ec80091e1617543a38a83169d2d766f684131f352ce60048c5e8fb30c243ec4b379dfe3c342ff8f04965704d48288b1d863a2bfe2de8c430db929c66198839183500de4a28875123a24a4476893b11fe00dc455495792ae0e12450d1ab07cd1fce3f98bb88d57307c6ba8c16846708cc43a8c871252236448786ab11d90f1e33483c68f8f1f1c5d58a271741227e53d8c1f16ea2ce46238bc490bf225442f88971142058c44f47ef809e40d402683448ce3327415e45098e06142226ec537131d) (ReplayFast.packedGroup 6 0x66c0ce816d146229ac533843f092e124c01e806f084d05b60b68f8f1f260e642b98f0282db0fbc15183ed14762fcc5bc414196061efc1b5404b806e012c00281410cba112a0a0c22d009602cc01b806b053a0d04091814102da0de431f863d07cd05b6252850f02da06620a0c023010a1dc439a829d1f2e291c8288be3113e1c640a0422d8096001401b865d045a112e61683f702661bc43b5422d894a012c14e9051045a09b4045429d8c962ea2116c0370b7a1a04287806b094a012c018822d18be09b462a82a0845b08b40b684bb024619241a0404b806e0f5c03583e30066012c14e8a47043219141c1c641175a09da14ec4a503060662025c3e30096291c10c86450c822eb425283d71671012e2528383006e0f5c03583e300660a5c225804b18be09b414584e6809700dc03580c3011609bc136804b05160a72225c383094a00dc1eb806b07c600c434081830542317a1c1c3d70166008c3b884a5010a3e847d5840f1f2d060e061839f03050a2e1a2828b055505b627c82b1013e0fbc106816c85431fbc29780c9159a26ca116c4f905622124183809e816700dc05981c7000a08b40599045006e02cc0e3803307aa34a403585f30542266c2dd8641068232ac2fd868517090a860198ae109fe008c3b8803315c20f5400f81cb1f1a3d9c65585fb094e02bc16f8f8f1cc63de422582a11489071e04983dd17f502ce01b80b3038e0014116c9e30be505ce5b48b2d14e605cc5dc4205887e08b457c8465097d071e05980370be6071c0b2863b1335071e01b80b301262fec01183d700d61dc42f985d70a6e2fd46b08808816700dc05985f3038b2b6c4cd8641068204cc5d540b3806e02cc2888bf507ee13ca0a9c83b017d02ce01b80b317f6054c10c873f0a6d054e00f8031006e14dc29a813300d6153c102834102a634cc320850d1956071c57a81dd034d054e1c1815313520712282ca2b146a265c51442918ca60a42279c4e7094a129c30580fb1439139e04582f118a609bc41241999f5206647cf44d1902a2d62266c7e9165d12b6177854089430e844af42f185e212847e184151f75128620d84111fa5121e25685ec88f30bbc547446d9be23ea420b8f9e88cf37bc7ce84171f4d114e6f98f97083a3eaa220cf0d078a3df2200cba5057d0f862de87768397064c0e58bb88757008c3b8814086d72c6c5e043619aea41243ca83ef0b322eea18acb69182e076c60842b1875a0ec456f42918caa34ac4ae8bb484ef09e457b827484cb16846648d7d0f8e1b440dd414196d22cb460a8315028108467c882111ed908ce0c982319072278460d421198c2064c4ae81cb87d60fbc5c6419387da0fbc5bd4173988e30520b1cb511412296a0a0cb6917e629ca082c1cb14a900f67828f2f1cce3dac6f5803d00860a9408240e9914a22a454188a28183194c31585990d720e143ee87c6814f03545af8b5280ef16644a04037806e1fbc36f8c53019201dc0a080a718d209b40c9868901d1029e053803718a61fbc07d80c1028300dc3f7807702c631a410c80370fde032403b8163032631a412f826d040203ec36f80f918a6029c0b98141189a0dec1a88641068231ac365861f001202fc3d08bd10333103c7ca4141832603a60a08c69040203a20c9c31b141905ce243815282c700dc3f780fb014e314c292854717bd02fe46b88d31506234201bc03706361ec418b821d188200dc3d8812d0636291c05f8872822b0b5413b40bf81aa1d1201bc0a7006e006401480c5019a075c05f81390a8e04542958c4d02c315ac2c74115806e02ce3fc836b103900de053865d006e02cc08a8a4704321bc45d1864b0c8a190418f8a2f051231ac0b0800902c60d5c822817282c72ffc7c88ded08262e2c7cd8b3b2086176c1b0416185121b84029865d13d60e0c0b086f901aa164c338848d05d200246158aed0e6a058c3e7894682c71f3c1084115816604541a0864120da0a4408ac03718d602cc0538abd022a313456d82890402058c0c981ed0bf2002413284010b3a3e5c20f8df283271234836865f189a08dc00481990a92119c0c981b9967641220ccc58f0aa61a9c3ee87e108f21aec1588ff70bca22920b1cc6b20862af4045411f8b4a163208ac03718d602cc0b181150706161c0cc80230ee208ca08ac163006e31ac05980a7023e27b41188d23022a00241d5858114d206e457643ab8cba18441d4d0451439045601b8115168d072e5e18bf31699047e0b1803718d602cc05381cb075215242c081b9023d0ea605980370012029c39a82370b1e008c4a285530fe615ec4874361a04a14120dcc3570333411428541638166022c01b8c6b208902ce01b80b30de2048c52386450a1e029c0b18c4d06c206e46158199017224d20dcc4f9013e060c2cc883d0da226020b1ca470c8a029c1b0850f023f30ac08f8c251275047e6158c251446243a059c50f006e029c08f858b01660d141a082010c82058c626899b06a22ce41f4823712d213445e981b912290e0e0e08a4285ef008c3b841638402143c0118945121e24ec49483ef0b8d047e11b850f006e029c05983450682080410a821d0c8a0c7c01a82f7189a00241c181630a92047c1f486d5209211ac59f886c82c7313400486490c8a192c11b850f0706152436a8c7d02c50e0e4d1811f03262cfc511886685ef))))) (q (q (q (ReplayFast.packedGroup 6 0xa72003c03b015e313401880370a96091c050806d148e00240bc86a90bba01cc344837b014e18fc31e908d20c2017c1a8800680bf118c63e4007806242342ee8033052e055c01685f302fe1e041eb846b16d6161406b82c70e3e3ecc233848b18f6001c02f827c80e700ec0578c4d06a2197401b803b015e01b42a58c4d0142291c0999051040200240bc86a90bba09ac01982970be6098417380b3052200c40ab80e9017e01cc836863f0c7a197c1f3839f08c6047a039d05104c201cc2a58c4d014205e409985f30d02079c62f858314b231ec1a5834d1d9e172c76e40b3805a152c4d084590ea61a042ca406d807600dc2a580af189a0284099803102ae00cc2f9817f048e19141878641067a1aa4836850f0166030408d908d20c21f6416383510ad61c7c03680b907d20f5c23584630186119c0b6804508fe001c34d805f122239942758e36817319243258c7d18bd001e6f48db51b8637ac6d5810b000d01b615884f9013e212432a806c816700ec05780370c92192c626813307ee2282057c5f300461dc41f040a18fde314c6978bde813b20644098a83101d01d62c58b8880df02bc064908c80d709dc36e8c130fdd018e4a3893b121e12b4455403b806e00ec18d8a47002d012e4cc8c2f14b900ee01b803b17f6006405982a90d2e008c59e85510a76024c01583f90096018c5d0818300dd018e01b803b17f614ec15485510d2e2cf404880190166008c02580c5094e0fe40678093005616ec0c18309208a09140dc87ef16e5012e42d88571086216424d8844807f0e5451c403b809600ec53f803700760714059804b00461dc4016806307d20f6401f873502e601d47d9403f985a0fa409983b5188a0d046a0830f02ba00fc7d9406380660a5c011806b17421dc40b980e1013a0392025c03b016600dc32e85bb00962e8c01180b90aa2175c03183e903520f5c1ea873502e600143088473014233b4061807592c2039403a8a771836311c5994063807602e42eb80370aa200cc5d180b3052e008c02585bb0cba01ac0b980e101ca0fbc6aa861117e20f747c58c5f00c616c41338f4481cb262c5e140e19f2e3dcc1f78140817300dc01d8ba30166008c02585bb0cba02e41f483d707aa0fdc616800502661cfc30883411a8209b4187815d018600fe01f8c110bce305201fc961007e018c3c18a790bce28d2061cfa11f56105c6f940b9804601ac39a817303263e5c0318075998a179c2328a35087d018e51983271835012e2dd82f6807b10dc844403b806602cc01b803d004603040a6803b00c60fa40d483d507b202e414883e11f6605b435c87dd009601d2031c0b3007a00dc01d80c300c501d603a8a6a80c700cc060806b029a0a440708a3114d6299c03186b9092e14743d387dd0f9a01d41e2860481c301ac7d98045013b0fbc7ca40438b3216cc41985a2807700f401b8033016603040a68109007606a414880e5016600f401b8033018200ec2de83d907aa06a41f481090086012e0b680452092288c100850f0515010e1f48033018205347b98043040216a43c287a708ca09b46f983d51f420a4420b86010095010e1eb8005089205fc19682471e660794404846b08c639b47d580e100860274152820e82832f0c4e08b4c807700dc0358109007a00cc05980c1029a0a4401d80e5946229ac533843f0d721aec3ee84970c0201d62f18b091651018e5a28bb51096293201dc141006e071c059803d006603042de806b0212053422483c902a63e5c7b38f8d02da01142e582d3090a10ec3a5874d22e647dc01d8afd144500ee20184fb0cba091c33a870300c609ac136833d1ef2379474f80e50075018e1238f2b03ca0b241428f79041609bc0318de51f1e039c03a415382120504059803d006e01ac1f78045038e054c1ff86df08dd054e2298063004e1102022c9e50089050601b806b006600f405980c102120534018819b053a4144100826b04c2054c0dc814114d6299c24b80bf039b19b449b41b99f2e3e2c7b38f8d1ef23d142e585b1164d054e0ab852f0556054a0a0c4bb0b2e168c3c287a70f06458c1f782a714a60dac3ce8140833700dc01e85bd00d604242a883e3039a06e433a819b18bd06e601b806b0a5e0aac273419b806200b4019803704da0a845fb4109806e00cc01e80c101860fa405c40c3806e00f427c8033018201ac15883ef0171030610c82f4817313e4329809f01863314232804b0ca610fc3a78a348097300c21f403d80960f5401e803700d6071c00283df006602cc004806f148e08641c1406f852e3e547d986c513de0fbc022403d806e02cc02583d507be00f4004806f038e001410c8a470c822eb42528453021202e45748c0d181e21345fe406f806e012c1ef83d500d602cc0e385bd007a1bc409180050432291c3208bad0512002428784a508a601bc06083ef11ea3e3a060cb490bc62d2a037c6530d722e0c06087dd04c900f602583d500660a5c01e8037016616f4035818305221294144820104da01bc22281b90b5a29ac5338b110a3a2ffa037c16d08a500f601b80b30096071c1ea806b0b7a17740198297094a0014201865d048e143c34088530e061a641878183007a0804136806e82db28dc51a85e1146501be252818308a6143c201806f14d6178c47d406f86c2108c2e4403d80d60a4419683450246) (ReplayFast.packedGroup 6 0x284205800701421da411b8319001e197483e812316fe04cc01040a1800e0284070c67706320d6c311804a8143003c02580070ed2080411b80370142194c35c87a50f220fb45c78b9316c62e02068c237006f028432980368143362407040898ab61ac201dc03b182900860ec802080ab2b5c5678000806f411c1184021915623fc43a80891265003e0078769000d003e0038319001e1ec4009c38f02260302007c0070632004c0858021006e003c015811e801f2a742a686790bae0c6432e907d026a04b401c8d2f001e01541f984750df602846524055806a25b411c8117149100e683e812d0a9a2a7433c831914820fcc4dd86fb00d6015201bc013000e042c01080370072147c33e84d110360e2a05cca9b0f2900de33c85d7063200dc83e905115d604bc0689035014306ac035c26106b500de2a485d7006e41f405c8c6b143d00e600380210026042c2eb83190cfa00e48288bab101213741368d9680730084009810b0bae001c5d580370cba1a4c48f4037a0fa31ac05080e516e2014c09c40218026042c2eb800700422a742a680370a1e26bc24e89ed038603440eb40378026042c0038021153a15342eb8037093a034403a8039026a02e4079871c807315340038a9d002612742eb80af00d500de009810b000e00841a3867d048e14d401b808f003200a404680c5019a40d40aa8038806f153454e85d7063241f401b80ed04720d6c31e8215135607fa076c135049a298a010c013021619f40768b97093a152401041178c2e09c2053c0f3014e034618080d081e702ac07980d08217001c18c865d02162a7411b811b0cf204cc22b907d025a284c37d84df022e0f5c00283da826719e450389b5000a1a0a08dc11b000e042c2878a9d0266201445382370096085410e8973104e0fa41938b86826726bc08dc661000e042c54e82372105042e61f80070096080483e81230236042c5e4411b8236141451840218cfa143c0e98a6d18720524530858d075a179c14085530041046e84186270cc61e5449a411586321a7205fd07d000d00e62b180388027001c05f8a9d063241f437d8215018e001c18c80bf022a004c37d8215023e2a7411b811a823f00b4049859f000a320a08dd07d042a04b433c83190cba045c47e800512f5045e10084b50a1e0c6433e8a07071a1a4c64185970f2a1a7a08ac013100a012c10e82150402004c00380bf153a30ec4b9811507d2412445341158a1e209c29687950b322b9c4964073825a04d432e803507b601ca05fc013000e02fc33c8a8d000e004c05f8679063241441008bc9022e28dc08a8a32822f001c18c90510402042a08aca871069042e6ba87950b3224f205fc0bf12ea19f453081d3086a11e453640e5822e286a05fc67d1872074c21a8a6d03b6179405f401381da004c18b8201000e2a7407240c186320c5c10a80c10e8a08ec356410993be01d2082c97f0b45012e37d80068027001c18c9051040241f409186610cfe1ef439280130096115a009c7850b4620e43158725098a004a076c0070632414410080ed1462420c331893481db03b4313866314661e52076c67f21061ef43c28a31107228ca072c0e50cc6256c22b40e98b3216d2072c67f0f7a1e1484189591072256a070cc15171a30444c48bee81a332ac38640c7871e03040c840c3873e1282060c0d5052502fe82d8d3a809301241f48cc48027004c52740b989a60282059cdf11f2a10747d440af818e1b3c81d80f117bd00fe1cf803e814f12740ef8be10d9d01ae510806a814331ac55e409d8a1e1bf454940758386075c2ca4073826a2dda031c07300c62d72039cf8b1bca10647c8406d8a561f5c413406b89720e1a031c41f0822379a01dcb69050229ca01bd1871a5e00dc23983f3208100de8c38d2f08ed008e1a788490e16027a003c65d006e00ec2a5800700c626b43a2854b0cba0c6c18b885505f2032c34585070a02328401183f70fde04542dd861104c223642ca85910a6613d42434063806e00ec32e800700da018c08c863b0c8a266c1a081330a662862031c03b006e152c32e800700c6086410e89f700da01ac2dd827f133619041a08009025218ec42783f70c7a18fc56d8215014201cc068904500ea0662039c3f700e60d441f3407387ee16aa035c0230a961dc40358133068234cc187815d11da251445589f9128101be5e18a2b15e22efa036c03b0cba001c0118c4d0ee201b42eb8119093a00140bc86df0e4101b601d8c4d00c600dc01187710e6e08644fb820107ee072c7b3814100da0d0409181cb0e6a0eac119878b09d21324258892880db087410c854b063e0cf4699806f0ea101ae1fb853306ae0842031c0370076152c00390510c8a1cfc320899b0e6a197401187710232213c418830f23560eac08290510c961974322864103f6266c18e8345025e1cfc01185fd048e0fdc1f78f2b1ece3e3403586110c12184c7c780e101da3de2003c00706360c5c01b803b0402291c650868b0cba008c1c7817100c6313435483510ad6177404a85f3122a248449b8939126a178c4ca4063810a018a003c0370076001c5fd801918622f1c0628023208a1fbc40e86a907fa0024036808718bd01b606780c500561f64100809c80bf24dc2f18938800f00ec0578c4d006200dc2a580070de20d043a886450d521774230846b06a2)) (q (ReplayFast.packedGroup 6 0x28c05280ed18d6037c0ec867d172e14c441685ef1e3d03b60ec867d0df6085c100907d00b20c6432e8bd901da0fcc287882d0bde33e478b814d0a6a371433c870308263c6a052c03d0cc21bec100800702da0294069cb950321029601e800716ca1bec10b820120fa016418c865d01462f6409680750a1e008433c814d03561c0c4bd8c4e80eb0e8454f404981220234160403d814a012433e879f15c601d438780d30c62148401e40d38cc6281c1f485e5035233140338783082a113417040a58cfa2b8c08d852321121ef43c286b517ca176c3e186bb0cc61e7c05280a9022a1c3c17e81c501a5045624b883906e6181a052c67d15c6046c29190890f7a1e1435a8be50bb61e7c0518cad014a1c3c17e8bcb15c6046c29186630389029629190890f8a14f424b81cf0afd01260248ae30b32045c052867d0f3e028c17e860f12de2f92052c11715c6166438790890f7a1f0c3c284d70d76058c6624049822a046c33e879f01462b8c2cc90890f7a1e14392853518f22f94052863100920fbc17e8d9b0b4e297c0e940a58cfa046c571811521121ef43c2859918f22f9429a87c30d76120c3cf854d0292410c7eb8405031a1c3c17e81d3014a06e410980d283a7076455a8f1e831b166424b88390b423f94303820107d20ba413c8d2f075d012608a867d0a62198402481d9195a04ec8418f1f031a3aca0e5c28d1a2d071e18c8029019a2f32075c82d0d7a03ac1ba89f0832320b44a6890a82530c64828821720fa31ac06f410582520f32010c375004103ae6178b4106ea27ca051c67d0146170a05fc02b00320892051c0eb017e314403ac2fd0bb2001c33e8ae30b32198c0e38549093a06442ef810501460b1406980750dbe143c138867f045632ea082c00715c6198c2cc8201020a18c429083ef173a19fa0e3c0070cfa0bf42ec8be5038e0afc16286df04e20b5c8f088290c61071e0038ae30cc6176410081050c6214843b641058436084c00380e50a4a1c142448004817f02fc2ed80070236148c08282fd15c631dc33187c309ae071c16286df04e208ac168894a81a30c8c06841c7800e0716100882d1295041600380bf0bb6046c291870f18ee1f0c35f894a817f001c33e811b17ca148c1f680be81d7001c08b80eb0bb631dc3de8c5105fa2b8c4a585e714ad03ae003867d17ca001c1f68117017f1fd457140498cfa03ac318870f15c602fc4a6867f0b3204145f287bd0f8608043c286bb0091014602883fc8373052409541ad83e609c20d4cc770f861aec26b87bd0f0a19842cc8cc5142a179420785b2833718ec3aa41939f3e16c47a74191893a1ccc4de41839072191c3c14173878615fa08fc55b023d05b61ba887e82170fbc0854163942a103c61b41538b3226fa0a8c8f707d6241a0a7c0fb095105360038c18829312dc40141418d160cba09ac653172104ce2a58c22823f12cc29f411b86e222e208bc51b06e222d208ac371180d042e32886b90f7a34c433f40f389960744343886a81d719943318aae81cb30f427e84b50a4a02f450d813681c332441ad40c78a4622e2060c0f9058902fe1b88a6e81732124202809e815f22045a08882814f0dd444440a193421142037c08d018a0ab2035c2ed0e5100d6075803480971474511403f89620e2201dc0070482343c5be403987e22ef201bc01120a2085c5ec4021910e1464441401386d22332007c3a1133d002e295907a800f001c070800b000e41f43b4831b0025002e010865d006e154401c803b000e0c6483e86fb0cf204bc10a800b001e0aa454b81ad0a6e031c4c786950e06142419c81510acd003e01086fb063202e41ad400b801e00e400386fb04021da439a803f0fa21aac2f48a71001500ee01c8021006e003c003876920fa1bec0918735040200ec0258b97007e255c037404b8bae1bec18c8aeb0172475201dc08500762dd453d8c17183e1e941d6882e80770214005803b009601ac60d87a5075a360a035c8390f063ff40ed404b810a002c01d83ad0dc62a0c1408c1a807728e40358c571a75002e5b48c1114e63054177800a807300844bc8037807200dc0508006806f00e401d80070ed2003c01080bf0246012c10e80a7172e00da053c5d70a92029a01bc2370e6a1f443ad803700de0eb41c280690c5e058a01cc03b000e0c643b4800f015e19e41dc86fb018208ec13080390126210442d85fb181500e600380c10476008418c876900722c640a887ac8183045400340af817e012c10e8215000e1da401d80210a9a175c060849d01e602bc23b40c1801e14d440e80ec81730974130860e8077001c3b482370632003c2f98085018219e41dc803b01ca012c10087d10f9617a47fe8a71062900ee00387690632030433c83b9001e02142f982370b7a368c7bb8c830076165c05c40c18096080400780850be6001c3b482370b7a368404287d10bd201ac3d285d080d72dbc41c8b68806f2d345a8883716c1008600380370636291c01087b10252030201bc00706321bec0358036818f097c1ad4037800e1da401086fb04022a74007803680df26940374037839600fc01b406b8cee01ac1bd402180421ec418d8a47062e085406340d1829e1eb2021c4050085028618c89908043008400380a10cf2012c31181148043003c01081cb000e1da454d80d081cb19540a08d3c8043) (q (ReplayFast.packedGroup 6 0x19dc836850f001a050a08dc3ef14460cd4199820d0b51031e01b800d02221894063811b06de1b0a08dc36f0235031e312811102d6050c06389d682870e740a0ca231101046e45983ef18e6125c3a18b6d0851031e0638a22806f034c006811b063241f401b8033063219dc20580e88237034c33b800d008e050408d800d022219dc836850f08160dbc45a88bd115e22dc12b875909d9046e0068677028200340888879001a102c33b80ed20da143c4418653111621f4442816d0b320c4c37540ed8cd219ac4fa40df8632037c0768343029603861ad82d906ba03540aa40df86320382069c0df001a034c18c8ae5063219dc070c6fb20fa04bc02440d381a6037c33b906d153a102c61d831914a21d94287835d0f2a050c313862b0b321c9c277891681bf034c33b800d20da143c0708167031a194c1b7839f01be22ca070c67720da102c070811a831b0dbc44940e18a1e0034088865306de15bc07088b4823700344e58111081619dc836850f001a046a0b3c1111396059c0b5c51d1101059e32980df1101046e32980e111050446443836f1171043e1b7886081a7080437d80d281db07c4074c35d06b632d408840e782ca0fda06fc3ef040902de33b8659016e0d62069c00d0125028e0518c670f6a371a052c9c31e6d028e12a824b04b23742049c09310ee081c449404799961704006c0070042003402389e7037a34741ca85d905fa1acc34580a3109e20a40b380d307ee0f046a140a38042001c006804713ce06f468e83950d66251419082fd1266037c4c6859b0bce1bd43ee87991b0a09ec1c98c6502ba2f942a18928808f00340038c09001a028c0038047076e0f0445e90971459028e1ce800c813b02f4821408988be3342021c209008500360068089189a279c20580e9013a039c08d8904813b24344db89428113003433b89e7013a41b429580a3011203b42a48b3b064d028e32980890d721f2c07687a70fba11742cd83270bc634ec30080a50b9e0fa405188a5091a10ac08740ed9232054c49e4089923624344a18089127d027600685630cee1c9c04e8645050e0dec133835a817712c405d40e9925a012c48440e581da331205dc43d03a20cc43ae84650b4d02764f3809d0ac61c9c05d893102a6244a05dc59913ce001c32980bb0236230448d86770cb210142aa830f066205ac1ad8f3904c23f6a05dc653124e20fc488409d925a02ec3298917127e145c83f40898cde31fc4198b62801b0084003800d031a243a006c09d000e008432d80890cf230f45038945125203a400686b30d160c8430c83db04a2025453e400d800e00844a085e7140e0fa40728433031e1f545f282810856127400688aa81d302740448a0707d2149401089471282166433485e5198a1e0c7fe844d0f0e30dc0748553088d0226010891d128219bc32989450bce0224494409d804202744a080e7121d02760108007128224cc1a98be50a9a24a42ab86690ca61ae45de914b0ef60fa404e83bd0f7104c61f6844f0d6904ae0a4812b07ea04c41d741a987da0c9a0c8c7830f0a3ff43d380a4831b194c0c68ad507de2ef20c6c3ef02e504d62cc813481db03b43c541738ca641243e883370bd21d6c314411b892e046a073c3ef0f1d01e607385f100f1034e1f780d282a7054c26b85f50fc21ea4052416d8ef61f7408541638ab20b3a093c6690bca10fc1be8c208237194c08bc5e5185104562268152821715642bc812681db13a426340a58bca0292075d1491989038633585591a8e1de206fc39d15a9034e1ce8aa8818f125c639851d015f1dec0b940a58c0635f2051c3ed037502861939049177a22fc1048a74812708246ec403d841215f42b8803c80e7082401ec6530c59008603980070126008418c803d06ea30ec0508ae5000e281c1f48327111902861ba80071106146c01e8c3b08ad024e0398319000e00f454e905120fa080402c808306ea220434e88830a2a13044454021804219e40398319000e00f4110404981060d6a010c073000e00f40108c770f7a1f1429e809316ca194c5cf8048812701cc003802118ee1ef43928a9d20fa048c1ba80ae80e700f42b780730c6214840854073807a15bc03986530126281c1f48bbd15c5024e01e856f022e115a039c03d06e215bc063845680930dd44e789d1147a2522023c7bb117d00f601e8047019e1bec00380cd063200a416c86ac808f00f40518073014a011c37d821720fa016418c8679025219743ff81051a5e06ac36d80a0808f028c01e865d0df601240528047007a001c33080730df60804049882d06ea2232052c073007a001c0b6837505ae2202049c67d14da10d403aca8f0bca0eec0c140478232183c02381aa80e700f437d907d00b2085c4b98049153a001c5b2820100ea143c41383e907424122024c03d0df6080400386610092176c0b680df007a001c02485db0d2e1a4437d8217040241f418c80d3153a2d9403a850f004219e40394049807a1bec83e8059000e197405280910052023404980490616001407080eb0a9a331a075c6e708e50386052803d0df6001c330820102da037e509876c814b00f433086fb040241f418c80070cba028c0528a9d01a6154406f867910120ddc0d580e11731037e33e8123172e03aa069c03d0cc21bec100800701a605b2052c03d0cc21bec10b820120fa) (ReplayFast.packedGroup 6 0x39c5a982431406271414c41118dbe065c23483410952185406140e18346072407a80e0821f0d5415b8cfa81671c4c05940c3801a090c5a987108177030c05d410b8dbe02fa076c0ed0a960dec320864f001a042c5f4838f06aa05c415c856b0b22260c0ea816f05b61ec43068710821703b43278351001a002423640ed84fe152c36f80ed220e462c00380be81db0dec32080f3130e03b2083c8bd020b0d8c46940f38a9603cc22a40ed8c9e00341a880ec81e71b7c2a5800d0e2e06940df80f7028a0b544be827281db00240cc40cf819e235a075c5d7001a22b405d836910f2266c31d838101760034456836910f2266c33a88b515b6143c31d865911722ae44ce842d0fba218439684070e3622bc4498cd7117d03a651188ba818b376c06240e3914622ec101888881c311a404387c881bf04ec09c8059062d02a60c586f3020d01862cd80a9174e123403040d9801a232c1b4888281a7038c36640d1922a245c478890112360fbc24880668187001c06140a7814e1e5a067c3631181031e2698a0a813f07dc1aa4083857217644c240718f561ba2001c01f0066031c0388083000a07a4345801f006200cc2159053028e000c13181ab0c160ad40bc85b1013d020e348842f047a05e400280d505ca46ac15a861d093a159c0af4071803e031c3458031006601c42178179000a08a48298147138a095413181e108b61cc40414071803e031c018803303d2033c15a80d104d20cfc8298147000608d413185b10822040425581ab05061714294815700e2234a068c01f018e07a40678229049e001415a81e90856000c2d88a00819f1a2c018803315c217dc4bb8179000a07bc8478539069205f416f837f0452093c4ee40c78862433c07d878c818b22b41b488788187003424040bf834e068c0898ab6817b005c14a40bb801a2f5205bc1f3044e001c67d40b58ca60c9c6ba843f07d2080426c8408815f03ac3c340a789c60362050c68b000a10ac0bc80b9000500a6003918b086202043d98343019203dc0cf40218ca60282006c021001a203a010c0af0cf2008418c8007001a02d41a086fb00b2029c2058029036e0d6c59a8b0b0106001463291aa816b02bc33c802106320d6c01080af0176003400380b5014e102c59a80b70bb21e4c09486fb033a2c2c16040b78042001c0c480b6817702bc33c8021000e003462d80a6815f02bc01040b78df6008205ad07d004102be003800d015e029e053893a815f0c640038677017641f409680e10df502462f284af080a19bc4108afb0d921d743ab855f0932124c26b8ffd0ec6109405a8d7d150213c202ac0550ffa103c046c1811de606045ab8e7e811302f465740858d1a0af201bc517006d01de2ac803f892e00fa035d1870162268c13c402180d6008203ac66b0dea2a145b1406f8cd20f9201bc4ed09ee00da010c021001a24ea035c00d12e101262ac803f8aee20ac3c340378fc617ac3be810a8053006c01880d08043003401089391176195c0578934804300344f385ae801f051c239400d804200a440e803f063200a40068021001e19e401b86fb20fa04bc10080490b86085c03785d90c360d6a024c679007e0c640068048806f003401f800f063200dc0948ae4801f0234014803f0cba0034010800f153a1bec05d82010c7601bc41881191156251447f890f073e2142007c08d00ee00a4010803f02460c6432e800d0ca601ac37d8201042e03a431d806f0bb204644148767128a23fc61981b508ca003c21f406f928e021403a85cd128901ae0148021007e0c6432e800d018601ac37d820100b22b648c5808319f60d6c31d8119011225142e18a0306060f3c3ba406b8b7e01ac182806e80eb01d4502408d807e1bec1008029004225146ba8c330f063ff41db893312821b1c4944037807e1bec0148021153a00dc1d08874811331245024037840200da037c5f300dd01de83e803e80df02147c4403f801a00a43cf403780ee1e52016c3a300e500a601b80cd005219dc006802d063200fc6268bcc807f00fc014801900561bec111907d0272033404680910552285c58589d2807f102c33b81c6805b00dc062800d0032433c06780cd005a00a433b803f189a0554836852b07fa20041f78235016d00fe01f800d006e02fc0628019219e03340468029011e022409e81dd00de043c0c382590dc902260068037019e0334015840b047e022201fc037001a1fb201bc677006e41b42958c4d001a02ec01f80d301e6143c1f784c30eae1d8c063836f116a13b445e40d3801a19dc01b8c4d20da14ac05d80d3007d02ee18c80df20fa03a410b86fa807f00dc626800d0cee041401f906d0a1e031c44583ef0b3203b426180bb0eae27643b184ec820b19dc836852b001a2202079c4b1095e2442069c36f1165031e063888480c30b2c03089da818f0dbc45b404787e205ca01cc5d31b3500de01b803920fa011c48281230cee41b42878b43125d011e0698037007241f437d8217043e080433b8955008e176483681290a1e031c0a6812316860fbc49288fb0aae20240548105050e08d480d881e818f242448585e71aea0edc0c140af873a049a01cc0c70cee00dc836800d0222050c1b788bd1166143c1f786590ca6052c07988b1091e18dc057803881e71f4c4dc80f30d8222da0a5cbed136e22fa0a1c00d10f2)))) (q (q (ReplayFast.packedGroup 6 0x24c44486530fa217a463f88808097024c444807100de01fc441840d009501fe049888900f2223c4468a510fba1582025c04b110101e6038806f111222342cd807f0c7619d40b2888b00f2220a03fc06f011e2224446859b0cba024c329809910fe1f4c43e8885075a1b6403f4099911241b4626850f0a56220c3c48880811f0264047888a8133221c037865d0126222432987d310fa22141d687730cd2222a047c88910fe024c1a9406f91162224037888107de024c3c7407f989a220a037c08f001a224442e806f1112223c329840b110601fc44385c104fd01fe28b86b680df21ec444840b1106222c1d8807f110e2f742ac851700dd01c6038889081272224049839510fa0e8442e80bb194222041f7868b073e21dc32e80990fba02c410085a9147e1e2c44184e9016641f443d84db0762221444690f3144e20c444340b391120fbc09184cb189a147444340b19112024c1ca887d07422174650888107de1ecc091888d1b1a12c444240998f0a1dbc40b85a88127002c1d2839710ba21f404c80bb110e222432c809510fe2234049880d0161024e0498888816322140ca88808133002c1d2885d0a960e5c43e868b074621dc44480bb129e2ecc43f888d0127223c2cd90f3153101e62f3807880ff21741d0807f06a621fa03fc405093a21741d0866f09c2024c03f89c908f6143c0a04093893a15242ca82e30a1e14ac2a983d3110102462a7812a811f00343bf4083801a376a024c5990bca1f743ef87e10f0a17d435d8cc5186e103c300400b917a02ec041840b0016230404788b9092e22d464b8048811f02ec041800b118214ac45d88bd011e18fc33a8827116a0fa43d7408f8176344c041c083116a22cc3cd88bb07de023c3c584e91041023e45d88b318fe22fa041c0bb116622ec047800b118212542a2400b81d6002c45988b1117622f404888b51b36174c35a400b81d622c404188b9117601c445e88c30cd2166435a852b08161e0c45a844d080a002c56d85b7115a08bc43c4083889222ec4588071118622f40988082812322ec45983f10d6a1e2c27480910d86074445b409180e23134461408f989a22e2041c40b116901e643f8885023e223203ac09301c501ae0a48ac680c3178c2a885db00c10196032800100d300345aa406580ca000445c4065808600040038369110d010e02180ba809f2bcc4694043801a235400680430872232c00088cf0ab201d44694043800227f405d4001801a01c400088d90c9e1a2413f837b1196143c464865f11a61014257804315f641642af875d0eae124c26b876309e223442cc82e10d92109403c85b680870fbc468400180e2013c00088750c9e1a2413f837b10d2143c433865f10de101443683ef15f6156c4354001800202ec327827f008623e447888ef060e23da021c0bb06f618ec2a4894f01760dec31d86890a1e09fc327804f00d611c40418311008623cc454890d12360cec1048938808702ec035804f08e2020c13f837b0cbe1a24287864f00ca010c48481e300d101964808a231229010e032889b0bca010c4834065880a049425780650989020e344850f04fe03a4459406b81760dec32086890a1e09fc327804f001a0cb400380d318762c140418009011e0534059806a811f143c55d835100d5020e3d8838f0226037a035c5f31f660a6402283e91761000605d8001089209fc1fb806b0bb2193c1a880830c420bfc3c0408386f618ec344804f001a16242518793018a0bf4041860c80d70dec32f86890a1e09fc327844901a2023c37f844906a212341fb806b0ab602442028a8b19123ee2048c90907d63f2a047c44901a20fdc0478927011e243449f8c89080a2592047c4490922023c483893507d60242047cb3b1f8501ae488892312060c1c490400180e20004455864f04fe227444d88a51a6a1d7423286b51145000605d804f0892023c035800704fe00041b188b28003013c003827f0276026400086890a1e193c1d38125064a22d2047c3a700e202c406b8891011e09fc27488810caa110a06bc20106ca02ec327868904fe0dec069850f152a0c9445940b18132112406b8071009e1954058889104fe2202058c0d901c202c464240e198e2268c68040d984b6321438a8c5881af02641d3844900e2013c157844305d213a4047825b049e035c06c87151346373a06cce5704be36b206bca0308623962047c8910c9e09fc4418d35110101c633e80ba80cb1d5c7fe875d09ae179435283490b71013e2b6817f0176193c07686890b16160c1a8808f058e003406a8159019601c4027806481a7036400388b480cb019400680e106d20d8c06b800701b2222c3f580d281c301943fb88cb01a6234a06bc065116a22f43f880d3880a1c047ed8f1b0362157406940c5801a0312038c0bb001a0dec3209051018a02ec1bd864120a21a24076858b04fe152c038810b04f101c605d837b0c82193c006808f01aa056406583510d1203b42c182f9204e0b7413a868501e601c406b84cd0d5e1a840c940d7801a00247d940c3801a041a047c00d01761a24076837b0c82160c2c5854b0336038404780d70192040407d873916a6030c089812f20a2043c84640d7801a152c05d80ed0d12162c1bd819b01c2023c327827f0c760d44320858301ae05c408881a71a5e039c4a8846303f9039e05d800d0c2a) (ReplayFast.packedGroup 6 0x2ea062cadb0175030e83d80ba81831f0405d40b38d1202ea052c6810175027633b80ba811b19d405d40898a5602ea010c0bb006e001401085bb0075008601b800b001a02bc037836311a6019c05a88cb080a008405d8037001a002c1b188d3015e01bc03380b511961014295816300d1019e00688c907de019a010c07300423f3c77184e515e501be006806e8107246c579891680ff1fa4589405f80be0fbc0224073802202d438989d480db02ec05a852b0a8e042423d406b80d60d8c5538aa3154210146698599059901ae5838b0302a62c02030cc4d0175017605d800d006e31341594059801a024c464401387de004a02bc6690cd6245a026c967066e029200fc55b003d00d608188d1039a24e2010c011155604741da401181760044344401f8aae244a008c0bb0a9e151c2a680b50022007c836863f0c8219dc1c88123000a001c2dd808908e21294821808b009a40d409b897702260e3c059802107da002c0398898803f02ec00880b50e2600d405d854d0dae1354836864106822a942a784710cee2afc63183e90a8e129400f8ced019603244bb81770dee014e01080b2803f02ec2a3854d094a02d483686770c820d042a781d90006002c47a80af0cae01b43e7808d05d205ec16a8060802302ec00f84d50e76004200fc0bb0fae007a008c0bb0a9e151c001854d016a0fa426786d7002241b433b8053040208942dd88f5001601b432b80af074a412402f8c2880a702ec83686770a9a133c00880b50a9e0fa42a380030d2e100403f82b900c2002c1748657000a16ec02c401f816a209c1c68cb307220a6c00280530176001c344801f0e2a09b413789b080a702ec56d84a4803f02740454019a0da02ea008ca910a8e007400c801b00d6007c05a8011072201348218052802302ec548805d00ae26c417484d50006153c2a3801d0032006c035801f002241b202dcfd11fc61064705401181760fa405a86410cee0044005865701062b6c02cc8f5015e01b41d287ce80a7007c02d805900a6022c4d884a50c2e0ea205cc00902d102de2ca8ac502c102d620580ba816713e402f8fa11f5610547d8408d95a21b94210808c81632cec0a8409f83ea027a054c0dd015102be00680ce80d7153403540a38322331204dcfb11f223cc47bd8f4b04923e6a04bc84901720ac466f84f8812b16ec05d40358b760012008c011006902062a4803c80f732343698337151101be1b188d0801f0fdc02e807b0a92176c007406d90d212cc0364039914600e4454406d90c621a4436886f062219cc09a405588fa04342ca402980520252025c029080d0126014832a808f00a438d4043805227ea01ec0290d3100ee01e800a800702c40018048806f001c001804a8053196405d4013812e2082002c04700070da405b80bb0026091c00680430052000c0028317006e026c65085c111a6218c161885500dd00de009803700da00344688863074203044db88d4806f00a400283170f62016400980030d52028c3a4402980263134123800d0862020467986ed196242648c5919319d62aec064801f005202bc02a8862800b00dc1968013189a034c00683510012234c202803a8007091c00680050006410201dcde704a63d1a01bc00d0075004e05d80b3001a004c05a80c30816034c01b88d28187004c05a80c1001a23446d488d48183003446440b78166002a05ac00d119d02ce12380828027003400940b1801a3652057c34317d61c22051c2b7016d02662358b6b034e044c063409386c60da4024408fa3e20b12030c27100c101fe36f80c1206901e60e5801680eb2044560858e80e318d438981b280df231c4688121112900fe00e9098807b0d8c021402d91ce01c40168c2b11ca19a44708653007a238c2ab86b0805b239c03788db00e200fc47585d70cd200b4287803d11c6154447085570d461f743f1853d0aee1234472863311d101c647385e711d101be473803d11c6239409888df005a01c429388dd007a238c0ca88e0807f00f4471803f0aae238201fc02d0a1e00f401f88e2805b2394038803d11c600b42ac87c111bd00b601688dd00de23ac01e854511c500b603c800b00e201d41f4807f11b6153414d8add0c86048c4a7802d112d01fe1f68075807a238c470855700de23ac05788e680df01c4344807100f2002c2dd804720f601d201ec03d00f22fb201ec8e9007a23744db88e4807b01e4005807f0a9201c429588e5007a01c4037803911d501fe46d88e90352239203cc007008e00341b488c480e323b40068071118901d61b288c480e30d9c1b680498016001c0234039807219642a48377001a0cb400480c3009235f201cc039189a227201cc071113600e41f78cc5114901c603788a90a56229403881150f0633141f487d7053501c6452889907da1eba037c56d065a01942dd80c480c3028c023c88900c201bc049888110fe012c023800a80df012c3cf88891116018443f86b50f061134205888314962232030c04b01262224329806100ea1f442f4883911150186030885d012622243298885111a166c3e8806f001a21ea037c04b00162224329839b097a21f4258868b17ce2202030c04b001622244468061134e21da030c889111a166c04980b4809701e4447804b111201bc44690f300c20a7c43b404b80de01c4446804b110e01fc295873c80ff)) (q (ReplayFast.packedGroup 6 0x69c05882bb009a0052007c037001601bc00380370022002c0028095004a1234044800f0126225446483ef139900a600280950246009e003808900c2143c01b8026804b001c0448061006e008400a8019001601ac03783ef18b900760088005000e0224030850f006e007404a80250246009e00a800b00d601bc25783ef01ca0412012c005012a001c2c280610112143c01b8351002a002c035806f07de259c19a869b00050076003858b004201841a88760803302bc0048103092200a41d888c6802300142a58007011201842b680370dbe0d44032800b20aa0254037801500d60fbc00880bf0b0a441c0264011800e1b7c044803705d607e467483f6800f00140068007002200dc005839d0cae045c08240138126013a008c037018a02ba003c0c1000d003e01b80ae800f00342468007018a00dc013800f0b2a02cc1a880110116005413780191049003e02b8033001e002c01285e5005600740098d7d0fbe17d42d985991255007620d801c80270ef41b18f1900e6004a007c033091a125c00784050a2e00fc1de8034807f0d4478c403586a201a2019c00b06c62c8c24b8b30804f00dc062848d000e015400b401d804e0072015c40f080a0072009c497120a2c340098b20802b007400a83ef00b9009e28b800b073a0d8c590878f164500961b18b24803b245c00780a300290066289806a802b2c3c1b18aac801f00cc58a4007818203141a88015003a003c5079039055600640e0800d000e091441d88cb11a6235c03b88ce80331a3c393805a801f007400a8351018600643208025001e152c2814025838606fc2a4838f07ee020a007c351003a0054061800703da091401b81d70e4603f407b82710116003c552401d80220054013800d003a40e41a888110055007600a80c5003a00d45f48021004a024447a40358022009e4a980c6804b01e468b828f0ea5007600a806d03b1005606280ff004e01f400a80190c7e18ec00e838d08c6020200ec0ff018a01f401380c3008200d40f680250032190400a8075091a00dc00e83930572040c01f883b015e019c469403f8762016428988ca806b12340628034803b010406280ff002a009c061807500fa0f442468351014e245c00e8029078e2f5a00ec0b3018a0f4407f8015004e030c03a8351014e01042f9803f0032190401b81ed205200941c982b9003a07ac5e78aa504e1007648b80c500c60bcc00e4041818a009c06180ff002a01d41e88351005500fe0628027003218ec07f807d010e0202015c037001600240538d9c803b026c00e8fa108223e5a00ec0370bca02ba003cbcf000e007404590cf01160bc40108267012a09bc0a685f3005600fc6138fc91f6e3d5c2d88b3106c62b4a01fc5f3082a3dfc7de85ff008a144c28e86ef00c201fc019c363156500ae2f9840f0836017c7ec40078056001c07c80cb01f625ac04a803e8057003400380fb0042032401983cb005500ce01780c102b500ae015800701f601a4003803300a60142015c04b000e00cc029802b0082106c20a80511e1d01060298007009600cc78c840f00a23c4a015c00701f203bc01780c9009603ec0428033003a00ac194808d00a60104047840f00a201c2047c3bf1f05010620d84150aea0102046c595163e0e3a020c14d005e00740468079027e06bc020808f077e3a6a047c1af01520efc72f40419dbe38e473a818508920102046c5130a2e2412042c053000e03ec019805101824114041c09700d101c67c083bf1e2501a63af80691f3210447c74069883610547c54053800e03ec0108011009616540a68017815e002c24b8068800f014c00380950009001e019801d0056001c194830d000e014c2e08017013e09c200bc033208a04040458bcf00a6001c3458011002e184c01e401780a61704080804b0022165400380c900560bec00b8011006e00bc00e80190c7e2b0a029c0330752001c0258bcf0dae02d400880710f46040407a8463011e00cc00e802b06520324065802f071e0d5405e8176800f001c0199045001a02e2003c00d00664114025801d000a025400380b50022014c1fd808b016e1292029c0c90096001404a8007016a00bc0ad8011006641143d180030aca002400f80a700a6020a003c033208a2f3c0458007011a02ec25240078066411404580f50192018c003804b005e00740ba813f18960d3a025c03300960304821404b81ee03fc0258085016a01c2042cbcf0115012e07f80f70116012c5e7405b80b6014e0298e03082a383a029c4211045012e07f80f70116012c078878d0066007406d85c0809700cc04e80b5208603f4078802f0056030c06780850096001c05a80f701fe01c404a897701160fa400c864106aa11c40618052809703c407e802f005600cc04e80b5208603dc07f8071011600741fd80950186033c042897707d2001c0ea804b13fe014a067c0f701fa0ae40d6409d81fe03dc0198bcf208a022a046cbcf006600742a58019011a027482280d1012e018c067859503aa40d2067c019013a03445e78033208a023404b8063018a033c0a740d18a9600640468641005603441c781710ea60582068c28f1a2d033e05d80c3093e00cc822848d019e00d60148034819f02340618bcf003a025c81a8062817700cc8228bcf095603ec061804b00c600640468096807300e405d40c788f6) (q (ReplayFast.packedGroup 3 0xd8c468811b1191000601b80050002025401d4001806e000405a8017015e000c00f80128003000400380890ada00dc00280650012002c04a81e300f62e6a004c56d000a019404a80268003001c0448061006e001400880a1001e1c4c000809503f22f3c1fb8047154a00242c58021003200dc0058015082e372c19b8db2802b3a8419b8f2c80130014030800700220284044800f00020fdc0238037012a02941f4854b0132002c01c8043001200b402483fd144a0574532872f0b5a17a43f2835f127223441d98934801f01841a88001000a025400e8061000e0044050854b011200dc01285830052002c0078047007a) (ReplayFast.packedGroup 2 0xd006e001c000800b016a143c0014001800e00040ac80d5019a20445558963000a0684099854f0a5d001600081570062410c002801b005e211c4088aab12c600dc0118b3f00160d8c4314005800e00040ab803102b2348c00d80c9015602b42ed8707010214ba000c0370016001c28780010007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36011 : (runProg 6 (evenMask 217) (s36011,get4 s36011 0) p36011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h103 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36011 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4012 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5183 u115 115) u117 117),Z864,Z864⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5840 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6865,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4758 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1032,(R Z5321 u114 114),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z6088,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,Z7064,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4859 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1227,(R Z5467 u114 114),Z1227,Z1227⟩,⟨Z2233,Z6357,Z2233,Z2233⟩,⟨Z3472,Z7440,Z3472,Z3472⟩⟩,⟨⟨Z653,Z4968,Z653,Z653⟩,⟨Z1464,Z5723,Z1464,Z1464⟩,⟨Z2482,Z6652,Z2482,Z2482⟩,⟨Z3763,Z7708,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z912 u114 114),Z5212,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1836 36),Z5878,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2930 u128 128),Z6889,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z288,(R (R Z4777 u12 12) u76 76),Z288,Z288⟩,⟨Z1079,(R Z5376 u114 114),Z1079,Z1079⟩,⟨Z2072,Z6142,Z2072,Z2072⟩,⟨(R u63 Z3231 63),(R Z7138 u95 95),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z436,(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5488 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2256 36),Z6436,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3534,Z7490,Z3534,Z3534⟩⟩,⟨⟨(R Z701 u94 94),(R Z5025 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5763 u109 109) u115 115),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6709 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3809,(R Z7781 u95 95),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4416,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u115 115),(R Z5262 u114 114),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5972,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2957 121),Z6925,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4796 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),(R Z5397 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,Z6216,Z2151,Z2151⟩,⟨Z3351,(R Z7218 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4896 u12 12) u76 76) u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5538 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6500 u95 95),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3649,Z7585,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z736 71),(R Z5045 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5783 u117 117),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6764,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3861,Z7809,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4735 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,(R (R Z5288 u109 109) u117 117),Z1000,Z1000⟩,⟨Z1960,Z6032,Z1960,Z1960⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6988,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5422,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z6288 u52 52),Z2189,Z2189⟩,⟨Z3413,Z7267,Z3413,Z3413⟩⟩,⟨⟨Z606,Z4938,Z606,Z606⟩,⟨(R Z1393 u95 95),Z5570,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2423,(R Z6588 u95 95),Z2423,Z2423⟩,⟨Z3715,(R Z7630 u52 52),Z3715,Z3715⟩⟩,⟨⟨Z811,(R Z5094 u109 109),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5812 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2826,Z6832,Z2826,Z2826⟩,⟨Z3884,Z7834,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4022 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5193,Z882,Z882⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5847 u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2905,Z6874,Z2905,Z2905⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5330,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6102,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7075,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),Z5471,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2239,Z6376,Z2239,Z2239⟩,⟨Z3498,(R Z7458 u95 95),Z3498,Z3498⟩⟩,⟨⟨Z658,Z4972,Z658,Z658⟩,⟨(R Z1472 u61 61),(R (R Z5738 u114 114) u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2491,Z6664,Z2491,Z2491⟩,⟨Z3780,(R Z7732 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z916 u114 114),Z5224,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5910,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u57 Z2940 57),Z6894,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,(R (R Z4781 u12 12) u76 76),Z293,Z293⟩,⟨Z1088,Z5380,Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u103 103),Z6160,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7151,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,(R (R (R Z4881 u12 12) u76 76) u109 109),Z472,Z472⟩,⟨(R u121 Z1280 121),(R (R Z5495 u114 114) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,Z6452,Z2274,Z2274⟩,⟨Z3570,Z7518,Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R Z5031 u109 109) u115 115),Z705,Z705⟩,⟨(R u32 Z1554 32),(R Z5768 u114 114),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6716,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3828,(R (R Z7789 u52 52) u95 95),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4603 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5269 u109 109),Z971,Z971⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6937 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4803 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z5403 u114 114) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),Z6232,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3357,Z7224,Z3357,Z3357⟩⟩,⟨⟨(R Z517 u12 12),Z4904,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1346 28),(R Z5547 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2388 126),Z6512,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3663,(R Z7599 u95 95),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),Z5054,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R (R Z5791 u109 109) u115 115),Z1659,Z1659⟩,⟨Z2732,Z6795,Z2732,Z2732⟩,⟨Z3868,Z7814,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4742 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,(R Z5293 u115 115),Z1008,Z1008⟩,⟨Z1966,Z6044,Z1966,Z1966⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7005 u95 95),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5427 u117 117),Z1182,Z1182⟩,⟨Z2204,Z6304,Z2204,Z2204⟩,⟨Z3428,Z7287,Z3428,Z3428⟩⟩,⟨⟨Z620,Z4945,Z620,Z620⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5575 u114 114),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6604,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3722,(R Z7654 u95 95),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z825 1),(R Z5144 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R (R (R Z5823 u109 109) u114 114) u115 115),Z1712,Z1712⟩,⟨Z2837,(R Z6850 u95 95),Z2837,Z2837⟩,⟨(R (R Z3978 u12 12) u76 76),(R Z7851 u52 52),(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4030 u12 12) u76 76) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z890,Z5199,Z890,Z890⟩,⟨(R u36 Z1820 36),(R (R Z5855 u114 114) u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2916,(R Z6879 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4766 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5365 u109 109),Z1070,Z1070⟩,⟨(R u36 Z2042 36),Z6118,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3197 126),(R Z7080 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5476 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z6400,Z2243,Z2243⟩,⟨Z3505,Z7463,Z3505,Z3505⟩⟩,⟨⟨(R Z678 u46 46),Z4977,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5747 u117 117),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2504 u128 128),Z6680,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3786,(R Z7772 u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4350 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5229 u114 114),Z938,Z938⟩,⟨Z1877,Z5934,Z1877,Z1877⟩,⟨(R (R u57 Z2948 57) u61 61),Z6898,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z297,(R (R Z4788 u12 12) u76 76),Z297,Z297⟩,⟨Z1103,(R Z5386 u117 117),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z7167,Z3322,Z3322⟩⟩,⟨⟨Z484,(R (R Z4886 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1290 28),(R Z5500 u115 115),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2291 u76 76),Z6468,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3594,(R Z7535 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z714 7),(R Z5036 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5772,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2632,Z6733,Z2632,Z2632⟩,⟨Z3835,(R Z7793 u95 95),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4634 u109 109) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R Z5273 u117 117),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z6008,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6942,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R (R Z5408 u115 115) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,Z6248,Z2175,Z2175⟩,⟨Z3376,Z7232,Z3376,Z3376⟩⟩,⟨⟨Z538,Z4921,Z538,Z538⟩,⟨Z1353,Z5557,Z1353,Z1353⟩,⟨(R u126 Z2394 126),(R Z6528 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,(R Z7604 u95 95),Z3675,Z3675⟩⟩,⟨⟨(R Z780 u12 12),Z5066,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1677 1),(R Z5797 u115 115),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6807,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3876,Z7824,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z1017 u92 92),(R Z5300 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1973,Z6057,Z1973,Z1973⟩,⟨(R u57 Z3033 57),Z7031,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4850 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1200 32),(R Z5456 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2213,Z6324,Z2213,Z2213⟩,⟨Z3449,Z7300,Z3449,Z3449⟩⟩,⟨⟨Z628,Z4949,Z628,Z628⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5581 u117 117),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2461,Z6620,Z2461,Z2461⟩,⟨Z3738,(R (R Z7658 u52 52) u95 95),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),(R Z5153 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R (R Z5828 u109 109) u115 115) u117 117),Z1729,Z1729⟩,⟨(R u63 Z2843 63),(R (R Z6854 u52 52) u95 95),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z3987 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4040 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,(R Z5203 u115 115),Z901,Z901⟩,⟨(R u36 Z1827 36),(R (R Z5863 u115 115) u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2925 u128 128),Z6885,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z267,(R (R Z4773 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1075 u117 117),Z5371,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u36 Z2049 36),(R Z6134 u95 95),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7120,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R (R Z5483 u109 109) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,Z6420,Z2248,Z2248⟩,⟨Z3524,Z7470,Z3524,Z3524⟩⟩,⟨⟨Z689,(R Z5015 u114 114),Z689,Z689⟩,⟨(R u62 Z1509 62),(R Z5755 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),Z6700,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3803,(R Z7777 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4392 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,Z5233,Z945,Z945⟩,⟨Z1893,Z5958,Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z6910,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4792 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5391 u109 109) u114 114),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z6200 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,Z7185,Z3331,Z3331⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1305,Z5506,Z1305,Z1305⟩,⟨Z2308,Z6484,Z2308,Z2308⟩,⟨Z3617,Z7549,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1608 32),(R Z5777 u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2638 u52 52),Z6757,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3854,Z7800,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z984 28),(R Z5281 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,(R Z6021 u52 52),Z1953,Z1953⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6969 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4811 u12 12) u76 76),Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5413 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,Z6268,Z2185,Z2185⟩,⟨Z3385,(R Z7262 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R Z544 u76 76),(R Z4931 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5562 u109 109) u117 117),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u63 Z2407 63),(R Z6580 u95 95),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3708,Z7613,Z3708,Z3708⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5079,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1694 65),(R (R Z5807 u115 115) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),Z6815,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3880,Z7829,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4752 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1022 u92 92),(R Z5308 u117 117),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1981 7),Z6072,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R Z7059 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4854 u12 12) u76 76) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1215,Z5462,Z1215,Z1215⟩,⟨Z2223,(R Z6344 u52 52),Z2223,Z2223⟩,⟨Z3458,(R Z7367 u95 95),Z3458,Z3458⟩⟩,⟨⟨(R Z649 u109 109),(R Z4958 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1450,(R Z5713 u117 117),Z1450,Z1450⟩,⟨(R (R Z2477 u46 46) u64 64),Z6636,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3758,(R Z7697 u95 95),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5168 u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),(R (R Z5833 u109 109) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2876 u103 103) u115 115) u127 127),Z6859,(R (R (R Z2876 u103 103) u115 115) u127 127),(R (R (R Z2876 u103 103) u115 115) u127 127)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4014 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,(R Z5184 u115 115),Z875,Z875⟩,⟨Z1765,(R Z5841 u114 114),Z1765,Z1765⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6866,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4759 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1044,(R Z5323 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z6092,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7068,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z386,(R (R (R Z4860 u12 12) u76 76) u109 109),Z386,Z386⟩,⟨(R Z1229 u96 96),(R Z5468 u115 115),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2236,Z6360,Z2236,Z2236⟩,⟨Z3488,(R Z7453 u95 95),Z3488,Z3488⟩⟩,⟨⟨Z654,Z4969,Z654,Z654⟩,⟨(R Z1469 u61 61),(R (R Z5728 u109 109) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2485,Z6656,Z2485,Z2485⟩,⟨Z3775,Z7714,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4170 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u114 114),(R Z5216 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5886,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u57 Z2933 57),Z6890,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z289,(R (R (R Z4778 u12 12) u76 76) u114 114),Z289,Z289⟩,⟨Z1081,(R Z5377 u115 115),Z1081,Z1081⟩,⟨Z2076,Z6144,Z2076,Z2076⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7145,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5489 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2259 36),Z6440,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3545,Z7494,Z3545,Z3545⟩⟩,⟨⟨(R Z702 u94 94),Z5027,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1518 62),(R (R Z5764 u109 109) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6712 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3823,(R (R Z7785 u52 52) u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u115 115),(R Z5264 u117 117),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5976,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2959 121),Z6927,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4797 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R Z5398 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),Z6220,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3352,Z7219,Z3352,Z3352⟩⟩,⟨⟨Z493,(R (R (R Z4898 u12 12) u76 76) u117 117),Z493,Z493⟩,⟨(R Z1339 u94 94),Z5544,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6502,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3653,(R Z7586 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5047 u115 115) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z5784 u117 117),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z6770 u95 95),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3862,(R Z7810 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4736 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,(R Z5289 u109 109),Z1002,Z1002⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,⟨(R u57 Z3020 57),(R Z7001 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4819 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5423 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6292,Z2194,Z2194⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨Z609,Z4941,Z609,Z609⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5572 u114 114) u115 115),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6592 u95 95),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3716,(R Z7632 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z814 1),(R Z5096 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5814,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2827 63),(R Z6837 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3885,Z7843,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4024 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z883,Z5194,Z883,Z883⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R Z5848 u117 117),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨Z2910,Z6875,Z2910,Z2910⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5334 u114 114),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z6104,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7077,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),(R Z5473 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2240,Z6380,Z2240,Z2240⟩,⟨Z3500,(R (R Z7459 u52 52) u95 95),Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4973 u114 114),Z663,Z663⟩,⟨Z1490,(R (R Z5739 u114 114) u117 117),Z1490,Z1490⟩,⟨Z2498,(R Z6668 u52 52),Z2498,Z2498⟩,⟨Z3782,(R Z7769 u95 95),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4313,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5225,Z917,Z917⟩,⟨Z1871,(R Z5918 u95 95),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6895,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,(R (R Z4782 u12 12) u76 76),Z294,Z294⟩,⟨(R Z1098 u54 54),(R Z5382 u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6168,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3318,Z7163,Z3318,Z3318⟩⟩,⟨⟨Z473,(R (R (R Z4883 u12 12) u76 76) u114 114),Z473,Z473⟩,⟨Z1282,(R Z5496 u114 114),Z1282,Z1282⟩,⟨Z2280,(R Z6457 u95 95),Z2280,Z2280⟩,⟨Z3589,(R Z7531 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5032 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1555 32),(R Z5769 u115 115),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2626,(R Z6722 u95 95),Z2626,Z2626⟩,⟨Z3829,(R Z7790 u95 95),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4630 u109 109) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z972 28),Z5270,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,(R Z5996 u95 95),Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z6938,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4804 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5404 u114 114) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),Z6236,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3372,(R Z7225 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z518 u12 12),Z4905,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1347 28),Z5548,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2390 126),Z6516,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3665,(R Z7601 u95 95),Z3665,Z3665⟩⟩,⟨⟨(R Z754 u95 95),Z5057,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u1 Z1663 1),(R (R Z5792 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z6797 u95 95),Z2735,Z2735⟩,⟨Z3873,(R Z7815 u52 52),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,(R Z5294 u117 117),Z1009,Z1009⟩,⟨Z1969,Z6048,Z1969,Z1969⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7007 u52 52) u95 95),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4823 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1187 32),Z5428,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2207,Z6308,Z2207,Z2207⟩,⟨Z3443,Z7293,Z3443,Z3443⟩⟩,⟨⟨Z621,(R Z4946 u114 114),Z621,Z621⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5577 u115 115) u117 117),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6612,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3733,(R Z7655 u95 95),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z827 1),Z5148,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1723 36),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 Z2839 63),(R Z6851 u95 95),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R (R Z3979 u12 12) u76 76),(R Z7852 u52 52),(R (R Z3979 u12 12) u76 76),(R (R Z3979 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4032 u12 12) u76 76) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z891,(R Z5200 u109 109),Z891,Z891⟩,⟨(R u36 Z1822 36),(R (R Z5857 u114 114) u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2917,(R Z6881 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4768 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5367 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2043 36),Z6120,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u126 Z3198 126),Z7081,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4869 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5477 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2244 36),Z6404,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3519,Z7464,Z3519,Z3519⟩⟩,⟨⟨Z679,(R Z5008 u117 117),Z679,Z679⟩,⟨(R Z1498 u94 94),(R Z5748 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2505 u128 128),(R Z6684 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3787,(R Z7773 u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4377,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5230 u115 115),Z940,Z940⟩,⟨Z1879,Z5942,Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R Z6899 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z298,(R (R Z4789 u12 12) u76 76),Z298,Z298⟩,⟨Z1105,Z5387,Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6184,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z7168 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z485,(R (R Z4887 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 Z1299 28),(R Z5501 u115 115),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6472,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3595,(R Z7538 u95 95),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),(R Z5037 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1566 63),(R (R Z5774 u114 114) u115 115),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2634 u52 52),(R Z6739 u95 95),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3837,(R (R Z7796 u52 52) u95 95),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4636 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z978 28),Z5274,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6012,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6950 u95 95),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4808 u12 12) u76 76) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5409 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6252,Z2177,Z2177⟩,⟨Z3378,(R Z7258 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R Z540 u76 76),Z4922,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,(R Z5559 u109 109),Z1358,Z1358⟩,⟨Z2401,Z6532,Z2401,Z2401⟩,⟨Z3677,Z7605,Z3677,Z3677⟩⟩,⟨⟨Z788,(R Z5069 u117 117),Z788,Z788⟩,⟨(R u1 Z1678 1),(R Z5798 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6810,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3877,(R Z7825 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4748 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1018 u92 92),(R Z5301 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1974,Z6060,Z1974,Z1974⟩,⟨(R u57 Z3034 57),Z7045,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R Z5458 u114 114),Z1205,Z1205⟩,⟨Z2217,Z6328,Z2217,Z2217⟩,⟨Z3452,Z7302,Z3452,Z3452⟩⟩,⟨⟨Z631,Z4950,Z631,Z631⟩,⟨(R u28 Z1409 28),(R Z5582 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2463,(R Z6624 u52 52),Z2463,Z2463⟩,⟨Z3739,(R Z7659 u95 95),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R Z5157 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5829 u109 109) u115 115),Z1743,Z1743⟩,⟨(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R Z6855 u95 95),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4042 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,(R Z5204 u117 117),Z902,Z902⟩,⟨(R u36 Z1829 36),(R (R Z5864 u115 115) u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2926 u128 128),Z6886,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z268,(R (R Z4774 u12 12) u76 76),Z268,Z268⟩,⟨Z1076,Z5373,Z1076,Z1076⟩,⟨Z2054,(R Z6136 u95 95),Z2054,Z2054⟩,⟨(R u63 Z3228 63),Z7121,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4873 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2250 36),Z6424,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3527,(R Z7472 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z691,(R Z5017 u117 117),Z691,Z691⟩,⟨(R u62 Z1510 62),(R Z5757 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2512 57),(R Z6704 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3805,(R Z7778 u95 95),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4404 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,Z5258,Z948,Z948⟩,⟨Z1894,Z5960,Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z6918,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,(R (R Z5393 u109 109) u117 117),Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z6204,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3335,(R Z7200 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4892 u12 12) u76 76) u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1313,Z5532,Z1313,Z1313⟩,⟨Z2310,(R Z6488 u52 52),Z2310,Z2310⟩,⟨Z3620,(R Z7569 u95 95),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5042 u114 114) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5779 u115 115) u117 117),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2710,Z6759,Z2710,Z2710⟩,⟨Z3858,(R Z7801 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4716 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),Z5283,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,(R Z6024 u52 52),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6978,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4815 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5415,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,Z6272,Z2186,Z2186⟩,⟨Z3386,(R (R Z7263 u52 52) u95 95),Z3386,Z3386⟩⟩,⟨⟨Z545,(R Z4932 u115 115),Z545,Z545⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5563 u109 109),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u63 Z2413 63),(R Z6581 u95 95),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3710,Z7615,Z3710,Z3710⟩⟩,⟨⟨(R Z808 u96 96),(R Z5082 u114 114),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1695 65),(R Z5808 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),(R Z6816 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z7830 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4753 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6076,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3069 u115 115) u127 127),Z7060,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1220,Z5464,Z1220,Z1220⟩,⟨Z2224,Z6348,Z2224,Z2224⟩,⟨Z3469,(R (R Z7368 u52 52) u95 95),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u109 109),(R Z4961 u115 115),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1455,Z5715,Z1455,Z1455⟩,⟨(R (R Z2478 u46 46) u64 64),Z6640,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3759,(R Z7701 u95 95),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),(R Z5170 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5835 u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R Z6861 u52 52),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4016 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,(R Z5185 u115 115),Z877,Z877⟩,⟨(R u36 Z1773 36),(R (R Z5843 u115 115) u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6867 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5324,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z6093 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7073 u95 95),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4861 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1230 u96 96),(R Z5469 u117 117),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2237,(R Z6368 u95 95),Z2237,Z2237⟩,⟨Z3491,(R Z7456 u95 95),Z3491,Z3491⟩⟩,⟨⟨Z655,Z4970,Z655,Z655⟩,⟨(R Z1470 u61 61),(R Z5730 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2487,Z6660,Z2487,Z2487⟩,⟨Z3776,(R Z7728 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z914 u114 114),(R Z5218 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5898,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u57 Z2936 57),(R Z6892 u95 95),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z290,(R (R (R Z4779 u12 12) u76 76) u115 115),Z290,Z290⟩,⟨Z1082,(R Z5378 u117 117),Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u103 103),Z6148,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7148,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),Z459,Z459⟩,⟨(R u121 Z1277 121),Z5491,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,(R Z6444 u52 52),Z2269,Z2269⟩,⟨Z3546,Z7508,Z3546,Z3546⟩⟩,⟨⟨(R Z703 u94 94),(R Z5029 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1519 62),(R Z5765 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6713,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3826,(R Z7787 u95 95),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4584,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u115 115),Z5266,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5980,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z6928,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4799 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R Z5399 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u46 46),Z6224,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3353,Z7221,Z3353,Z3353⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5545 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6504,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,(R Z7597 u95 95),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z742 71),(R Z5051 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5786,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2717 u100 100) u115 115),(R Z6791 u52 52),(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3863,Z7812,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4737 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,(R Z5290 u109 109),Z1003,Z1003⟩,⟨Z1963,Z6040,Z1963,Z1963⟩,⟨(R u57 Z3021 57),(R Z7002 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5425 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z6296,Z2196,Z2196⟩,⟨Z3425,Z7275,Z3425,Z3425⟩⟩,⟨⟨Z615,Z4942,Z615,Z615⟩,⟨(R u28 Z1396 28),(R (R Z5573 u114 114) u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z6596 u52 52) u95 95),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3718,Z7639,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z817 1),(R Z5098 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5817 u109 109) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2830 63),(R Z6848 u95 95),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3886,(R Z7844 u52 52),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z884,Z5197,Z884,Z884⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z5853 u114 114) u115 115) u117 117),(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,⟨Z2911,(R Z6876 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4764 u12 12) u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5336 u117 117),Z1054,Z1054⟩,⟨Z2030,Z6108,Z2030,Z2030⟩,⟨(R u62 Z3190 62),Z7078,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4865 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1234 u96 96),Z5474,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨Z3501,(R Z7460 u95 95),Z3501,Z3501⟩⟩,⟨⟨Z664,(R Z4975 u117 117),Z664,Z664⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5741 u114 114),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2501 u128 128),Z6672,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3783,(R Z7770 u95 95),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4316,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,(R Z5227 u109 109),Z919,Z919⟩,⟨Z1873,Z5926,Z1873,Z1873⟩,⟨(R u57 Z2946 57),Z6896,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,(R (R Z4784 u12 12) u76 76),Z295,Z295⟩,⟨(R Z1101 u54 54),(R Z5384 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨Z3319,Z7164,Z3319,Z3319⟩⟩,⟨⟨Z476,(R (R (R Z4884 u12 12) u76 76) u115 115),Z476,Z476⟩,⟨Z1288,(R Z5497 u114 114),Z1288,Z1288⟩,⟨(R Z2289 u100 100),(R Z6460 u95 95),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3591,(R Z7532 u95 95),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),(R Z5033 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5770 u117 117),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2629,(R Z6729 u52 52),Z2629,Z2629⟩,⟨Z3830,(R Z7791 u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4632 u109 109) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R Z5271 u114 114),Z973,Z973⟩,⟨Z1931,Z6000,Z1931,Z1931⟩,⟨(R u121 Z2964 121),Z6939,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5405 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z6240,Z2166,Z2166⟩,⟨Z3373,Z7226,Z3373,Z3373⟩⟩,⟨⟨Z519,(R Z4915 u114 114),Z519,Z519⟩,⟨(R u28 Z1349 28),Z5549,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2391 126),Z6520,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3668,(R Z7602 u95 95),Z3668,Z3668⟩⟩,⟨⟨Z758,Z5063,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5793 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,Z6799,Z2738,Z2738⟩,⟨Z3874,(R Z7821 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1012,Z5296,Z1012,Z1012⟩,⟨Z1971,Z6052,Z1971,Z1971⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7008 u95 95),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4824 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1193 32),Z5429,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2210,(R Z6316 u95 95),Z2210,Z2210⟩,⟨Z3445,(R Z7298 u95 95),Z3445,Z3445⟩⟩,⟨⟨Z623,(R Z4947 u115 115),Z623,Z623⟩,⟨(R u28 Z1403 28),(R Z5578 u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2454,Z6614,Z2454,Z2454⟩,⟨Z3735,(R Z7656 u95 95),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z828 1),(R Z5149 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1724 36),(R (R Z5825 u109 109) u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u63 Z2840 63),(R Z6852 u95 95),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z3980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z892,Z5201,Z892,Z892⟩,⟨(R u36 Z1823 36),(R (R Z5858 u114 114) u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2920,(R Z6883 u52 52),Z2920,Z2920⟩⟩,⟨⟨Z247,(R (R Z4769 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1073 u117 117),(R Z5368 u115 115),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2044,Z6124,Z2044,Z2044⟩,⟨(R u126 Z3205 126),Z7087,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5478,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6408,Z2245,Z2245⟩,⟨Z3521,Z7465,Z3521,Z3521⟩⟩,⟨⟨Z680,(R Z5013 u109 109),Z680,Z680⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5753 u109 109),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2506 u128 128),Z6688,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3789,(R (R Z7774 u52 52) u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4389 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R Z5231 u117 117),Z942,Z942⟩,⟨Z1885,Z5950,Z1885,Z1885⟩,⟨(R u121 Z2950 121),Z6900,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4790 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5388,Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6188,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,Z7171,Z3325,Z3325⟩⟩,⟨⟨Z486,(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),Z486,Z486⟩,⟨(R u28 Z1300 28),(R Z5503 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6476,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3596,Z7539,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R Z5038 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1569 63),(R (R Z5775 u114 114) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2635 u52 52),(R Z6755 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3839,Z7798,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4642 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z981 28),Z5275,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z6016,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6955,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5410 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,(R Z6260 u95 95),Z2180,Z2180⟩,⟨Z3382,(R Z7259 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R Z541 u76 76),Z4923,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1359,(R (R Z5560 u109 109) u114 114),Z1359,Z1359⟩,⟨Z2402,(R Z6572 u95 95),Z2402,Z2402⟩,⟨Z3689,Z7607,Z3689,Z3689⟩⟩,⟨⟨Z799,Z5071,Z799,Z799⟩,⟨(R u65 Z1689 65),Z5800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6811,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3878,Z7827,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4749 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1020 u92 92),(R (R Z5303 u115 115) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1975,(R Z6065 u95 95),Z1975,Z1975⟩,⟨(R u121 Z3047 121),Z7046,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4852 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1209,(R Z5459 u115 115),Z1209,Z1209⟩,⟨Z2220,Z6332,Z2220,Z2220⟩,⟨Z3454,Z7303,Z3454,Z3454⟩⟩,⟨⟨Z646,Z4952,Z646,Z646⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5584,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2472,Z6628,Z2472,Z2472⟩,⟨Z3754,(R Z7671 u52 52),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),(R Z5160 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R (R Z5830 u109 109) u115 115),Z1756,Z1756⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6856,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4044 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,Z5206,Z904,Z904⟩,⟨(R u36 Z1831 36),(R Z5866 u115 115),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2928 u128 128),Z6887,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z269,(R (R Z4775 u12 12) u76 76),Z269,Z269⟩,⟨Z1077,(R Z5374 u109 109),Z1077,Z1077⟩,⟨Z2070,Z6138,Z2070,Z2070⟩,⟨(R u63 Z3229 63),Z7123,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4874 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5485 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2253 36),Z6428,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3528,(R Z7481 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z696,Z5018,Z696,Z696⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5758,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u57 Z2518 57),Z6706,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3806,(R Z7779 u95 95),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4405 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,Z5259,Z964,Z964⟩,⟨Z1895,Z5964,Z1895,Z1895⟩,⟨(R u121 Z2955 121),(R Z6923 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4794 u12 12) u76 76) u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R Z5394 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6208,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,Z7207,Z3337,Z3337⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1322,(R Z5534 u109 109),Z1322,Z1322⟩,⟨Z2313,Z6489,Z2313,Z2313⟩,⟨Z3644,Z7572,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5043 u114 114) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5780 u115 115),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6761,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3859,Z7802,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4733 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R (R Z5286 u109 109) u114 114),Z997,Z997⟩,⟨Z1957,Z6028,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6983 u95 95),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4816 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5420,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,Z6276,Z2187,Z2187⟩,⟨Z3388,(R Z7264 u95 95),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4933 u117 117),Z599,Z599⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5566 u114 114),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u63 Z2418 63),(R Z6584 u95 95),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3712,(R Z7621 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5088,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1698 65),(R Z5809 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z6827 u52 52),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3882,Z7831,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4754 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z6080,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7061,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4856 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1221,(R Z5465 u109 109),Z1221,Z1221⟩,⟨Z2226,Z6352,Z2226,Z2226⟩,⟨Z3470,Z7392,Z3470,Z3470⟩⟩,⟨⟨(R Z651 u109 109),(R Z4962 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1459,(R Z5717 u109 109),Z1459,Z1459⟩,⟨(R Z2479 u64 64),Z6644,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3760,(R Z7704 u95 95),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z856 65),(R Z5172 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5838 u114 114) u115 115),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2878,Z6862,Z2878,Z2878⟩,(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,Z5190,Z879,Z879⟩,⟨Z1791,(R Z5844 u115 115),Z1791,Z1791⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6872 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4761 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,Z5325,Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z6100,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u92 92),Z7074,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1231,Z5470,Z1231,Z1231⟩,⟨Z2238,Z6372,Z2238,Z2238⟩,⟨Z3495,(R Z7457 u95 95),Z3495,Z3495⟩⟩,⟨⟨Z657,(R Z4971 u109 109),Z657,Z657⟩,⟨(R Z1471 u61 61),Z5736,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2489,Z6661,Z2489,Z2489⟩,⟨Z3778,Z7731,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4197,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u114 114),Z5220,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5906,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,(R (R (R Z4780 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨Z1087,Z5379,Z1087,Z1087⟩,⟨(R (R Z2078 u100 100) u103 103),Z6158,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7149,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4880 u12 12) u76 76) u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5494 u114 114) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2271,Z6448,Z2271,Z2271⟩,⟨Z3566,(R Z7513 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5030 u109 109) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1520 62),(R Z5766 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2585 u54 54),Z6715,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3827,(R Z7788 u95 95),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z5268,Z970,Z970⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5984,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6932,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4802 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5401,Z1129,Z1129⟩,⟨Z2160,(R Z6228 u52 52),Z2160,Z2160⟩,⟨Z3355,Z7223,Z3355,Z3355⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4901 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5546 u115 115),Z1341,Z1341⟩,⟨(R u126 Z2386 126),Z6508,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3658,(R Z7598 u95 95),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z746 71),(R Z5052 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5790 u109 109) u114 114),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2731,Z6793,Z2731,Z2731⟩,⟨Z3866,(R Z7813 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4741 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1006,(R Z5292 u114 114),Z1006,Z1006⟩,⟨Z1965,Z6041,Z1965,Z1965⟩,⟨(R u57 Z3022 57),(R Z7004 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1177 u95 95),(R Z5426 u115 115),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2198,Z6300,Z2198,Z2198⟩,⟨Z3427,Z7284,Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z4944 u109 109),Z618,Z618⟩,⟨(R u28 Z1398 28),(R Z5574 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z6600 u95 95),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3719,(R Z7652 u95 95),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z823 1),(R Z5111 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5818 u109 109) u115 115),Z1706,Z1706⟩,⟨(R u63 Z2836 63),(R Z6849 u95 95),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7847,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,Z5198,Z885,Z885⟩,⟨(R u36 Z1819 36),(R (R Z5854 u114 114) u115 115),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2914,Z6878,Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4765 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,Z5363,Z1060,Z1060⟩,⟨(R u36 Z2041 36),Z6112,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7079,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4866 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1235,(R Z5475 u114 114),Z1235,Z1235⟩,⟨Z2242,(R Z6396 u52 52),Z2242,Z2242⟩,⟨Z3503,Z7461,Z3503,Z3503⟩⟩,⟨⟨(R Z675 u46 46),Z4976,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5745 u115 115),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2503 u128 128),Z6676,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3784,(R Z7771 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5228,Z926,Z926⟩,⟨Z1876,Z5930,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z6897,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,(R (R Z4785 u12 12) u76 76),Z296,Z296⟩,⟨(R Z1102 u54 54),(R Z5385 u115 115),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2086 57),Z6176,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7166,Z3321,Z3321⟩⟩,⟨⟨Z483,(R (R (R Z4885 u12 12) u76 76) u117 117),Z483,Z483⟩,⟨(R u28 Z1289 28),(R (R Z5499 u115 115) u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6464,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3593,(R Z7534 u95 95),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z713 7),(R Z5034 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1558 32),Z5771,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2631,Z6732,Z2631,Z2631⟩,⟨Z3833,(R (R Z7792 u52 52) u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4633 u109 109) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z975 28),(R Z5272 u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6004,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2965,Z6941,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4806 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5406 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2167,Z6244,Z2167,Z2167⟩,⟨Z3375,(R Z7229 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z535,(R Z4917 u117 117),Z535,Z535⟩,⟨Z1352,(R Z5551 u109 109),Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z6524,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3670,(R (R Z7603 u52 52) u95 95),Z3670,Z3670⟩⟩,⟨⟨(R u32 Z774 32),Z5064,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1672 1),(R Z5794 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6804 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z7823,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4746 u12 12) u76 76) u115 115),Z141,Z141⟩,⟨Z1015,(R (R Z5299 u114 114) u117 117),Z1015,Z1015⟩,⟨Z1972,Z6056,Z1972,Z1972⟩,⟨(R u57 Z3032 57),(R Z7029 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4849 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1197 32),Z5454,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2212,Z6320,Z2212,Z2212⟩,⟨Z3446,Z7299,Z3446,Z3446⟩⟩,⟨⟨Z625,(R Z4948 u117 117),Z625,Z625⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5579 u115 115),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2459,Z6616,Z2459,Z2459⟩,⟨Z3737,(R Z7657 u95 95),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z830 1),(R Z5151 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1726 36),(R (R Z5826 u109 109) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2842 63),(R Z6853 u95 95),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4038 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5202 u114 114),Z895,Z895⟩,⟨(R u36 Z1825 36),(R Z5860 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2923,Z6884,Z2923,Z2923⟩⟩,⟨⟨Z259,(R (R Z4770 u12 12) u76 76),Z259,Z259⟩,⟨(R Z1074 u117 117),(R Z5369 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u36 Z2047 36),Z6128,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3207 126),Z7088,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5479,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2247 36),(R Z6416 u95 95),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3522,(R Z7466 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z683,Z5014,Z683,Z683⟩,⟨(R u62 Z1507 62),Z5754,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2507,(R Z6696 u52 52),Z2507,Z2507⟩,⟨Z3801,(R Z7775 u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,(R Z4390 u109 109),Z35,Z35⟩,⟨Z943,Z5232,Z943,Z943⟩,⟨Z1888,Z5956,Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R Z6908 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,(R Z5390 u109 109),Z1109,Z1109⟩,⟨(R u121 Z2117 121),Z6192,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7179 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1302 28),(R Z5504 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6480,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3613,Z7543,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),Z5039,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5776 u114 114),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2637 u52 52),Z6756,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3840,Z7799,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4644 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5277 u109 109),Z982,Z982⟩,⟨Z1952,Z6020,Z1952,Z1952⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6957 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4810 u12 12) u76 76),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1148 7),(R Z5412 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,Z6264,Z2183,Z2183⟩,⟨Z3384,(R Z7261 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R Z543 u76 76),(R Z4929 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1360,(R (R Z5561 u109 109) u115 115),Z1360,Z1360⟩,⟨(R u63 Z2404 63),(R Z6576 u95 95),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3707,Z7608,Z3707,Z3707⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5078,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1692 65),(R Z5804 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2812 126),Z6813,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3879,(R Z7828 u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4751 u12 12) u76 76),Z179,Z179⟩,⟨(R Z1021 u92 92),(R Z5305 u115 115),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1976,(R Z6068 u95 95),Z1976,Z1976⟩,⟨(R u121 Z3048 121),Z7054,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R Z5460 u117 117),Z1212,Z1212⟩,⟨Z2222,Z6340,Z2222,Z2222⟩,⟨Z3456,(R Z7366 u95 95),Z3456,Z3456⟩⟩,⟨⟨(R Z647 u109 109),Z4955,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1447,(R Z5712 u115 115),Z1447,Z1447⟩,⟨(R (R Z2475 u46 46) u64 64),Z6632,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3756,(R Z7687 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R Z5161 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5832 u109 109) u117 117),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6858,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z5208,Z907,Z907⟩,⟨(R u36 Z1833 36),(R Z5869 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2929 u128 128),Z6888,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z270,(R (R (R Z4776 u12 12) u76 76) u109 109),Z270,Z270⟩,⟨Z1078,Z5375,Z1078,Z1078⟩,⟨Z2071,Z6140,Z2071,Z2071⟩,⟨(R u63 Z3230 63),(R Z7137 u95 95),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5486 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,Z6432,Z2254,Z2254⟩,⟨Z3531,(R Z7484 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R Z699 u94 94),Z5019,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5759,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6708,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3808,(R (R Z7780 u52 52) u95 95),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u115 115),(R Z5260 u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6924,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R Z5395 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨Z3341,Z7215,Z3341,Z3341⟩⟩,⟨⟨Z491,(R (R (R Z4895 u12 12) u76 76) u115 115),Z491,Z491⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5537 u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6492,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,(R Z7576 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),(R Z5044 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 Z1614 32),(R Z5781 u115 115),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2714 u114 114) u115 115),(R Z6762 u52 52),(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3860,Z7808,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4734 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,(R (R Z5287 u109 109) u115 115),Z999,Z999⟩,⟨Z1959,Z6030,Z1959,Z1959⟩,⟨Z3018,Z6985,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4817 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5421,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,Z6284,Z2188,Z2188⟩,⟨Z3412,Z7265,Z3412,Z3412⟩⟩,⟨⟨Z605,Z4935,Z605,Z605⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5568 u117 117),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u63 Z2420 63),(R Z6585 u95 95),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3713,Z7624,Z3713,Z3713⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5091,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5811 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z6831,Z2825,Z2825⟩,⟨Z3883,(R Z7832 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4757 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1027,(R Z5319 u109 109),Z1027,Z1027⟩,⟨(R u7 Z1987 7),Z6084,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7063,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4857 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,Z5466,Z1224,Z1224⟩,⟨Z2232,Z6356,Z2232,Z2232⟩,⟨Z3471,(R Z7435 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z652,Z4963,Z652,Z652⟩,⟨Z1461,(R Z5719 u114 114),Z1461,Z1461⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6648 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3762,Z7705,Z3762,Z3762⟩⟩,⟨⟨Z859,(R (R Z5179 u114 114) u117 117),Z859,Z859⟩,⟨(R Z1763 u114 114),(R (R Z5839 u114 114) u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2888,Z6864,Z2888,Z2888⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36011 ok36011)
