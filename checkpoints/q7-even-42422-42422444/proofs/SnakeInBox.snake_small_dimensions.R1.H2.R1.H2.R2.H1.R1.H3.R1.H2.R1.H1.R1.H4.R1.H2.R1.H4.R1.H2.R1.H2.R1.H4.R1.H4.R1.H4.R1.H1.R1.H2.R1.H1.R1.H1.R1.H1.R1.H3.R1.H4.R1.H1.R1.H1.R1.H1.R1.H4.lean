import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26238 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1106006) (lf 155653) (lf 155653)) (node (lf 810742502202319010) (lf 119860458373196) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 130305886871749) (lf 8191020978444014092300) (lf 130305886871749) (lf 130305886871749)) (lf 2007253)) (node (node (lf 42334217805837) (lf 119853479051275) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 9150566961834990714964) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9003002018649834291348) (lf 7969849206241004863510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1103490770692259866) (lf 3959857203) (lf 3959857203)) (node (lf 14967062686) (lf 7969885243834116915238) (lf 14967062686) (lf 14967062686)) (lf 3342673)) (node (node (lf 121506572230797) (lf 9150666019036560490540) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 7231799291609604079624) (lf 14161600707) (lf 14161600707)) (lf 130857723248842) (lf 3359103))) (node (node (node (lf 1335435) (lf 16107266160) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 15435874390) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302214727) (lf 7010501415318493364236) (lf 5302214727) (lf 5302214727)) (lf 136905708437720)) (node (node (lf 139275) (lf 92369446043676) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 131948912345174) (lf 4228259887) (lf 4228259887)) (node (lf 8120967257) (lf 7674638252865355120666) (lf 8120967257) (lf 8120967257)) (lf 3391789)) (node (node (lf 99516339626117) (lf 9150503887250951602216) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 1103489672254357546) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6913040483) (lf 1044939578966261808) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 12819095707) (lf 8265060178308352278580) (lf 12819095707) (lf 12819095707)) (node (lf 112163408068740) (lf 7305658325498614562824) (lf 112163408068740) (lf 112163408068740)) (lf 16175194287) (lf 1008892084880637963))) (node (node (node (lf 11074084997) (lf 1008911876090232843) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 136354877866086) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085556881) (lf 7969786150348663422988) (lf 123709085556881) (lf 123709085556881)) (lf 3293443)) (node (node (lf 1433759) (lf 131951865233436) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1103464381204840456) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 8191102056431446442020) (lf 120410684874907) (lf 120410684874907)) (lf 3227961)) (node (node (lf 1220745) (lf 810742497637990444) (lf 1220745) (lf 1220745)) (node (lf 102816351084699) (lf 1103490773510832196) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400238163494748198) (lf 7674737351848366751806) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424615)) (node (node (lf 15101075601) (lf 1080962874132316212) (lf 15101075601) (lf 15101075601)) (node (lf 5436399625) (lf 7305793433487435923464) (lf 5436399625) (lf 5436399625)) (lf 132507057856689) (lf 1035920282332479528))) (node (node (node (lf 1122313) (lf 116554944118795) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 1008918473160179788) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 8781559983183671934988) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 1450129) (lf 7527046293573482151976) (lf 1450129) (lf 1450129)) (node (lf 106114751766697) (lf 1103463281961631756) (lf 106114751766697) (lf 106114751766697)) (node (lf 8265136760400524181660) (lf 8191246171619522560036) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227975)) (node (node (lf 120409073868947) (lf 9150503889449974857772) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935485086) (lf 127557308424272) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870068535266164902) (lf 8781623064364780814404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 8191327221019652587528) (lf 14698520779) (lf 14698520779)) (lf 2023669) (lf 98961818288139)))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 131955086458956) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724033677) (lf 7010438364923710062604) (lf 114912724033677) (lf 114912724033677)) (lf 8121147495)) (node (node (lf 112709673787525) (lf 1035951066443415563) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 1117009263874310228) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1044942875756363798) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 46732801187861) (lf 11275108392) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 1103489671851704356) (lf 12148170915) (lf 12148170915)) (node (lf 193520556818520) (lf 8191327237512327004198) (lf 193520556818520) (lf 193520556818520)) (lf 3473749)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1044917586049024008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130857051963562) (lf 3473791))) (node (node (node (lf 1597603) (lf 16644137080) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 14630551642) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 8191102043237306908684) (lf 7449731143) (lf 7449731143)) (lf 2007277)) (node (node (lf 253963) (lf 94568469331996) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 1008926170010091610) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 7969849208440028119066) (lf 16711950553) (lf 16711950553)) (lf 3178801)) (node (node (lf 7822230220957683957892) (lf 9150539916047970631720) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120606761) (lf 1103489672657010736) (lf 8120606761) (lf 8120606761)) (node (lf 15504007363) (lf 7969885249331675054128) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 14966841503) (lf 9150503893848021368884) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1044926382142177288) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 1116978477548142603))) (node (node (node (lf 13221601413) (lf 954875276826345483) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 8855355995265201438784) (lf 128104984289445) (lf 128104984289445)) (node (lf 131955422757008) (lf 7674701295563557027852) (lf 131955422757008) (lf 131955422757008)) (lf 3383707)) (node (node (lf 3288473613) (lf 981870486714236956) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 1103478674856214536) (lf 62125695672361) (lf 62125695672361)) (node (lf 990912328639266970) (lf 7969759141945038684196) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391803)) (node (node (lf 118757323341960) (lf 105564659515436) (lf 118757323341960) (lf 118757323341960)) (node (lf 102816283967642) (lf 134705745264708) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407277777063) (lf 7969930293024530235454) (lf 131407277777063) (lf 131407277777063)) (lf 3342703)) (node (node (lf 2885984291) (lf 8486484157588052852788) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 8191237149027105013768) (lf 5973254153) (lf 5973254153)) (lf 1085498367919587504) (lf 11543863340))) (node (node (node (lf 756683911430455428) (lf 1117009263874179083) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649251) (lf 9150593979034708475980) (lf 102816082649251) (lf 102816082649251)) (node (lf 46734814781461) (lf 8781650055176219508748) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 1543675923) (lf 8486276985408123666472) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 936825696159399948) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690001999) (lf 1044957170347261988) (lf 53332690001999) (lf 53332690001999)) (lf 3490121)) (node (node (lf 8043618171440365453450) (lf 9150539918246993887276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 134705745428568) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904835915945) (lf 1044949476047454278) (lf 136904835915945) (lf 136904835915945)) (lf 3449251)) (node (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 5534689831825006821388) (lf 44535388921925) (lf 44535388921925)) (lf 2023651) (lf 1116991671687872519)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253702) (lf 123159530176596) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8117504253868195217548) (lf 6272586616372495335436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986798679)) (node (node (lf 95118293049477) (lf 126452897726564) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 1035947767908483158) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973401685) (lf 1044949472826228758) (lf 5973401685) (lf 5973401685)) (lf 3260711)) (node (node (lf 99516339626131) (lf 8855274917277769089064) (lf 99516339626131) (lf 99516339626131)) (node (lf 837768498751226002) (lf 134705745002532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025179345) (lf 7010555475006696325162) (lf 123710025179345) (lf 123710025179345)) (lf 3408215)) (node (node (lf 4228112407) (lf 12080414772) (lf 4228112407) (lf 4228112407)) (node (lf 6778626117) (lf 7969687068957837836296) (lf 6778626117) (lf 6778626117)) (lf 16175177933) (lf 10470088732))) (node (node (node (lf 2483101701) (lf 981886979388424203) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 15033204832) (lf 2751782921) (lf 2751782921)) (node (lf 6510223437) (lf 7453250294686092181516) (lf 6510223437) (lf 6510223437)) (lf 7449862207)) (node (node (lf 1187979) (lf 9150395794262824747036) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1117012562409193562) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275530) (lf 8191246166121964421146) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375413)) (node (node (lf 1252047977422446598) (lf 1035920280117755944) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1405189058732654632) (lf 1103500667773452336) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1603345245797105732) (lf 8191327243009885143088) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3375461)) (node (node (lf 15101075615) (lf 954862083760619572) (lf 15101075615) (lf 15101075615)) (node (lf 13356253318) (lf 7969786148149640167432) (lf 13356253318) (lf 13356253318)) (lf 1657386792661942320) (lf 11274616843))) (node (node (node (lf 73735) (lf 112159246549068) (lf 73735) (lf 73735)) (node (lf 1044931881915957412) (lf 1080969471202082880) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (lf 3260681)) (node (node (lf 5436219409) (lf 9150566931048665137180) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491191848) (lf 1103490769484300296) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832853197) (lf 8191147092427720228900) (lf 14832853197) (lf 14832853197)) (lf 3522875)) (node (node (lf 85232590831888008332066826) (lf 123156845821996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592287) (lf 1103503967784779846) (lf 4362592287) (lf 4362592287)) (node (lf 127008828350631) (lf 7674737355146901635140) (lf 127008828350631) (lf 127008828350631)) (lf 3457393)) (node (node (lf 11476967587) (lf 1035926877187637300) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061658411016) (lf 7969885227341442498568) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 958547) (lf 1080958476085461003))) (node (node (node (lf 352267) (lf 123151745466379) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 9150621000632472748108) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 7969930269934786052116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277079)) (node (node (lf 10403094675) (lf 7822230227550390878248) (lf 10403094675) (lf 10403094675)) (node (lf 132503030800529) (lf 1103489670777962516) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376087631) (lf 8191147093527231856678) (lf 6376087631) (lf 6376087631)) (lf 3293515)) (node (node (lf 156132597514260) (lf 1080958476085805100) (lf 156132597514260) (lf 156132597514260)) (node (lf 4765294659) (lf 7231754255613330292744) (lf 4765294659) (lf 4765294659)) (node (lf 131957033582760) (lf 1044957172628963398) (lf 131957033582760) (lf 131957033582760)) (lf 3219847)) (node (node (lf 95119098552483) (lf 119859653066816) (lf 95119098552483) (lf 95119098552483)) (node (lf 1495239061920104516) (lf 6272559594774731063308) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1859763) (lf 12886007872)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 136353669906516) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898083468) (lf 7453178237092054122508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1693419988264583256)) (node (node (lf 7526974222789667537028) (lf 136347495727115) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 1035951066443415638) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901719) (lf 7010528444612839030810) (lf 8120901719) (lf 8120901719)) (lf 3195179)) (node (node (lf 14295474325) (lf 9150449844055423057960) (lf 14295474325) (lf 14295474325)) (node (lf 11363716796102272647188) (lf 1103496269055787046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305041) (lf 1044939578563608618) (lf 15101305041) (lf 15101305041)) (lf 3359067)) (node (node (lf 1302679) (lf 837768493448773684) (lf 1302679) (lf 1302679)) (node (lf 117111747289283) (lf 7969732104954111623176) (lf 117111747289283) (lf 117111747289283)) (lf 7584211047) (lf 864776894657298443))) (node (node (node (lf 4630618117) (lf 954868679756480523) (lf 4630618117) (lf 4630618117)) (node (lf 3288670217) (lf 15435874404) (lf 3288670217) (lf 3288670217)) (node (lf 6510223377) (lf 8781415867995595816972) (lf 6510223377) (lf 6510223377)) (lf 210014103650366)) (node (node (lf 1302667) (lf 119857237147676) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9150666047623862812768) (lf 11745452199) (lf 11745452199)) (node (lf 12765570287405265141786) (lf 1044957169676173338) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506485)) (node (node (lf 14563860629) (lf 1035920280117870632) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814629402) (lf 1103490773108179006) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 7305793463174249873470) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 15101075613) (lf 981883680853770292) (lf 15101075613) (lf 15101075613)) (node (lf 5436399685) (lf 7231979435594699227144) (lf 5436399685) (lf 5436399685)) (lf 132507192074449) (lf 92368037134376))) (node (node (node (lf 1122439) (lf 116554004594699) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 8265096220299510841420) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 7969885229540465754124) (lf 6107619411) (lf 6107619411)) (lf 3244301)) (node (node (lf 14026940557) (lf 1116978477548732444) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 1103503963624030216) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101304989) (lf 7674728330355460833316) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 102814874558611) (lf 136350985551916) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 972891876573773904) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394310) (lf 8191291225207982391364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359091)) (node (node (lf 12013854883) (lf 9150666023434607001652) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500821782538) (lf 7969903241739952013320) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 811091) (lf 837768490630152203))) (node (node (node (lf 1400971) (lf 131948912230411) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 1035944469373567060) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 7969741119849947774998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293467)) (node (node (lf 12013723795) (lf 9150395800859894513704) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 1103489670912180246) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15034212570) (lf 7305793449980110340134) (lf 15034212570) (lf 15034212570)) (lf 3457357)) (node (node (lf 10537361557) (lf 1035922479141126188) (lf 10537361557) (lf 10537361557)) (node (lf 13624713411) (lf 7969624018563054534664) (lf 13624713411) (lf 13624713411)) (node (lf 15906463915) (lf 8781650092559614853200) (lf 15906463915) (lf 15906463915)) (lf 3441021)) (node (node (lf 95119098552453) (lf 131954281152576) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495239061920055308) (lf 7305577262904345001996) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 958565) (lf 13691347020))))) (node (node (node (node (node (lf 286725) (lf 704523) (lf 286725) (lf 286725)) (node (lf 774711505958748292) (lf 123158993305676) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713566560397) (lf 1044916486805815308) (lf 112713566560397) (lf 112713566560397)) (lf 2007221)) (node (node (lf 81000833945388945089052676) (lf 1035947767908483083) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 8855446078252865290324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775721031) (lf 8191210135125922136086) (lf 52232775721031) (lf 52232775721031)) (lf 3473693)) (node (node (lf 1220629) (lf 11274993704) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 999883787524096026) (lf 3557187619) (lf 3557187619)) (node (lf 1843297) (lf 8191246172719034187814) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 10537312397) (lf 102266661453876) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 7305586267904576503816) (lf 15235342531) (lf 15235342531)) (lf 130857723248810) (lf 3383707))) (node (node (node (lf 1597579) (lf 16643981319) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 16107044950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 7305649320498383061004) (lf 6375989323) (lf 6375989323)) (lf 1121531563521933528)) (node (node (lf 253969) (lf 8043537106642709839900) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 136347495727190) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 7969786158045244817434) (lf 136904298930389) (lf 136904298930389)) (lf 3457325)) (node (node (lf 117108525670533) (lf 954855485751328808) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 1103490771766001706) (lf 134152566636692) (lf 134152566636692)) (node (lf 6778806339) (lf 7305793455477668479024) (lf 6778806339) (lf 6778806339)) (lf 3539291)) (node (node (lf 14966579355) (lf 918833286741590068) (lf 14966579355) (lf 14966579355)) (node (lf 116561454579844) (lf 7674593206973476683784) (lf 116561454579844) (lf 116561454579844)) (lf 132507192058031) (lf 85768618082315))) (node (node (node (lf 13221568645) (lf 105559827677195) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 136355548954736) (lf 128104984289447) (lf 128104984289447)) (node (lf 132505178579089) (lf 7231979437793722482700) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 783713206245867654) (lf 136349911810076) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 16040583343) (lf 1103472077786349576) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867210) (lf 1044926384021225508) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277113)) (node (node (lf 1777813) (lf 8855247897879028072492) (lf 1777813) (lf 1777813)) (node (lf 104466155454634) (lf 1103496271069052996) (lf 104466155454634) (lf 104466155454634)) (node (lf 128108608643271) (lf 7969885257028256448574) (lf 128108608643271) (lf 128108608643271)) (lf 3457383)) (node (node (lf 1008911880251736208) (lf 1116991671688151092) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5973270537) (lf 7453367386077380771848) (lf 5973270537) (lf 5973270537)) (lf 132507057660081) (lf 1035920282600914984))) (node (node (node (lf 9740061023700435124228) (lf 1035944471588290644) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 1035940071327055948) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 8191291194421656813580) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 1712273) (lf 7822194198753371848744) (lf 1712273) (lf 1712273)) (node (lf 97318390276241) (lf 1103473177566429196) (lf 97318390276241) (lf 97318390276241)) (node (lf 1826911) (lf 8191291207615796346916) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 6862900449933387776138) (lf 954857684774584364) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 134705745363024) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870067985174806694) (lf 7969903275824812474438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1044953869933281288) (lf 14698504387) (lf 14698504387)) (lf 2007267) (lf 98962757812235)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 136353133035596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121510062301325) (lf 7453160222693544607756) (lf 121510062301325) (lf 121510062301325)) (lf 8121147479)) (node (node (lf 95118293082253) (lf 1080987063388209163) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 8855473099850629562452) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215151174) (lf 7674737329858134196246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407)) (node (node (lf 10182981046450943836164) (lf 126455112319016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 1103490771363348516) (lf 12148170899) (lf 12148170899)) (node (lf 193520556818512) (lf 1044953871946547238) (lf 193520556818512) (lf 193520556818512)) (lf 3490133)) (node (node (lf 2080595991) (lf 12080300084) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 6272586614173472079880) (lf 1613893) (lf 1613893)) (lf 1974509) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 918836583665713163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 126458467762266) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 7010528436916257636364) (lf 7449862223) (lf 7449862223)) (lf 2007261)) (node (node (lf 385035) (lf 9150359765465805717532) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 8486511200076538052698) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 8191210137324945391642) (lf 136354476007636) (lf 136354476007636)) (lf 3211569)) (node (node (lf 1252017190627065862) (lf 981877083784003624) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8120705065) (lf 1103490772168654896) (lf 8120705065) (lf 8120705065)) (node (lf 15504007331) (lf 8191246178216592326704) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 1302685) (lf 954862082821095476) (lf 1302685) (lf 1302685)) (node (lf 5839052867) (lf 7231916385199915925512) (lf 5839052867) (lf 5839052867)) (lf 62129856716849) (lf 774711504212951080))) (node (node (node (lf 11074183301) (lf 112155958018059) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 8265096213702441074752) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898653840) (lf 7969849200743446724620) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3178761)) (node (node (lf 5435957261) (lf 1080949679992782876) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 855758703843328008) (lf 62126769446957) (lf 62126769446957)) (node (lf 999919527894007962) (lf 7010555471708161441828) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440955)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1103512763743715396) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 1044949475510583358) (lf 135805324288199) (lf 135805324288199)) (lf 3375473)) (node (node (lf 2886000675) (lf 8855419039062914973748) (lf 2886000675) (lf 2886000675)) (node (lf 5973352457) (lf 1044942874816839688) (lf 5973352457) (lf 5973352457)) (lf 1085498367919390896) (lf 918828887084204043))) (node (node (node (lf 1138699) (lf 119855827861590) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 1035940071327170636) (lf 12550791339) (lf 12550791339)) (node (lf 12544308436063486623812) (lf 8191210134026410508308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162391)) (node (node (lf 1812111379) (lf 9150359772062875484200) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1103496267310956556) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338135) (lf 7231916401692590342182) (lf 6510338135) (lf 6510338135)) (lf 3162443)) (node (node (lf 8043618172539877081226) (lf 1008900880974135340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575601) (lf 1103512765085892696) (lf 12953575601) (lf 12953575601)) (node (lf 136905372803241) (lf 8781587036667273412678) (lf 136905372803241) (lf 136905372803241)) (lf 3473785)) (node (node (lf 55528894308389) (lf 112163071557696) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 5682263784414951669772) (lf 44535388921869) (lf 44535388921869)) (lf 2023635) (lf 1116991671687872523)))) (node (node (node (node (lf 1204357) (lf 1106020) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 14227898452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 7010456379322219577356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712130791)) (node (node (lf 112711552835717) (lf 126450683117579) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 1080983764853276758) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 8191327228716233981974) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 117108525670547) (lf 9150422822457658785832) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 1103478676869480486) (lf 1482805) (lf 1482805)) (node (lf 15101321433) (lf 7305703380186586021930) (lf 15101321433) (lf 15101321433)) (lf 3424599)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 7231862342004387381256) (lf 6778691653) (lf 6778691653)) (lf 16175177901) (lf 10469212171))) (node (node (node (lf 4630585349) (lf 102261292744715) (lf 4630585349) (lf 4630585349)) (node (lf 3288670245) (lf 126458870415456) (lf 3288670245) (lf 3288670245)) (node (lf 7583965261) (lf 7674611223571009454092) (lf 7583965261) (lf 7583965261)) (lf 210014640652382)) (node (node (lf 1187975) (lf 112160655638556) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1035951066443448416) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275482) (lf 8191291202118238208026) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391797)) (node (node (lf 10256777031044682629126) (lf 1080956277062549544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 134705745100848) (lf 1531963) (lf 1531963)) (node (lf 1603345245797105700) (lf 1044953872617635888) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3391845)) (node (node (lf 1286289) (lf 8486457135990288580660) (lf 1286289) (lf 1286289)) (node (lf 126457193447558) (lf 8191147077034557440008) (lf 126457193447558) (lf 126457193447558)) (lf 202317723467824) (lf 11275427880))) (node (node (node (lf 188423) (lf 112156897542155) (lf 188423) (lf 188423)) (node (lf 1044928033423917192) (lf 9150593972437638709312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107603027) (lf 7969876222341210996748) (lf 6107603027) (lf 6107603027)) (lf 3293449)) (node (node (lf 9731940489) (lf 8486511165991677591580) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 1103492968507588616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832853149) (lf 7674701308757696561188) (lf 14832853149) (lf 14832853149)) (lf 3244351)) (node (node (lf 85232590957989897410068490) (lf 11543543852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 134705745281094) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805726941383) (lf 7969885260326791331908) (lf 135805726941383) (lf 135805726941383)) (lf 3482023)) (node (node (lf 12013838499) (lf 1080962874132430900) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8191246156226359771144) (lf 1663051) (lf 1663051)) (lf 974947) (lf 12080701492))) (node (node (node (lf 614411) (lf 126452897726550) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 9150666036628746534988) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486509076) (lf 8191327227616722354196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3293463)) (node (node (lf 12013707411) (lf 810740297675210792) (lf 12013707411) (lf 12013707411)) (node (lf 7084346957107568115856) (lf 1103490770289606676) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376054863) (lf 1044931881713664038) (lf 6376054863) (lf 6376054863)) (lf 3342667)) (node (node (lf 156132597514252) (lf 1116987273641639980) (lf 156132597514252) (lf 156132597514252)) (node (lf 5033730115) (lf 7305541231908302716936) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093864) (lf 8191327260602071187536) (lf 136355080093864) (lf 136355080093864)) (lf 3375485)) (node (node (lf 99517145063587) (lf 123158187999296) (lf 99517145063587) (lf 99517145063587)) (node (lf 12248998395249496195084) (lf 6493920523659648335884) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1728691) (lf 12885426187)))) (node (node (node (node (lf 1335431) (lf 15436177510) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 14630469718) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436465227) (lf 7674539165976971395084) (lf 5436465227) (lf 5436465227)) (lf 136905775456473)) (node (node (lf 7527046280383705464964) (lf 136348770959460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1080987063388209238) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 7674611231267590848538) (lf 6510288981) (lf 6510288981)) (lf 3244331)) (node (node (lf 12147925125) (lf 7822338313941447966760) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 1103500667102363686) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272273) (lf 7969885246033140170794) (lf 15101272273) (lf 15101272273)) (lf 3391835)) (node (node (lf 1564831) (lf 9150449850652492824628) (lf 1564831) (lf 1564831)) (node (lf 117111747289221) (lf 8191093033839028895752) (lf 117111747289221) (lf 117111747289221)) (lf 7584211023) (lf 918820090991050763))) (node (node (node (lf 2483200005) (lf 105562176667712) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 16107044964) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965201) (lf 7010555458514021908492) (lf 7583965201) (lf 7583965201)) (lf 3187075)) (node (node (lf 1433739) (lf 123155772080156) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1080990361923141732) (lf 12819226795) (lf 12819226795)) (node (lf 121510733373595) (lf 8781650062872800903194) (lf 121510733373595) (lf 121510733373595)) (lf 3522869)) (node (node (lf 1237129) (lf 1116985074618499112) (lf 1237129) (lf 1237129)) (node (lf 1414164371814563866) (lf 909831586185822270) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808136231) (lf 7674728344649111994430) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 1581201) (lf 1008905279020646452) (lf 1581201) (lf 1581201)) (node (lf 5973270597) (lf 7305766411889671651336) (lf 5973270597) (lf 5973270597)) (lf 132507192074417) (lf 1008898684568207400))) (node (node (node (lf 1237127) (lf 981901273039798283) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 8486457149184428113996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 8191246158425383026700) (lf 14698586323) (lf 14698586323)) (lf 3326221)) (node (node (lf 1187977) (lf 9150620974244193681436) (lf 1187977) (lf 1187977)) (node (lf 106114751783085) (lf 134705744773128) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804045) (lf 7969876235535350530084) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 120407060603027) (lf 864785692227010604) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583406) (lf 1103500669920936016) (lf 105565935583406) (lf 105565935583406)) (node (lf 9076870068535266394278) (lf 1044949475913236548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473779)) (node (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 7969930263337716285448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 811059) (lf 918833285130780683))) (node (node (node (lf 1663115) (lf 136348502523990) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1080980466318360660) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406036) (lf 7305703369191469744150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326235)) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497287824) (lf 1103490770423824406) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123160269373598) (lf 7674728331454972461094) (lf 123160269373598) (lf 123160269373598)) (lf 3490125)) (node (node (lf 10537361549) (lf 1116987273641754668) (lf 10537361549) (lf 10537361549)) (node (lf 14161584323) (lf 7305577260705321746440) (lf 14161584323) (lf 14161584323)) (node (lf 16040878283) (lf 1044957173836922968) (lf 16040878283) (lf 16040878283)) (lf 3473789)) (node (node (lf 99517145063557) (lf 136352327729216) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082885) (lf 7453151215494289850380) (lf 114912724082885) (lf 114912724082885)) (lf 958549) (lf 14228185172))))) (node (node (node (node (node (lf 155659) (lf 1138774) (lf 155659) (lf 155659)) (node (lf 810740302977712260) (lf 13691027532) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301381) (lf 8781316788803793485836) (lf 121510062301381) (lf 121510062301381)) (lf 2023543)) (node (node (lf 81000834017446539126980612) (lf 1117012562409111563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 9150593983432754987092) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 7305793441184017317910) (lf 52232775720983) (lf 52232775720983)) (lf 3490077)) (node (node (lf 29139004465171) (lf 119858042454056) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 1103473179177041956) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018385) (lf 7969930279830390702118) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 14832345229) (lf 105565196386356) (lf 14832345229) (lf 14832345229)) (node (lf 14161633475) (lf 7969669054559328321544) (lf 14161633475) (lf 14161633475)) (lf 130857723052202) (lf 3408255))) (node (node (node (lf 1335443) (lf 16644104312) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 16643981398) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 7969732107153134878732) (lf 7449731147) (lf 7449731147)) (lf 136905574121688)) (node (node (lf 385041) (lf 756690506016423964) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1080990361923141718) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 8191147086930162090010) (lf 15101272277) (lf 15101272277)) (lf 3506477)) (node (node (lf 117110136348821) (lf 954855486690852904) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362510377) (lf 1103496269324222506) (lf 4362510377) (lf 4362510377)) (node (lf 6778806307) (lf 7969876242132420296752) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 12819095703) (lf 8486421107193269551156) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 7969741112153366380552) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040911023) (lf 1035913683047514123))) (node (node (node (lf 10000375941) (lf 1080969471201902603) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 918836584336949306) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429430988) (lf 7305766414088694906892) (lf 131956429430988) (lf 131956429430988)) (lf 3416479)) (node (node (lf 1187857) (lf 9150449837458353291292) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1103473177297993736) (lf 1450033) (lf 1450033)) (node (lf 999920078253867162) (lf 7010528450110397169700) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309881)) (node (node (lf 14563844233) (lf 9150395803058917769260) (lf 14563844233) (lf 14563844233)) (node (lf 104466155454618) (lf 1103500669115629636) (lf 104466155454618) (lf 104466155454618)) (node (lf 128108608643239) (lf 8191246185913173721150) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)) (node (node (lf 1335331) (lf 8265123228703135580212) (lf 1335331) (lf 1335331)) (node (lf 5973352517) (lf 7674728314962298044424) (lf 5973352517) (lf 5973352517)) (lf 132506789224625) (lf 1080956278606266408))) (node (node (node (lf 11342520453) (lf 1035944469373550603) (lf 11342520453) (lf 11342520453)) (node (lf 11611234467) (lf 1080976068271849548) (lf 11611234467) (lf 11611234467)) (node (lf 1744981) (lf 8191327223218675843084) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 14027202705) (lf 774711500656181288) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1103489670241091596) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690034775) (lf 8191327236412815376420) (lf 53332690034775) (lf 53332690034775)) (lf 3408201)) (node (node (lf 8043492070650799079562) (lf 8265096202707324796972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1103512764549021776) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 7969930297422576746566) (lf 136905372803303) (lf 136905372803303)) (lf 3408249)) (node (node (lf 55528357404707) (lf 12483067962) (lf 55528357404707) (lf 55528357404707)) (node (lf 981896882577490058) (lf 8781623031379431981064) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007251) (lf 1035926877187244043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 14227783764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 8781325796003048243212) (lf 121509793800333) (lf 121509793800333)) (lf 974951)) (node (node (lf 112710479126669) (lf 1117015861950873696) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 9150666041026793046100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 7969885235038023893014) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 12147925139) (lf 131952670539816) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 1103496268921569316) (lf 12550824099) (lf 12550824099)) (node (lf 193520556769360) (lf 8781623047872106397734) (lf 193520556769360) (lf 193520556769360)) (lf 3539285)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 7305604282303086018568) (lf 46734412128323) (lf 46734412128323)) (lf 1941709) (lf 3539327))) (node (node (node (lf 872488965) (lf 954865381221548043) (lf 872488965) (lf 872488965)) (node (lf 3288670247) (lf 131956025983066) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 7231889365801174908940) (lf 1712209) (lf 1712209)) (lf 1941725)) (node (node (lf 647215) (lf 98966515908636) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 8855446081551400173658) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 7674737332057157451802) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 10256777031044682629126) (lf 1008898681950879784) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171528109326376) (lf 936845487368699952) (lf 171528109326376) (lf 171528109326376)) (node (lf 1859779) (lf 7969930285327948841008) (lf 1859779) (lf 1859779)) (lf 3490145)) (node (node (lf 1581215) (lf 8043735278220454035508) (lf 1581215) (lf 1581215)) (node (lf 6912925767) (lf 7305703361494888349704) (lf 6912925767) (lf 6912925767)) (lf 202317723713616) (lf 810740301231980584))) (node (node (node (lf 13221666949) (lf 981896874993221643) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 9150539929242110165056) (lf 128104984289417) (lf 128104984289417)) (node (lf 131956429430928) (lf 8191210129628363997196) (lf 131956429430928) (lf 131956429430928)) (lf 3211529)) (node (node (lf 3288473609) (lf 1116978477548617756) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446953) (lf 1103486371437723656) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305051) (lf 7305703376888051138596) (lf 15101305051) (lf 15101305051)) (lf 3473723)) (node (node (lf 50031738724379) (lf 11543429164) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 1103496271203270726) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 8191327250706466537534) (lf 128108608413863) (lf 128108608413863)) (lf 3408241)) (node (node (lf 3422904355) (lf 8855446060660679245876) (lf 3422904355) (lf 3422904355)) (node (lf 1477229061658427460) (lf 7453376393276635529224) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 1085498367650955440) (lf 981879282806915083))) (node (node (node (lf 106507) (lf 119852807929867) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 1080976068271964236) (lf 12550758563) (lf 12550758563)) (node (lf 12544308436063486623764) (lf 7674737328758622568468) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211543)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (node (lf 106114751733905) (lf 1103500665357533196) (lf 106114751733905) (lf 106114751733905)) (node (lf 53332690001951) (lf 7305703377987562766374) (lf 53332690001951) (lf 53332690001951)) (lf 3195211)) (node (node (lf 1286173) (lf 94564711579692) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 134706148212846) (lf 12953567408) (lf 12953567408)) (node (lf 136355549880550) (lf 8191327255104513048646) (lf 136355549880550) (lf 136355549880550)) (lf 3506553)) (node (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (lf 2023603) (lf 12482723851)))) (node (node (node (node (lf 1335429) (lf 819211) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 126458065109076) (lf 96218610196643) (lf 96218610196643)) (node (lf 8707854109071898132620) (lf 7231817308207136849932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16645021926)) (node (node (lf 112711552966797) (lf 131948912345099) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 1117012562409111638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510288983) (lf 1044953870872805398) (lf 6510288983) (lf 6510288983)) (lf 3326247)) (node (node (lf 117110136283283) (lf 7527136365566029725736) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 1103489671985922086) (lf 3557187605) (lf 3557187605)) (node (lf 15101321425) (lf 7969786166841337839658) (lf 15101321425) (lf 15101321425)) (lf 3473751)) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 7305649318299359805448) (lf 55531042086981) (lf 55531042086981)) (lf 15906480301) (lf 10470121500))) (node (node (node (lf 1409392645) (lf 1080966172666970123) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 131956428636256) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 7969759128750899150860) (lf 62128917192781) (lf 62128917192781)) (lf 210014640652350)) (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1080987063388242016) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224209946) (lf 8191327230915257237530) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424565)) (node (node (lf 86871553228934) (lf 1116985074618384424) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 1103512762401538096) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604253569890156580) (lf 8781623053369664536624) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424613)) (node (node (lf 1581213) (lf 8855392017465150701620) (lf 1581213) (lf 1581213)) (node (lf 15436669062) (lf 1044931879700398088) (lf 15436669062) (lf 15436669062)) (lf 132507192107241) (lf 954855489039663144))) (node (node (node (lf 319495) (lf 1035940071326973963) (lf 319495) (lf 319495)) (node (lf 1044931881915957384) (lf 1035933474257403968) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5704933443) (lf 7453376395475658784780) (lf 5704933443) (lf 5704933443)) (lf 3178765)) (node (node (lf 1187981) (lf 9150593952646429409308) (lf 1187981) (lf 1187981)) (node (lf 91882494649641645491191824) (lf 1103496267042521096) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101305045) (lf 7969849213937586257956) (lf 15101305045) (lf 15101305045)) (lf 3309887)) (node (node (lf 87421711769747) (lf 126455380754476) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405487) (lf 1103512763877933126) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407143297191) (lf 1044943978355015748) (lf 131407143297191) (lf 131407143297191)) (lf 3506545)) (node (node (lf 15235063971) (lf 1116991671688265780) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1044943974328483848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974931) (lf 12080021515))) (node (node (node (lf 1155211) (lf 126450683002891) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1008922871206690900) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 1044957169273520148) (lf 121510599237829) (lf 121510599237829)) (lf 3195163)) (node (node (lf 14161191059) (lf 810740298614734888) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320616) (lf 1103496267847827476) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376054815) (lf 7305766428382346068006) (lf 6376054815) (lf 6376054815)) (lf 3375437)) (node (node (lf 1279038238836817932) (lf 8486511174787770613804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 7453115184498247565320) (lf 5033746499) (lf 5033746499)) (node (lf 136355549880488) (lf 1044953874765119568) (lf 136355549880488) (lf 136355549880488)) (lf 3391869)) (node (node (lf 99517413499043) (lf 12885721152) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920104460) (lf 7010429357724455305228) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1108019663920054450) (lf 12886040640)))) (node (node (node (node (lf 1597575) (lf 16107233392) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 15033172054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 8191048000041778364428) (lf 5436465223) (lf 5436465223)) (lf 1121531563521933528)) (node (node (lf 7527046286980976582794) (lf 1080990361923141643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 1117015860944044118) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 8191120065332397817882) (lf 66526963769429) (lf 66526963769429)) (lf 3309867)) (node (node (lf 14295408773) (lf 918826688732299304) (lf 14295408773) (lf 14295408773)) (node (lf 134152566751396) (lf 134705745018918) (lf 134152566751396) (lf 134152566751396)) (node (lf 1013431976714764496) (lf 1044953872214982698) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440987)) (node (node (lf 1826975) (lf 7822338320538517733428) (lf 1826975) (lf 1826975)) (node (lf 116561924366530) (lf 1044925282630533128) (lf 116561924366530) (lf 116561924366530)) (lf 13503521126143398363182) (lf 954848888546885643))) (node (node (node (lf 9463472261) (lf 105558888153099) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 16643981412) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298487312) (lf 7305703363693911605260) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195139)) (node (node (lf 1302663) (lf 10469802012) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1103458883646619656) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 7305658340891777351716) (lf 122610245066907) (lf 122610245066907)) (lf 3178809)) (node (node (lf 1777815) (lf 98967589650476) (lf 1777815) (lf 1777815)) (node (lf 105015911276699) (lf 972881980969123902) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400242012121219142) (lf 7969876249829001691198) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359079)) (node (node (lf 1843345) (lf 98962758090804) (lf 1843345) (lf 1843345)) (node (lf 4765294601) (lf 7674701293364533772296) (lf 4765294601) (lf 4765294601)) (lf 132507191877809) (lf 1008898681950502923))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 8855392030659290234956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916739) (lf 8781541968785162420236) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 11879456905) (lf 9150666010240467468316) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1103512759717183496) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832803997) (lf 7674737337554715590692) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 120409073885339) (lf 9150449846254446313516) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 999913474338046032) (lf 105565935583390) (lf 105565935583390)) (node (lf 8781695141208057757862) (lf 8191327254005001420868) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506547)) (node (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 8191291192222633558024) (lf 120410282221763) (lf 120410282221763)) (lf 679987) (lf 954862082686615563))) (node (node (node (lf 1155085) (lf 136347495612427) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 1117009263874195540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9002984002601856041108) (lf 8191147084731138834454) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375389)) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827363070096) (lf 1103496267982045206) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123160269373598) (lf 1044942876830105638) (lf 123160269373598) (lf 123160269373598)) (lf 3539277)) (node (node (lf 14832345243) (lf 8855473077860397006892) (lf 14832345243) (lf 14832345243)) (node (lf 15235326147) (lf 7674512142180183867400) (lf 15235326147) (lf 15235326147)) (node (lf 16040681643) (lf 1071984269159415896) (lf 16040681643) (lf 16040681643)) (lf 3506557)) (node (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301387) (lf 7674512144379207122956) (lf 121510062301387) (lf 121510062301387)) (lf 958517) (lf 14227767307))))) (node (node (node (node (node (lf 286731) (lf 14630838362) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 126457528238156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 6272568601973985820684) (lf 130306155323589) (lf 130306155323589)) (lf 991351)) (node (node (lf 95117487743109) (lf 123152013983755) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1080980466318475348) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 7674728322658879438870) (lf 48934106488855) (lf 48934106488855)) (lf 3522845)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 1103478676735262756) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401457315920) (lf 8191291208715307974694) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424597)) (node (node (lf 990878240020267148) (lf 112162266251316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 8191029983444245594120) (lf 15235375299) (lf 15235375299)) (lf 129757540335786) (lf 3441023))) (node (node (node (lf 1597587) (lf 16643981323) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (lf 3113076)) (node (node (lf 90119) (lf 9150341751067296202780) (lf 90119) (lf 90119)) (node (lf 4228243499) (lf 1117024657037197398) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 7674701303260138422298) (lf 16711885013) (lf 16711885013)) (lf 3522861)) (node (node (lf 117110136283269) (lf 8486457129393218813992) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705077) (lf 1103500667370799146) (lf 8120705077) (lf 8120705077)) (node (lf 1892579) (lf 7674737344151785357360) (lf 1892579) (lf 1892579)) (lf 3375457)) (node (node (lf 14966579351) (lf 8855355988668131672116) (lf 14966579351) (lf 14966579351)) (node (lf 116561924366468) (lf 8191102041038283653128) (lf 116561924366468) (lf 116561924366468)) (lf 131957436235950) (lf 1080949679992307723))) (node (node (node (lf 11074117765) (lf 954875280248963148) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 9150539925943575281722) (lf 97318121808009) (lf 97318121808009)) (node (lf 123159329734800) (lf 7453340366678639755276) (lf 123159329734800) (lf 123159329734800)) (lf 3482023)) (node (node (lf 1140957193) (lf 9150539909450900865052) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 1103475376321282056) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253801626) (lf 7305676355290286866468) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359035)) (node (node (lf 1777801) (lf 102266124582956) (lf 1777801) (lf 1777801)) (node (lf 104466155389082) (lf 1103503967650562116) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407277777095) (lf 1044943977952362558) (lf 131407277777095) (lf 131407277777095)) (lf 3309935)) (node (node (lf 2617548835) (lf 981883681524891700) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 7969876220142187741192) (lf 5436383241) (lf 5436383241)) (lf 1085498367919587536) (lf 11543085067))) (node (node (node (lf 11342585993) (lf 1117009264881107028) (lf 11342585993) (lf 11342585993)) (node (lf 12550774955) (lf 1117004865827684428) (lf 12550774955) (lf 12550774955)) (node (lf 48933972369477) (lf 1044957168736649228) (lf 48933972369477) (lf 48933972369477)) (lf 3326223)) (node (node (lf 1204243) (lf 8264916056523206393896) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1103490769752735756) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510338139) (lf 1044953871812329508) (lf 6510338139) (lf 6510338139)) (lf 3457353)) (node (node (lf 8043618172539944263818) (lf 8855392013067104190508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592305) (lf 1103503968992739416) (lf 4362592305) (lf 4362592305)) (node (lf 132506789404841) (lf 8191291226307494019142) (lf 132506789404841) (lf 132506789404841)) (lf 3424633)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1044957168468213768) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 1080962874132037643)))) (node (node (node (node (lf 1106053) (lf 15033171979) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 119860995244116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132676) (lf 6125012663782550487052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974935)) (node (node (lf 112711552868493) (lf 1117015860944044043) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 119853479051350) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 8191291199919214952470) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 14295408787) (lf 136350717116456) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 1103500666968145956) (lf 12550824083) (lf 12550824083)) (node (lf 123710025212113) (lf 1044957170481479718) (lf 123710025212113) (lf 123710025212113)) (lf 3359063)) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (node (lf 5704884293) (lf 7674539163777948139528) (lf 5704884293) (lf 5704884293)) (lf 1941677) (lf 810733698323546123))) (node (node (node (lf 1409359877) (lf 102260353220619) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 136354072559706) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 7305676342096147333132) (lf 7583965263) (lf 7583965263)) (lf 16376496348)) (node (node (lf 81605370723245044590002182) (lf 810733701544968220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 9150593986731289870426) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 7969885237237047148570) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 1252047976952643590) (lf 92365688324136) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 171531867521064) (lf 1103496269726875696) (lf 171531867521064) (lf 171531867521064)) (node (lf 1859747) (lf 8191291214212866113584) (lf 1859747) (lf 1859747)) (lf 3514795)) (node (node (lf 1843359) (lf 8265096207105371308084) (lf 1843359) (lf 1843359)) (node (lf 98531217821735768159698950) (lf 7674638242969750470664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 202317723713584) (lf 11275395112))) (node (node (node (lf 13221798021) (lf 1008918473160097803) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 105559827857472) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728595) (lf 1044939576550342668) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 5435957257) (lf 8486484144393913319452) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 1103489669972656136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832853205) (lf 7969786163542802956324) (lf 14832853205) (lf 14832853205)) (lf 3506491)) (node (node (lf 50031738740763) (lf 119858310889516) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592303) (lf 1103500669249847366) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 1044953873557159998) (lf 131407143526599) (lf 131407143526599)) (lf 3441009)) (node (node (lf 11208532131) (lf 9150593965840568942644) (lf 11208532131) (lf 11208532131)) (node (lf 1477229060987322376) (lf 7674737322161552801800) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 1085497268139327664) (lf 1035922479140667403))) (node (node (node (lf 221195) (lf 123154362794070) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1117004865827799116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102762974708232082422267924) (lf 7969885233938512265236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3227927)) (node (node (lf 10134659219) (lf 7527082322370501181480) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607913) (lf 134705744805900) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087639) (lf 7969786164642314584102) (lf 6376087639) (lf 6376087639)) (lf 3244363)) (node (node (lf 15944730714125) (lf 1035922479141011500) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 5460866824533992112136) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465768) (lf 1044953874094030918) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 12885606464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 6124985642184786214924) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 12483387450)))) (node (node (node (node (lf 1597573) (lf 1138788) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 131955623329876) (lf 127004935774371) (lf 127004935774371)) (node (lf 8707854107422429315212) (lf 7305604284502109274124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2039929)) (node (node (lf 6346382602072256233604) (lf 136348502524004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 123152013983830) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 7969741122048971030554) (lf 66526963769431) (lf 66526963769431)) (lf 3162411)) (node (node (lf 12147990677) (lf 864783493203755048) (lf 12147990677) (lf 12147990677)) (node (lf 3557072917) (lf 1103490771497566246) (lf 3557072917) (lf 3557072917)) (node (lf 123709890961617) (lf 7969849217236121141290) (lf 123709890961617) (lf 123709890961617)) (lf 3490135)) (node (node (lf 1302683) (lf 136351522422836) (lf 1302683) (lf 1302683)) (node (lf 46734412128261) (lf 7674584199774221926408) (lf 46734412128261) (lf 46734412128261)) (lf 1957999) (lf 837755296490422283))) (node (node (node (lf 2483134469) (lf 918839882200645643) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 136354475212896) (lf 2751766537) (lf 2751766537)) (node (lf 7584096337) (lf 8191120057635816423436) (lf 7584096337) (lf 7584096337)) (lf 210014640521278)) (node (node (lf 1433745) (lf 10469687324) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1117015860944076896) (lf 16040468655) (lf 16040468655)) (node (lf 1558295504352788506) (lf 1044953871141240858) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473717)) (node (node (lf 1237141) (lf 9150593959243499175976) (lf 1237141) (lf 1237141)) (node (lf 1414164371814629418) (lf 882809988421550142) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603345245796859940) (lf 1044957171152568368) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3457381)) (node (node (lf 1843357) (lf 9150539922645040398388) (lf 1843357) (lf 1843357)) (node (lf 126457193447558) (lf 8781442887394336833544) (lf 126457193447558) (lf 126457193447558)) (lf 132507192107185) (lf 954855485616750603))) (node (node (node (lf 581639) (lf 116557292945492) (lf 581639) (lf 581639)) (node (lf 1044931881915941000) (lf 954875276960628812) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5704933395) (lf 7674737324360576057356) (lf 5704933395) (lf 5704933395)) (lf 3195149)) (node (node (lf 11879456909) (lf 1080949679992897564) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 1103500665089097736) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101305037) (lf 7305793448880598712356) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 102815008792731) (lf 131952938975276) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 1103496271471706186) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805189808295) (lf 7969930296323065118788) (lf 135805189808295) (lf 135805189808295)) (lf 3539313)) (node (node (lf 11476983971) (lf 8855473082258443518004) (lf 11476983971) (lf 11476983971)) (node (lf 12175202411205714526218) (lf 7674755336560062316552) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 974899) (lf 12080734260))) (node (node (node (lf 1269899) (lf 131950455947350) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 116554944135252) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 8191048005539336503318) (lf 121510330671253) (lf 121510330671253)) (lf 3244315)) (node (node (lf 10403111059) (lf 8486313014205142695976) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 1103500665894404116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123710025195679) (lf 7969849215037097885734) (lf 123710025195679) (lf 123710025195679)) (lf 3440973)) (node (node (lf 156132597465100) (lf 9150593961442522431532) (lf 156132597465100) (lf 156132597465100)) (node (lf 13356277955) (lf 7674476113383164837896) (lf 13356277955) (lf 13356277955)) (node (lf 16040960203) (lf 1044957173300052048) (lf 16040960203) (lf 16040960203)) (lf 3416479)) (node (node (lf 99517413531813) (lf 126456722931776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495237412451287052) (lf 7231790286609372577804) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 991349) (lf 13690830859)))) (node (node (node (node (lf 1204363) (lf 16107044875) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 819286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449747535) (lf 8781343810401557757964) (lf 7449747535) (lf 7449747535)) (lf 136905708437736)) (node (node (lf 7527046286980775231620) (lf 1117019159478976523) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 126450683117654) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 8781415875692177211418) (lf 8120901717) (lf 8120901717)) (lf 3375405)) (node (node (lf 14295670933) (lf 918826689671823400) (lf 14295670933) (lf 14295670933)) (node (lf 134152566751380) (lf 1103512761730449446) (lf 134152566751380) (lf 134152566751380)) (node (lf 1859683) (lf 7969849220534656024624) (lf 1859683) (lf 1859683)) (lf 3473755)) (node (node (lf 10671579287) (lf 918833285802065972) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 7231871349203642138632) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175194343) (lf 85767678558219))) (node (node (node (lf 10000343173) (lf 981890277923356683) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 131956831289446) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353741) (lf 7674638245168773726220) (lf 132506252353741) (lf 132506252353741)) (lf 3252619)) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1103463281693196296) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 7969741127546529169444) (lf 122610245001371) (lf 122610245001371)) (lf 3211577)) (node (node (lf 14563860617) (lf 8264952087519248678956) (lf 14563860617) (lf 14563860617)) (node (lf 105015911211163) (lf 999903578733396030) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400242012121219110) (lf 1044942878440718398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408231)) (node (node (lf 1843393) (lf 1035926877187522612) (lf 1843393) (lf 1843393)) (node (lf 5973352519) (lf 7969849198544423469064) (lf 5973352519) (lf 5973352519)) (lf 132507057856721) (lf 92368037249064))) (node (node (node (lf 1630343) (lf 116557293060180) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 9150539935839179931724) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916691) (lf 8191264172823892541452) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 14026940553) (lf 94569274638376) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783081) (lf 666609718516678668) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832738461) (lf 7969885242734605287460) (lf 14832738461) (lf 14832738461)) (lf 3211591)) (node (node (lf 120409073901723) (lf 8855355984270085161004) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 1103503968455868496) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076843046387410583718) (lf 1044953873959813188) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539315)) (node (node (lf 15235113123) (lf 12482953274) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 1044949471886704648) (lf 13758980291) (lf 13758980291)) (lf 13651122103079349665842) (lf 98965106901044))) (node (node (node (lf 24740957921293) (lf 1008926169741606923) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351106279510458380) (lf 981901273710936148) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 9003002017000365523092) (lf 7305766419586253045782) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391773)) (node (node (lf 14161240211) (lf 112161460944936) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1103500666028621846) (lf 1466419) (lf 1466419)) (node (lf 15034212510) (lf 7674737338654227218470) (lf 15034212510) (lf 15034212510)) (lf 3244369)) (node (node (lf 86322065875085) (lf 9150620983040286703660) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 6272568599774962565128) (lf 13624729795) (lf 13624729795)) (node (lf 15235375275) (lf 1071984269562069086) (lf 15235375275) (lf 15235375275)) (lf 3539325)) (node (node (lf 6641602578041397330052) (lf 13690912844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 7969660049559096819724) (lf 114912724082829) (lf 114912724082829)) (lf 2040053) (lf 14228217940))))))
set_option maxRecDepth 524288 in
private def p26238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e03a8096813b01d404e44818c02120223ec60108f911e6300847888ff180423f431f8c060c7a191c6030645187e2ff861e8c4717fc3114d9d80ee36720b2c07702c9058e03b816282d301dc0b443b580be0ed230ec6130c3937863018de09d8b0dfc1d84ec381be37226cac05d1b293b0616180c28d2f1a5c12e4ebf8a5a00aa75ec58d0c5d1a8e3a986a28d5f03343574ebb8b2a0a4a75cc595081d04ae0c6805502553ade01482069d27146c22643b780be0eda745c22f1d2538d607184488dab1c9436a468f855601540c68e8b0d1e38d2369c18b0d251a3e34787610da51bce36b86f2928f25241a689469d6b0b040614eb3804e004c1d14eb181ba01a602c80689d5f03c401542478082091a756c19901853aae0e782029d530374120805d1cf200540344ea781ba030a752c0e50185195632a80849d4717142b84ea181c6030a74fc0710265398602e8e609d3b0dd41ed4e9b854a38d236fc6df0ddb1dc43764e9980f20ac40614e9785d6030a74ac18d00de03b40994667805a0212057c667015d197632e80ae841308241064e93819a1a4a47dc34d11f53a462e282fa9d1f08c43494e8d80a208ac01880629d170cd41a9464f8c9e1ab2720c2ab0d27014400087250d26082c00480031c81000602886530ce60002744c5c505ed390e00680af1c8618f234ec7250d393a1e1028e8583a20a52371c6d70dc5195632a80ae8cbf197c0574e8381ae0bca740c64f0cb104ae076812a84b70cd412d4e7f88b213942594e2d80ba38b273ec07104b539ee3c286c98eee1b22380c059007e0374034465b8e021b5c32d4e618a9a0ed2146c07501ae0a347304e798566086a73bc5970ac538b61598e2c9ceb12cc3c2871b8eee1c6a382c7770e09379e18083388d2f1a5c6f382ce9ce710fc2e54e718c1e13ac31b4e6f83420d8a71ec19b06bd38c603a8e3c8f030b0c1b146c781aa38c2324c6490d8d1dd63c187810ee9395e0698e568d3309740578e430d3139b60e5853b0425391e3b0868e8c9f1d8432746af80aa08bc723413380a602bc35781329cd706d445f4e698f061b1a32bc7710cad1aa635482d29b5f177c3138daf0eb1399e72d86369ccb367c3984e639bba14ca3bcc7790c4d398602380969cbf1dc434c4e5580aa395272ec3911bbd396e32487808cab19743b786549cb3032413c82d29caf01d401e80968cc3198405746e18ec21b8272ac1cb0419394e029866f805a031c719463f80a6198a31dc053019a08e4057865d0cc218ec31f864b0cde00060318001025537260208dc89ca3195c3b886aa9c9f03b43314e4d80f6030a331c663015d392e3b0866e8d5f19bc3b086608cc7198c6f1812a8c87190c3574e3180ea060c718466b8ede19aa719c063015e38cc3254e3d81aa06d404b468b9c7a1a2a724c18b0255391e01780629c8b1dbc34546758ee219d2721c7710cbd059e03b81668ce319c43a286909c8304ac0318e3f8cd638f63b7864a9c7718346f94e3980a604aa71bc317007607ba332c6430d25082634980af0c861992100c201002a08220b5c07702d538d60e5820a82d703dc0b546a9815e1aa4719c76f0cb938c602280969c5f017415f8e2d839e086a3a8c5af0c8f191c3a84da19b4218626f7c0431b7d0d7603b816a86b70d74060835a83b7128421b8dee83b307640ed85f49c57129c3104db78c0218ba304c6090c311dd630386368c8b19143ba8db69c5318642fb8e279c361d92359c7770d65389607181c28c9319243b9c7730c4d388e70e85069c4318441d6848a9c1706a427f450b8c4e142c70587749c3f142470ec7291c3719143ba86269c333834284461d8bfe187270bc6070c3138566ed802a9c27045c708c5ff060e0c7a707c5071c1b1c14705c7770e5138263008307023e0c7a703c4d10c5d18862ff86209c0b1a04383c7690e0d380e2ff85650c26187a700c7210e5e1b3a6ffc7030e331e0c38c461d8aca18726fec0e105e537ee2458df98e061c3e3c1870e8d6b1da435a4df7857609ba6fac58d09a20f842074df38c6616b46f8c7810f061d2a6f7c6190a0e1d9e3b387690e5534962fd849108a211aa629cc5304f234926f6c04d074d074e0e981d1069137ae1bf83e4863b180c18e4de98d16379e3b786a89bcb0efc5ea4de38e8a19c21d9c3b30a86152c2fa4de1860e0c726efc5f90a6e377631387350ed21de26edc1d303aa17d21d8c05f0761376615b80c29baf135c20a4dd5833a13ea6e9c6130c4537462ca862e8c4b17fc3124dcf8a2a11326e6c0c10385372e2ba85710c261882123c05901ba091c0344dc980b2092c0344dc7821a07d40154dc5856e169a1f2c07b07c9370e28c862e8a1f143c3174db980f60de46dc4dc180be0ddc1d94dbf80b2037c0344dbd833a145427e4dbb80b20eca6dcc3fb07c936de2fb86269b6b137c3174db3896236c631387191b5f1e0c3b94dad83ae09ba6d5c7650e671ddc3994da984fa369e31386a30ea61dea6d2c4d70c5d368e2aa8d949b431d8c6cfc7830f01367607f81649b37366c54184931535366e24b849d14f5366622e845f0055365e16585b29b2b075c15c82229b2713946c8c4590961363e24a84311b01363624c84a11439362e6c3832b1b13241c24b89029b0f27bc24b89f29b0b0cac48646198bee18626c1c433086e29a26c0c3ad0799) (q (ReplayFast.packedGroup 6 0x3e667a18f989f3f0e2c7cf849110e93e7e37b81031e5317ec7a184728f4b11dc3d247e580da01c414081e306391e967c7889f0dfb17fc75e43a78dee21541d3847707163e3c44f85ff00e601b41fb86fd0d0e1a9c4498f29020601bc036807102ea0a043d281ed0fc937b602683a08fcb04943f243a79bda1bda1cec39d002e0e9a7cec3ff08893e6e3ae86470b653e5e06c809a9f23100c1bc839e8def3e4443283f31f1e227c2ff86f70c5d3d0e385875e8def3e44432807300da163442a838f0dee0fda1f9c3f311123d0c26b871d10aa1c1c1c78f9887e701bc039806d1f2e3c9444184d110aa10c41c783f30def1bdc3838f999a4a21d27cbc07300da1c7c37c8f971106134442a8431071e0fca7cbc71d0e0e126c229846b0726224a7c8c06f00e601b47c488831f22136c26a885511123e562188f5d0e3e3e4e37c83f49f2311ec2f58f8f0c42227a7c7c645093221d27c6c6f907ed3e2e27385089f13133c22d847a8c8b19147c3c7651c2d3e1618383489f071c1439985310bb211aa7c0c39507ed3dfe27784b89efb11447bdc70508d53de622d847e9eef0d3419d4f75860e0c827b9c307063d3dc617785c89edf369c1404f6d8c0618ba7b5c26706913da6385876d0c313d9e2f3862e9ecb13441f084c29ebf134c7af4f638e0a13ac7b0c7290a0d3d7e0ae84c49ebb139c25a4f4d80de01cc227845b1e993d6e38e8f598e0e11b27abc2bb06bd3d5634386269ea7048c23f4f51885a141a74bc2dd1d2d3d3e2f2862e9e9b12dc4414f4b824a0c827a4c11908f509fe165827e9e8f04240ba4f4580e601b421983f49e8701bc03984cd09aa220c79288649e8339a433e4f3f84ce160a79ec721096d389e71386189e77099c1a14f3984ce3cde18383429e6b0ba42e54f33824a0c8a798c2e106d93cbe21a83f482e701bc03681729e5b1ca42844f2b83da1f92794c7cf1e4f163c3174f2588a612da737c2bb067e39ba32ec073084a1972791c07501aa030a790c4d109913c7e024809898ef059c63b4efb81c63bea61fc0cf018e033461f4ea1833a3a8278ec5270b013c6e01e80989e33067c07b81629b3b165420b44bd897a3672744c2491d113c5e07e830702c53c2606e80431e113c56078819702f2058a75fc20104060c2418f416782c6059c07f84c28aa714bc75f454f8a9e154c2fa4db789b636da789c4dd0c5d3c461c183810be93c3e26b840e825704ac338820a9e1b08a40e3820a81d303a474d8e398ce238e271ec36b1c793c2e0cd80c29e1309340344e9181ca3a42041ce81010506160c2862e9e0f16342c34f05856a0d82781c2b70b760bda756c05b1d593c061bb8eff8a8e0eda77ec0e50b8a11222e1c5c30c5d3bee28a81c29df31714226435983520d6277bc4db0c5d3bd615a836b1de7066c1b04ef18b260a5a777c3570185075614785870be2075418f82049ddb169c775c5270b0d03be07781349dd300bc0314ee78a720ed2772c04100d13b8e1bd83a29dc3192419b4edf8a4e157a76ece490ce2084276dc58b0b0d3ade75b8e9a9db30c0419b4ed789b611ea76ac5bf0c5d3b4e1bb83b09da30ddc1cf4ecf80520e82766c5ff0c5d3b2e244812c9d830b0c2d3476f83523b020d2c1a502691a6e3b7869a9d93163c14946db8db6189a75bc6910d860cb2752cddd0a693a7616183588eb71c5c3ad4e958cd63922736c0d300d1394e1bb83a09c7f0364204809a9bcb0ddc1d14dc78b1e0a5234bc07104e6072434b437b86fa0dec2fa47838a2a13fa3bfc0631c7e39223bece5b0c651dee39685068ca7199432980628eef038c22347718df61d7a3b7ce471d351a5e14e86968ed3005c75b465580da1952104c05504110ece02f83b28ec301b472947538236371a12dc07104b51d260398e9c8e8f0aac74a474580ae39b23a0c05f1d49199e03686668e6b0f2c6f2406380a2018a29ac5f90a69082e02a820a810b01b4042425d80e209720a8c06f02a1054e037815287af01cc1eb43af80ae0eba107c055041d084e02a8212841b0154106421180aa0842096c053025904be029812e8263014c09843d580e60f521ecc07307b1020e0368082863317f418c446f8bf611ba239c5fb08e511c62fd847088db17ec236425f80e2097a1edc07307b511ae2fd846a8a6f17e429b45318bf214c2299c5f90a651cbe3b487408e271da438946eb8ed21cd2350c7770d4119fe3bb867e8d831d8436046698ec219a232ec76f0cb91b763b786ea8db71b7436d46d18dba1b4235dc6dd0d751a9e36e86a68d0f1b74343472d8e5e1cb2390c72f0e411c5e39787168e171cbc38546fb8e5e1bea374c72f0dd11a1639786848e871d4c3a146f98ea61be2373c7530dcd1cde3a987368c831e0c320473d8f061cf236bc6d70e911c9639287468d8b1c9436246c38e8a1b0a31ec7710c791a263b886888c4f1dfc313475f8efa189a3aec77b0c4d177e3af85de8eb71d742ef47598eb6177a320c7590bbd0036320800c8c7b18f40064ec7866a063415383529d37015474d4e4981da014c7244e7980ba39e26fbc0791bed374e2ff8dd29b9f038c6e7409f80ea027a04dc07501350c8630183209b4701746d1421b80ba086a111c05d0445087e02e821e843b017410e422180ba0882137c07904dd36b603c8dac88f7180423d413580b604d204cc0750131) (ReplayFast.packedGroup 6 0x341c77c8cf09aff02f427f4d03842619c409648918166111c7038863816611342c884469017343c6b8853b1afd1c568248891017a017c02e805909fe35e42b587151a0e2e9c68185c519e208e443147159122412405e84ff1af215ac29c848d2096202c2e284a70e29412e02f805917ba359c11888629af314e405f80b300be017422685a71a0e359c29d8d78a093224405e80b300be016400e800f094e13fc824844d17ba359c1d183bd1ab141262b288189123129c246881111222062822c6370ef71dec3c542f3850a0bca6fcc4d30c5d2ede6fc846a9123203440090450ff5218e1d687b88e2b007400783a300b21c5443188910f820e4c116823117551c5602c87150a760eb43dc822d04622eda38ad0490f721ed43df8451072638841e686e70e29412602f8059045a08c45d65047a04e3d823adc6110eb63882822c4511c42141c3878726a0870eb41c98d50901702cc405504189760f9281fc57d0afe156281ec29f041140ee0e382ad041940e626e84788e4b0de41f2415181d605bc0a841d983b2086a378c3d70b3a1c943785037895e054a81ac18b01da04b21c3c3870be940ce05980b106f201340155031854a084a817c0fb026940b63018dd0a0570e44298502983363ef2813c49b07263e0a234c5d908d214d2812c3e1082d408e290853107e2408637d8738a03f020480ec75d0df20fe2805c4e709613bae2ca8095052920862528f889037012404f481780f601e477547f98d8a206c40b88210a4201d403c8fad0a62078c14b859507221fe2410c6c51042402c399874d017602e41b1901b86da0b142d748219ff6208280bc6eb0e9d402e03d80790b2e402a80acddd1f59402e2c785848fdf01d403c82e103ee0a42362c6c50fdd400628a84469feb05041914daf817601ec03c85e90c264022658c1e90a6d31de21985ac982b14842fc8dae960701ec03b84d3098d2046309861e901716e422647c9886a388a3cac75f0e5a10c428346c580f601dc3e488111606202c7fa87ff0bf61d7c38588050d8a3eac2718103098e132c26985f30f2a0c7c08487d68d8b17ec2478e1e801b1b140064b03a016053440884ad017201dc27d88051cfe13943908b030ebd1f2680088291fbe02e403d802300ee06e43ca9015095a053440287c9094613543108613076e14042778c77196a121c65847c983721e540a687c900ea008c00880770ffe405c26b87f90102205c1d28c14a02f06e43ca90170f9140662548620a02f053425680b900ea01dc402850109de30740408ffd0ff1405605c807b00ee202c26684c7099217ac7e88620a00340040df88109ff3135c7fc4ffd80f601d401180110b1a3ff2809c5d90646040c2385011872a14c260ac3951829403e385846aa0034004805500d89be1052805c1b50f2940062fb90010ffe1dcc7fa87191016053473f8804a013161c2c4858b0b4d401e2cb8634a0031274800870b200e17542358393102d401e24e8e28a00b0bbc1b1836ca007167c2e450018bee1d7a7ffc39308d53fe62c88ff89ffb0e8c20b46b78e6e1ada7fdc07500f20ba47f74ccb8c4e1a1c0ba4c3b84ee09cc61d4c21984209d46654ff980f601d421f84149fef114c2364ff580f601dc2678ff48e1b1aec3864ff588b613227f9c02d00c53fc63ae86470b593fbe2c982949fdb1d7439b85309fd707a47d64fe99dda16127f3ce5b0c693f960fb82969fc7113420a4fe189ce12ca7efc01f017204d27accf590ef13f767a1846a9fb70e2c6ef4fd98572075c10e4fd78092026a48dc9250722246a0efc5d30bb2122a0eec1dd03be17d2796cd93092e139438d8f2c9fab073c11f821c9fa702d422546df88420dd41d786df07b53f4628984fe9f9f10941ba853b075d3f3608d83229f97183431a4fc981c23c2a7e3c4d7080218ba7e2c0e1033a030a679c2b1050a07441374bb59f8a2ed41188cf29f8b08b411c8ba88eeb1dd43b14fc38726377a7e0c04f1dc521461c7839310a13efe07180d517f93ef603c82bb01853eee2c685829f7303f41ae4e7d84ea072c73e4fb7809e00aa7dac2e70b2a023c14a425d853a0724139825c81ef067c07b813485fb068419f8f5685eb0bf405b82f49f67367c3194fb1895218926f9c4351be53ebe2758e209f5b14842994fab88a2123c2364fa98a421664299853f1f4f1cf43984f9588a23e527d2c451091e13ac70c846c9f471e1429087330a653e862758e711f3f14247ccc72d0f153e562478e7108da1c1c3c34f8f822e0c7a7a4c4dd1e91227e2f68893823e0c7a444c5ed063d220e26a862e90eb135423c486581e2058a1d3c893074e1cb438b870b1f1e227c24688831112129c43a886491073e3c254889e90eb21d427584511a4a220c2834f2b8cfe1ca2449c893113b17e43af4883891a183c1dc848a90ab0aec1b047e588b611e23e7c4a31f111e962c5862e87e70dfc1db43a780de01cc0368f2b11120e9c1f9886509b6133c42a8f9511050e9e1d38f8f113e1e9479588890fca1f3c1d38f8f113e17fc24d862f0b2a164c42a8445112622741c884331aad3cae7cc8f2b0f9d3e667cf8f8f113e3d362ff8f269e573e7c3f2c3a7112617e43f2886507263e623f2c06d00e211e42f98f4d0e3e1a8c3f28f2b05013e7e26a83f310c91e9643286f788f217ac31043a78dee0e9c3d28f9f10c9))) (q (q (ReplayFast.packedGroup 6 0x44762fb911ca27f0e2c081847e9e6b164c79a500fa01e1ce289ec4532277114454a513983da377a88dc6332236141a89bc3951fb93ffe24d8ffea26b0de4859513388a63f72898c0d5012d44be2f085e30ab1447e26b911ea25b0d841a3512b89123002894c75d0ef21cdc35a91278632176c299512589d618ca85cc2ef06d91c5e39687170e16183c85c512389d6399a85cc45109d642e2260c4c10be93f762fd8fdca2430bbc2e5510fa21e189a88fc43f0a39441e2fd9106a23b12347c3511b885a165c2e35097a12e1d7a88cc047013d44068808778a14b134c85251178bf6426a1c3c385070d44562b5861ea2271aec18c51118c4e052c887c68702e144362668ecca217011c04c50e39432438c4c445dd8bba0c62884c3271185441e24f8f868bbb1774238510581b20262881c2571e360a62880c6eb2055408e2189022a1ff0b942e750fd88a23d6255bcab7091e2a8a87dc3951c0d43e624790f789d6387a87ac4e71ccd304e6098c1f0c623072879c4990c3143c63098562a1df183c2778e668ecf14243b386189d5f01ec23c847b06f23aba876c4eb151d3d4e26d839b1ea543ae2538478a1d317dc2fc89d486bf0aec0d0835e9ec31c6c7b050e7802e0812872c02506b9438e19389eca1c30c9c4fa50df85c20a6286ec47308d60c5c23450db8356030a4ddc4ef1375436626b8ecc8a7f08a429f50d78e161ce286ac0e30899434e1a5814b068943462908feca19f10dc70e50cd8e9a16b2865c4370b59432630685990c65431e7d685af044e14fa862c0e505f5430e0a390c184aa0a1412950bf8c26156285ec49b09d617f470f50bb88a6402a85cc46b09160ee42834dffa01637fc23550b789de2a6285ac3ad1ad942ce02783a2a1631c6439350af832e059236dc6db06d142b60848faaa1570e4c69250a98762158a770c3011dc1429e2fe81091eb1237646e8109151942062fb85fb136d3f2e2cc8fcaa0f30b347cd506f886e16ca53bc49514ed415e174836ca0ab065c0e150539cf618d2665c5fb0212332a827c19702c53e1e70d8f868de3109437841a7834e04d2369c2310da530ee3069052984330ec61050238722408a074c19101d104ae155812a9d170a7c74547c1885a1f02075c58f20dd00d60758034a09700dc82a503780aa415a812d04b209d063e0c790369fa313448124fc9856a3f227bfc19d1fa13a260728e888e9311647bf425b854e096a3a2c4210e910aa615487449ffb134c8534f93809e42027b7c1a320f11eee26f87ba9df7135c7fe4e6d833a3bea333c0c70ccd36b601e8e6c897b068c25e489d857236b23e8c58b1f2622541fa889d00da01cc038858f1ede1f42853c15d098d42960ae84c50be60d22851c2bd0185428621a85069f270fd444e85fd00e601b43ae8f930866227284fc5fd0eb942760f68280a1370e543b883f69edf07b414090970d49227644e858d10a5227644e858f0b1a1f2a37bc62d0ded22762fe806d00e207b47b743f587ea16343ed43f58b161f9c3f1807300da10cc1fa86fb113942663078632a12f1bec1c883f6a12b0e9c849c521205542462b48810a11f0acc110508d804a004c102508b839e087a844c5f10abd194e3298210a10f0c1c1a24e2d847638b2818c1cb20613be626a847a8f830f0482f47358f822f7c39a8be28f833be43e05085a02e16ba841c1c70556082a78dc0d31e354206124828520ff0744101507d88b6131283dc1a310c936862fa837b0a5600aa65ec6071b4218ca07fc0ff09820d72085ccbd045e042a83cc4bf09f941de2c6852d07be160283ac4d917ad41ce01780cd00c541c60e78222a0df099c149486f8092025a42ec0170761215e437885d092e215a437c49d092621ba836c4db08fd41ae1dc8bdca0d305ec04c506788a611aa7bdc4531ef521460e38850880300740078401074141963b287051a49387670e850c89f7144425684faa0c7180425550618a2e18ba765c1931d95417e6aa83c71ad141760c88e4088eb007400784d108ea0e7a82dc4d10829042e1158ccc806b00d40b7810a8cd319a433b505980be01645ea8bcb07722f7a82bc06d053e0324057505584f20212829c5990a79413e6aa83c91add412e1de83c31abd40f65a683c716813be61e183c11ae908260e582089cab0a9472a4d7f8d121aaa6bccbd507762f2a005c00b075d2f5e2c9862e90bf391c1064851844e40f2423c60107450fb65eb83ed16ed1f1642888470722217a3e0cd69079635ba2b0c6031b6915762b085e90ab91efe1f085808f77165404a84188f6b07b429b47159afe1c543da856b0f73412c40647b59af2129c3da8d79094e35fc38a805f00ba016400e800f101a1fec4008437103a159440c881307460eb41c9904f17811ed66bf8d79091a1c543dd87b50f8a1efc3dc87c1176f0e4c2288bb71c4135fe38a8d7f1df141462908530a09f08c467c504d89a23db23e2c5690aca1f12825c4371039412600e800f07453be602f80591ae20f045f34d799af21c5402f80591afe2f841e08d6c8f8b10dc3e24e0788a211aa6bcc7151afe20041e58b86997b32f411a8cec99e3089c1158bb0970f017c02d805917c22e1c2438bd28e2b1c5402f805b00b235fc6788be1170e2f4c243880099e31c5431087151afe184c3128cf10f5e15ac6bc881899e302cc02e82310472) (ReplayFast.packedGroup 6 0xef46ad44758bc2017c23a84d1112241643e287c11ab521ae40684eb09ce21aa875c05b00b20064007921e880317ac40680bd09fe49143169249249613ac273886b09861004875524b89d621ea924c715104949169228824a48f133c3175245901a1c5427584e710d6133c766524389d6200290fc149036a04a2320c3010c81431e2c982e90b913cfe162836c8f0f14843c287870f121ccc3978647218d223643382672295219e2c78f3e90af215c433848f11193ea63068fa8a3ff162c90f4d9d812a36728fec4d323f9470626e91c0a09703248254fd18b1a3f42874c4d323fd1f9626787e4882717f487441d5850a0752208c4130c5a1042920c0411c2948fe17382db018548f60fb831ca477047c91b439f809a0e7a91cc13506160c7a91bc4a51df148d60fb8de09f8b0adc7e247758eea385a919c07500f6105a918d02517c5034e069809aa45f45bc4c74101a2fa0402557c4dd023245ea080cd99020200aa54ad153152a2aba8c0c02b02b24602916c431234313ac7115087a342421a915c5a1244a172a90fc59f0b0543962eb86369ac322749144d1180ee01e41a44cc99ac234f2662d0e504dd30866108d11185609e46624c4180f6487a61ac1a9068930966128d15188209dc6674c25984a09cc13c8c34984b309413a8cc886730d3419c4d619aba18c46b052299d8a15728ffc15b23fd489e27f84c6a44b0ac415b8582a4470ac41375221816a111a90fc379005548361748298a3d717cc18f518b8942462a840c5fd210144ee4f884e713e5044e8f5913b15010406906811302b204f408049299252126c49b521d926e10c44905207a40e27ea90dd2151f1d23ee47d88fca433347c66a82731a2d485e2c385a104dd0446088802aa42b0c24185802a9c7f012471f521392ee126c4b44e7b9a3a353c19a8cb6952b13ac54a433b869a18dc73d833aa423111c2e5520f88b213bc710520d89ba3664015811308f5414e0c381ab06b9403604a900c949b045c1914a4b869a414c19d49df869a277a4e7c9af139e0c9c5258a18939f273c526849b14a5273e24f89ce8c6b481c31a520b869a0cda495c4eb09ce24aa541ca8309222a6a904c58f1bf1481e1a689e881eb0d3419b8e7b0c7103ce07980f50be947be30391eea1b7067427f41b38366436a6cec4df1b39481626984c2a4070d347e5520188663e6a8c9c43123252cb65968f9aa3ff118c2625179a30e45e28c9c38f0936355a8bcd179132d461e8c391929ddf0d547774c8781160b9c14a4c85872644e25c0cc8717020f0464251fd82ba13228fdc4d90c5d47e605b80b506c147de0f681eb11d547d62ba8558a3e717b43104cdba3c20c724c0c98103da2762629cc5319b547c68d68772a3df183c5124e758c1e13bc22c8e750c6547b622891d29cb7396c7e551eb88a6116453e51e98882030a8a3c4dd08f5438687089908a5717e48a342178a56085c2af51e782ba0d128f2c39908fd478e02783a11f0f00a410149638bf23e1a24ec497093a258a8f0c1f303f600aa8efc3d3096147764f883271319476e2c88db4a3b3183c22c84ef1cea18da823c49b208d475e37487389f3f3e7c31b515789be455a865c647219547561c887b4a3a70e4c7ee51d18baa12ca8e7ce1b0e52473624a8506a3970b342d751c9871614d2549c4e709d62a4a8e3c4eb143547163c291c38bf2386a8e0c119094e11ea8dfc49b0726419a8ded0170b65411e21b9046a19b10dc81390cca377123428451b9872a419c8dbd0d70a6d46d621983f09f1b3e3438f51b3858207628d8c32b11fd46be3aa8506a32f0c1c7c7511b8e521e1488d4db19b62465a8d6c719096546ae24d8f639ec63492707c38f0862126c7079066a237183c275911aa35313ac86447558e5a1d528d3c049030d46961c78fdca3470d148d0c19b10ab0d2442a8344a33f0b2c2d7474b8e7a1d2a8cece1b0f0a18e28cdc38f1a4946660819194a01710b427185069ec3139c7b0900aa32f114c2595195830e035404d4fe188a63f828c9c8ed065626128c8c437231f0b247cd518d861a0d0a525c49b146d273e2508a4a935f26bc4e7849b136d26be250849f135d462e24f8a10a31345e48c3c327065223f27f1c07500f602c47f150b188a23f7253aca75093612848584a9da2fa0d0a00dc01b03c209a40614a7594ea127c54e4a7594ea1264542518580b601640a44a9d89222a72858c49514f93f5e26e811903663f5c0c344b58a0e42c425a518389d6139c4dc5181868a0d1c03c917ca2ff01dc03c8346a2fb0c34187802aa2f701dc03a8186a2f3243c19289faa2ef182c50e5175894e18928acc4dd22b1393e0298e4ea2e710c42508506a2e3184c715509989de42628b7ca37064e27ca8b6c3b10abd45ae2758497197945a60a584b6a2b3129c8ac51678ad2187a8b2c5691ba5458e383874e9bff114c6ff51618b2e16ba6d0c02b061a36828afc3ad187545762f58e2a9f671dcc306859909d63eca8adc17902c9456608c8480a2af16447665155894e3e228a3c1ed228d43b627390ec9e271804789515389de139c54e5151865224228a7c4dd023211fa6d5cdab0c3145362468e289def18042c88ef6952f13bc54b514b8be20d0a8a4c499152d451e3bc86b50dd60c6489f8534a287133c22d9142a28b19fc0b8514388f23e248a0c3791bd9)) (q (ReplayFast.packedGroup 6 0xeec5ff46aba60a121c355512b81b6016475680c317d20674895530f87820efc5b786ab828e2ffa169c273044e0b4a16ac29d00e209741398e5f0d56197c1a882d4a61b3b145fc530b9c922faa104c07104114c26113822f18062fb45b793071d862ff2983cc0307822dbc06d8dc8a60b04ec5f453039d162fa2349c69317d14c0629d837108520eba178c2f10b9e037c12b4bc7a6022f1c1e08d56a6030ee41de8bdaa573164c17292b8a5ff27d41a689e493cf27dc1a689e6a5fb08848388256a5f715cc2e352f98a36418a97bc029076d4a8e9518b5aa5eb3a34345903aa5e701140944f91809218047c8528b8c024a2a978c04d025104ae0e3812aa5df010c03452ed85ca0ba494e52eb82522afa974c04924fd330e1bc83a29753330c11b8ba8a5cf0d240d08342a5cb14643bb52e3931e25440f68a309eb7114c7ad84b089fb13f496880c2a5c303f40b152df8bfa407a96ec58b244a16842e452db87820ee45e552d9895213e296bc01500520e8a7f7c12509ba45ea778c11722f511d677884751fdd4b5603d80791db53f9603a80791fc93bc603a80791de111d6008802108ea0812961c0bb01720d8c96152d380ea01e46e352d1817201ec03b9226a59f163c40b52cd8b2a36d225bce01096d1fbe7c287ef0d894b2e2f685f10ab13fbe03a80791fdd44b605d80b900f201dc89652c988b212ca844c5ed21114b1e31281451113222430f52c589fe13342645009817601ec03c9008a58745fc79886c49f0b01e403b8f84a5830b2c5d643118052009c18851c9889e17648e49266a57f07dc52652bd8b263b3295dc287056a0d240d080c2a57307dc14952b79bc23dcc0259278a5574a1c9558317256e3cac50f52b78bfe28926d3cda705054ab62f185e10bfe15d42b682430ac53a0656d92ad16c5199e7408666a54f4a9c4db4d118bce18a403c80751a220a5436252b58ac615b2959cffb0d894ac62ff8601255f06fc255529587820f1c94a8b52a55b0f045a950638bfe418a955c60313154aa61de8b44a54f0e544d452a58b7615d2951c3c1169d4a86194898ea53f033c0668b2ea53b17fc3019178a0430fe48108536a537180c020820503a208043148dad048e0a5294cc5c50ae94a5e2cb8866a52b2d24027927ea5272c2c1e08b0ca5230f241e58b42966b0ab414f8b34a51f071c14f820ca51b0f0c5a0528b88120e724eac4091e3d23662ff860313aa042446c52898446093a943c5ff144a127c3008a0ca50b17fc3008a74a507180c2ff8601135e484c0f68ab7956e2a22940c0431bc949fe3008de4a4fb163c93dc5270b0549e6133826d040549de26d86fca4eb412484785c8a4e70b8c14c50f19d8a43c2938c563057e07626eec5f91bb941ee790907b09853b3e00a8ecea37b0c2418e4ffd846e08e48de85369aff0f847fe4c35834630d20f7c0cd053a07240188273046a0b3c6bf81eea497492411a924aa48f1804923526f894a120226cc4cd09b20592936c62d0529034e01e80d2a4d7013423c52699c0e37ee2288dfa898313041a451ff8a4e47fa933c4dd08fd38ee2cc8e3a9e1f10fc78752658b3e3c728e8c4e71b3e1c648e88632a4c7136c24052618ad6189292fc0e30a3949762fd8e1a9dbf3b7c2d3525b97ee0eec5fc5259927623e40f688ea83cf079c0f489d4a4af495c4c881e712a5495e0f581e9127949260189248a4ab1804441525380460e82928c1dd04dd493e0d0833f02cd49362568164a497193c1675249846a018a922c62f080e170c921c0e50891487e05a8448a1d7004c8754c1180e201bc608469797e62fb434b8bf0a1d7009c1d050858a72071c10641e1851a0a1c0f0507d83ae0ae410d505f8b260a4a82cc3e11e4141261608220a03727ac1938986a02f13942844fa3858241c279fd2150056043418f4f2b8bf238a42e98e629dbb134c7664dab86961d3480d4d0988660e44683c5ad202e14c265ac11f06451f7e3ef886b196932f66d58536996b16648428fac9927149c632cf1d1d8a158a5c3c7430f1121ae1a58f3e90770f8c26147df9f463f2a3e2c04f18811eae03c807505221eaa3c8c54d1b811dfe0e7821a8e2b01e415c80c288eb0b941034401899e41f2107c7050dc9000e4008cbd0006182c406848d24861d9a0b8c52710cd029623a880c8007016c02c8149017a13fc4068019001e000c09480a509d62e1c38a885700b6324c02e8d09046205e40c18cb518ca031c016c02d0efd029600c800f000604a440684010fbe05c40528d0682e31c5443d80a5864e06d441d4003900205c44358715017a13fc41287d3170e203405e805f00ba016c00c84971ada342464987c50f2205b40b28cb51c9219cc33283291dba083c05280030efd1e4608c879082e302f427f904910022034924845b099e13140a58103092e41640b88f2b0a11416622d8f490f21341e310924a8803100465ed0492491100620087f1064e1f4a647c3d30b01100665e90490fa6100419480bd09fe185c30286150f5e323c3ba4cbd901a12842004c8f80be0174647855d0b2e32f2647c0b300ba016c02c85670c32207422687b90ed6323c6838bdd0c8e064474585b29cff053473f504990022246275880c90c7114424547c58a7632f223ac4eb0e29100620088250e2a43ac30d886b0bc2017c23a862f10c6412482c905f0f82) (ReplayFast.packedGroup 6 0x12bc5fc80f917d2039c051925b17e60adc158812d180a2fc4339853b050904ce0c780f917d202b407382c3057a2fd45f881911d3d02be0c7812f180203ec5f580f917d202b407384bf17f601cc057825b180a0b0c5fa81910265096e07d8beb025e300425f8bfb095a063c0298bef095e2fe429d86de815f063c0978c0101f22fa407380a3025a19b437680ae831f12bc5fc80f917d2121c5ff812f02a73dfc60041319d424c42057c0fb17d612bc5fc84ad097e1d145fd405382620ae45f88071015a0acc5f9925b01f22fa402982bf17ea064405786f3025e300407d8beb095e2fe40a9848717fe144c7b78dd517f612b43a2415382620acc5f9925b01f22fa415f8bf503220ae45f88071031d04c60988b6f004a1aac10d4131895e2fe41e0812f1802006400f8ea117f904be012815317de04bc15f821b04b6496c098425b81f62fac0978e6f17e201c407c8be9032612bc5fc8489031f02b40738132825f054c5f7812f24b62fcc1598550825f2fd42578bf901ce03e45f48193091202b4099818f025d054e0a98bf3095e2fe41548c050a76096c07c8be90326122405680e70aa2340c099425b895e2fe407c8be901ce0ac45f8825b1d950aa60a98bf301f22fa40c984af17f2122405680e7056e1544099818f80e201cc5f8857d17f5054e6f4925b01f22fa405681931d1d03ee07d82a9180a19945f780f917d2062c056801f027e0adc2a88ea71d1e2dba07dcbf301f6496c1d984af17f2006400f813f083a155a07dd25b055230143328bef01f22fa40c584af17f202b4073813f05860af45fa8bf1066a03ec1d98153084e12b40c742a985522fcc92d8662855319c42578bf90cca2fbc29d80f917d2062c073813f05620ad45f88bf503964cac19a8643090e0aa43318c0117fe1a34106867517fa13ec0a946718aa2198a332c0250ce219dc92d8bf30566199233bc671076612bc5fc80250852301416082228ce30094601867124b62fcc1218e788ce3300c2a48c050cc712bc5fc8429076703e45f4818b00de014c05680e70cc5096e338903081f719e436a869d0cee391c0e5825b04160b1c76340f981f603e4013800116de0ecc98b8bf887672b841d98c028cf712b428045579f7e030a2a8c019003e04fc06280c287b715442ab85f4815b0a6c1ed8c05004a02b499182228ccb2b7c10e43db85462fcc056829b004a0f6a257c02707610f6e56f821a831f140460040ad97de0a945f882ab17ea199419f82ad180a04fc0568c01258a118c28040ad97de0a945f882ad180a15f45fd82ab17ea199419f8beb066602b40738027095e063c33d86f307b60dd41d88bf88ccb2fbc14f8bf3027e007c14d82ab17ea006406182a517e200946fb82e71ead190e15684890a7640d22cdd31f18050a9e20f82af0cc1015602a820d04623a6c72382a703222fa409e83cb17fd0a163329030827f37a41428bfd027e4c6c5fc420d819e37a209fc28517fa4c942cd8be9027e0a141068bfc8b370a145fe841d0b362fbc0008197033a066c5b78beb18022fd406784890e8d0a166f4912b050a06645f442858c86166c5f786730cca08c42cd8bef180606240608e4121063a6c0668bed17e22fcc1428e88a60f16f4226459b8b3619ac3215305816a113292dc0cd1bd144ae0cd8bf49bd300045b7459b8c9637a45b786ab0b3537a62cd8c03048608fc5f98bed1b7703349244adf8486300a321c199032e4c2c5f4463b8a9a08722cdc19b17ea0674600812f01824c8c1104353850a0bda12ec3c117f104c6601824317e504be3188c04801704c46dd4001980600045fc800b17ea04bc9828bf28003036c0008bef048a4c7c098c01700d1000606d8dc917da0d4c112825d17ea420c34886c31bc609345f9836702762fa40008bff17ea0644197849902610d4e06d821190ba01a2097c21117de2b7c097400b801609745f7400b81b6002c355806880171aac00a82bf043a300c2a6854917f2002c602400183220a841b3814716de0334747823917de000436a864306a60b3c16b833304e216a444e8bf100e218ec2cd8c05058215542d342d184e20b4256fc0db1b922fb411290831c8e1ab43488de3049a2fcc1b382ab0016301456f8bf100f20af46f48197033244ac9908bea9bd30af403c80db00b2030a56fc00b01b637245f68adf04e60b4416780d11fe1097602c80db20522fc46e48bed1bd209345f982a5038e0894105868d1cbe09726f4c0db028e4bbc0348bff002e0ec492d40098322014c68186610266391c00482129a0700140038d0285a716ac068829b057e0aec5f78bf1260e4c245f68e551bd20b4a995c29b05662fbc0e59035842619c481a420d877e2ffa0e4c1c9054a08ac1065329a5ee088a993c3c117f94c961e08b6ea627122498953238a92300a990d03517d14b160d4857d258a140298fc54d076d3a9e02c8ea6a63b0f041e18bfd0a222ffa153c071054e198298dced326330f1c5fb5317827a0f0c5ff4fb79d8a2fea1bdc37b1f6d4c5624486dea62704d45f45311a61e2ff2355c24518050846162800b180a0b042a482451fb23f540a38bf117da0a445ff813b04e62fa4119848711c9002e355813b17d24c145f9800b17de0914097c14717fe036c97783bb17ed002e1518429261214ec10886910d2a378c371800b025d4c167848bf7028e)))) (q (q (q (ReplayFast.packedGroup 6 0x100e024837908060e820e4c1c9178e0f0c1df83bb178907260e48d0707920f145e74d079aa20f2c5e041c98392354a681c4d5094614722a1c5e90be2150a662c2bf044130162fb87791c521bac2e9902a9807475c6c74c01888a2d725ffc4eb20892ff62c98f1297f705347f04bf9872649a25fbc3ad09d649a236bc59305d21b5c9064b9d973a381a5fac0b509fd1e1e2cc878721912fce2fd8f5897e3128c23d4bef973a42aa5f6c4d5094603be81780ef08f52fae0a691f08ea30d9c3a84be98c1e43ca5d4c5f90a4244025ced0d70a612e1e309862096df148429e41c983923592570d25f0892147256fc39d074601246eb46b78a661adc3e14aad932a27e41938a428cdf01b4028866e952302046d34a5d8a4243245c38c3a923f161c2c082bd0b4d063e2cc818e9237136c23c469980e21a623e1c30106311efe1278791857e088a3c1d1f306391d1e29090108e8b16346da46b383da1ccc35991268e2b126c1c990dc8dc7147c2e990070b051b8609885ef20b11b7e1a68e708daf080410285931d091b562a98eda8d570e4c1c88a5c8b6f16dc317469d875a35c22efc5210c22177a34bc49509ca388a34ac45b07c241ec23f46938a924122212c16302d2068c261409d884a027233ccbc507d62f0a338c6710cea247a33bcf11076119d61c7891a8ce7013477146718726246a336c0491dc50876120821c8ccb036c81446638096011c0c34661816202e40e1465d9aea357c1e38be28c87135408f847b0be6117422f91e1064118ee07881648b7f0114882459d81e242ba2cdc0d50aaf011404c45439e220eda27dc9df13dd12be5d4823104522e72215c58d0f7d108e2f08dd087b300a413782bd20ed0ece012801304050ebe2c78267052d0dce21a85ac86bb16446d2425d8242097216ac59f02e10b4e2c982e90b9d0ae62d080c2854b0e6c8364285809601040a4425f8b2a0a6212ec1fd1ee9096e03d805d1d6908362738a9a84132a442758aaa83972a4c55641c9978e0f1c5e8418f8a42341a0a9c2a50411053e7af8c3509fd04fe2c782670b0d04c61f08f06825f065c6628f7301e2456a07dc5fb1b6103e62ca900c815f0b0c78540a3856e16f417c409d86e60f5a02ac3ff013900262c68f1c8003000400440538aaa0ed2000cfbf00022dbc1e38bf7261e3b4c5fc400980122ff407d8bf900024c6c5b74009825e03ec5fc8ee702622fec60280fb17f204fc02f80f902a63ef45f8805317de072c0518055053e00045b7822f0012395434686951cbe1bb436b825f0b3a0ccc2d4844907ce0f64256814f015d054e5fa813f032a1e0c600413181f64c32051c0fb17f2028c60284251f6d028e0a98c0100aa014c5f7829f24b600045b7822f0262063c5fa80fb17f2017c051876e82a701540298bef053e496c0008b6f045e04c40c78bf501f62fe402f813f0856108c6028bfb0586393207dc00116de03e41e18bff027a2fa40c9815281f3002409f813500aa014c5f7800101f5014e0008b6f00a62ff412e805317fa00045b78c030f224c62029cc0300a639845fc405380a60afc5fa82b900aa496c16280f9044a08fc1b3869681f3014c15c8bf10582301407c8429057e2fd402a925b00022dbc028908b17da0b542d483b281f3014c16082b900022dbc2a280f917f612bc8ff842681f30f4c2c4405380ba04fc7268bfb01f2014c5fc40f980ba04fc06180230b35014e0298bfd00ba04fc1e980f918021c540e4800116de4c7422641c9825e300c2df858481f3014c5fe805500022dbc1e18c03025e2ffc60282d305460dd4210807324b600045b78051001204fc33086e101f24c4c1d740f98546496c0008b6f00a2197432585391faa49245f640539806014c2a6932880ab2fcc601835d00aa2fbc159854d04b501560008b6f046203e45fe8bf306ba017c0008b6f027e07245f684fb17e208345fd807b01860adc15a8c0517ea107c02a420d83922fb427d8bf117e60a1410680f917fa0d7402f8c0300022dbc09f83d3083601545fa82b501861f0c2a185518a8e162227dc0f917fa2fcc601800116de3e4c98c41c981f22ff45f9835d00be0a140008b6f027e0722106c0f917fa2fcc1ae805f050a300c0008b6f027e09241218bed17de0726106864b1c8a072474c8bf0841b00045b7820d1d1903e65f98c0300022dbc57085c501ce113428d8bff079203e2257c3bd17ed109e1fd844886bb0d745fc8c030b8a0ece0008b6f0786113428d8bfe86a70ac41a9435d80a62ff2179c2b105e50a160008b6f050a2fbc7738bf90a763014097932685a7064c09e8be8855316ec15b82fa850b14e46018243050a3a8c5fe42858a72014c159825a8017037c005425b9806090c97b863a831f2fa40c886928267151c2b6412d81c604b2097c42d18063efc0974131801204fc09a412f825a2ffc0008b6f07920f0c5fb8f0117f104b62dc8e9281f74c0c5b740f9a48a2fda073c44909ae1132057c35d17d502b60728dd88147008c03d8bfb1806108477f8bf8801312bc5fc80fb17d600242138421083a30045fd8bfd097e36f2029d30f17f100262578bf9025e30040048019003e04c2004c18f00a62fbc2578bf901f22fa405680af014604cc602853b00122fd415a82bb17e62fc498482d31caa2ff434a86e31f9e4c045fd8db917ed028e0c7805317de) (ReplayFast.packedGroup 6 0x1fc62c785828fa70e4c2908bee8f7306fc00747af899e3de234ec4ad07c902fe6a28c8281671004403405f860e479a02dc12523d6499a02cc4a510e900762fd90fc801f003c43b8801093238a2007c82500b61a743f8801d001e204c3dc83a30ff60e4c02c80b3170e206202dc4a9014a200202cc7f10d3a15ac3d783250fa6204c3dc87fb0726007400783a3017e02f41b0805f00b601640a481c9022e16e4736880109223322059c81300be016440e80b3031e10b40e447b980b6016425381491002047c00187d3064a18843d785eb0c2615ac43a8819103a0e2c29083ad0a623e9c61d40b3902602cc02f801d001e129c254880107461fec22687b920851a76312861f0c26206402f88011efe1a742548890997315d463acb870ae12dee2c98f6c912f135428e4893885617bc7b2487b846a2e92439cd4519011fe62f990a90f8b09b41a4476b809a469a304c58f1ece3daa02ec5f921a100d630084651c12224c19191050ff207ec81885f30bda17c418581e3091a129425387c523c236c41d880b3017a06d440680971e2e017444b887b0bf2387470f8ddf07720f1c27684e5171a2dec01a8b7280bb02fc05e805d200a21ca02ec8770c3201742d486091cee1daa43bc60b10011dae865876a8c1301742b68255058a1824439c8770c1638a2304cc750c121864305887298eb1dac323906e8f8b441425387c5147a224c2f98e15064640c40da9105094a129c0f18959146e282c461839121e51f1681888930be638540da9105094a17dc3e2860b22ee287c4ff894d116e10c4633c391203d1f168a6910482d3341c44985f3023e0c8c0b48d5108fd05a63e28d07220a123408f88930be648dc2f68e2b061643941918e090c021374267816904063efc00b8047076244ac84584f923de38a454a8cb918ce2f9c6878c7502de08c445347c59a0e224c2f9811f064635443e2847e9aa3013c75f47c59c12047c3e288931baa17cc91b85ed1c5618b426d81bb035a0d8c16184470b9615d23e2cd07023e224c2f9830b0be243941918e0906da354491187c508fe18b40dd8f030b05354687288930bda38ac1b68e791a0e17c46a885750ae616ec2b14d51823e224c2f985ed0be2382430083b11aa23b7e31691089a0f1fe4449830b21ca047c19181fd00563b7c6a8837f0c5a17c40dd81ad1a0d3b7e449811f064617c47048edf222633cc1478582a227224c76f81bb06da17c42c790290b053b7e8ad811f064640c430088930be617b42f88e2b0ff2449c70491130c0244ac84585ed20ae3b7a8adc2db05860db2895c5f10bda17cc2af91b32595449e2ba857320ae06ec05792708ff3224c2f68e2b0be217cc7048601004602ec3f786c5076207643fc8ffb0aea157a882c11f0646461488280b10fde3f7c7728148a20b047c19188930be611f423d862d1c120c2c87286010f8a449c8189104a24f17c42f685f3221125ae24c896aa24b08fc95a5113835a0d8a884c5810b0e0af492851058c5a013c2f882030b0207548064bd58aea30442b947c1a20a1f0496d8bd4a20b2f7c6ad83bd1ad144062cf8572a1e710c40409020a1cb0c2444944fd888613f2115c5210455259626e8480893b036c0a392ef0901124e24e896b092625924e2c9b1071e268a4ddd183137627127eac58f1e3908f602081cf047a3f5286ecd5f1ade0ee46ba4085810a10f260cc06d00e63062727c06f1c9d0276376809c9a5705348ec465b8bf217ec54440858cb60212243c487090a34aa6a2cd45091212146a14d459a8a121c6a650af9206289419589eea153118c230802aa14728f4484832b13e9420e0ce851c8bbf17f40f591130bbd41ee290870904571cdc37387430a6a0f3c1158540a0db0e448da4d9b9b362ae4553848f151941a66ca824ea0bf2ad42758aa0a09b163c29782650b0541162888444a06b099c6e3503183ee0c8a535c07921450cf60d0833d25c1296e52d839314d540ae51983ad143940361b681bb015d402e29081eb0a69400e296852f02393fce6fa900b1ec93f5603480b704353f3e29683e30b113efe0208ebe9f7b18b42c34fb786b645f442a4f9381ca11327acc07100da30ba63fc483090a31fa787c41510de103a692c4911a4a083c1e64f0b87c2002277fc49508b213943ad4e019c023d72771c567200539468258e511cb13b2e06d8ee49d8f00449294ea38e461c84368878b1d4504a6013801702513ad62d28f1c915b013c6f241f9a21222b20f8c1f103f200aa753c0c71fe5175e1a687731cce39a42eb83389d47439419c4e9f8afe17d274dd01b14153a667348de68e1b1c3418c4de7869a379a749c4a1131d3a3e21284c881fb03f40b44e8588b23a12744c437203d3a16277848a823b043c08e802a9cfb038c057471789221c5a737c29f1cf9397e307912497e313545f845438bc6150a720c0e5260d108e26b84228ccb01643324e3d8b2a413210ec2b30439028e07280a29c2b136c8f24de98b223c3a6ecc2e920bd375615a8e3c9b7b08a4841459d8b2648322cdc1830b3505e60bc859c9823162c932419f80da30420b5c19f02d5275606c89d49b630164920401b861a006a6d3c58b242d369630990a89b1f162c9154d5186ee0e0423f4d078b02428c2c34669840208140e8926c82a34774517403582a219a401a4bc781aa41a25e2c04b1c29)) (q (ReplayFast.packedGroup 6 0x33fa8d9c1bf21a91efe3df836c987f30fc32886c3066146be026804f0645469e1da81c8a30b189430f85ed02860c7a8c1c24b2303051c3c1516982860c8a812c43722d130fe61f80019d4e3ba40004d79a04a35e26becaa309de2ac2549cd7d1a6616ac6ba41cb9526072a8bec43114e545de0818e1083972a6c27781caa2d346bc2d9515b872646dc8555067888a0ed41fe8388a0530ed41c44fef8bf61d7439b83930a6217647ee4d25871e3492305c60b092e38a2321c1b70c85389e1b385ae9b1b27b445a89dd141e053419c46439fde17dc3218d8d1c4d3fbe30b922f094238a430590028c87182c30b8643215d3c5e21a8d9687db047c1f64da18e661c1429885d908e11bf67fb906702061bf252ccf17205105666d0815900550a967f7811f1c2a0a947c74a5794b2125c52b514d9b5a3c2414c4ef989aa127477c514b89aa047c8f5847a8ecb470c3b24ef9894a3be40a4845f035e04d231dc34925ce18ea5bdc4cd16f544ae6cc831ca24f0b1c4b8495b8592256a73ec431134d05660ac819b1cf91eee717907d1e6d03e63dd8c4101f1354679981251aa2016a889c2b304452c0e1db838108f10a962f982a48f730c1c3dc41a99f0a06a2320c5fd0c811fe658187f89d0b183c74247878c1a1e1a40cc4dd103130660378c188cb717dc32d4e1588ba3852885c5f90ef138ce0288e329cdf01d4737401b8042006a33ac3e70ce91a562688694a20b033492550fda0de2902249c49324252a768bf8a9ca1f710cc6cb50f38282093a876c49f09322832872c595011e49ca865c3890bd6157a7dfc5671f7d431e1c989fc8c87181c7148499093e190c6c64d07a3161912402c11f23d648da321c8050c86283208ac1151a0e0c8a152c309022a0a946cc50b99a3a3adc68547679b321d9a37ec38b0df91d9e6ea80250ecd1ee63dc8f729b0b36144fc50b783f63f32448d0ed1121132e0af84caa153057c85284c70be630d2852c15f099141d661a885484c70c1c1318f72a0e34bf412a42098412139c85b506f93ee0c9c4c9504385de095c12a9071057e0db2814c865063d407e80881fb03e602f2808c31d064604846cc455d8b9a38b42ae40bd9b3202f418f435786ae3cda7becf7d052503c60788f88a01b16546db50059b32045418f500393de0c9c4c54fed8b264b9c14982950bce41d48854fc9899a3db27dfcfbf21713f1624f8a129f7f0d6c0df81ad06c6168c7b44fb7856e095274ec08f0829112e05b844a8343068474e4e25a44238927bed10b05290b4e86382d31cee415a664c4430185132e75784ca955313343174a978052005c1014891952e2aa2078c45b099e3a3c07884c889033dd4015439b9efa1e121ccc6290b9d049e7ba8cc8822b049c08a411d89b60e6c23d8479073204721cdc4db08ba224408e839b09013dfe27f81a309913de67ba83a110e93cae1498f2b052919b6207866d08293dd6935847a822b04540154beb88b213bc5f54f7189d63e7a386c34b1f3d11b622881090e1a11b2131c753063909761f1813e83530c1c12e8f6b02b221da02fc15d060e017c13181a910a93da61778f710b9a16443bb4f678b3e3dc2321c4a50c851bf626f86fc9ebf135c8164f3f8b4a030a795c04704093c8e2fc8fec9b9b013c44841698c0213743d24035823e00d40b44b75912211ea1f7c62d05310b6616c82e301850fb665a831f03fa07d42f98e151ba90fa605b8dcc816702cc1f683e907de2dd2777c09520a529ae03283a08007000c5354eaf800642a2750c00320193a5e001900282d3000c0b44bc580062f120f8c00303e10476001811c9cfb000c7db4e77800639f236ac0030da9190e00186428573000c15c4e4d800639321bdc00306f502b600180ac815f000c0574e6f80064aea54ec0031539387e001923e9c3b000c90d4dd580063cfa6d8c0031f89368600191808367000c0d9410180060402620c003188136760018eee9b33000c90a4d45800647a2683c00323c133ee001917c99b7000c6d04cc980063aba660c0032051320e0018fc897df000c74b4baf80063c8a5b8c0031d411dbe001876e8ea7000c3a940c38006030a015c003005522460018d9890ef154c433416782ce131a42bc239173d20ee2ca8ecc8dfb02546ce818707a645a227ec4df0df90cfe0a19030852f165404a829682c3000c82c815f1eca0f84268858b1bd237d422184fd057209ac2c24089800641640b08f6507c2162c19f86d50b0a1dbc221808920b5206e133914b027d11fe04f881b008a11fa412d22501ae0be240ec81d067e416240ec58d07c204c42c285271d8120367b28d7f0bde20323fcc4d30ff11fee0f181031ee91fe6001815d0ff63d7c09087f8901b13441f08131249e131a400c003215220ec01547fb9eea0c1c0ae8d7f0cc63dac8ca45538006154a3dcc10d0ecd098e12e82628ecf000c66d469ba022435c87d467989a23af2131c003214a3d7c13190a882c70e6448d41118d3639ba05ec00302420442059c67916e1000e0018800814b0ef467d40038f720294001401989423caa007c4d71ed9000e41287b90006200442b84ab0c1620348c281030ff63da47d5400390021ee440684970c16003c05e8019000606d470481630ece138c27280b289630fa42584819824a3d2c2f9847a902708dc1188cc0900f2e8c5cb8227175d) (ReplayFast.packedGroup 6 0xee469f4bdfa5fe279c6ee85210a62424c8634bd39a922efc1e08d429787161c75a826e9783279c5dec52117452e9e1c88b80974717e47314b9f8ace47fc608859f1ac12e5e2c58da70b012e2e01384cf07c63a3a5c4c0c1016a0be20b2c16510a92dfe5df83bd1a852a062a48582825f0c1c1a1834504d604ba539d1ef1ccd24467948a7d118e2a045f58a4690330f7c78348178a5a162205ed01103ea07f405e47359b821cd2406c0751fc601ec05880e708211fbe12b854d049d1efe3038cbc8f030e743e042639f0a098a3a9c3bd19b90c6e027831a8e4b1cd476885508d8735e491843538d860d4c1de83c71a811b0e69d8bb9078234e21abc357171117d6392891e8aa319742a883c9078a2f7a2a8cbcb0796356a092c4bd073a3b1c76781251032373423d44c1872646aa25ec4dd09be0e721fece7706d902960da80a486d73bdc1d0435799220f1c644435397760ee45de40a5806a029219ed1af00f60de480242f78b16167c63240b3a3d611f2052c0a501663fd216fc24d04824222059c0a5016607dc72b82de85db01ec1ef876685bf06fc1b58a750956092c3c082df05da11141ce8d751abe0ee41da8d6e85db092c3c0836b048e06fc53a84ab00ce07dc0f98041089a0bdc1d180270a5a0bb41b682bb04de05047b942f79aea357c20883b91d8a35ba16fc2470496019c0fb81f3047a1fbc17b82df24510bde293836d1b3a37dc057858885bf06b479f42b38b1e437a052c0b3014a0c746f0830905660bbc7df87be856702cc05287ef063a0c241598257049e0b7c0dd81ad0ada086406142dfa1221efa159c0b3216e02943f7831d1b320c2418585f11bc20c8c17082df24460bb417b82530446050c0df82b303923b142aa858885ef02cc85b80a5063a17c418583091bc20b8491182ed0fde366419e856d05ee06fc15981c91d8a154219ec0a50f060bde052916885db0e746208f06814b02cc05281ad037606fc2c590b70fde1d9c15c912120ee1dda052c0b3014a0bb412a87ef037606b41b682bf01850bb617680b2856711147209076814b02cc85b81bf014a15b425582b3037606b41a982f70fde1d9c79f9077073a0722159c0b3037e02942b690b7088a4c142c6881703761d9c79f9076814b02cc85b91b321221fbc3b3852d014a469c1ce8cc30b1a247a052c0b3216e092411f87ef0ece14b40fb81bb012e0db484891b30c2e07cc0a1831f1c220cf41da8df7014a0e746618f06814b02cc1b681f303ee37dc01381a5044a0d9418980a5187e0aca059c6bd0165080e6c18a73151a464c55c41d5a3fe15ca059c1d5122202cc0ea86c3021a046c2c581bb035a0b4c09582b90042080a196cbe70462343a0eac60301661e942c581d5063a0c8c6f085f10612046c9598dd5037606fc0d682b90b0241dc142c3e309c107560ea86030f4a06ec0df81ad255e0d4c025810d050a15cc2c5859f065a3042142c58b05d216ec09541d599f206fc30187a50b1606ec0d68285028618842f48daf0572160c2c092b703a90cb61fe85ca850b180c3d2858b063e384495985f1057216042c181d587fa33cc2e5412ba0fe1b12059c0b306260c741918de106120754095857503ab02cc67c40f384522e9a059c28503aa0c1c1b28603062615d42b885390a4e184c7b992b70bea012c07986731e6e0d5c1a4902f097a0594717880d037e1d4c25684c108c2027c22283b1065a02cc5bf8bc920d62f4a5bfcb7f1703431c5024b7f97022f0498a8bc2865b0cb40524a93857a09ba0eac1d5050b461414246c58b06161403d855283ab15d43018dcb03aa15c4293836d0376050c18f86c51982163c0fe8f7d25a6161c1ef8d9883ab33cc2ba80e1035a07540a18c7483ab0c7c71685f103aa3c0c2c490f10ae107560fe81d500f6387a3a9c5270b1e4b3c3a983850b0d21ee43d8cf1173208bc667487b99de21ec65f4a59809a0e8a3c0c2471d9605040df836d1ee606b43f78a590f02173252cce771ed1244618e83090d8637842f6861f062604aa361c31f0bda187c36142d39ff60b4a1fec3fd088d1b0e0df84ab035a0d4a196c2311d6e0cb436186511d4e30b41e38c328f771eec5d183bf17411eee1e183cb19fd1b06360822d04622ec2360cba5047233ba327cba51a020f0468242d785ae193c03146bd9d963fd2347c24b1fe90dae5cb9183258d02960528b9e86a748e40a4431b9f0e0e8a17bc603063619da167ce2d1c5e0db20f7c04f073a0e8c7af8f8682570d940df81431e2a04dc53a8cb7192a2f8c673818b046e04ac69981ef1d16347483e8d0a82570dac73c8d4f0256342a159c32d1d6e1af45bf8e9517150a160df84ab14ea2f8c0d6836506260acc6998239059e0ecc09a82851d5641fc85c42cf9a66033411c81bf035a0d94189827103ea0bdc685829f059e1ab4360832c85ef38bc83e87bb043629641608e7b21aa2a4c48842b3837e12ac53a8be3037606b41b2836b06a63cdc6a78d1d14b232dc8c082f70566342c118868ea30312ac30181fd051e460431783a3073a10141bb8734a30329d42558d5f17c60f1c7c98d749d7f1b1c61242ed8fde0b7c17681ad018519de2a58676972f3b2c8c04b93972a2e5c1dc8b92973f2e7c5d14cf98646050c3c14b9f973e0ee45d046c59c5e3afc3628017015e3692052c0a5078e0f0467c40a5814a))) (q (q (ReplayFast.packedGroup 6 0xb8c1bf8c1085c738942ae412f816648d46f081e31ee638240978309076a11141ce8781028a0b8c22290dd093612442068a61150610cc6ad42e3888a0e7486e82e3081b0f141dd8d68861348d46f0824b076a1114704839d039238247b981031bc2078c24683091e520b8e4a582e3142d0c26184833f87260e3c502430993fa0e4450942e393fa284c50888b5010210d4810412f816638247b98f850f720c1c301812f0ad2184c8b2839d088a3c440a287c0825f02cc7c287b90a52378470483070c060e7422284ab14ea04bc23081f70cba08f403382e31d8a153c135c4611f9e1604135862d214a030a171c52907c6432a0fbc24b0cee0722097c0b31f0a02943dc8027246a0c1c0b280fd833604ba059c0b303ee03f43c1833f016507ee8338352826713841f19028822b4bfc14289e70bf20e4c86840fd816603f47af80b3247a0c240fb811505ca164c95c9103053209842b38f1b2511045605280b303ee32d481880fd247a0c2485b858f1fca1d9c099856d022904ce2c7810303f60e741ad813305323c6c2df87ef06a504ce2c785f10bda04cc78e837f0ac6090c965413385c606bc79f40fd816603f409992b903ee0b9485b923d061240c417682611822088c87942df895629d427c8a951a9904ce05280b303ee32d481890b701fa48f481685951fca1d9c87285f10be60bb440c9077089a04cc6f2840d0532371408181fb06b60b7c53a84ab17a50cf67c1874c82670e2420881331b460a1c12841fba5fe481c1428493072611cc384870b0e6e1db430c85d30a6105be4688a6f151103f605981f70b1e03f417292b922060a642b38f1b20d103f685b80b30b1e3f943b381f7196a48f42f8858f014a3db427083e30b0e160481885f3073a0e240998da32182051453a835b1a9e191490340b3816603f40b781f3895249820b7c0fd0166180c1ae80b303f60294059816f216e027c402865b0ef21bac5ef839d06b607cc4689051188629c44bf808111b507ce876864482df2e7c07ec0b302de201485b82ed1df603f43b381f30a5a2a4a0b7c0b3100a02941ad816f25fe150c19e84a90f061894125839d0b862cf456583c9166d170e3b98d9f014a4bfc51c8fcb1475150e059833d0952459219ec16f016607ee4028a1303f6191451e41fb8922127c551416f82de07ec85b80b3100a0e7419e87830c42078c2f585e91b5e0ed43b3838907a617e43af8ddf17461bec355852120da296a19ec0b3100a0cf40f185cc8927481c24f8284867b05bc2b68323063a0c2408ac141022907ee0598805095205bc0fd856d216e17c42968543063e1d9c0a280b108921e02142c9ed069a27720b7c0b3050a452c8b28527216e180c1ce849303e6170c19e831f02de1d9c05883b1089219860a081c88b9b2e9c6ef433d8be617b4185833c8b87078c5d185db1f86170a249c0a5050a4594059914b0bf2149c85b8323063a040c08685f305fe17b419e87790e0e124c2e1849f072644f423845c3814a17e431386d11b19124e1ce835b0c8a481c4688d3c850b149c0fdc0b30952129424681fb03c6094e32288d11bbd07ee05984a9094a12342fc90b706460c74081810d0be617b419e864511a2244208ac2572226094a059c11501660a1407e81f303f619cc17691150bd22e5a07ec323063a046c2f985ed0be203f2142c115050a45941da8493022a498422280b3073a072412586230bda050418f4493822a1e0c142c493022a02cc1ce80a5050a170c0f981fb1baa36bc1d891150b99170e1ce85c2850b045424980b3073a0294301828521220ed42e6c44506b617322e1c323063a043408d81450bda17c4184802b222a40241d884450ad21f02142c52d00522e5c14287a48b67078c05292ff21222f02249c115014a02cc8488bde82df14b4013802307c63abc249861502dd124e013852707c63abc747862d1785045633081150b6607ec0f9849305da2e5c29688291ba9124e33080a5240e02cc08a85b303f607cc0f1835b0b86203424945c38b6602cc1ce8115173e0294330920703f607cc1ad85c30be214b418f8dd5076e0514058844706a5170e33080a5016616cc1ce8115173e481c0fd81f306b6180c5cb92d507e61d9c1f184e10b8617360a38352892744641ce8b9f03f607cc3018b9725aa0fcc3b383e309c2170c1a98247049617342be90dd185a124a2e1c4470b863b5405b806720e104560528661240e16cc059835b0ce60e7422281150406352469d88d1156d203628f852d1746226c6ea466181661982339c1fb03e6180c176858d152617c42f4852d063e19cc4068dd4952716347838a930b0116ce08a831d061217c42f685f3064602cc2d98661167d29be1c7839314dd2cfe0529207023604341ad8b9701fa310451e88d114ea34f2468c3910726297a2d9c115063a17c42f685f30646046c0598661014a196c903835b01fa0e74222809f147a080c70d8cd31a92312469d874d092609e42d986aa8cc329d4322433d8c0605bc03d83e30ecd05be76f8e8e822b02cc25540fd8c060bb42c69108816702941ad811f196a0c7c0f985f30bda0c2c0598e2b240e198408a8e151716446407e8a9509f22cfc6558c6b189a05bc46690ef11a102ce08f8cb503e6447418f85f10bda17cc301847b016618b419e9108986708f48444c2d9a32348413a8c4e97cf) (ReplayFast.packedGroup 6 0x31dc836859707a63f523c8c499153509461fc861703ae15b4170825704a23c6c6ca829087f319142508645037e1fe42fb87790dd606fc1fc864523aa25aa1fcc1d70c8a128405981bf0bee1d7c37d89a1117624fc4e6808113420e441fc41d78f82167478d8dd905de415c169824f0ace075c3c847c18c8a12843e08645037e1fe624c8a608f83191425081bf12a217dc3ae873723aa19140df80b31d251efe2c585671ecd1ee62c786188f4b127c52b4781a192120c61d47678a42457a392d15113211aae296881882c711740b1468fa24a15d233bc0b51fd906ce8bd81b280bf3e1402f467389be3bba263c4c710010226044881c8ccf062c727449d82821272331c60f17fd197606b8e6e8cb70f9409f43878c020e1a321c59711190e1e2c7888286230c441c344c780ee01ec263461998ee46d42e6c597191d170e6c383271d25089e53192031489042e0858227172916de4c390fb12790fe621983f88b6b4a8448345b39d260ca46c44085819602122aec6671d4d153e0d781bd0571152e0a481990269150e06d92ee8a670f8448f4529893e124a28bd2251d05138605280b3196a441c24944cb831240da249c901065627b2234c6c30b720722225c44b2189089e0858ba1044e2eb2208c0471fa11036331919483bf1c440ef43db829646621d9c0b31aa10b762c980b705ba0aec7be82950816172a1c4c1e917450e16059821f211646f21bfc37f14d10e0e6c58e28870325cc0408a6686ff123c533412b876604aa1abca85072a29a21a9cd451bad0cfe133863a8613183c3068a9e822b0eb408a42fd8bf23a92176c5830b0a14b41f242df80220b7a171c2b90b050b7e01183a3246509be2c68db684d7450c078425389aa21d47ba8e528433057483a87f884070e5486841f786864b9c1b04167894e49820b2c19901dd03f65fa8166818b03f40628b7e81fb34e45dc83c31a7903161e483bb177502ce05981b70166465c05980c5203e01e4008801f01fa3bc431686c4818b02cc06292bf01fa005c013802920ee162c362826f244602dc90840c581fa41dc06241158a4214f47d38532818b04541da80c4822b03141bb80b300b602941ad84450c86424453a84ab240e080c6a440c5802e009c011802901fa02cc29680c50b02205c316858f04de02dc060809b02ca13fc40040c5822a03f429680c5027202cc1bc805b088a02941ad8bdf1a8e2f9c6a541158d1e0de4062844501fa14b409c80b300b602941ad811506a504e62b490be818b0de407e80b3018a016c222856d09560b8a062c3790a5a016c09c80c50ab104e602d80c5224a2932062c5ed063a12ac06240fd816603f40fb8139203e3bc403c80bb0c5a3bb460883b6827303f409c9091076904e605980fd06ee016c1c081f7014a0d6c321920702720b7a0fbc07b06fe407a092c75d1e523f7439b846881fb02cc09284df01f9059608b90528273134c7bf9204824b04940b280b3216e3e3c08b85f30be247041ce83891c3a01e47de917a825f02dc2d34125814a0d6c0598a4d025e190c90381f7024a04e410c41f7814a02cc0978643240e0d6c0528643149a180c0fb82191d8e12f42db814704aa0b040d9421980b605bc69f41f78b6a04e425e862e825f02cc526812f018b111409280c4825f094c24680b3149a3e3c0b2812f1d8e051c0fb9089043206ca097c5f10be60e240979009203d094e24680b3149a3e3c2b6812f1d8e16940d9412f814a016c09741fb856e0be20fbc5a705823eda0b2c0b302ca045c444816501664afc7c785ed222a0294526811700f6407c1bc8385002e009c2bd835b0ad2092c2d380b707c6026c82985b303f505960598a4d00f6407c1bc81650eee03120b2c0b300f6407c1bc805b095504e62dc824b06a504ce1c987be825f11140978c330f0104be0f1835b04960d4c12992fe818b072412582e2816702cc06284d701fb180c75e40b3825e03140598f850f7200a491a8307216e02940998c35099603f2099c027060e0594268846109fe130a097c0c5216e0bb2062c0b31f0a1ee4183860302660dfc7888309018a18940978c110c2904be0598e0902660c240628625060e180c7c287b91e220e047b990b70c2a0f6c0a0872524860952062c12f02660c2405983070c063e143dc8f110c0a0e041bf83831ee6382491a80a5044a12a40a2813903ee153c1ed8255182212341ce8027171221540b284d90986411440b826b05fa0314714816f06ae2f2c67e905d1a7d0c2605983070c063e143dc8f110a960ed20fbc4a90c2904ce099812f01663e143dc8027060e029430181af10aa13643d24133816638241ce812f1ee642dc0998f850f72009c0148307014a07dc361806708920b8e86e840d1ab60efc6aa41f7828a1f0428b921f0a2220040b24133816638241ce812f1bc2092c09984a91c6a0722099c0b31bc238241ce8f73060e180c2b681331c6a07da099c103091a0c2419f8f28825f02cc7c287b91c12180c09782e3222a17ac2f48613073a04cc3d242e3816604bc7c287b9060e180c1718493082202cc704839d1ee613840a2852914ea4372294c067088d138620880b31c120e7425586c2882302cc7c287b9060e04bc1718e09014a3784301824b0822124e30a8f1088230e742558e2503910c264fe8a13180a2862171cde11f0a1ee405285670b3e)) (q (ReplayFast.packedGroup 6 0x16341c3800f14321e444cb810913d21de435a87c303d60704487400d92b2209c411833705920b2c48780b3132e28f463e8ba312d6148c2928107020a003219bc58d0a4e003c4cb85fd0eba191c51e880d04b245842c1427d8bf2470c17e86270f0a176c36884a10dc503d61b2920713d209f44cb833701ea18d451b84eb144903d6528827d132e0c0407a863904b21e143648de702961b8219bc9e904fa265c2fe8365240e0cdc2718a72866f282c13e8337143210345124337932e17f4200814b190d09f619b827d12b10236269858d07c220146bf90a90bca17bc287808c8c6b18d463fc1b913f51036228849123490ece2328a74866f134c3018f2684fb134c13883b3149a045c7c78a1905fe17c42fd827d04b204c4206814b0c4e1b4419c427d869a0cdc13e8a3c866f1a7c7348ed9066e265c17f8f8e84fb31f42fc827d058e243c0598ee1132d31f60f681e9132e31ee059890e8c67138c8f786328c6b27a45288c7b0f0a18d263dc3010d92379c905814b04b21b8231ad1ef0c6929462cb85991e1629024adc5470769121e2438c7d090631ea499c0c1126502fe63f80be926702d417d428f851e0bd248bc95b11ca245c165893292b732f44ad8a5099a307dc15a8f36999317e42fd89249987038417d4cbd859a449a2b1c7410ac52a161c78a84996f24e44e8832514a932ae268883a992b3e2c7068ff6992312547cf4acb892a2b2a647c4eb191310dc5d94c879d321dca63bc495245931ae1da8d6c8e2f1c5c3c586de95972b2c9074c6589f231ca5b0cb611fe12e7e24a8b9e989f09dc6894c4989362a0e2758a830e261cac2844c4389d62eca5ffc5fd0ea12ece2838f9921912b2e389872b159529de24d8a769503149c44e8a8094db17f447a481397fe08dc1198bb28d7310c453640f38d72204c0794c418bf617f44d84c3f9882105261dc39305f90976296825c867f08b469b425d84ba0cfa619c4591b652fce228849117e52fee1a684e717f6053475148ab8bf21dca435c969021222aa1e8c49b07a1205e0f5915a8e9f13ac331886b20490fe6306859907f21d3c2d78233102d0f461c99027086e1b947fe83d0926318343078930824b17e40924c2da0f642aa601c5f9180530162cb8f0a98070e4c0924bff99a208e45cd46b990262e6a358c58f0d621f0c0f18299052601f412c81771e823b62358c6b10d7239a43428ed902ee096403e8dc697cf1374091876b24cd04560f6811494e31d343c28a7097bf0e4c4ce4bd387262dfa101c5f904052f2e1c88c0321251e262908788978712448584b9d87262e725e0c4370cc514c61c985308eab10dc28387550b592e7e21b91a094df11141ce8a6e87370e6c72f400d801a0cba5cec52117391e260f68ba28e5f1d9c3a1872f0f121d3c5384b978bf23eca3a8c60d0b321d743a88fe6971316647f84b7f89362cfe3068bf6967b1c1459bc729159713ac28445318bf21de4383875d0e6e14c42ec8ffe956f3b1476984169547414439887331b3e1d34538c59914e12a768d48a939cca4142542c43123552a0e24d84511f5d29c67138fca94df05bc52284ab14ea355a531c43714c313ac71d4a5b99ae33641e08b9294af17e472d4a4f8ada35da522cd8322fa2ae24e6cf65085604c482c8bf50346000a4d0c4a722c914ce2c6853292ff07b44b5c5f92251258e39986b3227e1ed2362cf3f1f75131e05786c484cb0994263493f846e1572488c5430291236e1c58cbc91a3008400882048b87170c4b147819fb611e239fc73f0f0a1e022a9c5af1be23f2a046c58d1bae1604783808d0005056e2f7855302b6416244dc3df005522262c68f129107163426f8f4f1009131e26990e9098d20760e8824e903306d400c480587c247f23b2d2a9169d14a601490e68707321c6ce40f187c203c200cc019103202cc3038383103202cc00c88050eca14a470b48198c8a006424c90028033006413781bf1a0d070626b92c30b1a18bc79881c10bc602bc6608fba902f08b47d4480184ce197440085a4901b17e40f68da890031aac18781f08cbb099c07583af0d5601d40498cfb0cba2a723fcc26703ed1f067fc85a08f73134496880888f23165426b8efb0c5e179c17845a18b2a13441f086790bca178c2618f210856068c2d082b919923a7230cd12125f517de2cb800881130f8409f881b0bde0222178c2671e763ed46ce4019803202cc17880a50bed169613381710b4a07da2fbd1b113d500662fb82f103ae078c00c8a028bef0bc40df901a85e3075c0f18e5c83af185c2fb80b305e2075c85145f785e2186419385f7137918660eb82f1149e17de24c86448b6f0e5423844e1895a37aa178c1d705e213848c344a184b2482a178c1d70c2e02cc74d82f1094248ba178c0b303ae185c1788e9b0b6e0c9c30b80b3155a17dc5d48e1b0ef21d7c837874d0dd61bec29383910c321ed42c789488b6f075c30b80b3155a3a6c2fb8e1b0ebe1d3437d8ba920de149c05989850b6e0e443dc42f183ae162c3c885271822159c96e82f1035e39323c8c617016643f430b85b397523a6a29fc58b1dc512862508c0487f31484375872f0a7e3eb20ebc1d705c706fc05285b30c8909462c580c105760b8a0ebc1bf03ae1914250914883af191425081bf0c8a1fe41fc8251037e075c32285f70ebe386c37d874d0f22) (ReplayFast.packedGroup 6 0xfb450c811706ba28da08bcbfb055502f62fc8829022e3e3c05e8f730be60c2c4f4858f04fa19cc26f8095036a0f740c389fb240a052c27185d684fb045c7b989e9149a078c50581b513f6481c319827d14320e2c02d42b58bf2243c15a8a19006a38244fd9207058e1b6a15acc7d1f850aae0048a2e82e33cfc0b842a9931602cc48142a78bf2377c3af8f2303c61c2c809428d93a608f640c8617155908de0ad842a843717e46d940ed88a61bf201ec4f7007a2efc028831f061601842a54051822e00f410d805111f603b40a08bbe81db00f40ea821b00a223ec67b823701da347a11bc21b00a223ec081803d058a04dc78a8c81195223f44508e4906d2378c36c86510cfe3a9c0bb42338c2e0f92076c0cd053e04dc78a8c810da632a2028c1d504661c0410d803d03aa4a7411e810d026e045c8278051051a2e9411b8cbf01da342a146c22904622e645f180ed9d2217141f4828f1b8501460708051045208c45cc8b9117c60a3415480ed16f101460708d05174a325c63c80cf00a201bc0c68e491a16392c15482a71a1903b60c6806f055608c45f28b8517b6107c07680cb0c7d08f667b8231177d08ce0a086c084373dcc6f0804b007a49e479b403d83aa47e41ad803d1bc2056410d8ee50d8104ae2c58877025508864608599117d086e01e835b1c123324183821b1ee63e3c1a4814b0206443c450421ba3f233020acc2f3095900f60ac91f90cca066c1b082b500d200f40208291184a237c4a48325127905660ea8ef305760ad4360821b04420564102c0130a9507fe048829482b3086c77982b5057603048bc835b02b208141488ebb0c422f1c2f6885482b30d6c77982bb056a0754360821b01760b0c8fc81ff11be309404b809b20ee0562110c221046607fc75f88de846708141488ebb0b350886025804505220c8a10dc1d51de60b0c060917906b647e431085e90036413410041d583aa0afc77941d58442086c35e81d520fa08cc90c88df0c4218943098693209a087a119c1d511f608f41194323984a237a11ed07d231908ce10d8b87043d088634a821ba0fa086c3bf908b058249f40ea907d22f2197479b88fb043638b468f8d1711be09d462580471d55086e8bc8a4d03aa41f432e8f3711f608f490c8221043602dc46f82911d76155c19142218f56005411941d5844245e40ea8e2d047b46f473c4233805244aa0ead07d044245e432e8f3703aa422c2c48237046615120ead07d044245e432e8f37066a15141198589047a1b0c0ea8be28b1345e42c490a28d8741f411091790cba3cdc3bf823d05822efc9038d8524fa0b244a34589949a335400c92068a8b41f48bc865d1e6e2ec468f823d240e29341f2c01921450cd683e822122f2197479b8239046e34cc68a8d1f199e1a4c2a292070efe34d419580bb016e030431889db0d8a162493e8d31066a2a5c1f28ca284431af41108239046e1a5466746bd970e423a110c6bd170e087c1108015016e01a235ecbb104662e6434acb87211519761ad8e2f1bc1193e2488c2c84b3424412c45cd89a6173231ccf7f09f118d613c855c8c670e5413e460990321c922e6c15d0c1109962c782991d92024413245a1892210422b0c8dd13b1154626a926e8a4b139c85d85cd0ef9148e3fc8f3b058606a2213c3fb1b72109c2228ecf073a43ac81987ce8a1f1cd42a844f781661af2256c30719a108be6828d2d045e2f6a250c8c30212286205fc0bf10e5119e275877b1cbd118e194898a8823400c51243e5897e0f92206c5f918810e6e3dd864e870f290c40c8a3a86ff12b427c437b8b1a3c3a1a9c86b12890cde1008b1103cf496419b81e723ee251219bc93b03ce25ea140c4a920320a0431242f18bf643e2140c6130ae10966930856b028e410a0e9c58b04ce0ba46ec90351e5642342948047061a074c36a82f1208107462c7927d20fa324a0e0c37f14bd05865e88485170504c648c834d1225041676182470b9503d603a807b0829023654a88191121003e1db86c2801b074410380b320fd002641483e10012290c6088a41001e25640068a3d0a4231f404682fd14320e2c22d8160801b003450c8a3d011b003c4ac800914860f846088a410a4231f461d400d801a003c4ac800914860f846088a410d2a0e2c51e852118fa0bf2007c009148620a42d0400d8012290c2c688290ac2265c2d08959020a003451b888313d20c041f08009148630445208a3d0a42183463e91c3182a0bf4394844f0716119c7f9400d8012290c0db800e801316a400488c3001a023407a8c7e820b3c4c50c400d94a228dc51e800d219a2862006c5a9001222244614009948628f40048a3714a200346ee81050716414452085271399041e54990c8820b41647b281a309c60f842c688291bea3f4421680d901863ad471d8a40801b116c50c8a2509d6123c72f839b0f160e2c3968f511be900261f084d1105204142938c110262290c00681d10012130c2f285eb0be6118c757837b0821002608283e11822290c00681e30a4e04c412c80090b2e163475a882909ee18cc79f83530f0a01f404786a105022562082c16d001e0f842c6891f0bc62aa2007c3e10b1a10fc3e08de91bae0124898400d801a28f42fc800f13f61974903862713d21b4408289971bce3b640a5814d04b21b8451741059ebe0032007ca3d0bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c70d8daa8457050423e40f3970e18843028115045606fc07982f324c20e7c20284bd084625e454f8f31069616b225ecaa512fa13ac24a870d1e61108e5c38621045606fc07985eb05e6498408a839f080a17f44b581e3086e16244b782b30bfa1d7439b875f0e161c5453c81b5037640342ab847c880b17f454c8ab312ea3cc41a5875f21de1c2c55590ab0fca28421cfc39f12fe2aca1cfc5fd12fe2a7c5cf8aba85e72e1c179890a870313ac82b834b19210bce1158115170e28e40f5896a84a33d340e988671d823cea079cb8701e625541158b87022a25fc51c40f3837e08ac2fe81150c4218142f48b8701e60b84798834b04a23d3425e88d30d623f9c94b89e284a318840df80f324c218941c08b871e620d2c1288dc1022a17ac179843718e231b424a849b078629e45be858f24ee451c78d824b21bd0bce1798aa487031114202883a85e73e5473884eb0f161cb42a28a8b1f121254632425184560c4c2ff825108ee3c9a128c38114b103ce0df822b06262e1c2ff815b0a8609441798381073e32ac96684f904124bc484680f312150e060da812885e709442a18eb30a9509463128543170e15c480692bd21d611dc2a5422b837e2e1c05289d1014a263c1158495014a08ac2fc90f7131d08ae1158b87137e00d453c422b970e08ac05289be8457029408a81bf1f4a263a110c4eb091e388a0dcc4d70a39056e662908f06d904560ad81b904a206d41158109116e230408a8a63117504560ad81b5037208ac08488c1116e2e1c11082510c4217b4081831f0c66181417988b308460454454422b84a208ac0ad8a0d142e06fc5088b971425094611581b9170e28540848e6a845718842f5810308f618b47c48ed708fa056c2f48b870be906e60ad86210bda040c18f86050bd62e1c4c989950b3206e45f88ed71f12263c4c389bb1be506e631085ed02060c7c4c48b870c4217b418f899313161f4c4c8415b8c4217b4081831f0c0a2e1c312856b02b6262c4c988ed13220eb40dc863f1311056e081815b0373189431085eb1dae11f4875856b070204ec2a5415b82b606e48ab822a8373056c5098b87142a28344fe8bcb142206e4115c2511169056e312856b0c4217b4081831f0c0a2e1c320815b120627fc1158a1e82b718942b586210c0a2e1c0ad890b1472281c115c1eb1cb9056e084815b117a28140dc8a851461056e24883ad08a217f4290815b072623fc11583150eb119060849157114222fc45b8633075a18fe24883931859094631085ed02060c7c5c382511312262c4c981bf1892263a128c6210bda040c18f85e9170e04245068a15037e06ec0d68a1109d6284c1288b9724c2285a128ca130f12252c3ff89010f0e18fc50b92bd03a609441b1463f8f0e1e2450b9057129518ce4c881091179182e5c28be109122f42304c5f914d9175e17089788b5f28fc1d68a228597238416589148b37166c5d5823119d5166e11688568963164c2b590fe86f7290440c90fc82d3397450184a722ea2e1c77b8570829f0dec27e8a030c4228742f585ed0c2628cc2cd814f144e12c451a816922b628422cdc9e306f614847d686b70e62040c3068641089e451c50e845114210dee2538a1122b6287209cc9531032256207ec4eb01fa04e424a87c88273140c86d80fd07ce10d428184eb0b52300207ec5af01fa0dec309859b0a4e16341998437092a119c2cb90771f7616046d283b1207e2a0409c81d086f7298c51c85f917d628aa07ec5af0b3616a40b683330a0613441f080fd0a6617bc7b28bf5089a3d341bd40fd87c213442ff858d0a4e184c4e685f308b619b4226930501f916be2cd858d14c6182c2818a410a4e16bc26883e11e1627342cb85e50bd617cc22d866d14ea10b423345af89d616bc39485448b5f182c38d91c31cfe2ac22d6c4951781166e2758437092a141c39491c31409162624a91a08a8b10dc8e6401f804a007c08e8eb288c7118c51244fb89ce4672062c4fb018906a62cb81a88a031ccc6d087fb0a6d12c622c84ef1c7643243c287330e3612c482844f1864a02f2128c0bb04a1015606c805489bf038c80044b78c12461a146c28d13b10b7616182dc894340d412483ae8903422c6ca8dd8829b053425b8f7681db1c1438d80ec87db206491743e9920e0ce64f98325131d073631386d10bae0ce47bb84f1039a1a621f2c5fd0ebd0f768b185ae870338ac25389110bd611f21b4c38111990d2656d833596a60ef45a443238fca1402185c5990ece1d2c2d6415ba156435c84940f189b6058c1db8d6d09f2116c08b89cd1eea056c07842f3872a1484828869b0e661cfa15ac4d71ba109f60f591b884c712844cb425da4ae23b446f81ed1211061e0b18480822f0f842c884d10c5e164426885e5214a130c08b818720b5045e2f284d10986429408b8187887e13fa08bc5e523fa045c268859101aa3c3a08bce3d08ea022205eca3d132e243c15a8959017a045c4f483071ee609741314117814a02f446185f9105227ec0c38a43059a09f4505859507da286408b925d054e3e6c51b874d071610b426b85af1d7210642cb809307be41346ea427d93f60b342fc9200830f27ec05e88c3066617e4414818714161dcc734827d1432047c65a831f03fa17cc17f8d9906722e2c0a68a2e84fb0e54153418793f602f446186031052) (q (ReplayFast.packedGroup 6 0x2860458579000a227405085ff00de01b486a8e03030a0e9c1f98c0f183e14ec60b40a1811615e42ff806f00da02840c28c1a8153172c6c785c70ad63a0a050c08b0afe15e4002889d0142221c2fc80a88143028405585cb1b1e171c2b58dfc815713ac43c40a18a0a10d405580a1106e139c215883e81571f2c21584e70f990286036807104fe1a7c3508d9f0846224c1f18da5166e089a045c06f00e2327404580a0815301bc038884113c6029e3248f76814301c40378c9f0c6202461ad8c988117067c2ff85770309001e1ff80d9088d001604580ff183201b40398071186203ec002835f188d001603980ff00da022c00280a718c10016045806d00e603fc07d8c190342311c048816b1816055c62f80a1091231541da806d00e6001c00280a9015614e42aa8c271c72084a053c157014d03fe0ab80fb0122022c07f8181033e06ac036807100d606846158265052e3bac0e6815503e10996038806d033e05ac6038c371bd63d6424480a083e3455c1ef81f11265073616c8bef198506ae15b8dc6830303ec1ad808b02ae073207fc15701f60244045806d0afa03fc309835b074e0fcc6ca826507da05ac0c040ff81f602442be85ff03563d5c1328fb901fe3a7a132c157011601bc0368c1283030604050806d0c6231742448c0c830301b46268c451812122443884e710d9055e04884f881f713f407d82670122022c0cf815703023c1481a41cd80da01c461c8c370c6230aa0c0c06b075e40d4133888d1e72067c2bd81570cb60b6429440fb811601b4039807104ce30c2053c63118bd028641e834d105d02462ff920881170254045859317fa3b743fb809100de01cc03680a110fe284479283951f1902862fc807300da028484d885a814301bc039806d1eba1c7c37c83f7072a1ff2048c06f110e220443084e701f5022e04a82710142029c05480ab00de01cc0388265103e022c048884110fe278c7bb81cd0d9e174479e409180de01cc036807108461bd47978473106d022e0c0808b012201ac7b5858f04ce0c3c263834684cb060404a84d3101e11d440f806f00e217343f98493086e326c6538289050e0aec1ac8264892702542498435069a20aa249c06f00e2326c1438367194111d67ce8fd3244d11ce415884d1c023dda211c06f00e239a4211883f1eee20c2211c71900de01cc7ae418183023d321f6cc2918d214ec62d4237846e209c1c7c4a900390e0e2c78267070508de11b838f07da21f41c7823707da11cc039806f110a108c4348f250e3a1c4c383848f1c0e12d41dc8e8488e708dc1c783ed09ce2212211c237071e0fb401a87eb110a01bc0398f5d07cb1c841f243ed9012007425383ed0e361ca42468f8a87db01bc0398f251b2621621c7c237111e21fc438801d00de01cc3a4871d0e0e129c50890ab110d08de037806d104e17fc00e80a5046e263c253887114221f447668df909a21e844278f471c0a466a11bc0a50bfe0e3c11b8ecd1bf213441f6879b150a1e7a1f6c4d3099e1e721c7c01d091a1f44766924709a20fb42fe838f21ee21621c7c01d091a01bc03681091e8e1a0438384731f560e3c42543ed8fba1f6c54287e0846f02943e841db9ff60d8a099c3070a45016e40c85c300b620640598493093e006452681e300b6206405981330925016e40c86070032076c0598f3300b6362c0f188da83b7006426e861710320fb4208849709d645ac70b85970eda1cb4211917320363d4c0ed815125a208da0edc4971c2e1db439684eb22e61d8c387916b0eea0abc3038e851e5a483c0ed83ab0de1108e24b8e170eda1cb430b845b1f160542202c9010ad228521c4c5911ce50e060b9878e86c701e403d80bb1fd10c2e8708a3c85e70b948bc425fa3f23df2128ca5b17260f1c3a9422b80f6226a0dcc521071105a64b9881912d90456308890a81e70e741d1804904bd00760528169131618940dc80a50ad605a40798115170e08ac3d688f5075a06fc4c784eb092a2f2c47780f1003a23c2115c625037202942b5816901e618842f485ed170e06d411589910a42495c5d1422b814a11d412841b9814a05a44c8822b02d203cc2cc898b0a420bcc4c783ad0616342452e842d130e138c0dc42f382d203cc531898a845705a411580a513a508ae052822b02d204540df898f06c60bcc4d34363a4ee3e944da42f3845605a44c78bcb01e508ae0b480a5138105a61158169080a0bcc5c38a23142e28ec2d7849107260ed46a9422b82d2101417986210bd621d43f284f90396246c115844506c62f846b983c71ab90d8e1b183c9078a2f721b1cd5907962f220b4c6250c4215ac0da83130bd217b45c38daf04a20c4c312856b040209740b481bf01e62e1c50f8363146105a631081bf0c4a15ac0da831301e6045430285e90bda2e1c6d7825104020e040b4897f03d625341b1c3ad092a0ed466f416982d23fac4a8416983d61ce43858169143a42ac5084251a0ae4af4128819b05ba0d8a1c0c56b070225fc46f4405880a162c20286250ad6150c00f854b036a0c4c97884771d99101620282f301e618842f48b871b822a841d68423037e2ad482f8d6d17ea13e422685330d723592211caa1092a06fc55a43818ad6240c1c08906880b03cc290838b1e450bce07985990bfa188430282f2803f007c875439f9206287c0f587de85e7) (ReplayFast.packedGroup 6 0x22405584a70952186c0768a31131e284450e81eb072642ac0a7870911761cdc0ab40ed844a03fc2b880ed143e055651183d1141903b620684e502aa05ac5098a3b086e383c8c78507140a254c394870501da18cc7fb416b89ca08940b58a17086e1d548c781738b2e07444a5416b83d613948238393215609f43848a0909fa1cdc46081578a6a176c236415593122654823899081ff380c07f84e502aa26244c98bb71321055670180ff09ca1164206822502aa1ffc50a8a130a422f2c7108eff13fa1c4418083150b2227743598ecd03a6252a0aace0301fe205c0a6cc49147103fe50f8a21131628340f583930a42114c807853481b3285c6248a3e8157089405580d901121234050c575065228f40458225014201bc27280ff0272415c1a591ef1f3d03fe04584e503d603ee2fe91a12272470c5d183b903bd036611280ab0652129450c806f102e28f2055c225015312dc05e4089844a12dc05482d30112079c51e80ab011202a411284b7146e0b4c0f38201011601bc27284f919d1022604584a910224b6404880888153022c05484a910224b64044889103960fe41044089844a0224845908f028e204a054c225096e290c11284b7147a02f40f580a9146e02ae2528a1922b601ba054c225082610dc34b806e814316d451b409189ce13bc50e40899a1e08a40448ce88117022c0488a2f003a28a4052898d03d6129c50d915b141d02460458329014a2632045c22513e20cac2788a290122289c254808b2031024611289f1065613c40488e0314560c944c680a10bda286c18f8103023e3e9450740a1945238ac507839316fe286a048ca2913e2089419584f1145a0fe45158613203238ac51383d1141d022e3098a2b07f217fc5168ba91402022c1ae8a268117184c5158a1b075a140c24a91c709f231aa044c32d1a1e091c19f408184ea09e4663407384aa2ed4169890d037e241c5318902801b0a2c0064071896e243a037c463120501b6185839321c501ae05985670ad60bbc87e4007935222c40408944800b001c002832706561f5405987b0800f1fcc00288191029001600282370fe5001603587c7012201b4038800500de09fa002c08900e602cc003800501160fd44c787e7070215ac930867f091a446c3f0408b812205cc34186a300e201b484e8814811301cc003808900da01c413f86a70eae12a48b283a70b32467a044c1f3103d01ce3d8807303d22052039c2c700da01c413d809100df1a94342817280d7022c035806f00e6022443f80a10cfa1c6405440a181160224035887f046e210403780a113c60d348ec88708143022c044806b00de21fc03980a101531d2443840a1800e022c044809100de01b40ba81031c220f944c7408980d60284440806b0b1e001c2ff8f2721b21354426808910b5028600380910bfe01bc039806d00e202a405580a101b23c9c26a88611e4a114c391814d0d0e20cc7a3817522ee1f8a06cc07300da17e484b40ab800e17fc11b806f00e601b43a4871f0df23c9c26a80ab10863e0441c40ab80de01cc22c8071029a476473a834b0b2e22343f640a98b1e001c11b80a921b220da054c06f00da01c405587230d0e1b440ba8f770206163c003806f00da4364054882b1e8e38443ed40ab80de01cc79280a98b1e001c2ff8f2721b2135442440a1846e20f2048c0050f25022e002879300d601bc03981730cfa1c647ae880880d708dc035858f000e17fc9238679107220dc421808980e601b488b406b800e01bc038806b02e619f43438d9f1cd23ddc0458089112a20cc2c785ff17ae0b5492383a70c1a0244183840d0c4d0246133858f1ed63cec25d834b200e1612045c06f00e2024403581730cfa39a47bb86830df21a1c281807300da3cbc04488530f7220ca044c5f90c4d01ae048800500d601cc036808b01121e6c3d185f901421e9c3b88f2e8143001403580890f361e8c048807305aa408c1d3408b800a02443cb808b0da21e3436f879e8123163c00382370122443442040918b1e001c002806b01220224886884f110e1e842fc806f00e601b43ae86270df21a1c1fb817507160e5408187af142102462c78007000a02443cb89e3099a3db43ec85fd00de01b43af8ccb0d0a20b40ba81030f9d024603780711eee39a404880a1014f17f43b940a180de01c47bb86d10f1a480c1d386cd0df239a42c780a1099a3db43f0860f1e8a292c60287da814322ac44340918d9e1a1436586eb0b1e0244050880f0d961bac0038b7b0f821f8c70190950fb502863f38fc91115024640f8007000a02443d087c10f46380c84a879a812301bc0368f47000e0c940488a1102ce1ef2048c007000a1f04254926104d61eda045c005046e01bc03887971eee1e62003c0070bf22262003cf55000a05cc3d44005904e08dc0db800710120014039880f0faa200c27385fd186500167098004800f001400387d11db9001e1838218800b1fb400287f306b601cc1a68b3b00de01c405340058fe6001c00284e300de01cc03887ed1eee0cec36785d50e4212e42bc8edd1011001e3f980051ede1fb40378071069a0242002c00701160014036807106b605ec615408b8fe60d343f64007800a15e42ff817d0c5d0016045857d01160014037806d00e215e42bf80a1183a32ec0038cb30152209465285ab108a20d419d860f10f1))) (q (q (ReplayFast.packedGroup 6 0x28c0d88e408227044c0f841b38b42438a089c1f50c5618a4300839d1d660e2c2f185ff244a1aac2c383e114b20e8c1e981130366010c2a5848d03fa3f742ff86010c0644e44db41fd8bfe18045448ab11afa23647ad41f58c5618a4300839d0bc6181c91286ab14b206cc00c8fc51c5107c60f885e30c5207f40fa8ec50b0d07f61dd83bd03fa09dc5878147158507f65938147158d07d65858277164507c65848277164107be31480790bc601ec2c341859632061481d8b6483d7079c58741e98c0612da046c5ff0119077e2ff929883a712dc0f38b0c83a317fc4ac41cd825229620e5c62b0c0218a407281cb05be11220e5c5e30bc202b42b141c181c2070a0dcc5ff0c060cda0d5c5991475068625b81e6833f0f1c5a4418596322d9429d8b4c83032b14568853b15b905f613092251b8d05ee037898e82f3434c87a4175861a1f120b9c7a5038103ce85980f2817302e427f416b892a198a0abcdad0b39055670d911a8257178c95a4005800a38ca08dc0051c8503ee002885081b3001431e40c5800a197a05ec0050d5102a629382f6814328dc24a8a24811749ec520406f886e39f2028c051225607d46ea405183fa3f3201ed1c51ce100361c88bde801300340378503001204ac80c8613132617a43eb8225037a06bc061899105022ea42c5854f130e48941c44009801a089400480a8801b01bc1128313001a02f40db80a50465003603780a5044a406425480ff0c2601445108a15011612440ea800d13ce00f2028c22500de13dc80c85ed0c2603fc25480a501420ea41d68385001a0d6c06281ef0639003611284f7203217b47c780ff095202947088de1001a01448fc83bb198205642cd863b063638f41ce40a180de13dc80c85ed1f1e184c07f80a50116283445b85fb070a0c7c08180a12222421a006d0190bda0c7c08d84a90f06180c79b834502f2003455440a180de27bc80c861306b6277c1da8bbb046233d2045c06f09ee4064309838500de406430983b500de12a47d88225011608e4118839b19da1714140408b80de03fc25480a5044a2f445d08491045a08a45d68b95011603840ac408b86b60a145dd406f81b201bc05080ff011628d45088e03146618345188393143a40ac327408b81b2028407f808b00de03ec50b8a3b029a288a07dc0ff1c0603ec51c8a21142a053624a8b3d215503ee07f80fb14ee284c5418a1e81f703fc07d8e3d175227f44ff8b8116fd03ee0dc894d17a6252a078c1e31745022e04580a101b201bc07f80f1146a28447018a330c1a28c450e902b0122055a078c0d9014203fc045806f09ce03c450b849b08a628ec70c8ffe81e3022c06c80a11c06139c07f80f1143e283424d839308a6386423540f1892a11645658a39142a2cf47ff40a181e2036430b80a100de0ce44ca8e03132603ec4c58acb011503ee7018993130a26444c58495075a2f2c4c38117076a0d6c4c1834d0e2e350c253898881e3036430b80a100de029400e898f132a129c701898b1312264c5e9899081b3089400480bd05c60894078800986520022037c22500de029425b80a1132e022406c406f844a01bc8c480f1a146016c05e406f80de03ec0a680f081b303644c7414d81f601bc07f898f132217e486740ff913e38aa07dc0fb01fe28c471583f90c2628ca07fc495143e17e4715861313de1d4451040fb81f610dc24d8a1313da17e483c40fb80de263c5188a1107260a9a078c0ff01b203c44fa8a1f14261c5c7d2917713c903c621b85f907a2162450640d993120f444c840a1801201be09580f101120284701806f143e0534509406f825603c4044831300de0284701801d091a07ac06c815512aa288427580fa82ab1e244a68c49129503660448e03003a089417484811956051c1ce8ba70b35028609580f101120c4c037801d091a05540b584eb01b202846448955142a32ac5428a0682d703c41128a21073e288a0aac12b062603c4037808902e605ac275815482e728ec50f8a13086e028454291ab12a632ac5c0416b81e2184c095831300de022400e848d03d605ac00e848d1446285c07d8a8512ae32ac504416b844a0f4405081730ea903c6095832513ea03c44fc83f907a227dc8b889ec81e30c94095850302d627d489d87f51c0627dc4f78495075a31245e589ed13d6129c078416b82560c944fa81eb02d627e41e889ed099e129c22d878082d70c9409589f50fea140c2fe8e0313ee27bc2908bcb09d612544f5811713b60c043ad844f08a227344f68e9722a904ae2ff8325062608940a783e90952406431285eb0c0a184c4f7816b076a089419289f7075a27d46e5812b0c7e27b2095c32513ee27d429081eb099a1fd4112882110ea3dd424e8103021e0e2c80587310e761cf435d854116de1f0c118859713b604ac5ca416b864a053c189822507d227bc80c861313ee0eb404584ef08b218142f689f502ae27b477c810302f206bc2ef830110aa276a0abc49117f1053e00e848d011212a407fca1101db3fbc518400986260894004806f231102862fe91908113129c00e4009947a07ac0048e5d141501be044801d044a028403740ab99ca0c5c63940a18112007411284b7014212540df8a3681430894044801d096e02f40df8089003a089425b808b146e139405084f91af50286044801d044a0282044c08b091a) (ReplayFast.packedGroup 6 0xc2c87190cd245e0f5c6a286f3099502b6300839d0c0602a43b48271009e49fc00485e30bc217fc1f384090aba0f0c5778aed025a1a3a054c04f108d026e300837907f60e92039c6030402234403085e30bc217fc0049179096e0b3c031893b0aea01cc2ad837a810b17fc3008603236601b2035c5ff0c02180c036406387fa018603185ff00d6018412192a480c301ac0308ea915b501ae04d85ff0c0601ac04283b501522d4c05682e102d20eb41bd8978815b17fc30181f1082102a603185ff0b7615b2042c06b00c2026c2ff8085049209342b38ac301a6018c2cb82c50bfe18043018aad0616438c2088451072612448328be9132e0c5c1ee846e810b01ac2f185e10bfe1804301855f22da0ddc5a4808501520b8403640a980c22b6c06e8063013617fc09c81fa810b1784054406b80c2178c2f0806b010a45b456d80171d61021603185ff254901ae03180610bfe0ed42b98b5315b636b40fa85bd1b89018e03085ff0c060214031857315b62db406e8069002a005c10e83b7163a2d4c29d84b71481018e030806b0486018a035c085076a01ac1268085013617fc3018b5316da2c7429d90fd06f6175a035c08500c2178c2ff86290b023b140c08adb00d615b2042c5e10c52021405682431925034e1708138815b17843148c93010a17fc2ba92ed1d52180c10080610bfe07a2042c0610bc617842ad912f010a2b6c06e8210810b0184031c24115b50186030862b0c52021455b8ec500c60a1c2f1858680c701843148ec50c56021455b92e9081e01f406b8062810b018c11280610c020e7404282490486256c77e80d31dce02b2069c601073a021477e929100c609242ff83c702de075c5ad40ad96862c2458a8b4b019e4bd2042c601073a02b49218084815b0184051cec518220ed2031c06100c6077c2ff86011da6060a031c0611d8a18ac314806304262ada031c0630c020e74042c19f16c5018e0308ec50bfe2f52030c09b0bfe1804301806300c2028c5a6903d07960e745a98b4f07ce15d425585a925da16ec281820116aa2c2c0e9841f00620212051c06100c6026c2ff86010c060f041de8b63168615d41ce92ed07ce08040e9893f1619018603181df00120182031c1ef044a018403185c5255a02b40d78e4080c70894030824901462c2c1218b17038e180c018809b0bfe18043148b4d207a0f2c067839d1d662d3c03183e70956192c326855d0cd639143448ae71b7a38dc7c88b3915e62b7c0d2812902fe2bec7248b00814717fc300860307820f0c0518b5b09564ac40a181b706162bd400c826281470ef41e183c1044a018404d81ef058a17fc30086030b8a4ab42cb80ad243e0f9c2ae80d305c20c2c55690e3067a16c2030c0610136180419a839d07ce3a04204855d15dd0276204855d15cd026e2f185e10c02180c138809b0ed2080412390b3049208ec8b683b70691026e1388113030a089404d80a301a60ec47628ed3076a005c29c80d7157a2b0c5678ad31f2e0f9c56d824312b62b1456e903b013a1a3206bc0d31da617fc30080d70307089c072c3c91691035e1d8801701ca18ac31485c51dfa3e4c55b81b7012d034e05181ef01a617140d892ac81a72bbc71f83488147093405185ff0c022bbc5a98e3f0451028e120824d0bc617841da855b0412028a04dc18501a6026c1268b628137034c089818503ce09c404d8ad5169a0f0c06b8b5a81a70614138811303ce034c04d818301af18042ff84ab030a09c408981e70136035c30181b710de09440df830b003231f20c1c0d70c020724759886f0306152a069c62b0c52395c06981fd1d8a084e974840e83fb09345a9824d0bfe18041df821916d107c61d690fc83cf18ac300862915d6079c572839d156e1054573837907820e8c0218abc83cf0f1c577824d15790616089818503ce07c47848dad15ca2bac1e2814715d907c61388113030a074c2ff860303d3068456141d38c56180431481d315d60f041e38ae715ca2adc1ce41d38bfe180c0e985ff0c060f0404d81a11615026e06b862b0c523b14974840f10ba026a0f3cb6315de36b47408adb03734ba40cf418584e2077c0c24113822617fc30081b904e2044c2ff86010c0607a40f38b0f22f2072e0df8a74837312ac2ff8603037e45e20c2c603096e06e2089c11304e2061403e81fd04262d4c0f8838b0395084e15881ef0c5618a455b8ec50e820ed4608921e83970ac431585ff0c52090c2e2856d0396487c55b84170afa4ab20fec18500fa18ac300862903fa2d8c5a98ab7073a2d241e383c515b6051c5b441fd830a01f431585ff0c0218a4121824d03fa10641098ad5159e0f140b78ad703af075c10cc1b70955084e2f18629207a3b144ad858083fb01f40f7862b0c0218a41ce8ab715a22c2c58b80c71d1a192c7228dbd19062ce20c2c22500fa18ac3008629075207f403080c7077a0f040f88e8116862c34121839d16321054746864b1c8a15f40c241f18562039410981f1169107f61d4807d0bfe18040fe821903e208a65a483bb044f2da428d84aa8433039415882138b8a0be49568209837e39020fec3a90c56180431481f5049a2b541dc8acf073a10541bc8a59157e4aac1d6857d00d64ab20fac62b0c0218a45b18adb07722d241ce8eb325ae010c61f41f183de178c3008629073a0fec2c081b1815a)) (q (ReplayFast.packedGroup 6 0x1b414d8eac80e701841e48b3080db033416b4053804e00dc000805300da2d9c0518b510bfe180425583bd087e0e745a3406d80a6009c1e18b511da60f245a34053804e014c036807307862bea039ced307922be2036c053004e00dc00085ff0c0201b457f807309560ef421f839d15f1014e013803700020184314819300da1214244807316622d3c7458b1b00a639842e440738bfe1804255842d0bfe1804301843f037e3a6c69290e280db01b4030862b0bfe180430185e5082234440dd836d011a12ac26281491b3a3c52036c1bf0bfe180c20840278bfe18043018ad9004e2b040368ad7090a02a453a406da5f200da013cad9004e04dc55f4027827a2b5c08192870a96120c01383b115a100de03680370002018431485cb0732256c0398ac1027a2b5a039d2a3027a2bf41e08afa80db01840008073073218a42e5895b00da026c01b85ff0c02180c04e8ad915ae0324568409d80c20e6431485cb12b6159c2ff86010c0602741e08b5b16be03262558489015306fc208409d80c217fc300862916a22d3c595819309563a2c0d781bd162e0b04111825b00522b7a04dcb4116860f04567406d80c200041cc86290b96256c2ff86010c060e2c23484ab037e01b2042c5470ae501ce0008061073217fc2b980610c52167c2e5404f80c24a7c0688ac8806f18ac246851d25090006039808500c2093c300809b013a2b3c759839d000200dc56a80d1010a2b1403982250c5617fc31486032166013c014837706f21da4568841501f20a2420e83bf25e62b1c56b8adb157e15b429c92ab02a6062425581350a262b042448ad8813b00dc04d8ad5000217fc300860307722b4456d856d0a8e2b742d58aad147606d41c980191519026e0008073044a021401b85ff013a2c6414f809b16c615b429c8b430066018494f8652813700dc042809d1632018494f8073044a18ac2ff86010c52180c1ce8eb316c615b429c809b2166013c01483790ed2105407c828925e22c9457a8e550d163ba204ec00100e608940428601078e0f0404e8b1d162a2c5c1ce92e9115a3c041f38ae3160a2c7c15185ab1ca102761e083cb078e00040398225006e17fc300860301364a542b68539013a40f45a28547169616ac5568a3b036a00640a1856115e1027631586010c52180c1ce8eb32166013c456802906f21da420a80f9051204a45918af31caa1a2c357409b80e6021404e400180e60894042803700c217fc3008b2f15922c4c94f80010c9639141e383c116522cac59988ad1e0215b45838b352109000603083c7165218041e08b2b06ee4ba452c800080e717fc01b8073013602a42ba8b62815317fc2ba9294813717fc04d40738bfe01cc04dc57515b501ce2ff803701a615d45b181b900e5021603085ff0c52180c054809b0ade3f640428b1105260682042c0610c52180c0e780848137018406480a90136095a064c0a90bc618a46ca8fa30b0502a601b80610bfe180431486030152032406b80dd15b62b542a68549047e2b4456e829915860ee42d58acf051a2ab47598049062e06d497540dd81ae09c406480a9006e01842ff86010c52180c06e854d0a9208fc14c929301ca2d945a682a308520ef41e19105168636ec1b2839d01e63e4432590e307ce0dbc5ab86dd22660f52072c5ff0c060f045aa82a30b5644141b28aac81bb00dc06480a916c603745b685551d01037611285e30bc2165c072855881af032411280a9006e037406b854d0aaa2d8c5b680e581ca4a5458840e58b560a8c30083c716920e7497483e71ca22bba06bc03701ba03240548e810a9208fc94980d716aa0f045b240d78bc6180431480d7169a0ef45a18dbb073a19341f3865720962bac7c8858081af17fc30180d681bb032405480370bfe180c56d8ad50a9208fc56e8ac301af16ac51d823d1301034e01b85ff0aea3a02064c0d3015200dc2a6855516c603245b640d3806e034c2a48e8081a7178c2f085ff23e903262d580ad80122432054c03700c22ccc5978ac90a9a0f045954073962201842ff86290c060a640d04037806e01cc03085ff25f202a42b685750a7208940568ad701922b3c1dd87ef15a103265618ad700c22b2431586010c520e7420483e705be0a6455e80d32096110432c81af1c8e030c94782bf158902b62ff807325f202a42ba80610ada1fbc11280610c0202b406b8b3101922d3a054cadb16222da405480d6813b01841274037a5f2027403980610c0202b401b8ad716622d3c11a80c9877a2d141ce840907ce18d4576403780c2180406b8ac9159a2b44150805707762b3c1ce83fb08120f9c5698abd084200dc06482790caa06546e78ad881af018430083c907862d04595839d081208d41f3863515cd02b65618b0b07862c3a04ec061013a01cc05685ff0fde15d2069c60123164a0a056cadb16d202a676980e4813b435404d8adb0a362da41e180e51b822d4a04dc5ff0ad90216795820080e7078c216808500e62b3c04d83a9236617fc30086030616438c29b87390dd216841e6409b8bc617842ff833516821a3c1e1812d168901ce3008603009e49fc0398ad101521da4138839d00120f9c04e4073815a013c04d8ad306ea10840308ac924fe01cc31585e30bc217fc30086290c060e7485983e705be10243b48295157a2b6c11f868f158a165c03182bd155a) (ReplayFast.packedGroup 6 0x266a0e1c033132d06e601989b6836700cc4fd41b1806628620d3c033126d06960198968833f00cc4bb4195806625720c9c033157106260198a36830b00cc4f441838066291a0c0c03312b105fe0198a4282df00cc462416d8066244a0b4c0331241054e019897282a300cc49a414d806623aa0a1c03311f104f6019890e827300cc466412d8066231a095c45b000501066d6824700823a1a000c615000104a63d780028227130c00141058802000a07dc5d305f903e627390f50ee617548d640e989ae01b2072c4a909aa340c841832281bb335c13c8c508003000418840d780023f02069c0011e4d03360008bc4819300043a240c580024b3205ec00106b902a600091fa814700045eb409d8002336a04dc0011b6902560009060811f00040ec408d80020772045c0011f8d020e0008ed480e700046ed40718002370a036c0010c5d01ae268800280b70b1c166895e806701ac019805a80d7191424c8a1e80cf002447d40658726063a031c2670b1e0d0c0fb82c305d901862ca880110ce05f42d340498dda0312001c003036e01245078a29144e053450d4049801224140248a29000645640db89a102ce286c1c58a2714562a745164049945e018440c8a28804f00048ed40198b2e16640454003809227c4013898d0092009c0a88019000612a493090190c2628b45ff8a2a803328a400c80630012289c4828a1b02ce05345074063945a289c03188b913c203f450d4063803222e45138027131a28a400489050bfa427c3af87370d0a1c2c03190151456268438a8a0e80c7078c18b81ed02ee253c03e83ae80c3009c0a8405380020ad200cc019145d01260248019803228a2024ca2f003a12a40138089144e01244d689b900a6272c21b84c1138d014e4d68e03138e2f4c4e44049944e012402990bd151d014e0448a7e809302245078a270726002402488c91146312484888ce8093007424681091e5100de30784850c6d009e059800380122412000c0010bfe180430181b3000217fc30081ca800301245b4800100920184598802716d617fc01b8003168a01ac8d983870b562d6a000c02700922dac0308b310546000431485a90b92172c0828b0f00a608941228b1b1e1a019472386ad1cb22bb49458b4500d60d941688e30806f009c01b40538bfe180c027c00900e101260a38000806f00042f085ff0aea0914095402f853e3942013c5ff0c06009c0df830b005e00ce0db8018805f009c0db80270bfe180c30081bf21c600040178eb325e2051c208849104c62bda017c0270bfe180c30081bf21c601ac00081470119009e30085ff095617fc3008a750002009c03380610bfe180c017805b06163444019402f8002009c03386010bfe180c0178075006648bc185853121c500ce03080af06d900be0308001004e019c3148aed006600bc14c403380c22cc40198b0f04f20742019c001005f37245b440278012000403085ff0c0218a43018dad253612dc14c892903d5000e00086012501000601b802f0006009c1e183c907960004019843f169900be9428002804f000c0008027005e10fc942402f80060004300839d159e0eec0518ad0804f000c00080610c520e642e58ad5077e0f145688f01159d000e01385ff0c0200bc56b806315a2000c56783b900a62b52001c02f004e18047598003034e2b02001c601073a00bc56b806315a2015c0308ac9000218a403680730106026c20480491f22172c56a83a3009e023c001829f053a2b146ca8ac680072b4c20d80611592178c31480030b0e009c2f383d9057a30d45d74003844a00042d480610c5209c48728293017a0624001408f8c0201241d1800100c218a41ce84090b9601cc112862b05be3acc01386030ed208fc047809505122b143b792f1158e2b340748abe8137020c017806d00e60894300839d15ae018400085ff01360e24255409b957a18041ce83e700c22b2400085a90c5618a42dc841506f242cc5618e51053a15f45634083805e2b6a039c5ff0ae62b6a036c02f00e6002403640738a7218041ce8061159200043148603081201247c883990b962b541d18ad30ace168c2a4804f083614a45628ac301f606245d7406d8c020e741f3802f00020184301806d216614fc294406d957a018456480010b522b0c72882a30b3e2b72031c0270002018431490630a22018a017c02f006f01b401b8001004e10fc31585e51d8a18e2036c00100c218a4031c39912b6172a01bc4df004d00be013802f00660f1c1de84df169900ce300839d004e137c04d402f806e00bc03083bd1656000419a83c7169a16e45aa82a30b52002403083bd165600cc036836500d500be0178601004e17fc04d80538a2212aa01bc037169e18042ff84ab0a26009a01bc027078200dc2898601078200dc2ff84aa806f009c000862b0bca2d6c21f83fb0c7100be3b283c92519009e0298027006e00042d4806100123f7c0398365037e04dc031813d010600bc9428b6b16620a8c03640838bfe180453a8af680e717fc301860121c60004013805300e6020c1ce813d011b2d1424892868107000401b80610bfe1804301843f139e020c2558b30810718042ff8603006e000421f89cf0886009c0298073001203341f3813d033204dc5a28af703861024017907302da020c576407380d600cc7ef80090b520d940dd813d00e6)))) (q (q (q (ReplayFast.packedGroup 6 0x259204dc0330bf207b4031898f09ce10c42854027805e465c05380c5036e06e401981b1013603ec07c82fd03da009c0d040f98bf203e207dc1b1232e032401981a9043903e63af87210329029e01580a702423dca053c1b5036e162c01580c9006617e40538209038e10441a5845923e2052c1a285f317ce03e2053c1b5036e162c06480330bf2029c07cd22f082213ac87b850b1b3610d40b9402b81f206dc0da9197006617e401580a704121d7c39084112592052c8d1402b836e00ac2c580c9044503e6015862d036a44b467d80f902ba05d207cc1b50be6465c01781b7005618b406481b9006617e43bc875f0e0e1c8407c81330bb217e410491f1229e052c7eb40f99d3648bc8718fe108a60f6c2db402b836a465c0db802b0a4e03240dc80330bf203143af87211d3645e478981b1004e026c1ca81ed01f61492015c02b03c600cc057cbbd045100ae11480c9036a00cc2fc8de101f2162c89680c50ebe1c8401580af0362114c3068c1501363f8417f8178813706dc01981b90136263a015c025005214bc01540af836e00cc0dc81b5225a04042968789131e00cc06291c30f0a17e43af8721015e139c2cb858107a636440f3413385fe14ac0e140f9805e06d46f08229036e03240dc80330bf21d7409980f90c8e2ab45de8f1700c501ee03d821e805700ac136869d0b0d071e8778410837730d433d41b9805e06020d4c02f013606020cac51f0ba6149204dc0c903da07741ca8125036e0eca013c0c5013602cc0dc8453131e139c013828d03ae10d40ca8bb321423d84114872707a6149c6cf85810b2e02ba0cac0b3135d009e01980b303720314229802703ae02cc4c781b9093644da0bac1d903ea087a099c1950f12071a07cc19f0f12263a062c1bb00d9029e55784dd02ba04ac10f817517ce07d4080402f836e00bc0dd80d2805f00cc2fc802f014e099c7b583470be20d2c02f88670326165c27d40a7806616a401785f90b1e099c7b58363068e0064183834b0706070c27d916e805f029c0178009034e0b84064858f04ce40d40ff8bc6805f00bc053819303be031407c81c301660c1c0d382cd02663c4c7a5837f041215d41478d36826700cc05981a704322844280874d0352472a07cd16f014f04cc0e1814b01f222342cb80a681f3052c01985f9069603e2099c077060e04cc1c18f3a805f052c020805f005e22340e1859722de029e8e880a6847f1144238423d814a013a11dc393006505a60cd8112829b05a40a6814325be073a11cc12b033611ea11ac3910065000e2628002843f1324001420387c2000a0afc15f000507d61f1800283e312ec00141db897e000a0aec15d0005076623080028377134c001419b899e000a0c3c4cd000505f620281b082e300243b0416f8b1e05f20b5d2cf02e105662c781da82af00240fa4147801207c20a2c4db030d045e2cc855281bf470c01940af9cbe079a003c5fd000e2ba2042c1ed00650206252811c80d302bc0348c2f04e630f2034c081189d01460fc816e805f017c79c400b81be37bc6df803f028e002c2a89263088d002e6f780511c06002c03485c51d8636fc00a8147043e36b408b80090b5205141d6802f092a12444718a11087e19c4042402f99be354c6808d2918b219d40174145927223a449383930922314a08bce03022e10fc0048a21124624bc101891c822f0024491892f0a6224b2079ca2111ca24bc3c488f281e30eb4485406981be10b403480090c3e18942f68145094e12a47728cc906420fa42c48902812b2404178890680d3051c00e405181e60b4c07980691c06002c2c9927501be3b940288dad053216f42168095028a38440788117088d03c6253800325b200241f4892b01e2202c51040f189ca202c0048cb70982249a034c0f30c49014607980df085a01a400880170c4a12a402880f081e7164c2e28ec31b5a0a62078c00907d223ec0b5890281bb107420d8bcc815f331c61182751999021606e8d2280c7075c0f681d880bf099c020859300be018c179829280c7099c01991ff04521484078405f810a010418380af00be018a057c267010a01042c984ad04bd021604280a9801208d2042c085022e000c020900d08261de4383922f006646fc8714085810a02a402982670ced02a602082e522f20b94175804102b23782042c5930152028c16e8361008306fc0da819b008202bc174859301e60e740ab84ab0109055e079859325ca01b2079c593033603cc02082e9047202140dd8593081601b2079c0af014a0ba42c980f3002e1b5c4ea85cb2202173a020c0a50b2601040ab4239815e12aa0ddc2950886330482b40858b96173c04281c883373cc40cd81bb036a3fec2c9806d05ba030a057c593015e3cd4036900d25c902be0dd90571ff602ba11bc7850c6d00ce0198a3c846b00cc63d401980660062119c0330555001e0198006814300cc050423180660da2116c03306a508a60198a40826300cc098422780664872111c03314dd087601992a6843300cc1ab421380662912108c033240d0826019915283fb00cc3f441fb806620a20fbc033104507d6019833083e300cc19741ef806629f20f5c033154d07a60198a2483cf00cc4e141df8066294a0eec03314150766019896083af00cc4d441d38066299a0e8c03314d1073e01988a6839700cc46a41c78066) (ReplayFast.packedGroup 6 0x1a2024c033003212940b1803d00020204208852f076201040c2826d1e0e0f4c101845909de086a01ec03d00320a940e1403d804e06dc0608001062610440c0922f042200cc307801909b617e473890f50f0a04ac4b14039822e00e40008027042200cc18981b7082200f49174039803200d40198001075201040c280470302070c024812b03da10442fc87790d6a01f491784eb00720c640818239013e12343ca8e9a807300cc2fc8001006a00641d48041030a011c0c08e1b0f0a10440e181ed009204ac03e922f1ce2397c15784290c4e1a1c02880570bb60c14181831505fa06cc0bb837100720d4403f811a80fb17e43bc86b5094a48dc43a81030716048418c4049800200d420884ef08b20ea40208185008e06048f7803300a206cc0f680570bf247c4733875d043606341b3834f0d460dd42108a9105060f5c03f80488083000401a8411066608440208d2b00a10106000833306b6084400c8035082247bc0198041094a01f427181051e3202fa03ec001042247bc06f82368083000420885f9224648ba01ac01923de000400480b31c12047c857816d026200d40958239247612347b881a6806b054469581ce800f48bc000c1bf03d2001c0008035038617f40c4820901f2473a003c019013e06d401a807d003204ac0cd8001088a084c23f80070082021a062c12b033618e401d407d806600d40e185fd000203040ee8213072240746ef800900fa078c159813c8183403400c40938b1208c480e408783d616240c94041806a104c000808700820262043c035082600cc0cf80930395010601a8413010e01042c48138810f16240a94041806a104c04340018002010401a841318220f4c10181e9041230ca020c0350082030204cc1d30b120742020c7bf0003000411483b7008216342c58033037e15b422282131ad20eb40e981eb0722063a020c01900823bdc04c40a18142122a04fc4db0256080c31c8084813301040df8001076e15b40198229013208cc104837f1ae20eb41dc810703d502662b68033045202645fa837f089a04046b4838b075a063c0f540998ada08a400c8085041235c41d68e3b03d50216101803a808306fc0208001076e15b41098445045235a41d681eb0b322d82031c19b0256032411c4041837e1ddc0fd806280030004296801908ba0104814405983360262020c033071608a48288737006a104c3ae4001803211741bc805900020f7c0fa837f041202140208213149d02161bc801908ba453c02c800107be07d41bf820907e6005c0118229013e018c1098d67010a318a031c23d05de162c7508618800300041ef8229006a0064222858b1e2600cc29080c517460e440314001847a00d402081bf05c23e7481a8000818300240a18151034e089c2fe8588810b0eb4118403b825605a201ac035003100be06084fe803303ac00c80a503850066096801901b2278c0918182803303640c481330bfa1de43838e1b0f0a03ac042803b06ca099c0ac858f23de006472f877d03de04e42738109005e078c07d4085810a03642fe819f1e86051a042c085024904b607581bf031204cc091803b025a03f40f7414782660c4c0d2822d1f56054a099c1b501d5049601985fd0eba1cdc29b8393036100ee07581bf026600ec0f7908114ea43dc508403b81b229d401d40d9837e03aa01dc17f01d600cc1c98041036a04cc1b28f29045a04947ee803b03da079422a845703fa036435f81568267029407541238a6200ca08bc0a9038503ae05481c301d602a4871916f05e21042075c0a921c6045c05480eb1786079a075c1b70366045c05490810ebe1c2c0fc80eb03d1045e11d80a921c503ae084823e81a70f4c6ff8202816b383470340af9c0e083c6c04099884a087a049c1d10426319a043c2351d1101b62778a20805f00bc0d68046805f011c01782db06aa0db2017c02f037e011a017c04700da00bc70f8cfb01260fbc04380c28127011c0368e1f013100be0238e1f002e01b401780930133030c04c80d5052102662f9834117ea000a049c06b07de035404c406d808e0104017858f04ce3cec76483af06960b1417082e700da05ac035815b045215bc78d84af022e243202fc1870145011e023805f005e099c1a3819700c322348bf82b917de048c81a4047812601848fc802f04ce163c1b18033016a03ac7be81e3008e1aac67d85a5015d02d677a80608127018477a903480c300bc133881b111a0d0c1a3857b061e024c81a8dc500c202d492681f101a501861d790351c5a05bc2c7836300c1024e1338343061a0c3c40d83470b1e0d8c091813302be051c049822a828f026400b869c8267099c1a1830f111a206c1a3858f02d649346e282031ef9048e1338343061e0d1c40d80b5010e49340fa8cfa80c30bec03085f102de40d4133858f0b0e05ac17d815f0942138484441218bb60bf2080c06b0406103a07dc5fd0ef21ad418c8303060a07dc0d88233028e07742ee86bf072e0e3406c40f9886e05fa062c0331bbe031411281a0818b017406287bf045103266f68478818b089c0a640a798b20f045bc409b81362dcc1e58c5681370efc1e18b76805700ac65683cb171900ae1df83c3171d009e0dc802f006606dc0da80c90056029c0629197004e026c91781230bf21de437591c909ce048c26e875f0e5a47c40a5876b2376)) (q (ReplayFast.packedGroup 6 0x2ea40238a64809f00040258049036a001400e848d009e13ac28487290e0a381c856839311ad013e0208a348097012c21b8013000a17f40268005086e17f4110404d97122882025c14f000101260008259006100fe550897f12e100c60008009071e241c000800d0012004c0da8005003a123401a89011216228408a84eb075a37ec85640138002424470180ad0002424400285fd006a00240248013086e00c42c4892280270004004803f212200d41c78012809300040029091036a00244528035124a04245f9892e808f01ac7a64045806a0014465810914f500fe0df81b5000a00d45088109117500e6306860f144100360048902800b00040078035071e263c01c8045000a26ac4e0803113790016000800f071e263c0028039008a01bc8488035003a1234006803f133a02bc4d2404584b2000201fc001001e0e3c4c7800d0072424401a801d091a00fc4da8b3f13ad00fe000838f001e263c2188001001e0e3c4c7800d0072424401a801d091a13ac6218507016a26ca01cc0090002003401a8005003a123400788ef11e623c447a8e070e121cdc01c8e030e8e23da01cc001006a003c478838f131e00c4486400d800a003c01a800d138900160da8005001e00e4022803f13a501167018000807f000401c9091000a00fc0078035081a250447a82c91f3606fc21b898e807f00042d48005003a123400789bd0082263c21b803f0cc6119c1a58642808700244794039800a003c01a89b10002001400780430716011c2c889bd13a20c241d680390002007424684eb10c61c4c3958044808f0004002801d091a003c020898f137a274c64789d0808b141c80b842d0201010e000800f00720004002801d091a003c4de89d106122fda020c38f000100fe4de89d3115e03f44cc40058002001412c800f001223b201cc38f131d0016000800f071e263c00280310002003c01a89ab086e0074246874e8063000421b801d091a0e4c7c187290a190016000800f071e263c01a801d091a27044da8451072611ac38487030e6e367c01c80050ad2243465889431e9a01ac84c80d30bed0016000800f071e263c01a89b5072600e400e848d1382114423587090e861b9c39b857113ae089430883ad0a4249a41e683cf0a7a150429a84e909da10e401882ad000900e60008035001e26d44e0801d091a204430f89d70c0a2fda01ac0890001004e4968bf31421003e00780b30012004c01a80010166002407f800f1206241c2478900806b241c7d08902801f004c00084f7014a406430984a9001e0d6c00480ff01660a0405e839d0ce234f45dc83c3076a34e2019c00902c2240a009c00f014a02cc033400f801e00040098fb0804f00042b283b48027004c7b98307063a0294059810d004e003c27b9087035e136465c80a301062a5c1d881c8801f00047b980ff0206003a013c00101fe0c1c18e80b301ae0c6c89a85e9027d004e0008f730206186c0009019094e003e00480b306260aa44838fa51201002e00086250002136c31680ff001600cc2b586210bd6003c00983a108ee43ac294914d0a95002e000819b09aa0074013803506fe002c4f98001003a27bc0cd84d509b6139424a80390c3a0ed485a8a548073000400e8445007235ca005c001033613541bf801d09b60104005844505ea00fc21884e71ae634bc24a891680170004020819b09aa0dfc07f861d076a0804273825d0002338467283c3077e2e6c0058ce28083000426a80ff003a0fa201fca090002007417a803f00b60b2a01fc437165900e62188437149100d60008027003a00cc30e8009000203fc2fc819b0ee61c64079893108b213bc87784b3069623ec0a5834505fe30544854033800231d4013c00101fe135426d856b0ad200cc1da8026806728e4019898f13a626f40bd8a60806717f470d874d147628c450281ab06e5009e00086210bd217ac26a856b09b611142b4819b0bf21dcc6cf803300ba009c5108597213100ce1c5866108f9009e0cd85f90ee61c643168f2300ba16042ec806d23bd004e43a84792072246c0098027000218948b291a71e36092c12683ee804f00049308444802711e443a891b08fa40e40078013000216fc316801d0c4a009c14c80ff0cd1009e2e2844a802711f400086210c2605048d340118c420002007cf7509aa00540088013028a005c013847d007e0ec400740279eea010c23b8204801f000400b804d009601140e483ef088a171430e800e8033374c000400780ee01ea000c0410002082401c80330bf247bc3bc81e90e26116405040018002010401a8049008e009c00c8e9b000e00cc1c880350bf210c40494019803200040238035016637848f1811f02510126054804f0166000401a8033009201442d9822880a300e40008c110ace08441ad8ec51a8d01260208035006617e400c82130ebe026437d839107e20f4c0624041800201040238049038600cc01a81dd0722442c37587b50301012600c80010082011c01a80b31bc2478c08f8550808302a401a8001006617e400c81b7082201440208185094a2fac0958252806b00d40008049006617e40038411007b125487b4035807a00d2024c03d00020124023805707620106020818480af006401480230101012601e8035003200e400084a502c60604024802100f2004403a80b101763fe410382f90762) (ReplayFast.packedGroup 6 0x8545d080690416019434880dd1bc6076c724802a80d30efc1e580cb01a2026c5d681e1012d019614d8225087a282437f811d1c8e071410a820b1741013e061829b170601ec2718433085e10ec3338b8d03b6030c14d8b830cce2e34432804f140a04741348f06809f2e0c083804f01860a6c3338a07171a0474432821500a6006c4aa82492581014624a805080bb0f14025405194620174519404b80a228845118aa3143d00a603a8077085a038c86a80e7010617ac0148a211446287c025847900ca2832025ca21085a0e2c0c7402980ee435404185eb00ea038c0738e35092200c40108478804b12440184021880e01c200ec21f0116450200cc019008201a465c401580520ec406d80e3002a0074287401581c6036c0e492d7003a038c06d81c9012600a400a836b0ae1007607180db0392024c06a80e1016e00a40128021002a018403492d70742002c042847b011a01cc047809d009601bc00e8017121a01fc21b8c210b1a03a4473401d8122007443d409381c6036c01483b10392005404983a1012a036c071850f00ae04bc00885e91f75025604980db01c2365440e409380c2010410b4091845e042c1e18806800303940004005800a0fa2044c00503a9021e2138000810b45740004083a032000203fc00511f501f688a800080f7340c000407997da000203bd261000101d68b2800080df00148fc406d800a4152035c0051cd901a630e800080cf12a400040638c4a0002030c6130001015e2b5800080a300144f7404d800a0d6a020c569000100de00282f48047129c00040178002015c0048017004628540be88108047000402b800f002e262420680371712285c2588a130f12252a00bc001006e014425381671342002c0208023002e17bc74b847a80470004028803702ce268402084a70016008c07a806080830004253800f0dee0e2c02085fd0eba386c323804d14e2365c2c78954809b28fc02e8a3a802f000401b89a1094e002c0b3804d00c200a400b845d16ea11e48a0891e80c30004253800b00c240642f58f7880c30004253803700c62684023837f012200dc6b98d6707860eec5ee8a6b1ab101360008037094e2684023816724aa01841bf809116ba35cc6b3902b092a013451140618406247a01bc0050002003c01b8fb100d60fa201bc0050002003c02b801300d60fa40728ed32032184c2f4800d0012242c1d6803719fe365484590490fe2097466e4037800a0004028800f00ae004c0338069094e002c03583e9026e0394769800d2032184c004890b075a322c24e8bcf114201b408180611a4e0d9c7458037031645143c240618002001400780570026019c03484a7001601ac1f481371a060394769800d2032184c004890b075a322c24e8bcf0f6617a48418ef51b6235046b588fb20ba1664063890d18ae01842e0851680db00240788d6480d70004002805100ae004c0068069094e140c24a84eb0cc635cc1b38d2d033a0702033c001094e002c033847a80d30004253800b02324704033c45f093a152a02bc00100ae0024154800f11da019c4c784a922ca01b2033c00905e20aa202bc06b0922019c228800900ad019e0009091000201ac033806f095212440348a39191e28c2037c06b00db12441da8d65075a3fbc51c406b80ce003400085fb171228848b2848d1fde287a034c393031e14c451940678012019c481800100ce01a42588a1f190a2532034ca2300cf000424885fb08ca00240338fb100d201ac87b8a3480d700047d88491001e12c41788a3125c6300a034c0011f62002404a406780021244034890d1c062424033890a80d30004248856b0ad228fc51d8067872602ba02bd1d312110146002806700ae01444f7406780120014000861322ce23f202bc001170e001402b89ef076a35941d689f680af0004002800f00ae184c8b2901907d212544f74057800200144f7849113da015c0338d0309c627e471d89f680cf001424a89f280b70004002800f05020fa202bc0050002002470189ef00a2498447e40518002001424684a713da27d41c98e070e121b9c6c0804f800a27da025c08d019a0a42024c61f0001011e0058dc11605011627184ef0109010e00084a3112e109c01d403f875a15c46b7403d84de00fc01e8043008a267c5108ba9137901164c78045086200244774045931e16240048608808700f402182810001010e00084d50946010c07288750bd6020c3114043800213542518ec7008a420c0de8043047237b4061837d1b1d010e000803d09aa128c0229083007e19ec0214045807a00fc28a80438002135425188971f62020c2b8403d800200f426a84a3007e07cc80c85eb08f20e2c021842d1a06138c02280471346041c4d3404788662ea44e94045934a10cc4eb4043807e01064c88995031e264a01ec001094e49840bd8445131e00f44c5403f800226840008e030002184c2539019131e11140bd8043007b12545ac91a0806b283401a803d001e262201eca110bfa00f201ac013000228340f984a922ca00c600289ed142e28543978a12803b0efc085401380122402002c001006a010400285fd003a123401f8a11219e000401a80310082012401f8a110026001400e848d14f62a2c5438fa10f120d2c7988966807f00040248041002606d4002801d091a012c0278a211536011401f8aa1192a))) (q (q (ReplayFast.packedGroup 5 0x44a001c00901123404694829f1ada13cc27784f50a32044c001805501ee3164337827900663b0c66f40178a2a0002002c00d004a0eb41da8005092a13ac6b6802f01722dc2000c0190022001c0078009001a237c01283ad0002001424a8201003a0ed466f81ed11d900060078007001a00941d680090022237c00b806300360f2c2488013008e000401e8543040200740f68b94803700941d688df0ae2080400e8521017a007c34d8013008e00f40f68cde8023001c007801900120034012802100c6009c008801d075a17b400d802b002612441c980291aa6138c88f839c8057008400580a2805335b4014804d00fe350a014c1bb00bd006e012800d075a0024002849509d635b400d84ff1a86068c1a2807e8043001c00c8025001a00841da803e804b00244854021800e003424a805a803f002447f401d8012242200dce0b18d5005621b8a3e800f018c03a8077044a009400f800b008e00a400a81b7035e020c0de85eb0bd248dc23c81410042010c003806b0186005c00e8c8d17a2033c00d81db080632bc01680a68037011c5e8800b000e030c14d9237021e11e411280591ac60ccc015808100a60854134886f0036340468d80a704920444694402b8836002c23c80471e3e029c0b883eb0322281c5028a5714110076005800708f2010c1c5804b246e05040db83c1083a01a41d5801d03b62f640158f1f16f20fac503402b853608941f3808107aa071410a86ef10be2e92010c00b0cf601ec0108ae0802b018c03a801f008e009403b800f21aa436c00b802b1ada0054277820d086e287200ac00b0256041401d8f49024e0054036402b8052011c1e083b900d2012c027860b0282092c11c84ef015500a60058164803f009403a8077001e0ed4015801f085a038c86a8dcf01ce06dc04185eb00a200c41d680290726354c1e680870dca3dec089402988a2264485388bc803f003c03b80750056005c0348025003e0ed402e81b7005200d40a0806480d30ee41d6804a80cb31bc7f7863280bb436c02e8a23146a0eb42758d6c80bb10dc5088a1d173a28c2027c98f086e275a015c075144201dc0188a39004a3fba014c00f029207340e4401f876a04ec0cc902f01ee04d400f81c901c6373c07380030052012c2778d5c8053013c018839300520eb451c402989de31aa012c07500ee00a40cc802b002e435403c802500a3012c027ca1f07262832015c3c500ba12440288079006100a6031807500ee08940148017078a0f2c1df805d092212541da8031001601440db81af010606f403d85eb0bda17a433d92371eea001c0a080c317060a6c0278a3b147e2ea4504811d038a) (ReplayFast.packedGroup 3 0xc246800d21622872006c0010012002c1c98007091a42c45108ba913fe002c0008007091a00240028057072642c4510878900fa17a40698edb1b2a430c4a6400b8012000c50f82f1146100260018009000a28440058057001e1034000848d141a055463b859113f9002e00480031422001c000848d141a28546478a168013008c000400780c200140208048800b00040118001091a004c00e91ed0019000e0338001800200641da8011000e003c0068025075a001403180830bd6005c00185c5006d000e0db800911be003400184910026002c23d8479035e03bc36384870036316c13c820119c1006e27780452282)) (q (ReplayFast.packedGroup 1 0x12340768001091a13ac0058c8f075a49a41c98a3a801728e4000848d072600547b14005800a0024112800b072600345e182a8801b0004004800b0726) (ReplayFast.packedGroup 0 0x7001200140008a1f0726012a000c003000a002400380010072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26238 : (runProg 6 (evenMask 217) (s26238,get4 s26238 0) p26238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26238 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4334 u27 27) u91 91) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z912 u114 114),(R (R Z5456 u27 27) u91 91),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1956,Z6898,Z1956,Z1956⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z267,(R Z4627 u114 114),Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),Z5766,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2188,Z7261,Z2188,Z2188⟩,Z3454⟩,⟨⟨Z436,(R (R Z5092 u27 27) u91 91),Z436,Z436⟩,⟨(R u57 Z1242 57),Z6266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7614,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3696⟩,⟨⟨Z687,Z5310,Z687,Z687⟩,⟨(R u65 Z1700 65),Z6756,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u117 Z2766 117) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4360 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5476 u27 27) u91 91) u107 107),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u7 Z1990 7),Z6950,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u7 Z302 7),(R (R Z4906 u27 27) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R (R Z5804 u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2259 36),Z7348,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3528⟩,⟨⟨Z483,Z5146,Z483,Z483⟩,⟨(R Z1339 u94 94),Z6462,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2509 57),(R Z7703 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R u71 Z745 71),Z5366,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6811,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u117 Z2855 117),Z4095⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R (R Z5501 u27 27) u91 91),Z1002,Z1002⟩,⟨Z2071,Z6988,Z2071,Z2071⟩,Z3325⟩,⟨⟨(R u71 Z330 71),(R (R Z4963 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5962,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,Z7498,Z2339,Z2339⟩,Z3583⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5202 u114 114),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1490,Z6602,Z1490,Z1490⟩,⟨(R Z2637 u52 52),Z7777,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3787⟩,⟨⟨(R u80 Z804 80),(R Z5387 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1825 36),Z6856,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2917,Z4170⟩⟩,⟨⟨⟨Z141,(R Z4567 u114 114),Z141,Z141⟩,⟨(R u117 Z1053 117),(R Z5718 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),Z7026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5062,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1219,Z6030,Z1219,Z1219⟩,⟨Z2396,Z7549,Z2396,Z2396⟩,Z3645⟩,⟨⟨Z644,Z5266,Z644,Z644⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6681 u52 52),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2664,Z7814,Z2664,Z2664⟩,Z3854⟩,⟨⟨Z859,(R (R Z5423 u27 27) u91 91),Z859,Z859⟩,⟨(R u117 Z1905 117),Z6878,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2949 121),(R Z4279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4339 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u114 114),(R (R Z5461 u27 27) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1963,Z6908,Z1963,Z1963⟩,(R u57 Z3020 57)⟩,⟨⟨Z286,Z4655,Z286,Z286⟩,⟨Z1108,(R Z5777 u114 114),Z1108,Z1108⟩,⟨Z2207,(R Z7270 u52 52),Z2207,Z2207⟩,Z3489⟩,⟨⟨Z459,(R (R (R Z5096 u27 27) u91 91) u114 114),Z459,Z459⟩,⟨(R u121 Z1270 121),Z6370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7627,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3712⟩,⟨⟨Z705,(R (R Z5317 u27 27) u91 91),Z705,Z705⟩,⟨Z1706,(R Z6762 u52 52),Z1706,Z1706⟩,(R (R u117 Z2771 117) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4364 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5482 u27 27) u91 91) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),Z6968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z4922 u27 27) u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5817 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2287 76),Z7366,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3545⟩,⟨⟨Z491,Z5155,Z491,Z491⟩,⟨(R u28 Z1409 28),Z6502,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2547 121),Z7714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u71 Z751 71),Z5371,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z6816 u52 52),Z1765,Z1765⟩,Z2878,Z4115⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4515,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z5605,Z1009,Z1009⟩,⟨(R (R Z2079 u100 100) u103 103),Z7004,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z3341⟩,⟨⟨(R u7 Z337 7),(R Z5021 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1195,Z5986,Z1195,Z1195⟩,⟨(R Z2346 u125 125),Z7508,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3591⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5209 u27 27) u91 91),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6622 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2646,Z7787,Z2646,Z2646⟩,Z3825⟩,⟨⟨(R u1 Z817 1),Z5392,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),Z6860,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2926 u128 128),(R (R Z4196 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4583,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1060,Z5736,Z1060,Z1060⟩,⟨Z2145,Z7035,Z2145,Z2145⟩,Z3415⟩,⟨⟨(R u1 Z389 1),Z5068,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,Z6081,Z1223,Z1223⟩,⟨Z2406,(R Z7564 u52 52),Z2406,Z2406⟩,Z3658⟩,⟨⟨Z650,Z5275,Z650,Z650⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6694 u52 52),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2701,(R Z7825 u52 52),Z2701,Z2701⟩,Z3861⟩,⟨⟨Z877,(R (R Z5429 u27 27) u91 91),Z877,Z877⟩,⟨Z1925,Z6884,Z1925,Z1925⟩,(R u121 Z2955 121),Z4305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4344 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R (R Z5466 u27 27) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1972,Z6920,Z1972,Z1972⟩,(R u57 Z3032 57)⟩,⟨⟨Z290,(R Z4674 u114 114),Z290,Z290⟩,⟨(R Z1123 u94 94),(R Z5791 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2244 36),(R Z7285 u52 52),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3503⟩,⟨⟨Z472,Z5112,Z472,Z472⟩,⟨(R Z1282 u91 91),(R Z6394 u52 52),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2485,Z7634,Z2485,Z2485⟩,Z3718⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5321 u27 27) u91 91) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1724 36),Z6775,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u126 Z2812 126),(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4391,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z978 28),(R (R (R Z5488 u27 27) u91 91) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z2041 36),Z6976,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z318 71),Z4950,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5826 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7380,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5160 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6518,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7727,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3775⟩,⟨⟨(R u80 Z794 80),(R Z5376 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6835,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R (R Z2903 u52 52) u64 64),(R (R Z4131 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4530 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5622 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2086 57),Z7009,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩,⟨⟨(R u7 Z344 7),Z5034,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1204,Z6002,Z1204,Z1204⟩,⟨(R u126 Z2382 126),Z7519,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596⟩,⟨⟨Z621,(R (R Z5215 u27 27) u91 91),Z621,Z621⟩,⟨(R u63 Z1563 63),Z6642,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2655,Z7798,Z2655,Z2655⟩,Z3829⟩,⟨⟨(R u65 Z843 65),(R Z5403 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6865,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u57 Z2936 57),Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4595 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5745,Z1076,Z1076⟩,⟨(R Z2161 u46 46),Z7163,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3427⟩,⟨⟨(R u65 Z418 65),Z5078,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1227,Z6138,Z1227,Z1227⟩,⟨(R u63 Z2415 63),Z7585,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3668⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5282 u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7830 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3868⟩,⟨⟨Z891,(R (R Z5435 u27 27) u91 91),Z891,Z891⟩,⟨(R (R Z1945 u46 46) u54 54),Z6889,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2962 121),(R (R Z4318 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4350 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,(R (R Z5471 u27 27) u91 91),Z950,Z950⟩,⟨Z1976,Z6926,Z1976,Z1976⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z295,(R Z4687 u114 114),Z295,Z295⟩,⟨(R Z1128 u94 94),(R Z5797 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2250 36),Z7334,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3519⟩,⟨⟨(R u76 Z479 76),Z5125,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1313 u30 30),Z6430,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u80 Z2495 80),(R Z7658 u52 52),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3733⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5334 u114 114),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1743,Z6802,Z1743,Z1743⟩,(R u63 Z2830 63),Z4071⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4431,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z987 28),(R (R (R Z5494 u27 27) u91 91) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z2048 36),Z6981,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z324 71),(R (R Z4958 u27 27) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5850,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2321 u61 61),(R Z7395 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3569⟩,⟨⟨(R u76 Z576 76),(R Z5178 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6574,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,Z7769,Z2613,Z2613⟩,Z3782⟩,⟨⟨(R u80 Z800 80),(R Z5382 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1819 36),Z6848,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2910,(R Z4154 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5710,Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z7018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375⟩,⟨⟨(R u71 Z364 71),(R Z5045 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1209,Z6018,Z1209,Z1209⟩,⟨(R u126 Z2390 126),Z7541,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3615⟩,⟨⟨Z631,(R (R Z5220 u27 27) u91 91),Z631,Z631⟩,⟨(R Z1600 u91 91),Z6673,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2660,Z7809,Z2660,Z2660⟩,Z3833⟩,⟨⟨(R u65 Z851 65),Z5415,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u53 53),Z6870,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u57 Z2945 57),Z4259⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4611 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5756 u107 107),Z1088,Z1088⟩,⟨Z2183,Z7223,Z2183,Z2183⟩,Z3447⟩,⟨⟨(R u65 Z427 65),Z5086,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,Z6202,Z1232,Z1232⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z7605,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,Z3675⟩,⟨⟨(R u80 Z679 80),(R Z5298 u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1692 65),Z6727,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2755 117),Z7847,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3876⟩,⟨⟨Z902,(R (R Z5440 u27 27) u91 91),Z902,Z902⟩,⟨(R (R Z1950 u46 46) u54 54),Z6894,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4328 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4335 u27 27) u91 91) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u114 114),(R (R Z5457 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1957,(R Z6899 u52 52),Z1957,Z1957⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z269,Z4631,Z269,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),Z5771,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2194,Z7262,Z2194,Z2194⟩,Z3455⟩,⟨⟨Z440,(R (R (R Z5093 u27 27) u91 91) u107 107),Z440,Z440⟩,⟨(R u57 Z1244 57),Z6281,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2454,Z7615,Z2454,Z2454⟩,Z3707⟩,⟨⟨(R u80 Z689 80),(R (R Z5313 u27 27) u91 91),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1701 65),Z6757,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u117 Z2767 117) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4361 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5478 u27 27) u91 91) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1992 7),Z6952,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z304 7),Z4913,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5805 u107 107) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,Z7349,Z2280,Z2280⟩,Z3531⟩,⟨⟨Z484,(R Z5148 u107 107),Z484,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),Z6466,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2515 57),Z7705,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3741⟩,⟨⟨(R u71 Z746 71),(R Z5367 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6813,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2858,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4447 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R (R Z5506 u27 27) u91 91),Z1003,Z1003⟩,⟨Z2072,Z7001,Z2072,Z2072⟩,Z3326⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4964 u27 27) u91 91),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1175 71),Z5974,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2342 u125 125),(R Z7499 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3585⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5205,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6610,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2642,Z7778,Z2642,Z2642⟩,Z3789⟩,⟨⟨(R u80 Z808 80),(R Z5388 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1827 36),Z6857,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2920,Z4172⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4570,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1054,(R Z5720 u107 107),Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z7028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5063,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1220,Z6050,Z1220,Z1220⟩,⟨Z2401,Z7558,Z2401,Z2401⟩,Z3651⟩,⟨⟨Z646,(R Z5268 u107 107),Z646,Z646⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6682 u52 52),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2665,Z7819,Z2665,Z2665⟩,Z3858⟩,⟨⟨Z864,(R (R Z5424 u27 27) u91 91),Z864,Z864⟩,⟨(R u117 Z1914 117),(R Z6879 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2951 121),(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4340 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R Z5462 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1965,Z6911,Z1965,Z1965⟩,(R u57 Z3021 57)⟩,⟨⟨Z287,Z4663,Z287,Z287⟩,⟨Z1109,Z5780,Z1109,Z1109⟩,⟨Z2210,Z7273,Z2210,Z2210⟩,Z3498⟩,⟨⟨(R Z462 u12 12),(R (R Z5097 u27 27) u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),Z6374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7628 u52 52),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5318 u27 27) u91 91) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6767,Z1712,Z1712⟩,(R u126 (R u117 Z2800 117) 126),Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4379,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R (R Z5483 u27 27) u91 91),Z973,Z973⟩,⟨(R u7 Z1997 7),Z6973,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z309 7),Z4935,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5818,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7367,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3546⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5157 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1412 28),Z6506,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u121 Z2548 121),Z7715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5373 u107 107),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u36 Z1767 36),Z6831,(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2888,Z4124⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4519 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1012,Z5610,Z1012,Z1012⟩,⟨(R Z2080 u103 103),Z7005,(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R Z5026 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z5993,Z1197,Z1197⟩,⟨(R Z2347 u125 125),Z7513,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3593⟩,⟨⟨Z599,(R (R Z5212 u27 27) u91 91),Z599,Z599⟩,⟨Z1553,Z6626,Z1553,Z1553⟩,⟨Z2647,(R Z7789 u52 52),Z2647,Z2647⟩,Z3826⟩,⟨⟨(R u1 Z823 1),Z5394,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1836 36),(R Z6861 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2928 u128 128),Z4211⟩⟩,⟨⟨⟨Z194,(R Z4590 u107 107),Z194,Z194⟩,⟨(R u117 Z1064 117),(R Z5738 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2157 u46 46),Z7142,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),Z5071,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z6082,Z1224,Z1224⟩,⟨(R u63 Z2407 63),Z7580,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3661⟩,⟨⟨Z651,(R Z5278 u107 107),Z651,Z651⟩,⟨(R u80 Z1640 80),Z6698,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2710,Z7826,Z2710,Z2710⟩,Z3862⟩,⟨⟨Z879,(R (R Z5432 u27 27) u91 91),Z879,Z879⟩,⟨Z1928,Z6885,Z1928,Z1928⟩,(R u121 Z2956 121),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4346 u27 27) u91 91) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5467 u27 27) u91 91) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1973,Z6923,Z1973,Z1973⟩,(R u121 Z3046 121)⟩,⟨⟨Z292,(R Z4675 u114 114),Z292,Z292⟩,⟨(R Z1124 u94 94),(R Z5793 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,Z7287,Z2245,Z2245⟩,Z3505⟩,⟨⟨Z473,Z5113,Z473,Z473⟩,⟨Z1288,Z6406,Z1288,Z1288⟩,⟨(R u80 Z2487 80),Z7636,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3719⟩,⟨⟨(R u7 Z723 7),(R (R Z5322 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),Z6798,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 Z2813 126),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4399 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z981 28),(R (R Z5489 u27 27) u91 91),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z2042 36),Z6977,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4955 u27 27) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5838 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7389,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3564⟩,⟨⟨(R Z519 u27 27),(R Z5162 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1447,(R Z6526 u52 52),Z1447,Z1447⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7728 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3776⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5377,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6836,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4132 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4531 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1020 u92 92),Z5636,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2089 57),Z7012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩,⟨⟨(R u71 Z361 71),Z5037,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,Z6006,Z1205,Z1205⟩,⟨(R u126 Z2384 126),Z7534,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3609⟩,⟨⟨Z625,(R (R (R Z5216 u27 27) u91 91) u114 114),Z625,Z625⟩,⟨(R Z1574 u27 27),(R Z6646 u52 52),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2656,Z7799,Z2656,Z2656⟩,Z3830⟩,⟨⟨(R u65 Z845 65),(R Z5405 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6866,Z1871,Z1871⟩,(R u57 Z2939 57),(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5750,Z1077,Z1077⟩,⟨(R Z2162 u46 46),Z7167,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3428⟩,⟨⟨(R u65 Z421 65),(R Z5079 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1229,Z6142,Z1229,Z1229⟩,⟨(R u63 Z2418 63),(R Z7586 u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3670⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5283 u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6724,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7843,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3873⟩,⟨⟨Z892,(R (R Z5436 u27 27) u91 91),Z892,Z892⟩,⟨(R Z1946 u46 46),Z6890,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2963 121),(R (R Z4319 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4352 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R (R (R Z5473 u27 27) u91 91) u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u7 Z1981 7),Z6927,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3105⟩,⟨⟨Z296,(R Z4688 u114 114),Z296,Z296⟩,⟨Z1129,(R Z5799 u107 107),Z1129,Z1129⟩,⟨(R u36 Z2253 36),Z7338,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3521⟩,⟨⟨(R u76 Z480 76),Z5138,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,Z6434,Z1322,Z1322⟩,⟨(R u80 Z2498 80),Z7669,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3735⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5350,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1756,Z6803,Z1756,Z1756⟩,(R u63 Z2833 63),Z4079⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4434 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,(R (R (R Z5496 u27 27) u91 91) u114 114),Z997,Z997⟩,⟨(R u36 Z2049 36),Z6983,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3318⟩,⟨⟨(R u71 Z325 71),(R (R Z4959 u27 27) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5854 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2330,Z7396,Z2330,Z2330⟩,Z3570⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5181 u114 114),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6577,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2632,Z7771,Z2632,Z2632⟩,Z3783⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5383 u107 107),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u36 Z1820 36),Z6849,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2911,Z4162⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4559,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z5712,Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z7019,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3380⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5049,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1210,(R Z6022 u52 52),Z1210,Z1210⟩,⟨(R u126 Z2391 126),Z7542,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3619⟩,⟨⟨Z632,(R Z5238 u107 107),Z632,Z632⟩,⟨(R (R Z1601 u91 91) u127 127),Z6674,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2661,(R Z7810 u52 52),Z2661,Z2661⟩,Z3839⟩,⟨⟨(R u65 Z853 65),(R (R Z5418 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u53 53),Z6874,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2946 57),Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5758 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2185,Z7241,Z2185,Z2185⟩,Z3449⟩,⟨⟨(R u65 Z428 65),(R (R Z5088 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1233,Z6206,Z1233,Z1233⟩,⟨(R (R Z2449 u103 103) u107 107),Z7607,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3677⟩,⟨⟨(R u80 Z680 80),(R Z5301 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1694 65),Z6741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2757 117),(R Z7849 u52 52),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3877⟩,⟨⟨Z904,(R (R Z5441 u27 27) u91 91),Z904,Z904⟩,⟨Z1951,Z6895,Z1951,Z1951⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4330 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4336 u27 27) u91 91) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R (R (R Z5458 u27 27) u91 91) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1961,Z6900,Z1961,Z1961⟩,Z3018⟩,⟨⟨Z270,Z4643,Z270,Z270⟩,⟨Z1103,Z5772,Z1103,Z1103⟩,⟨Z2196,Z7265,Z2196,Z2196⟩,Z3456⟩,⟨⟨Z446,(R (R Z5094 u27 27) u91 91),Z446,Z446⟩,⟨(R u57 Z1245 57),Z6350,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2459,Z7623,Z2459,Z2459⟩,Z3708⟩,⟨⟨(R u80 Z693 80),(R (R Z5314 u27 27) u91 91),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1703 65),Z6760,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u117 Z2769 117) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4362 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R (R Z5479 u27 27) u91 91) u107 107),Z970,Z970⟩,⟨(R u7 Z1993 7),Z6955,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z305 7),(R Z4915 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5808 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2281 76),Z7350,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3533⟩,⟨⟨Z485,(R Z5151 u114 114),Z485,Z485⟩,⟨(R u28 Z1405 28),Z6474,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2516 57),Z7708,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩,⟨⟨(R u71 Z748 71),Z5368,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u114 114),Z6814,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u117 Z2864 117),Z4103⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4459,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R Z5533 u107 107),Z1006,Z1006⟩,⟨(R (R Z2077 u100 100) u103 103),Z7002,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3331⟩,⟨⟨Z334,Z4989,Z334,Z334⟩,⟨Z1182,Z5978,Z1182,Z1182⟩,⟨(R Z2344 u125 125),Z7503,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3586⟩,⟨⟨(R u76 Z587 76),Z5206,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6614,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2643,Z7779,Z2643,Z2643⟩,Z3823⟩,⟨⟨Z811,Z5390,Z811,Z811⟩,⟨(R u36 Z1829 36),Z6858,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2923,Z4178⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4571,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u117 Z1056 117),(R Z5722 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2136,Z7031,Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u71 Z370 71),(R Z5064 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,Z6070,Z1221,Z1221⟩,⟨Z2402,Z7561,Z2402,Z2402⟩,Z3653⟩,⟨⟨Z647,Z5270,Z647,Z647⟩,⟨Z1606,Z6686,Z1606,Z1606⟩,⟨Z2697,Z7823,Z2697,Z2697⟩,Z3859⟩,⟨⟨Z871,(R (R (R Z5425 u27 27) u91 91) u114 114),Z871,Z871⟩,⟨(R Z1919 u103 103),Z6880,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2952 121),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4342 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z5464 u27 27) u91 91) u107 107),Z940,Z940⟩,⟨Z1968,Z6916,Z1968,Z1968⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z288,Z4666,Z288,Z288⟩,⟨Z1114,Z5786,Z1114,Z1114⟩,⟨Z2242,Z7274,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R u76 Z469 76),(R (R Z5099 u27 27) u91 91),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),Z6382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7629,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R u7 Z719 7),(R (R Z5319 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,Z6772,Z1717,Z1717⟩,(R u126 (R u117 Z2806 117) 126),Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4383,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z975 28),(R (R Z5485 u27 27) u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2030,Z6974,Z2030,Z2030⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z4937 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5820,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z7378,Z2295,Z2295⟩,Z3547⟩,⟨⟨(R Z515 u12 12),(R Z5158 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z6513,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7723,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5374,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u36 Z1773 36),Z6832,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4128⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4523,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1015,Z5615,Z1015,Z1015⟩,⟨(R (R Z2081 u100 100) u103 103),Z7006,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z3352⟩,⟨⟨(R u7 Z340 7),(R Z5027 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1200,Z5994,Z1200,Z1200⟩,⟨(R u126 Z2377 126),Z7515,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3594⟩,⟨⟨Z609,(R (R (R Z5213 u27 27) u91 91) u107 107),Z609,Z609⟩,⟨(R u63 Z1557 63),Z6634,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2649,Z7791,Z2649,Z2649⟩,Z3827⟩,⟨⟨(R u1 Z828 1),Z5400,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6863,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R Z2929 u128 128),Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4591 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5740 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2159 u46 46),Z7153,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3424⟩,⟨⟨(R u1 Z398 1),(R (R Z5073 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1225,Z6086,Z1225,Z1225⟩,⟨Z2408,Z7581,Z2408,Z2408⟩,Z3663⟩,⟨⟨Z652,(R (R Z5279 u107 107) u114 114),Z652,Z652⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6710 u52 52),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7827,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3863⟩,⟨⟨Z882,(R (R Z5433 u27 27) u91 91),Z882,Z882⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,(R u121 Z2957 121),(R (R Z4315 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4347 u27 27) u91 91) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R (R Z5468 u27 27) u91 91),Z944,Z944⟩,⟨Z1974,Z6924,Z1974,Z1974⟩,(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨⟨Z293,(R Z4683 u114 114),Z293,Z293⟩,⟨(R Z1126 u94 94),(R Z5794 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2247 36),(R Z7288 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3506⟩,⟨⟨Z476,Z5116,Z476,Z476⟩,⟨(R u28 Z1291 28),Z6418,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u80 Z2489 80),Z7639,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3721⟩,⟨⟨(R u7 Z725 7),(R (R Z5324 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6799,Z1729,Z1729⟩,(R u126 Z2818 126),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4411,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R (R Z5491 u27 27) u91 91),Z982,Z982⟩,⟨Z2044,Z6978,Z2044,Z2044⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z4956 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5840 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7392,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5163 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1461,Z6530,Z1461,Z1461⟩,⟨(R Z2585 u54 54),Z7729,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3778⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5379,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6837 u52 52),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,Z2905,Z4150⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4535,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5638 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2091 57),Z7016,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5040,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1206,Z6010,Z1206,Z1206⟩,⟨(R u126 Z2386 126),Z7535,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3611⟩,⟨⟨Z626,(R (R Z5217 u27 27) u91 91),Z626,Z626⟩,⟨Z1581,Z6650,Z1581,Z1581⟩,⟨Z2658,(R Z7801 u52 52),Z2658,Z2658⟩,Z3831⟩,⟨⟨(R u65 Z847 65),(R Z5406 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z6867 u52 52),Z1893,Z1893⟩,(R u57 Z2940 57),(R (R Z4255 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5754 u107 107),Z1079,Z1079⟩,⟨Z2173,(R Z7170 u52 52),Z2173,Z2173⟩,Z3443⟩,⟨⟨(R u65 Z422 65),(R Z5082 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1230,Z6150,Z1230,Z1230⟩,⟨(R u63 Z2420 63),Z7598,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3671⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5293,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7844 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3874⟩,⟨⟨Z895,(R (R (R Z5437 u27 27) u91 91) u114 114),Z895,Z895⟩,⟨(R (R Z1948 u46 46) u54 54),Z6892,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4320 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4358 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R (R Z5474 u27 27) u91 91) u107 107),Z966,Z966⟩,⟨(R u7 Z1984 7),Z6929,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3118 u128 128)⟩,⟨⟨Z297,Z4699,Z297,Z297⟩,⟨(R u7 Z1132 7),(R Z5800 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,Z7340,Z2254,Z2254⟩,Z3524⟩,⟨⟨(R u76 Z481 76),(R Z5139 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6442 u52 52),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2501 u128 128),(R Z7683 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3737⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5363,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6804 u52 52),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R Z2848 u53 53),Z4083⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4435 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R (R (R Z5497 u27 27) u91 91) u114 114),Z999,Z999⟩,⟨Z2054,Z6985,Z2054,Z2054⟩,Z3319⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4960 u27 27) u91 91) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5954,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,Z7494,Z2334,Z2334⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5193 u27 27) u91 91),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1485,Z6585,Z1485,Z1485⟩,⟨(R Z2634 u52 52),Z7772,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3784⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5384 u107 107) u114 114),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u36 Z1822 36),Z6851,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2914,Z4163⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),Z5714,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2117 121),Z7021,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨(R u71 Z366 71),Z5054,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z6026,Z1212,Z1212⟩,⟨(R u126 Z2393 126),Z7547,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨Z635,Z5245,Z635,Z635⟩,⟨(R (R Z1602 u91 91) u127 127),Z6677,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2662,Z7812,Z2662,Z2662⟩,Z3840⟩,⟨⟨(R u65 Z854 65),(R (R Z5421 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z6875,Z1902,Z1902⟩,(R u57 Z2947 57),Z4275⟩⟩,⟨⟨⟨Z247,(R Z4615 u107 107),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5759 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2186,Z7245,Z2186,Z2186⟩,Z3451⟩,⟨⟨(R u65 Z430 65),(R (R Z5089 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1234,Z6214,Z1234,Z1234⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7610 u52 52),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3679⟩,⟨⟨(R u80 Z682 80),Z5304,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1695 65),Z6743,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2761 117),(R Z7851 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3878⟩,⟨⟨Z907,(R (R Z5454 u27 27) u91 91),Z907,Z907⟩,⟨Z1952,Z6896,Z1952,Z1952⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4331 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4338 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R (R Z5459 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1962,Z6905,Z1962,Z1962⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z285,(R Z4651 u114 114),Z285,Z285⟩,⟨Z1105,(R Z5776 u114 114),Z1105,Z1105⟩,⟨Z2198,Z7267,Z2198,Z2198⟩,Z3458⟩,⟨⟨Z457,(R (R Z5095 u27 27) u91 91),Z457,Z457⟩,⟨(R u121 Z1268 121),Z6358,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7624,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R Z703 u94 94),(R (R Z5316 u27 27) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),Z6761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u117 Z2770 117) u125 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4363 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R (R Z5481 u27 27) u91 91),Z971,Z971⟩,⟨(R u7 Z1995 7),Z6965,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z307 7),Z4919,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1143 7),(R Z5814 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),Z7365,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3534⟩,⟨⟨Z486,Z5152,Z486,Z486⟩,⟨(R u28 Z1407 28),Z6478,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7713,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3758⟩,⟨⟨(R u71 Z749 71),Z5370,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6815,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z2876 u103 103) u127 127),Z4111⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4514,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,Z5549,Z1008,Z1008⟩,⟨(R (R Z2078 u100 100) u103 103),Z7003,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3335⟩,⟨⟨(R u7 Z335 7),Z5019,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,Z5982,Z1193,Z1193⟩,⟨(R Z2345 u125 125),Z7505,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5208 u27 27) u91 91),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6618,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2645,(R Z7780 u52 52),Z2645,Z2645⟩,Z3824⟩,⟨⟨(R u1 Z814 1),(R Z5391 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),Z6859,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2925 u128 128),(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4582,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u117 Z1058 117),(R Z5723 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2138,(R Z7034 u52 52),Z2138,Z2138⟩,Z3390⟩,⟨⟨Z387,Z5066,Z387,Z387⟩,⟨Z1222,Z6074,Z1222,Z1222⟩,⟨(R u63 Z2404 63),(R Z7562 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3656⟩,⟨⟨Z649,Z5274,Z649,Z649⟩,⟨(R u28 Z1611 28),Z6690,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2699,Z7824,Z2699,Z2699⟩,Z3860⟩,⟨⟨Z875,(R (R Z5426 u27 27) u91 91),Z875,Z875⟩,⟨Z1924,(R Z6881 u52 52),Z1924,Z1924⟩,(R u121 Z2953 121),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4343 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u27 27),(R (R Z5465 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1971,Z6919,Z1971,Z1971⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z289,Z4667,Z289,Z289⟩,⟨Z1115,(R (R Z5790 u107 107) u114 114),Z1115,Z1115⟩,⟨Z2243,Z7284,Z2243,Z2243⟩,Z3501⟩,⟨⟨(R u76 Z470 76),(R (R Z5100 u27 27) u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),Z6386,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2482,(R Z7630 u52 52),Z2482,Z2482⟩,Z3716⟩,⟨⟨(R u7 Z720 7),(R (R Z5320 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1723 36),Z6774,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u126 (R u117 Z2807 117) 126),Z4059⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4387 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R Z5486 u27 27) u91 91),Z976,Z976⟩,⟨(R u36 Z2036 36),Z6975,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z4946 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5821,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z7379,Z2310,Z2310⟩,Z3550⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5159 u107 107) u114 114),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z6514,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7724,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5375,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1791,Z6834,Z1791,Z1791⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R (R Z5619 u107 107) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2083,(R Z7007 u52 52),Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u7 Z341 7),Z5031,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,Z5998,Z1203,Z1203⟩,⟨(R u126 Z2380 126),Z7518,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595⟩,⟨⟨Z615,(R (R Z5214 u27 27) u91 91),Z615,Z615⟩,⟨(R u63 Z1562 63),Z6638,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2651,(R Z7792 u52 52),Z2651,Z2651⟩,Z3828⟩,⟨⟨(R u65 Z840 65),Z5401,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6864,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R Z2930 u128 128),Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5741 u114 114),Z1070,Z1070⟩,⟨Z2160,Z7154,Z2160,Z2160⟩,Z3425⟩,⟨⟨(R u65 Z415 65),Z5077,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1226,(R Z6094 u52 52),Z1226,Z1226⟩,⟨(R u63 Z2413 63),Z7584,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3665⟩,⟨⟨Z657,(R Z5280 u107 107),Z657,Z657⟩,⟨Z1659,Z6713,Z1659,Z1659⟩,⟨(R Z2714 u114 114),(R Z7828 u52 52),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3866⟩,⟨⟨Z885,(R (R (R Z5434 u27 27) u91 91) u107 107),Z885,Z885⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,(R u121 Z2961 121),(R (R Z4316 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4348 u27 27) u91 91) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,(R (R Z5470 u27 27) u91 91),Z947,Z947⟩,⟨Z1975,Z6925,Z1975,Z1975⟩,Z3071⟩,⟨⟨Z294,(R Z4686 u114 114),Z294,Z294⟩,⟨(R Z1127 u94 94),(R (R Z5796 u107 107) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,Z7328,Z2248,Z2248⟩,Z3517⟩,⟨⟨(R u76 Z478 76),(R Z5118 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1302 28),Z6422,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2491,Z7656,Z2491,Z2491⟩,Z3722⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5325 u27 27) u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1730,Z6801,Z1730,Z1730⟩,Z2825,Z4067⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z984 28),(R (R Z5492 u27 27) u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z2047 36),Z6979,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5841 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7393 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3568⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5176,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6569,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7730 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3780⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5380,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6838,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2908,Z4151⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5708 u107 107),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2093 57),Z7017,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3373⟩,⟨⟨(R u71 Z363 71),(R Z5044 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,Z6014,Z1207,Z1207⟩,⟨(R u126 Z2388 126),Z7539,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613⟩,⟨⟨Z628,(R (R Z5219 u27 27) u91 91),Z628,Z628⟩,⟨Z1582,Z6654,Z1582,Z1582⟩,⟨Z2659,Z7808,Z2659,Z2659⟩,Z3832⟩,⟨⟨(R u65 Z849 65),Z5409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u53 53),Z6869,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2941 57),(R (R Z4256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4610 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5755 u107 107) u114 114),Z1082,Z1082⟩,⟨Z2180,Z7185,Z2180,Z2180⟩,Z3445⟩,⟨⟨(R u65 Z424 65),Z5083,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1231,Z6154,Z1231,Z1231⟩,⟨Z2431,Z7601,Z2431,Z2431⟩,Z3674⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5296,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6726,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2748 117),(R Z7846 u52 52),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3875⟩,⟨⟨Z901,(R (R Z5438 u27 27) u91 91),Z901,Z901⟩,⟨(R (R Z1949 u46 46) u54 54),Z6893,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4327 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4359 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u7 Z1987 7),Z6931,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z298,Z4703,Z298,Z298⟩,⟨(R u7 Z1135 7),(R (R Z5802 u107 107) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2256 36),Z7342,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3527⟩,⟨⟨(R u76 Z482 76),(R Z5142 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6446,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2507,Z7701,Z2507,Z2507⟩,Z3738⟩,⟨⟨(R u71 Z742 71),(R Z5364 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),Z6810,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u117 Z2852 117),(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,(R (R Z5500 u27 27) u91 91),Z1000,Z1000⟩,⟨Z2070,Z6987,Z2070,Z2070⟩,Z3322⟩,⟨⟨(R u71 Z328 71),(R (R Z4961 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5958,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,Z7497,Z2336,Z2336⟩,Z3582⟩,⟨⟨(R u76 Z581 76),Z5201,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1487,Z6589,Z1487,Z1487⟩,⟨(R Z2635 u52 52),(R Z7774 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3786⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5385 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1823 36),Z6852,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2916,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4566 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),Z5715,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2119 121),Z7024,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨(R u71 Z367 71),(R (R Z5058 u27 27) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1213,Z6029,Z1213,Z1213⟩,⟨(R u126 Z2394 126),Z7548,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3644⟩,⟨⟨Z641,Z5265,Z641,Z641⟩,⟨(R Z1603 u127 127),Z6678,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2663,(R Z7813 u52 52),Z2663,Z2663⟩,Z3841⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),(R Z6876 u52 52),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u57 Z2948 57) u61 61),(R Z4278 u107 107)⟩⟩,⟨⟨⟨Z261,Z4623,Z261,Z261⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5762 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2187,Z7258,Z2187,Z2187⟩,Z3452⟩,⟨⟨(R u65 Z431 65),(R (R Z5091 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z6218,Z1235,Z1235⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z7613,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z3691⟩,⟨⟨Z683,Z5305,Z683,Z683⟩,⟨(R u65 Z1698 65),Z6752,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2764 117),(R Z7852 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3879⟩,⟨⟨Z911,(R (R (R Z5455 u27 27) u91 91) u107 107),Z911,Z911⟩,⟨Z1954,Z6897,Z1954,Z1954⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4332 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26238 ok26238)
