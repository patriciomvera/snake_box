import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s42200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 1116992771199516712) (lf 15235113123) (lf 15235113123)) (node (lf 5973352457) (lf 9150666041026793046100) (lf 5973352457) (lf 5973352457)) (node (lf 131957436235982) (lf 1130517868967493702) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 221195) (lf 864790093830291508) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 94564711350316) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 6051198665889813790732) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 1117009265149542484) (lf 5570256915) (lf 5570256915)) (node (lf 99517816152213) (lf 8486484157588052852788) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568218308758) (lf 1130514567211335702) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162395) (lf 972862187813208090) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 954848888547131420) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 1080969471201902650) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709823844560) (lf 1130496976098770982) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293515) (lf 1044949476047454278) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597573) (lf 1035913685531148316) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 105560230330408) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113813212455107) (lf 131948912394340) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507057856689) (lf 138004280246352) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112710479093893) (lf 100064618299446) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 9150593961442522431532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 1130511268005314572) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007261) (lf 6051225687487578062860) (lf 2007261) (lf 2007261))) (node (node (lf 10537312403) (lf 1117024658043895920) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 9150666023434607001652) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909905995) (lf 1103489671180615706) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227943) (lf 127557845057568) (lf 3227943) (lf 3227943))) (node (node (lf 10478020865789331144716) (lf 8265060165114212745244) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953567408) (lf 1080987063388209210) (lf 12953567408) (lf 12953567408)) (node (lf 56631493189671) (lf 1130511270018580522) (lf 56631493189671) (lf 56631493189671)) (lf 3277151))) (node (node (node (lf 4630585349) (lf 112159246352424) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375686) (lf 119853881704488) (lf 126456052375686) (lf 126456052375686)) (node (lf 1495239061920055308) (lf 138002668888144) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13651122103079349665842) (lf 7231754255613330292744) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187979) (lf 100064887128118) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 9150404814656219037748) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 137998641659924) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 1044957168736649228) (lf 3260675) (lf 3260675))) (node (node (lf 1252030384766599174) (lf 774704901707366428) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1405189058732671016) (lf 8486367065097252634678) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14832853149) (lf 138001460477984) (lf 14832853149) (lf 14832853149)) (node (lf 3326257) (lf 1044939578295173158) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 819749693805658152) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 954868681233039424) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 1130517867491098672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 136348770959400) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 6715425585324827770924) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 1130507969201946632) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 7010510420318724866056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 136347495383051) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 864790091615698996) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1130534358286712852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 1044957169273520148) (lf 3260685) (lf 3260685))) (node (node (lf 14496743572) (lf 8264952078723155656732) (lf 14496743572) (lf 14496743572)) (node (lf 4094124061) (lf 1008906379203444790) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 1130500274499485732) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 1044943977012838448) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 981883680853491752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 116561924366468) (lf 8855473088855513284672) (lf 116561924366468) (lf 116561924366468)) (node (lf 15906480301) (lf 1130534361105285182) (lf 15906480301) (lf 15906480301)) (lf 3424627)))) (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 119852807700520) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1035947768177016922) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 138004280164422) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1269899) (lf 1008905281637974068) (lf 1269899) (lf 1269899)) (node (lf 11068316686594672508940) (lf 7822284272944942678060) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1712209) (lf 1130488178260787212) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 119853881704455) (lf 14161191059) (lf 14161191059)) (node (lf 134152566636692) (lf 8486511179185817124916) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120901717) (lf 134705744887830) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 7969849208440028119066) (lf 3375389) (lf 3375389))) (node (node (lf 981871590655615114) (lf 85769020981276) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12886466718) (lf 112157300195386) (lf 12886466718) (lf 12886466718)) (node (lf 6778806339) (lf 1130511269750145062) (lf 6778806339) (lf 6778806339)) (node (lf 3490125) (lf 8191291228506517274698) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 1116978478823964700) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 981896874993221672) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 9150666050922397696102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1085498367919587504) (lf 134705745428568) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7526974222789667537028) (lf 864791193341919286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1116987273641803820) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670284) (lf 936825696159399948) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7986864191) (lf 738667307118886924) (lf 7986864191) (lf 7986864191))) (node (node (lf 10537312389) (lf 819740897712603164) (lf 10537312389) (lf 10537312389)) (node (lf 4362526773) (lf 981884780365168694) (lf 4362526773) (lf 4362526773)) (node (lf 1558297154224275482) (lf 1130517866014703642) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408169) (lf 7674593222366639472676) (lf 3408169) (lf 3408169))) (node (node (lf 120956816408724) (lf 9150539909450900865052) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581232) (lf 126450951569466) (lf 1581232) (lf 1581232)) (node (lf 13208400242012121219110) (lf 1130517867088445482) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 123154362794024) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 1035951066443415592) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1130484879457419272) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 6051207670890045292552) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 105557411708939) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 1008905279020417076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972369477) (lf 1130500273425743892) (lf 48933972369477) (lf 48933972369477)) (node (lf 3416479) (lf 6125012668180596998164) (lf 3416479) (lf 3416479))) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 8486421108292781178934) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832804045) (lf 138002265882656) (lf 14832804045) (lf 14832804045)) (node (lf 3211577) (lf 1044949473899970598) (lf 3211577) (lf 3211577))) (node (node (lf 12819095707) (lf 981879282806915112) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 981890278594658368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16108036326) (lf 134705745100848) (lf 16108036326) (lf 16108036326)) (lf 3457387))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8264952087519248678956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1130512367248523272) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 1044931879700398088) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 981890281211904064) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 918833286741590068) (lf 3959840787) (lf 3959840787)) (node (lf 16577716441) (lf 137998775877654) (lf 16577716441) (lf 16577716441)) (node (lf 3244303) (lf 1044926383081701398) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 8855247889082935050268) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1035927976967716918) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 1103490771363348516) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 1044953872617635888) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 98963160465448) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 9150666030031676768320) (lf 15503777987) (lf 15503777987)) (node (lf 7584211051) (lf 1103496271069052996) (lf 7584211051) (lf 7584211051)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 9328607239) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 7114014760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829040083011) (lf 1117015860944076896) (lf 58829040083011) (lf 58829040083011)) (node (lf 202317723713616) (lf 1130522267282505802) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 24740152582149) (lf 98965375451188) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292621) (lf 8855301941074556616748) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223437) (lf 1130493675819008012) (lf 6510223437) (lf 6510223437)) (node (lf 136905708437720) (lf 7674512144379207122956) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 3691307031) (lf 98963160858676) (lf 3691307031) (lf 3691307031)) (node (lf 1777877) (lf 137999044313114) (lf 1777877) (lf 1777877)) (node (lf 3211553) (lf 127554354970656) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356260913) (lf 1117009263874179130) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504007331) (lf 1130517866820010022) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 1044953874765119568) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 94567328481320) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1117004865827602472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 137998776573974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974965) (lf 138004280361054) (lf 974965) (lf 974965))) (node (node (lf 139271) (lf 954863185889493046) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 7527091336166825705524) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898653840) (lf 1130525561656688652) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 210014640652350) (lf 7231862344203410636812) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14295408773) (lf 954848888546983964) (lf 14295408773) (lf 14295408773)) (node (lf 8120705079) (lf 100062672142390) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956933029675210) (lf 138004279803930) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260715) (lf 1044942876695887908) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1117024657037197370) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 138004279935018) (lf 131407277777063) (lf 131407277777063)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 9328951336) (lf 10000343173) (lf 10000343173)) (node (lf 3288670245) (lf 7114358824) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 1130488177992351752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 6125012661583527231496) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 119856096297018) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 1080962874132086836) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486623764) (lf 1130511268542185492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 747678904554356756) (lf 3178761) (lf 3178761))) (node (node (lf 1499287) (lf 8855211860285916020764) (lf 1499287) (lf 1499287)) (node (lf 32439015923739) (lf 8265096208204882935862) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 138003608223776) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 1044942877098541098) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 94565113888808) (lf 14966841503) (lf 14966841503)) (node (lf 6778691653) (lf 9150566950839874437184) (lf 6778691653) (lf 6778691653)) (node (lf 61030076801099) (lf 1130511271360757822) (lf 61030076801099) (lf 61030076801099)) (lf 3375473))) (node (node (node (lf 1630343) (lf 981879286095626284) (lf 1630343) (lf 1630343)) (node (lf 11544125578) (lf 819749694074175532) (lf 11544125578) (lf 11544125578)) (node (lf 7449862223) (lf 1130522262853320712) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 1044946173351772168) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 1116998269764829248) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 8265096207105371308084) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 1103475377260806166) (lf 14161600663) (lf 14161600663)) (node (lf 3178773) (lf 1044942875756363798) (lf 3178773) (lf 3178773))) (node (node (lf 50029725442067) (lf 7527091322972686172188) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 9150666024534118629430) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457250336) (lf 1130517866685792292) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 8781587035567761784900) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 864791188308672552) (lf 11208532131) (lf 11208532131)) (node (lf 5973270597) (lf 1035940071327170636) (lf 5973270597) (lf 5973270597)) (node (lf 7584211023) (lf 1103503967650562116) (lf 7584211023) (lf 7584211023)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 819740903416971292) (lf 1106053) (lf 1106053)) (node (lf 810742502000967812) (lf 954868679756480552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 9150666047623862812768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192074449) (lf 1130522267685158992) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81000834017446539126980612) (lf 1116991672695062580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9150539918246993887276) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 1130500272888872972) (lf 62128917192721) (lf 62128917192721)) (node (lf 25502318652) (lf 8781316788803793485836) (lf 25502318652) (lf 25502318652))) (node (node (lf 46732801122323) (lf 136348770959460) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841255) (lf 8855473082258443518004) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 1130496975293464602) (lf 15101272277) (lf 15101272277)) (node (lf 3178789) (lf 936856480001851424) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025429) (lf 8486367050803601473564) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738356162593) (lf 119853881704506) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604253569890156580) (lf 1130534359494672422) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473755) (lf 1071984269159415896) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 100059182333963) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1080980466318344232) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 138000118751274) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 5460866824533992112136) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 1008906381418037302) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 819754094939258932) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1130534357749841932) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 1044928581433901068) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 85769020833820) (lf 1237015) (lf 1237015)) (node (lf 8120606761) (lf 7822284278442500816950) (lf 8120606761) (lf 8120606761)) (node (lf 9224371956382669815962) (lf 137999849668640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522861) (lf 1044928583178731558) (lf 3522861) (lf 3522861))) (node (node (lf 6375612447) (lf 8855473069064303984668) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1130511270421233712) (lf 131407143297191) (lf 131407143297191)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 131948911853579) (lf 11074117765) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 1117019159478976552) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8707854107422429315212) (lf 1130494775062216712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 6493992579054663139336) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 7114014727) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 8043645206227906461748) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510330671253) (lf 1103496267847827476) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 1044926382947483668) (lf 3293449) (lf 3293449))) (node (node (lf 14563860617) (lf 7084360458003596869660) (lf 14563860617) (lf 14563860617)) (node (lf 11584825526706189451290) (lf 8486484158687564480566) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101321435) (lf 1103473179177041956) (lf 15101321435) (lf 15101321435)) (node (lf 3522875) (lf 1044957170749915178) (lf 3522875) (lf 3522875))) (node (node (lf 10625612834976808796176) (lf 98959939239976) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561924366530) (lf 105560230625344) (lf 116561924366530) (lf 116561924366530)) (node (lf 1630363545429098538) (lf 1130522266477199422) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 1116987274916986924) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 8855256905078282829868) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 138004279656456) (lf 16040730831) (lf 16040730831)) (node (lf 974951) (lf 1071984263790706696) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 1008918476045942860) (lf 1543675923) (lf 1543675923)) (node (lf 4094074917) (lf 8855392017465150701620) (lf 4094074917) (lf 4094074917)) (node (lf 999917878626533526) (lf 1103489670912180246) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3227927) (lf 738675003700281370) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 819740901202378780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 1008911876090232890) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764496) (lf 134705745002532) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162443) (lf 1071984267817238596) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 1008906378532012072) (lf 11476983971) (lf 11476983971)) (node (lf 5973270537) (lf 1008922871877861460) (lf 5973270537) (lf 5973270537)) (node (lf 7449960527) (lf 1103512763743715396) (lf 7449960527) (lf 7449960527)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 105557411708968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061658427460) (lf 1008926170412744794) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16108085478) (lf 1130522267014070342) (lf 16108085478) (lf 16108085478))) (node (node (lf 352267) (lf 918833289358835764) (lf 352267) (lf 352267)) (node (lf 33538393350181) (lf 94565114003500) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 1130484879725854732) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 6124985642184786214924) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751396) (lf 981883681927544884) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 1103496267982045206) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 999883785980084250) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 981870486714007580) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 1116998268757737530) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 1130500274633703462) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 1044953874094030918) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138823) (lf 85769020735495) (lf 1138823) (lf 1138823)) (node (lf 98967590576260) (lf 1080969471201902632) (lf 98967590576260) (lf 98967590576260)) (node (lf 120410416455883) (lf 136347495776356) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057660081) (lf 1103512764549021776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112711552835717) (lf 100064886734902) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 1035922479141126188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 1103490769752735756) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941725) (lf 6125012663782550487052) (lf 1941725) (lf 1941725))) (node (node (lf 12147925139) (lf 1117024658312331376) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 864791188308705334) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 1130511268944838682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 127558247759904) (lf 3260711) (lf 3260711))) (node (node (lf 10478020867438799912972) (lf 8486421093999130017820) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12953567408) (lf 1117015860944044090) (lf 12953567408) (lf 12953567408)) (node (lf 65428391780391) (lf 1130512369530224682) (lf 65428391780391) (lf 65428391780391)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 116557292929064) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1080983764853276712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 138003608412254) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 1044912088490803208) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 864790088797077556) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728659) (lf 1130493676355878932) (lf 1728659) (lf 1728659)) (node (lf 3285391) (lf 1044917586854330388) (lf 3285391) (lf 3285391))) (node (node (lf 1252030385236402182) (lf 7084324429206577840156) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1405189058732654632) (lf 864791191127326774) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101305045) (lf 134703328296992) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 7305793449980110340134) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 94561892663336) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8855392024062220468288) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 1103500667773452336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083))) (node (node (node (lf 73735) (lf 810742494416699399) (lf 73735) (lf 73735)) (node (lf 32438747488291) (lf 810742494819418156) (lf 32438747488291) (lf 32438747488291)) (node (lf 6376005711) (lf 1103489669972656136) (lf 6376005711) (lf 6376005711)) (node (lf 2007157) (lf 7674593206973476683784) (lf 2007157) (lf 2007157))) (node (node (lf 5435957257) (lf 136348770959418) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 8855301945472603127860) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1103466581167652886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293453) (lf 1071984264596013076) (lf 3293453) (lf 3293453))) (node (node (lf 118757323341960) (lf 810733701544968220) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362575925) (lf 9150593966940080570422) (lf 4362575925) (lf 4362575925)) (node (lf 1008928926708908190) (lf 1130507971080994852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 7674755358550294872112) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516209168) (lf 1008905279020367912) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 131957301805228) (lf 1103490773510832196) (lf 131957301805228) (lf 131957301805228)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 123151745237032) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081294923) (lf 8855473103149164445786) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040902862) (lf 1130534361642156102) (lf 16040902862) (lf 16040902862))) (node (node (lf 1400971) (lf 1008905281906409524) (lf 1400971) (lf 1400971)) (node (lf 11068316684945203691532) (lf 8043645201829859950636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436465229) (lf 134699569905676) (lf 5436465229) (lf 5436465229)) (node (lf 8121147481) (lf 7231790286609372577804) (lf 8121147481) (lf 8121147481))) (node (node (lf 10403111059) (lf 119856096428122) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1008905279691817012) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 138004279771158) (lf 8120967257) (lf 8120967257)) (node (lf 3490077) (lf 7674728324857902694426) (lf 3490077) (lf 3490077))) (node (node (lf 981870491076804746) (lf 1080949679992553500) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935550622) (lf 1080976068271767610) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778806307) (lf 1130512369261789222) (lf 6778806307) (lf 6778806307)) (node (lf 3178833) (lf 1044949476315889738) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 94560953106439) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 1008918473160097832) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 1117024657037197418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1085498367919390896) (lf 138004280311896) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7527046280383705464964) (lf 918834388602028086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 9150666019036560490540) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1103496267310956556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986733119) (lf 747674506507845644) (lf 7986733119) (lf 7986733119))) (node (node (lf 12147990677) (lf 85765799608348) (lf 12147990677) (lf 12147990677)) (node (lf 3691421737) (lf 1008906378532044854) (lf 3691421737) (lf 3691421737)) (node (lf 1558295504352788506) (lf 1130522264061280282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 1044926384021225508) (lf 3162411) (lf 3162411))) (node (node (lf 120956816408716) (lf 8486484144393913319452) (lf 120956816408716) (lf 120956816408716)) (node (lf 1597507) (lf 1080990361923141690) (lf 1597507) (lf 1597507)) (node (lf 13208400242012120989734) (lf 1130522265135022122) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 6711214087) (lf 4630683653) (lf 4630683653)) (node (lf 3288670247) (lf 123152416636968) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 1103464381204840456) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 7010438362724686807048) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 105562444922938) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 98962757861428) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 855765300913094676) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 7010456383720266088468) (lf 3449251) (lf 3449251))) (node (node (lf 1237139) (lf 8264916049926136627228) (lf 1237139) (lf 1237139)) (node (lf 34638576115755) (lf 918834386655871030) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832803997) (lf 134704133701664) (lf 14832803997) (lf 14832803997)) (node (lf 3227961) (lf 1044957170481479718) (lf 3227961) (lf 3227961))) (node (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8486484164185122619456) (lf 1613893) (lf 1613893)) (node (lf 16644907238) (lf 138004279984176) (lf 16644907238) (lf 16644907238)) (lf 3211631))) (node (node (node (lf 1122439) (lf 94567328596012) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 810742497637990444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1130514566271811592) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 1044939576281907208) (lf 958517) (lf 958517))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 918833287144243252) (lf 12282405043) (lf 12282405043)) (node (lf 14967054487) (lf 1103472078725873686) (lf 14967054487) (lf 14967054487)) (node (lf 3260687) (lf 1044931880639922198) (lf 3260687) (lf 3260687))) (node (node (lf 32437673631771) (lf 9150395794262824747036) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 8855473083357955145782) (lf 4094074909) (lf 4094074909)) (node (lf 53332689952801) (lf 1130512369127571492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 1044943978355015748) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 1080962874132037672) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 8486457149184428113996) (lf 15503843527) (lf 15503843527)) (node (lf 62129856929871) (lf 1130517868833275972) (lf 62129856929871) (lf 62129856929871)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 85771235426332) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 131948912001064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 8855473106447699329120) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713584) (lf 1130525565817438282) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 42334217805837) (lf 98965107064884) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 9150449846254446313516) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965261) (lf 1103473177566429196) (lf 7583965261) (lf 7583965261)) (node (lf 1121531563521933528) (lf 7969660049559096819724) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7748434236364146507923) (lf 1117015862219309152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986405399) (lf 1080962874132430900) (lf 7986405399) (lf 7986405399)) (node (lf 16711950553) (lf 1130493676758532122) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 127554489204768) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 8043645193033766928412) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356260897) (lf 1008926169741606970) (lf 35738356260897) (lf 35738356260897)) (node (lf 1603345245797105732) (lf 1130522264866586662) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3490133) (lf 1044957173300052048) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 98965106622504) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1008922871206674472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 137999045009434) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 1130534363252768862) (lf 958563) (lf 958563))) (node (node (lf 253969) (lf 981884783385329718) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 7822239241346715402292) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 134705744805900) (lf 1728595) (lf 1728595)) (node (lf 210014640521278) (lf 1044925282898968588) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14295670933) (lf 981870486713860124) (lf 14295670933) (lf 14295670933)) (node (lf 8120623145) (lf 1080963973643714614) (lf 8120623145) (lf 8120623145)) (node (lf 9224371956933029675162) (lf 1130534358689366042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 1044946175230820388) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 85769021325340) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 7822338327135587500096) (lf 5570650179) (lf 5570650179)) (node (lf 135805324288199) (lf 1130534359763107882) (lf 135805324288199) (lf 135805324288199)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 126453166161960) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 131948912345128) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 134699301470216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 747672307484590088) (lf 2023603) (lf 2023603))) (node (node (lf 927828394321723526) (lf 123151745236999) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 132504104607917) (lf 1116991671687921716) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308434414017740820) (lf 1103490770289606676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 855765297221861396) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 9150359765465805717532) (lf 12282159251) (lf 12282159251)) (node (lf 11584834534455804051498) (lf 954863183674900534) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338139) (lf 16443572256) (lf 6510338139) (lf 6510338139)) (node (lf 3391803) (lf 1044943976610185258) (lf 3391803) (lf 3391803))) (node (node (lf 999903581552459926) (lf 1080958476085461032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042086981) (lf 1008911876358930496) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 1130512370872401982) (lf 61030076604459) (lf 61030076604459)) (lf 3408241))) (node (node (node (lf 1122313) (lf 94567060504620) (lf 1122313) (lf 1122313)) (node (lf 94569476931722) (lf 7084369473998944649260) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 1103503963624030216) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 1044949471886704648) (lf 991351) (lf 991351))) (node (node (lf 14026940553) (lf 1116998268757737483) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 954862083760619572) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 1130496975025029142) (lf 14966907031) (lf 14966907031)) (node (lf 3195157) (lf 1044949472826228758) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 7822239228152575868956) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 918839882200645690) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401054597152) (lf 1103500666968145956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408201) (lf 1044953873959813188) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 918834384642424872) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 1117004865827799116) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 1130525565414785092) (lf 7584210991) (lf 7584210991)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 85771235573788) (lf 1138821) (lf 1138821)) (node (lf 98967590576290) (lf 981890277923356712) (lf 98967590576290) (lf 98967590576290)) (node (lf 99740291179273090748661770) (lf 126450951569508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192074417) (lf 1103503968455868496) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112710479126669) (lf 1116991671687872523) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 981879283478380588) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 855760902866583564) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056429) (lf 675616912067182604) (lf 2056429) (lf 2056429))) (node (node (lf 46731190509573) (lf 1117019160754192486) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642742935) (lf 9150620987438333214772) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1130500273828397082) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 127556502716448) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 864776897476165660) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575905) (lf 1080983764853276730) (lf 4362575905) (lf 4362575905)) (node (lf 1603345245796859940) (lf 1130500274902138922) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3490139) (lf 1071984269562069086) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 105562176487464) (lf 872488965) (lf 872488965)) (node (lf 100066766635142) (lf 1117009263874179112) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 138000521404464) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 5682227753418909384712) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 100064618643510) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8486322028001467220020) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1130485979774369812) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 1044931879968833548) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856606773254) (lf 1080949679992406044) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120705065) (lf 8043645207327418089526) (lf 8120705065) (lf 8120705065)) (node (lf 15101305051) (lf 134701583253536) (lf 15101305051) (lf 15101305051)) (node (lf 3178801) (lf 1044931881713664038) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 1116978477548781596) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8265096213702441074752) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 1130512369932877872) (lf 135805189808295) (lf 135805189808295)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 136347495235591) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 131948912394280) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1103475376321282056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 7674584199774221926408) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 9060565050) (lf 3288473613) (lf 3288473613)) (node (lf 131954281685164) (lf 8265006135112823734324) (lf 131954281685164) (lf 131954281685164)) (node (lf 9003002018649834406084) (lf 1130517865612050452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 1044931880505704468) (lf 3178765) (lf 3178765))) (node (node (lf 14563844233) (lf 7527082315773431414812) (lf 14563844233) (lf 14563844233)) (node (lf 4362575931) (lf 981884781439172662) (lf 4362575931) (lf 4362575931)) (node (lf 15101321423) (lf 1130494776941264932) (lf 15101321423) (lf 15101321423)) (node (lf 3244351) (lf 1071984266072408106) (lf 3244351) (lf 3244351))) (node (node (lf 10625756950164884652048) (lf 864790088797028392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954875284410613892) (lf 1080969471202197568) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630361895557480490) (lf 1130525565012131902) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506545))) (node (node (node (lf 79174032212100) (lf 819754097288069172) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350187) (lf 9150404810258172526636) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 1103512759717183496) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 5534689831825006821388) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 1117004866834595916) (lf 1812111379) (lf 1812111379)) (node (lf 4094074901) (lf 9150539922645040398388) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568621060246) (lf 1130511268676403222) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3277079) (lf 747682203089240090) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 9150404801462079504412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592311) (lf 105559827677242) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 138004279885860) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195211) (lf 7674755370644922777670) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 100062269456424) (lf 12013854883) (lf 12013854883)) (node (lf 5973352517) (lf 9150593983432754987092) (lf 5973352517) (lf 5973352517)) (node (lf 7449960495) (lf 1130534361507938372) (lf 7449960495) (lf 7449960495)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 112155286781992) (lf 1351717) (lf 1351717)) (node (lf 1477224662940811272) (lf 8855446081551400173658) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 131957436235982) (lf 1130525565549002822) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 614411) (lf 954862086377865268) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1116987273641410604) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1130485979237498892) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1035947770123173978) (lf 10403094675) (lf 10403094675)) (node (lf 134152566751380) (lf 9150566944242804670516) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288981) (lf 1130517865746268182) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 1044926383350136858) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 1008892084880883740) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550622) (lf 981896874993221690) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913040483) (lf 1130507971215212582) (lf 6913040483) (lf 6913040483)) (node (lf 3391821) (lf 1044957172628963398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 85771235967004) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1117024657037197412) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789224625) (lf 1130534362313244752) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 112711552966797) (lf 864791193073483830) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 1116987273641754668) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 1130512367516958732) (lf 123709085556881) (lf 123709085556881)) (node (lf 137455329968348) (lf 7010456379322219577356) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14295408787) (lf 774704900767809564) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 918834384642457654) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 50033349713947) (lf 1130512368456482842) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 130857453862944) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 918820093004709916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581246) (lf 131948912345146) (lf 1581246) (lf 1581246)) (node (lf 61029808136231) (lf 1130514568553513002) (lf 61029808136231) (lf 61029808136231)) (lf 3342687))) (node (node (node (lf 2483134469) (lf 119855827861544) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1117012562409111592) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301387) (lf 138004682154094) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056437) (lf 5682263782215928414216) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 918833285130829876) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 1130494775867523092) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 693635708623208468) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 7527046286976412385308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638710399019) (lf 8855301946572114755638) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305037) (lf 138001863180320) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 1044943976341749798) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 864785690750451752) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 9150539929242110165056) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 1130522265537675312) (lf 136905372803303) (lf 136905372803303)) (lf 3391851))) (node (node (node (lf 188423) (lf 810742499986800684) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 7084360466799689891884) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 1130511267736879112) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 1044926382142177288) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 918839886428602432) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 9150449850652492824628) (lf 3959857203) (lf 3959857203)) (node (lf 14564352199) (lf 1130488178931875862) (lf 14564352199) (lf 14564352199)) (node (lf 3162383) (lf 127553415413782) (lf 3162383) (lf 3162383))) (node (node (lf 14496743560) (lf 8486313007608072929308) (lf 14496743560) (lf 14496743560)) (node (lf 4362575917) (lf 1080963973644058678) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1103489671851704356) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1044949474571059248) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 98962757812264) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 1080969471202246720) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1130512371275055172) (lf 1957999) (lf 1957999)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 6711361576) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 1080983764853407834) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 1103496271471706186) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 98965107015732) (lf 1663115) (lf 1663115)) (node (lf 11068316686594672459788) (lf 864785693166534700) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6510223439) (lf 137998104789004) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583256) (lf 7305577262904345001996) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 1117012563415990362) (lf 12013723795) (lf 12013723795)) (node (lf 4228309031) (lf 8855446060660679245876) (lf 4228309031) (lf 4228309031)) (node (lf 15101272277) (lf 1130534358420930582) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 1044942876024799258) (lf 3522845) (lf 3522845))) (node (node (lf 981871590588432522) (lf 1116978477548388380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819284126) (lf 1117004865827602490) (lf 12819284126) (lf 12819284126)) (node (lf 7181492323) (lf 1130514568285077542) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 1044953874362466378) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 94567060045864) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 112156897542184) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982156300426) (lf 137997837049864) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1085498367650955440) (lf 1130534362850115672) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7527046286980976582794) (lf 918834388870463542) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 819754092120686644) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 1130517865075179532) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7449862207) (lf 855760899175350284) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295474325) (lf 864776894657396764) (lf 14295474325) (lf 14295474325)) (node (lf 8120623157) (lf 100062269489206) (lf 8120623157) (lf 8120623157)) (node (lf 122610245066907) (lf 1130525562596212762) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 1044928583044513828) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 981870487788011548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 1117019159478976570) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 1130525563669954602) (lf 128108608643271) (lf 128108608643271)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 9060515880) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 1080987063388209192) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 1130485978969063432) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 1044917586049024008) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 112159514787898) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 1035926877187293236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972254741) (lf 1130507970007253012) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7969687075554907602964) (lf 3482023) (lf 3482023))) (node (node (lf 12282224791) (lf 774704904525938716) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115739) (lf 9150503894947532996662) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832738461) (lf 138002668584992) (lf 14832738461) (lf 14832738461)) (node (lf 3277113) (lf 1071984265803972646) (lf 3277113) (lf 3277113))) (node (node (lf 12819095703) (lf 94564711235624) (lf 12819095703) (lf 12819095703)) (node (lf 5704884293) (lf 981890278997311552) (lf 5704884293) (lf 5704884293)) (node (lf 136355549880550) (lf 1130534360165761072) (lf 136355549880550) (lf 136355549880550)) (lf 3285391))) (node (node (node (lf 1237127) (lf 864785690750451719) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 810742498040643628) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 1103496267042521096) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 1044942874816839688) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1008911878976176192) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 8855355988668131672116) (lf 12148170915) (lf 12148170915)) (node (lf 16577667271) (lf 1130493676490096662) (lf 16577667271) (lf 16577667271)) (node (lf 3293455) (lf 7231979443291280621590) (lf 3293455) (lf 3293455))) (node (node (lf 50029859676187) (lf 819740897981153308) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 9150620988537844842550) (lf 4094009373) (lf 4094009373)) (node (lf 53332287299617) (lf 1130514568150859812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 1044946177378304068) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 1116991671687872552) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 9150539935839179931724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929839) (lf 1103500669115629636) (lf 62129856929839) (lf 62129856929839)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 774704907143184412) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 136347495383080) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 1080987063388291168) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723467824) (lf 138004280197194) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 80999653353768227677749252) (lf 98965375500340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1130494775330652172) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905574121688) (lf 8191020978444014092300) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1220629) (lf 136348502524004) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 1116991671688265780) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843417) (lf 1130494776270176282) (lf 1843417) (lf 1843417)) (node (lf 3277089) (lf 127555160375328) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477275) (lf 8265006121918684200988) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592305) (lf 119853479051322) (lf 4362592305) (lf 4362592305)) (node (lf 1603345245797105700) (lf 1130525563401519142) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359067) (lf 1071984268622544976) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 98965375057960) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 116554944118824) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 16845283360) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 134706148212846) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 981884783653765174) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 8043600170231632674868) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 138004279689228) (lf 6107603027) (lf 6107603027)) (node (lf 210014103650366) (lf 1044926382410612748) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117110136348821) (lf 1008892084880736284) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362510377) (lf 1116992771199549494) (lf 4362510377) (lf 4362510377)) (node (lf 9224371956933029609626) (lf 134701180551200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375405) (lf 1044949473765752868) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 1116978477548732444) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 8265060184905422045248) (lf 6644392003) (lf 6644392003)) (node (lf 128108608413863) (lf 855780694075883568) (lf 128108608413863) (lf 128108608413863)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 7113867271) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 136347495727144) (lf 2751766537) (lf 2751766537)) (node (lf 8707800064226900869260) (lf 137997836353544) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 127552475889672) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 123154631229498) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 7527136372163099492404) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486509076) (lf 1130512368053829652) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 127553281196052) (lf 3227913) (lf 3227913))) (node (node (lf 10134659209) (lf 6715425576528734748700) (lf 10134659209) (lf 10134659209)) (node (lf 11584834534455804051482) (lf 8855392018564662329398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087631) (lf 16846225440) (lf 6376087631) (lf 6376087631)) (node (lf 3440955) (lf 7969903260431649685546) (lf 3440955) (lf 3440955))) (node (node (lf 53328528793629) (lf 1116987273641295912) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289283) (lf 1008911876761583680) (lf 117111747289283) (lf 117111747289283)) (node (lf 58830516477995) (lf 1130514569895690302) (lf 58830516477995) (lf 58830516477995)) (lf 3441009))) (node (node (node (lf 2751537157) (lf 94567328940076) (lf 2751537157) (lf 2751537157)) (node (lf 11476942986) (lf 7822239236948668891180) (lf 11476942986) (lf 11476942986)) (node (lf 14027448519) (lf 1130525561388253192) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 1044953869933281288) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1116998270033264704) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 16577519767) (lf 1130500273559961622) (lf 16577519767) (lf 16577519767)) (node (lf 3162391) (lf 1044957169407737878) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 8043600157037493141532) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 954868679756480570) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212113) (lf 1103503965503078436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424585) (lf 1044957172494745668) (lf 3424585) (lf 3424585))) (node (node (lf 12013838499) (lf 954863182198259752) (lf 12013838499) (lf 12013838499)) (node (lf 5973352519) (lf 9150666036628746534988) (lf 5973352519) (lf 5973352519)) (node (lf 7449960551) (lf 134705745264708) (lf 7449960551) (lf 7449960551)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 864776899690758172) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 1008911876090232872) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385855918090) (lf 1080990361923141732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507191877809) (lf 1130525566220091472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552868493) (lf 1116991672963498036) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 981879283881033772) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 1130507969470382092) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056413) (lf 1044917586317459468) (lf 2056413) (lf 2056413))) (node (node (lf 46732801187861) (lf 136347495776267) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 1080962874132480052) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 855768599447978010) (lf 16711950553) (lf 16711950553)) (node (lf 3162407) (lf 1071964470836232224) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799962132) (lf 8855301932278463594524) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362477601) (lf 1117012562409111610) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 1130507971483648042) (lf 1892455) (lf 1892455)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 105557411561483) (lf 1409359877) (lf 1409359877)) (node (lf 126455045701766) (lf 1008926169741606952) (lf 126455045701766) (lf 126455045701766)) (node (lf 1495239061920104516) (lf 138001460928574) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 630578716770140168) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 100062269456395) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 819754095341912116) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1130488178797658132) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 1044942875085275148) (lf 3227907) (lf 3227907))) (node (node (lf 1252017190627065862) (lf 1116978477548240924) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1405158271735988264) (lf 8265006136212335362102) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14832853205) (lf 138000118136864) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 7231979452087373643814) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 9150666010240467468316) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 954868680830386240) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 1130514568956166192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408231))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 136347495776296) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1130496974085505032) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1044925282630533128) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 9329000506) (lf 5435957261) (lf 5435957261)) (node (lf 131953275011216) (lf 864790091213045812) (lf 131953275011216) (lf 131953275011216)) (node (lf 9003002018649834406036) (lf 1130525562193559572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 1044939577087213588) (lf 3195149) (lf 3195149))) (node (node (lf 10067542152) (lf 7822230220953321111580) (lf 10067542152) (lf 10067542152)) (node (lf 4094124085) (lf 8855419040162426601526) (lf 4094124085) (lf 4094124085)) (node (lf 15101321375) (lf 1130496975964553252) (lf 15101321375) (lf 15101321375)) (node (lf 3277119) (lf 1044939578966261808) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516225564) (lf 918833285130780712) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 112163408068740) (lf 1116998268758032448) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175177933) (lf 138004280098878) (lf 16175177933) (lf 16175177933)) (lf 3359091))) (node (node (node (lf 1138699) (lf 819754097556504628) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 864785690750566444) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130534357481406472) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 8265123228703135580212) (lf 3557072917) (lf 3557072917)) (node (lf 1108004269683425430) (lf 1103490770423824406) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293463) (lf 855768595756744730) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 864776894657544220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 1035933474257109050) (lf 4228341815) (lf 4228341815)) (node (lf 123709958095056) (lf 1103512761596231716) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244363) (lf 8191264204709729747014) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 100062672109608) (lf 15235080355) (lf 15235080355)) (node (lf 5436383241) (lf 1117009263874310228) (lf 5436383241) (lf 5436383241)) (node (lf 7449927759) (lf 1130514570432561222) (lf 7449927759) (lf 7449927759)) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 116553870164008) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477229061658411016) (lf 1117012562409193562) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16108085454) (lf 134705745281094) (lf 16108085454) (lf 16108085454))) (node (node (lf 1155211) (lf 981883684142137396) (lf 1155211) (lf 1155211)) (node (lf 11068316686594672508964) (lf 7527136367765052981292) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8781650092566125297862) (lf 1103466580496564236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023607) (lf 6493920523659648335884) (lf 2023607) (lf 2023607))) (node (node (lf 12013707411) (lf 1035947770391609434) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1008905279289163828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769429) (lf 1130525562327777302) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7453340374375221149722) (lf 3277083) (lf 3277083))) (node (node (lf 8043492070650799079562) (lf 85768618328092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12886466742) (lf 1035940071326974010) (lf 12886466742) (lf 12886466742)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 1071984267951456326) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 1116978478555529244) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 954875276826345512) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416439491) (lf 1117019159479009382) (lf 120410416439491) (lf 120410416439491)) (node (lf 1085498367919587536) (lf 1130525566756962392) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6346382602072256233604) (lf 864791188308672523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 9150620983040286703660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 1130514566540247052) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986864223) (lf 7969687071156861091852) (lf 7986864223) (lf 7986864223))) (node (node (lf 117110136283283) (lf 810733698323644444) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 954863182198292534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1130514567479771162) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 6494001601647080685604) (lf 3326247) (lf 3326247))) (node (node (lf 86321998758028) (lf 9150503880653881835548) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953567408) (lf 136347495727162) (lf 12953567408) (lf 12953567408)) (node (lf 13208400242012121219142) (lf 1103496269324222506) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 119856096297000) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 123152013983784) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1130480481410842632) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 666607513789169672) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 105557411708935) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 954862082686664756) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569875) (lf 1130496974890811412) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 6051225691885624573972) (lf 3318163) (lf 3318163))) (node (node (lf 10671546515) (lf 7822194192156302082076) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399003) (lf 9150449851752004452406) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101304989) (lf 138001997414432) (lf 15101304989) (lf 15101304989)) (node (lf 3178809) (lf 1044946175365038118) (lf 3178809) (lf 3178809))) (node (node (lf 10671579287) (lf 954857684640038952) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880550) (lf 1130525564072607792) (lf 136355549880550) (lf 136355549880550)) (lf 3441003))) (node (node (node (lf 319495) (lf 810742500255236140) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 7822230229749414133804) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 1103490769484300296) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 1044928581165465608) (lf 958565) (lf 958565))) (node (node (lf 5436088337) (lf 954868683447631936) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 8265060178308352278580) (lf 3959873587) (lf 3959873587)) (node (lf 14967054535) (lf 134700240994326) (lf 14967054535) (lf 14967054535)) (node (lf 3211535) (lf 1044925283570057238) (lf 3211535) (lf 3211535))) (node (node (lf 14496727176) (lf 810733701947621404) (lf 14496727176) (lf 14496727176)) (node (lf 4362575901) (lf 1116992771199893558) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 1130511269615927332) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 8781587024572645507120) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 1035926877187244072) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 1116998268758081600) (lf 13893165251) (lf 13893165251)) (node (lf 62129856929895) (lf 1103492972534120516) (lf 62129856929895) (lf 62129856929895)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 100064886702087) (lf 548875) (lf 548875)) (node (lf 55528894275589) (lf 126450682773544) (lf 55528894275589) (lf 55528894275589)) (node (lf 50032947060803) (lf 1117012562409242714) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856716849) (lf 1130517869235929162) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 98962757812235) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 864785693569187884) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 1103472078054785036) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905708437736) (lf 7453151215494289850380) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 12013756563) (lf 12013756563)) (node (lf 4228309015) (lf 9150593965840568942644) (lf 4228309015) (lf 4228309015)) (node (lf 16711885013) (lf 134700509429786) (lf 16711885013) (lf 16711885013)) (node (lf 3178785) (lf 7969903251635556663322) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 7527136358968959959068) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1080980466318344250) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1103496269055787046) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 1044957172897398858) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 94560953106443) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1080976068271767592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 137998105485324) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1085497268139327664) (lf 134705745477726) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7527046286980775231620) (lf 954863185621057590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 7084369478396991160372) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 999876090942701580) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 210014640652382) (lf 127552744325132) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12147925125) (lf 918820090991149084) (lf 12147925125) (lf 12147925125)) (node (lf 4362526761) (lf 1035927976698921014) (lf 4362526761) (lf 4362526761)) (node (lf 122610245001371) (lf 134705744920602) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 1044931881579446308) (lf 3244331) (lf 3244331))) (node (node (lf 120956816359564) (lf 9150566931048665137180) (lf 120956816359564) (lf 120956816359564)) (node (lf 5033730115) (lf 131948912394298) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 134705745051690) (lf 131407277777095) (lf 131407277777095)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 6711214091) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 1117015860944044072) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 1103466580228128776) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 693629111553441800) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 119855827861562) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 98963160514612) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12544308436063486623812) (lf 1103489670777962516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 738671705165398036) (lf 3383707) (lf 3383707))) (node (node (lf 1302679) (lf 774704904928591900) (lf 1302679) (lf 1302679)) (node (lf 34638576050203) (lf 8043735279319965663286) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265136760400524181660) (lf 134704670638112) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309881) (lf 1044931881982099498) (lf 3309881) (lf 3309881))) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 14966579351) (lf 14966579351)) (node (lf 6778626117) (lf 8855419045659984740416) (lf 6778626117) (lf 6778626117)) (node (lf 16644964585) (lf 1103489673596534846) (lf 16644964585) (lf 16644964585)) (lf 3309935))) (node (node (node (lf 1368199) (lf 981879282806915079) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 9150395803058917769260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1130517864806744072) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 1044943974328483848) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 105562445267008) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 14564253847) (lf 1130494776001740822) (lf 14564253847) (lf 14564253847)) (node (lf 3326223) (lf 7305766419586253045782) (lf 3326223) (lf 3326223))) (node (node (lf 32437539397651) (lf 7084369465202851627036) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 1116992771199942710) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1103496268921569316) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 1044949475913236548) (lf 3293511) (lf 3293511))) (node (node (lf 6644129827) (lf 100059450884136) (lf 6644129827) (lf 6644129827)) (node (lf 5436399685) (lf 9150593979034708475980) (lf 5436399685) (lf 5436399685)) (node (lf 7584211047) (lf 1130522266879852612) (lf 7584211047) (lf 7584211047)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733704162213916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 918839882200645672) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979607107) (lf 1117015860944126048) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192107185) (lf 1130534361910591562) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000833945388945089052676) (lf 1080962875944468532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 8265096202707324796972) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096337) (lf 1130496974353940492) (lf 7584096337) (lf 7584096337)) (node (lf 2056411) (lf 1044916486805815308) (lf 2056411) (lf 2056411))) (node (node (lf 29139004465171) (lf 136347495727115) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 1035926877456089140) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040025) (lf 1103475377529241626) (lf 2040025) (lf 2040025)) (node (lf 3293473) (lf 972881979022753824) (lf 3293473) (lf 3293473))) (node (node (lf 15944730714125) (lf 864776897073512476) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592289) (lf 1035947767908483130) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 138004279902246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391835) (lf 1044957173836922968) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 116555346772008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 137999716098084) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 138004683096174) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 1008906381149601846) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 8264961099116549947444) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 1103512759985618956) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 85768618180636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705077) (lf 7527136373262611120182) (lf 8120705077) (lf 8120705077)) (node (lf 9224362949183415074970) (lf 137999715434528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 8781587017975575740452) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 1035913683316555804) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 918839883811356736) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 1130507971886301232) (lf 127008828350631) (lf 127008828350631)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 9329000488) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 1080990361923141672) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132620) (lf 1130493675550572552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 126453166161978) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 7822284277342989189172) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 1130514567077117972) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 1044925283435839508) (lf 3260681) (lf 3260681))) (node (node (lf 14563860629) (lf 810733698726395932) (lf 14563860629) (lf 14563860629)) (node (lf 11584834534455803985946) (lf 9150539923744552026166) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12913153249393756454942) (lf 138004682096672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 1044953872214982698) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 819754091852234792) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 9150593972437638709312) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 1130517868430622782) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457393))) (node (node (node (lf 2751602697) (lf 1116987274648551468) (lf 2751602697) (lf 2751602697)) (node (lf 1417261) (lf 819749696892747820) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 134705744773128) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 1044957168468213768) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 981896878281670732) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 954862084163272756) (lf 3557187621) (lf 3557187621)) (node (lf 1108007568621060294) (lf 1130507970141470742) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3211543) (lf 1071984264730230806) (lf 3211543) (lf 3211543))) (node (node (lf 50031738707987) (lf 8486322014807327686684) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592315) (lf 981890277923356730) (lf 4362592315) (lf 4362592315)) (node (lf 123710025179345) (lf 1130525563267301412) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457353) (lf 8781650085962545086532) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 981884780365135912) (lf 15235063971) (lf 15235063971)) (node (lf 5436399625) (lf 1008922871475208276) (lf 5436399625) (lf 5436399625)) (node (lf 61030076833871) (lf 138004280148036) (lf 61030076833871) (lf 61030076833871)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 981870490002604060) (lf 1335429) (lf 1335429)) (node (lf 98967120789636) (lf 105559827677224) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233317385788735498) (lf 1117019159478976612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057856721) (lf 134705745363024) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95118293049477) (lf 100059450884103) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 1008900881242652716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 1103489670241091596) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007277) (lf 693631310576697356) (lf 2007277) (lf 2007277))) (node (node (lf 10182836931262867980292) (lf 136348770959466) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989974220161190) (lf 1116991671688314932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 127557308121120) (lf 3211559) (lf 3211559))) (node (node (lf 10478020867438799962124) (lf 9150449837458353291292) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11806208975238779502624) (lf 123152416636986) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 61029808365607) (lf 1103489672254357546) (lf 61029808365607) (lf 61029808365607)) (lf 3162463))) (node (node (node (lf 2483101701) (lf 105562444922920) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 119853479051304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495237412451287052) (lf 138001997799494) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 6124949611188743929864) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 100064618692662) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 8855256909476329340980) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794259) (lf 134700106776596) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 1044949472155140108) (lf 3252619) (lf 3252619))) (node (node (lf 1252030385236402194) (lf 6641602571436743295004) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1405189058732671028) (lf 864791190724673590) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14832853197) (lf 138000520839200) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 7305766428382346068006) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 810742494416699432) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8486457142587358347328) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1103496269726875696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 136347495235595) (lf 13221666949) (lf 13221666949)) (node (lf 58827026571307) (lf 1117024657037197352) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 1130500272620437512) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 6494001586253917896712) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 136348502523962) (lf 2214731785) (lf 2214731785)) (node (lf 131954281685136) (lf 8486367063997741006900) (lf 131954281685136) (lf 131954281685136)) (node (lf 9002984002601856041108) (lf 134705744871444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 1044949472692011028) (lf 3244301) (lf 3244301))) (node (node (lf 118757323341960) (lf 8043591149838238384156) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094124077) (lf 9150566945342316298294) (lf 4094124077) (lf 4094124077)) (node (lf 14967070927) (lf 1103478676735262756) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 1044942877501194288) (lf 3309887) (lf 3309887))) (node (node (lf 87046201075363972919820304) (lf 954862082686615592) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561454579844) (lf 1035933474525855808) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177901) (lf 1103512763341062206) (lf 16175177901) (lf 16175177901)) (lf 3391859))) (node (node (node (lf 106507) (lf 98965375107124) (lf 106507) (lf 106507)) (node (lf 33538124898341) (lf 981879282807029804) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 666609718516678668) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 666609712812425228) (lf 2040055) (lf 2040055))) (node (node (lf 3422773267) (lf 1117009264881107028) (lf 3422773267) (lf 3422773267)) (node (lf 93091568025196665124454420) (lf 981883681524891700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568620961942) (lf 1130512368188047382) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3326231) (lf 909811792090497050) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 918820090991296540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 105560230330426) (lf 4228341807) (lf 4228341807)) (node (lf 123709958062288) (lf 1130534359360454692) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260747) (lf 1044946177512521798) (lf 3260747) (lf 3260747))) (node (node (lf 12013887651) (lf 1080963973643681832) (lf 12013887651) (lf 12013887651)) (node (lf 5973254153) (lf 1117009263874359380) (lf 5973254153) (lf 5973254153)) (node (lf 110620845065368920025317422) (lf 1103496271203270726) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p42200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3541c4838f07520764078870f18fa1adc127871d045d425683c8db304ce206c1c68a9b0636366415880671aae419c8438083212a426a40dc69d010e02240d5882504c2206a84dc38901a60e3c22e81d9213302fc84bd0590e1d425654d8d570d3a036406f8cb918fa021c0279061014e424e0aa81a895370e341858d5720ce421c686806507120e3c1d48a9b02761bd435b870f211a076406a80d901be32e4848cc7d211f013c03d508d831e422c6999053032603b465c508b8d2e42260448188a0a7414c0c980871971421e32c864d00da01bc191904aa10b1adc3688078a10703f4840c0bf20ff1ba483ec6bf0df204f2836c1c90fe94156033824d027608bc438c6fb10df1f343914863827601e4379c6f50d971fc436845ab83b2047c38887f30de5099e437838f0d96099c11185ab20f236cc041836f10e2086c6bf820b04aa09444328a6314da219c4318c7d1c6e373413280f1071a034c16e8d57061611743128e2501ce02fc37286b70e1e1d1c0f0833f0ada408a438c6cb04ce1964326864506060c1402e821d03e236641c68323049e055463e486f87121b2e365869710e221bc11190791b66195c32680c503a207340e48e331a1a34cc07e905520d941ee40287dca0f3022c138507781ce389283ac44708592a6e07b80fd15353fb60468feca0e7019409d5071845e41be36387248d971a5c32b864d03a2073483742678d2e195c32689c904ce1b2c0e8906f839238cc699852320db385c834cfff0a011b2e3658388905b201c3e2c7f90f891b2e36582671a1a20c4415882d04461a5c32c8645071e0ea41c6830b20d2063400e8031020a087467083051afe0bf44df50699aae063c34e8d33035606a407e805701da04ec06980ab05ba1bd424f86b71c4a1c3c07381d88d9720c44e18697139224940c486ca84cf27444e1883104e236cc1328267105620b441786971392088c34e81cd20c234cc0b989251aae06ac0d4805720d20ea40e680ed071a034c05582dd06160c6c22e849f1b32389411780e720d71c9405f86c70dd941a60e68388a0c31a5c8304223a0ce355a10dc21b003e088a833c1b10d2e06cc0da8d331a1a41960449060a0c707ac11750618216063282fc2c920bb02fc82dc73b20b31fc437250578d2e03a4164873b0d6e1b9405f845f08c2413282acd331aae414c82780810d3a1a5c2918a9d14fe09944a4817b035606a4381870700ae02ac35d86c308661b9c3bf8419017e0ebc0738dfb089e3892829c18f0322064c6708cb920a3015c053504f8d2e11b4234904d9c163ffc70b504b819a0e32824c0c50719411e037904583e208ea821c80b0faf184c366c6cd0fad4106078903f87520e2281ec05500f5408e33986b11f873eb47cf4aa380aa3f2a54dc7f51a6529de075807a90eb03c416e47f58d2e1b3e044818c8d9705cc69945ab8fea1b2c2d586590c9a0c8a365c1510fe916ae71b87f510ea2a941b786730d62200c36787e514ee202436587bf044a0c6c54d83e30b6a16ac5514a9b8cae193427e4a778ce6140c7cf487594ee147432686450d211fd653b87f510ea2a9253bc69715362a7c2a990231c6521d634e838d03a2144c2bd47f594ee19ec540887506de1ac440186cf0fea09c41c68db3039234cc1a48fc2a077182c0688388a0731a1c0a882f1064112c628584970961408e0e89023071940de0fd81fd0cc1026e2a6809aa06b146c80450338cde1a92811c36f153e15448118aa50ce61fdc40186cf0fca142c7cf503182a20c8a817c6751f3d1fde33986b28d931b243fb8fc2a05b3e7c332901f0fcd40ae09590118ce24042814c6cf204f1fd434c5025a04215ba808c2eb060915c634c857120221fda811c517203940863d3901f8d921fdc34c501d8cda1a1c348501b8ce63e7a80ccfef006d405628b86908a1f19b425b850f2029405e33d86b2a02b04d426e50138ade1e34808c7f90f4d403e33784b70a22152c09684dca01b19fc805c517201319b434847e18fc219023c7c7eb0f1d401e182805d0439401633685c50cfa1a3a3cac8050f291d0e3f58742a0070b5c069409b813606aa800c6af0c22200c40287d089633e7c2b787e90fd61ea2254c4a9018e12c27ebc3bf1fad3ffe046847b077e10c27fec67106053fee38e87f10e753fe61fa8e6e9fef1db42d9c7cd0df516b61f685ad0b6619827fac0cb019e00da7f9c6670b363fc634c87b30fd61fea7f7c1f503ee198227cc68309f201c423d83ec9fdb11f42184feb890a034a7f4c54508ad1a4e33e86929fcf117c24d479f8fe21e7a7f2c54508b53f8e2f086a48d2b19b434a4fe188ee12ba7efc06b1fbb03c403d4fdb80d601ea7ecc123042a00da7ebc08d08f610a227fc4ff0ca213e27eac477095e03142b14fd398d6148c63a4fc5811a0ee47e24fd188ea3f3e03883b707d93f3623a84ae9f9701ac7e4c0f300f53f1e23b85629f8b110c23984289f87199434c4fc18a9a1a927dfc4131f7b149c34c87951f7720143fa4fb98fce1ec63fc87b09f6f0a1c34c87370fb21ff27dac5e11f6715143524fb18cbe19440e381c906413ebe209852a9f5b1f947d5c805100526761b3836d152125464ce836512a13ea625d84bd006d17b62f585ed017d3e9e17383711f4b0d6c1a94fa383f2090a7d0c331067627fa7cfc6650d193e76249849717dd) (ReplayFast.packedGroup 6 0xea434d862921ae0e746aa50d7944217a451150d580de01ea869c6f921a31f8c37450cb810e1b0c0f8805900de08f486390cb0b6a433e32b864d0a0143362d9813aa19701ec864c25718f1431e85b8d3f1a36366c67a8dc7056a019407e847102761be435f86e9017e037c03d8c5ea18b02fc307873f8dda0b34363c6c70e7d430e12b8c50a183430469681c319c943060dd81bf1a0d42ee2e98d00a16f02040418d18816302c481f50b380ca0bf454ec33d02761d1c521c7f10de902c604386c300de000406281b103a207340e48a9d01060ad485980b1211e290a859cd6119da344c69b8d7701ca42ae2389058a107021c0c78191014e015c66140b18002021c3618a9d056a020c0e481cd03a206c4062869b05421a5c0588d3f1a3633d46e3847110da317c02780ab20b2039c6e084471b7a174c2918a40a0b30194841486d80ca00fc06f86bb80f202fc82c86d08163000404386c3153a07a40e481cd03a206c4068869b054209e405883a9070e0c2c43640b1810e1a5c05880e501d21aec6a690751a9121b615a808310da34446748d51212b03f40328471212302fc3748d678d7e1be40a2486d856a020c6b3873b0d6e1b94395826b073a21b42fc80be9acf0ad48514a9d839207340e881b11b3634646798dad1a7a0abc04080fd00ca11c407280bf0dd21afc37c83a921560e1a35dc2b501061a5c23585d3153a09ac39686bb0dce02fc0728d110a463542521c25104aa317a4e7c0c5207d1c1e6b38c5707e635aa189c9d10bea273a12ec3a9070d000634d825d0002021c383822306260a84361c1f904e90c4e111806f0002021c12e869706de0af484886c3070e0e3416980d103a207340e4823b1c66343469980350862385c29189f714860c4c82186b0a0cf1f4430946c384ba09dc00087071afe0a446d981e904464244185831b1a1a01946ab9067216e04ec37a86b70e32425437b86bb0d72020c04386c31c4a0134859803f1f9631f2859c697002e0eac2178e17075e0f746fd50958072015c10882fd19c101360f48083089e111c6fd8e17009a0ebc00b46c38616088c18d8d0d00ca355c83390b702761be435f86e92122097400082911b66020c34e848901ce1b0c1c7838903a238cc2be904f0ad602fc525826514151b0e1118d5720ce0c6c686830b00ca42dc09d86f50d6e1c3c07390bb1a66000484a870700de42cc6fd805b0df61b0c3b686590c8a0c0c34b81e103b215942b6856b031e06447168e3319c2135c0e88563090211f409b845d1c16385c01883b1217f08f485ec59d07c942ee0e4908b0712063c85cc38f03b142de07b80fd20da34ca859d08f07fa31f2848c707044601bc6bf8001212a095484842238e0e35fc6cc8247044642ca85acffb059142ce3838d7f1b32079c0338001010e425412e90b31b9a0a446d98083056242d485b838d061608bc39087e3210e1ba4069845d017d42de12e8001052236cc158808300ce07440e68e331a1a413c05f86e90d7e1c841889062a16b00046ab80df01ce31f4712804f1f9542ce3838d7f1b32079c000808704ba09dc34d82bd054209d4018906d1a66020485990af01ca355a859c001010e09d4013909508ba413c06981d11c6542be1558067017e417c374838f0d7e0e1c390830b045d1c1e000825d04ee0a5414b8db31b9a020c1548707036207440e68e331a1a355c827806501ca02fc37486bf0e4242bc6cc824b20be418c858c38f06160e1a857c7070362000412e82951b66020c14b8dcd05520744719904f039a34340328d5701ca02fc37486bf0df2072469980fd019a07c4856c23b21570c2c09d46cb8d961c72854c15519c1429e0dd813aa14b00f403c50a3873a0b2283fc7f10e391c1e000825d052e40fa000c70701920002383ccb91aae036403f90a31b661c1c00080cd03a207340e48e331a1a34cc0c980fd00ca413c833907f017e0ac46cc823b061604ec37a86f70d6e1aec387870303b6154c0bd400184ba355c65c8277071a0e24185838f0002063c0c9908b1a65000606c906700fe076438787110d6e1aec37a86dd012a00040028043007604ec6708c7d02aa3432383c69b04ba428c1528db31972355c06c906700fe4254013803103e241b46cc8d3300ce0ac40c9909b197209746ab803120da34cc0c990a31b661a6c15281f11b320ac4033803501b2419c03f869701a207440e684311c66343470b904f01fa148c38350a3997209748508d5701b2419c03f82770d2e0a3c13a8d7f006200d4022906d1a66064c04a86db0d6e1c04851838901a207440e684311c66343470b80fd0a4605ea851d06d1afe097413b838f197201146ab80d920ce01fc6998193012a1b7435d871103b1428634d82a3054e4276045909ca13f0a9c84ec1f304e9425612e80c507120b441d44a9b8d2e3ffc22484471c1637ec1f78e248eff1fc43b3470782f602fc38182678fe61b9a12ec26720f236cc0418d5720ce2a6c06280c903a207340e48e331a1a34cc827905301fa097406c80df01ce32e463e8e25009e02ac2198447089e385c6fd8523075e05ec20c87070f9a1dfa12ec0fd00ca020c34b907f017e097412f817917321c042a986b7211b1c3c0ed507f81fa019483f4a9b9aae2a6c846903ea0e341c43764a9ba0f236cc1c68a9b0636366415881eb00ce0c2c6ab9067212a)) (q (ReplayFast.packedGroup 6 0x1e5e3fc8796a39b0ba4322864d06760cbc80a8b6e8fd31fac3f44a9d8dda02fa42acd1f205233da174ca1105d20dbc1bb91d085d328443228659239a0ba4688919323b20c1440389e90ff20d74172875306a90ba68e6885505d22844322865923b20e3440387f90ea62a7408a8305239e27a254ec15119ca464c65d478d8ff21e32174d1cd05d20e3c1c488558d2e290434e81c903a2475c69642e9836a2844322865923b2201c3fc875305d20d841ae893913d204ac18242e9942221544e4835505d20b9454e51d98d2e290434e91d314ba1fdc2a891d78aa6292c8eac5150af5474e322864d202947368e691d1874a28828e7c35d05ca0d528e6cd1f2052191432c864d064227f4198901514b9472e2188dd4a39309d46ce51bd871e470c8de4a8f95060ddc54751c7a3862dfa8e2c06720c608bc8858d18a3870df41bb8b42a38316fc2e091bf8906181a8dec37b166146ee167860d0c0130862f78c20a37337542358de0a36f022413851b5874a46c60e4838ca35f079413951a5a0f23462830c3a5168540a60e3906093a3022434b89d093a7022434b803b007a327466689d1820a06940c549c985ce0df41aa49c186aa1d468148750905f11e4415c6190c0d200e40288030fed0c4e83c82bd0c8a1a5c32c86550c9a469400080b1055e46bc4e189c913a220bc415831313a617a42fc85c313aa3ffc3328673139a161c8d891b5236607248c99061064627041968305137d46d60ba9151228946ce68c85d31a4d46c634b89c91386421c34e86450cb2195c82090e300f60c0c0288055137e13841ae82e5138e12d47dd51af857a469405890870496094412b8d5b18b2014c03d9041818a41028d2c2bd234a40fa8d6c24b1b1946ae1258d149fa73f4c62851a98906469e2428500a34b0af4326865701a207340e8860b04ba468e2dc8500a34303f486d519f88f2034a8cec2a9055636028cdc3f71b5146661d88016a2cb11b42349164a32f094c6ad519581d644728c9c10520d9414606280c920a146468c891931906064464451938336064c65e5191998234440cb8c8ca31f0394646518d8c06182c306845d0e7d462e6a481b51a0145368a68ce5036633a28b9c1b11a7a06cc0da8d1920c233ca2fec0670dd61c8c05f85fd046d099e05f82670e591cae3f8872aa29745cc8a58c96a31311bc235846508ba01ac8a98ca72267013c53b46bf8d2e36947ff8da28d6f019c15780bf0dd21afc39086e50d6e1cec884913320c5461e045827104ea09dc0f290aea30b1a5c21691530866460e01d8096a30307ac2d28236a2ff019c83182350b4a368a8bec0bf22f7434483151798fc61c828bbc13b19e5274e32a864d062627442df85c50bd2274a8bac245049a315a8b9c28504fa35728b8c71322df1f8c36a516d8d2e31ac7ff8c68a14b019c12690a4a1f301f404080831a2a36040e490f8a2b7456c8b5c065027945a62e98d8ca2cf1a5c235846f22cb36347ff8d8aa2b703dc07e915aa2c717a41675161900a1d428afc5a51c1145761dc845aa2b741b468a515981a20e328abc1d10a0145561888b68a2a71a5c0468fff085a32942238e00a2a303940708c54a29f2f7c2f78be0a29b06d40dd8d10a29709e464851499b1a16946fe51478fe61b728a2d05d0595450e1fb8d90a2831a5c68a8d270b4a3ffc6924fbb8c821a647dd87dca27f44ec359513d8cca1fdc89dc6991f76200a89ccfab0f5d44de70084f31c3941ee320907b0f5d44d67f885948ff71fec34c513386160e1c1c785ef059d44c6077912f80b2029a896d093223944ae041806703d64424135871f22531fcc396512788ea034a868d0d10e4144960339108a2470f3c7f951218366064c05f8097223f1b943f886daa23b021c02780a6a23717a45d449b98d2e302c5d581731371424e34e9092a2331a7402780510359445e6d483f502b236aa83ac47320e94456235846f1bf9444e35f91118dd202fa887c7e30ed5443603380691b15442e0f28274a21307ac11850fda1fa073481f510781ce34fa882c4f31b76440e2d290faa0eb021c34b9074a20343fc11750cda19a1c8a87fc72301fa433287ec0b104bb1964326832304b943ee1d883e4a1f31fd487bc03104e943d634b846b08de43ce6de8fff1b7543c62e983b10a46107a830c08920c143be01d90ab81ae1aea84acfff1c0902c605890a120f2000484a90ab192d436e0329090a18f03dc07e906d1a3142ae6cd80db00fe0abc1d4838707120c6c0d881d1039233cc6d690ab1a31425600080b121421a7404182b5218e0ea41c3838906160c6c0d881d1039206ac84a827d21b611c406d827d21de33a4672839d21e1436e6a88d2d21b643c60c98942a1df019415a808321db02fc37486bf0df243ae0328142a1d334947ff8d26a12b32346428cb11912039484a50e780ca038412b80bf0dca1ba435b86bf0da21be4872c079000a04ea871c0531fb54316074846521891cfe39f80bea18f000405890c71931438607e9090a1bf023423980d2a18f0ad404183a91a7e0e1c1c480d9063606c40e881c919ea371c8558d1a816302c400089cf207e06c40e881cd03920ea41c3830b218d436686980bea1971f8c37c4be197ca17d45f050c7a196021c36181f100b201bc32b864d047a431c86c85b50a014376072839d20bd436e1ce8d50a1b3) (q (ReplayFast.packedGroup 6 0xadc660921d0db21e8c3929063045e43968858dac8db3018c36c86fd21c933068ae91e5056e089c0d8806301be035c64689d123fa330469e80f9219a418a90ed15d23ca0adc11381b101a2018c90e87cd0dd61c8c1178235001a167405f860b245b11c4827521d844e488a908d0d10469479611381c90362018c4e98d4101be01e436887f10dea050a8aec1692186072412491e52422358c8ae8ddca42303148f282df0492487411381692186072c0d880d100c64844915d20b0f9a488a914cd550c36355a913c69706ee2ca2912cd491ffe351a911c6fb0362018c0a15211a42247ac6d692251b6148466bb8d7b0d5a186c6bf51e5849248740e580d1071e479490892231aba35dc8db82d30c0e1ab46bf5223839647ac6d68db12446489630d9220a44747ac068860724431ab46d9521f9a7a47ac69b521d818a037c06b80e31a6e35546468d4d052e484e31282dca423089c0b490c3039606c4068806324161f3437d8715045235446aa86ad23f2355a114c1b10192018c34b8228a3cb089c0b490c3039607240d880d10192018c34b8d411ac6037c8f58d9d24161f3437d8715045304ec0ec80f72421089e0b490c3039607240d880d10192018c34b8227062e484c6a08ddb049a0924114822b01be36dc6b18ddd23d63674041915d071e47943038de108e2174c05f8dd50dd23ffc21887e31ba60eac3b583e4a3cb186c3128de11bae11c484bc56b017e425c0f0515da3d6367406880c501921a7434b869b05be2f0430d86251bc2174c6ea88c9885a45742184227839240a40318ce919ee037c15b8227074e42e41268399202a0df44645015a05233a40e48cf70732072c6839215036202fc37287f10e760b3c30691e4882334148308d0c844f40a480a8c850076072c6839215039233dc15b8ce901be06c40319219017e1b9c3f986b90dca1fc438786d10db605a486180c501921a5c03c82270822062c0c781d9012a0e3c90dc27705b110468148ce901a2032434b803301ee0414218801719763404208819b012d405681481cb1a0e48540e48cf7056e33a406f81b100c6486405f86e50fe21c3c36889d1197600f403c824919da40547d65219810601fc6799217a3fa321290ac69708d211b46808fff19fd484e0e480c900c61a5c18b89d31a82037c03c86d10da61fc43f986e50dea1b7490680b905560ac46db8d9d236e47f413a8277193a00c404a9211831e062a906c1c90362018c9068ccd01f204f2907c469017d48360e48d4101be072c6ed81b101a20324031869713a2041464e818b00fe063c05f846908c611b48c28dd4a17336dc18b8cf4a02b063c81481b119da33a485c9014a4170ac40f580830dd61c8c05f82370b3a17dc305904f1c65482607e81bb01060d3c18b920782f2477c8658704a40b46f45bf47338f461cca84ec61b0c0535866b0909d1b35480e9018d32a3d707cc8f55203869e36ca900c1f3054547fe3b08770a3fb021c1488270a3f711748b38d9923f3186c30351f7a23e02fa8fac7f30dce02fa8f9c0df1a7147c607d80f91a2a40a467751ef9b360d3c6db51ed81161b0a8f5c08b051e09ca8b8d17103b1470632a864d238133261a78178998700ec01e8cc319063eb466451e9818a0b628f3d16f0dbd477e07e813aa3b70d3c13451d9a3b202fa0c4c0890d3a1a5c16c80c501da06243fa8105035d474e044869d0d2e007402e805923b5473634d82750549430e47782e9207701cc81486590c9a05748c983209fbb201c3a9c7f90ea51a3603180df036a076409d851ba1961c4a174c68d0a3632f447782e91a36430c0a88d1b0cb2193432b815b23560ea419084fd016216e481d468d8a3632f43468bd580d601447ee468d91de0ba4326865718a21a345ea8383210e09541278d131a2a34c40f8831b047a16d469281650a021a5c28a856308ee44be1fb8d2897ab0e943464b9f8cb2193418f468d8d1a23bc1748b9f0712033406281cd05be1964326832304aa344c69881f10c4a08f469485b523bd2e7e28d8cbd11de1964326815706411a366958bd51a3e2e7c34682de97ab193432b8389039a47325cfcd2b0d3a03d46948d110b0215b45cf837717a930ce6898bc181da0a5c16c468d880234c43128d288a370454174869d0d1a0cd419c8c33035244bc1d48be71336146c08e8bc0a25f0454174868d067230cc17e8d130a2e44ba7d6c0871f5944be34e81a9123e26ec8c88fad81da0a5c8974c33822a1a74322864d0cae13743488bff023a06a44dd468d822a196432283050d3a195c8e98b1f0d1a1374695850915ed1a368e98b1f0ce61a5c5818c3311de1964326850323ce0544190836f0fee3eb434651e78aa6145458546c58e66005c3d186c4a3cb40a406881cb0c0e341c8f1c6ad1a19478669491df87ee34928eec01d009e476e0d7818aa3b31f3437548ef91de46f48e391d786de0e92830c61d0c0d405634e80c523b60b62477d01511de22fc17486450cb2193432b9061157a0c0c1829193208a34541278c51071a056c0aa91cd83a213ea830c8ef05d20ce48e98b6ea02b23bc8e6906091df47348ec83871a3e23bc32286970cb240548eb8304a3b347641d2904b071a07240e68ce50622411468a51db852e06ba8ecc6450cb20c0c80a51d7824604ac0c5501585d2191432683330656405458f51d1900e) (ReplayFast.packedGroup 6 0x6c406880c501921a7434b869b0e0e2f042fe8d1b21861b6468991eb05be34c4312861b1a6623248d946d981be08940d880d100c609240f388630db20ae43d18d330e4a478a2fec1b117821c1c06f80630102477c37a86fb0fe21f3436886eb0e4617f464c83790076092403c4bc181be093415588628bfb018c0d891df0df61f3439186f50fe21b4436d870701be03445e085fd10c601e415c8007007e30cc8f1c2332347167430545fd81be0314031824905b20b7c13b91a30bfa0ae4619861b1b6247ac6bd51a3810203240f2800704ea325c8a1c193012917f604081b10e46034411b859d0c1617f4619cdb323d635fa5e0c0630362477c37d87cd0e621c8c375808101be034406281eb056202fc11b859d05b2182c13b826b04d2482c2fb834f03a23782383c0df0362031403187070102477c37a86fb0fe21f3436886eb0e461cc44e9824d04920de48fe82d905be2f0413b8d5d1af607ac158861b04d602fc11b85f71afd0de60d880d11ac207ac15880bf046e43d42ce860b1b9908a61c782250d3a06ac114870701021a7411281ab00c606c438391df0dea1fc436886fb0f9a1c8c4e98249049a1be43f1870501fa063c1bc817b02f2148c6198d611b8e096c0e891ee986747f45e08d771aba07449048d6293a7037c0d880d100c6218c03c82ab05620ae4003803f1ac208cc8fe859d0c1636ca383c0df044a06c4383886305560ac468d91fd1a311c1e112824d0492274a1bcc1b100c60de43e686fb02850de634e82250356063c06f81390362018c36b870700f2093412489d306f203f490349d39866346a383c7230dd61a7411281ab01be06c406880c900c61a5c02087071ffe10b483a8449014a37946f5827108c2368415880be8e0f00fc0038d6d13a6093438349d381be06c4068806310c608cc15b82b90b3a3754305822286f31a7411281ab00c601cc03c824d04920de46b68707978236f21bcc0d101921a5c7ff842d08921c1c0528bc104e209748f742298d3a08940d5818f01be04e40d880630d2e345404080fd23be1bec37c87cd0fc61bac382817902f608a46c68fff20ea450c6c54229810206c432c864d0a4636540e883271b0a46f41b98415017d08960d880d101921a5c0e481cb044a478c1bc822923e636146ca8d39247a48dc6c091b704ea09dc0188035031610c40c78d8d010a274c1cc8d83244647f43e68c950dc202524e9d23d23e60764346871523e21f3466286e113a2025464a4229839640a406891ed045241a490689d2a0d31a5c3268657010602148348da493a747b40e581c9205206c403189d31b3a34f406f924523da034432686570576468c6d949d3a46a0de48f181c90362018c90e800513a604ec15990d8a43b48d41bc91e3039206c406880cd0192018c34b921d031600c401980f7086204ec37d87cd0dd61db405f82b3056a08f46ea8de10b3a16e4923d0fb1ba548d603980df22a2035c91a8d3ea43b01cc923921d0392491c92481b100c6491692280bea4930acc1548db6a48f072c0e4902903620344031864d0cae491c91a9245017e0acc15a8de12347468c305524586f2478c0d88063248a1ba291ac1692186034406f80e31a9a323483a92351a91491e0c781c9248e09dc1d28188a48f035c1bc91e30362018c04a86df248b1f8c37c8142845347b41bc91e3039607240d880631bb635446d680df01060acc92280bf0dca1ba43f887e30e1e1be41cb8228a48b072c06880c90d2e4904921ce131ffe10c470283b907e637ca1bcd1e3039607241bc830f1bb54906068846708d63814719923f8b72182a85ec5d31c250de611281c90362034406480630d2e42f48f98d851a72459491e92371b0246dc13a8277006200d40f9818b0862356c0c78d8d010a0de43f986dd012a32548fe8d8307320ab4129905e86f31b9c38880bf06f2076291bc22522ca07246c291f302d2430c0d880d100c6020c15980bf0dd21f8c3b592371b1a174c6cc860b0b3a43ec6c585af1b2d48f601d803d192a27446625237844a034406486971ffe10c46c583b907e636228b2c69722c942f606890bd241b11c4236904f23cb479430550bda3da478c0e490bd0ece1dac3b687f10fc61f3436d86e90df648dc6ce920d056a378491dc2271bb948e615d8db2a46f0c3c8f152358ba641846ab523387320b3a90cc30f1ba942f618591e30392018c90c830f217948c606880c900e61a5c6b68fff08620ee438350bd81a2033406486971baa3ffc2188dd3006a0eac85e8242a43347b48f181692186072490c85d3245f0c3c6ce521986164862915c30f1bc1486606680630482167487d91e51c1616d471b51e58b72089c70451e3a052072c68381c919ee089467791e3044e342a660c38f05bd089e06885b10c1508960e581c9205206c40688063044e33046748cf71a0e037c15b9215044a486405f86e90fc61c8480a824919da47ac67981eb046e167430591e2a02b0324831822f221633ca112d0290392330467b82b719d2037c11386590c9a08941938063074e33d41268399114e4052660c0731982479490ec0df22a234fa8f2ccc1044e05a486181cb0362034403191e5049a09249158d60a3cb089c0d891e5056e218a8aec0c920c608bc8858d3c90c7018c36c87a30e4a08bc008800710c5330611381cb03620324031915d23ca)))) (q (q (ReplayFast.packedGroup 6 0x34341128ce503a233dc1248ced23d633cc1a786970bee174c2f48bab1a0218947ff8d0507ee33fa370c0d123f117de34b86550c9a34342e185d31ffe3402208c229039e074467b8ce9072e08a40e78cef0bda0894672808103a233dc15b8ce901be19643268327036203440318697082208c42ce85f70c1633d468685a519fe3ffc680846b017e1b9437387f10fe61b6c39686e119e60d3c2e9826e8bef17b41128ce5010233a406f8cf70362018c15e83a7238e488c68685f7229d17b606481e503d609d4679441180c608a40e781d119ee08946728cef19d2037c2088081056e1964326832703620344392871d0f461fc4376873b0dc642e41d382cf238e18342f686071a191b8e0e7822919d2037c1128ce5010233bc0e88cf7056e06c403187250f461bb405f87210fc61cbc37180d10d2e195432686e119e607ac1a7826f0bf2343430586070c3618742e08d051ffe117c68046e1844a073c672808119d2037c064827123fa09dc4648c848823020415b81b101a2032434b90150e4a1c7439087a30fe21f8c376873b0eb602fc1c0834f19e609d4138803504ee10c41648d0119ea11ac22f8410845306c403182290dc247ec43782b7062e093c91a924b01ae456c8ae8c8d0e4247f43f18d3d0eb64822925c317049e0adc0d88862a48b1a5c235846f2449456e91a836f074e456a91bc27704e143fe87f8234a46b08946884a298c3634c2437c6e1049e08944378d1f0dc204e432c864d1451489e2e98d9ca29f0ae403180e1017e1b9437487f10fc61cec39082cf046218342f3859d229d488e15580d10c16181c2ce860d046243fe7fd82ce90df08a490e8d510dc208940688d11049e21bc87f82ab05620ae469f8d3d1aae41e41698606a1ff0894688831121fd482e13a8d3ca3f708a411291fb243a482c688521d83a23502905c6e1049e04e411491fb1aa20e3c37086590c9a21bc514c327062228a2880c7f90fbf1f7c3204a29a39206c4031910101a2032434e86970d360aac15882b91b6e36746f0827523fa181c01a8c9d0c3a10c46eb84571baa10dc4f9486f81fa1b8411480d100c61a7434b869b070e0c2c4378d490a4643fc15582b1057234fc69e8d5723fa181c646861d1a9a115c21b8a28a1ff018c0d890ff22b921be0d880d101921a5c218803504ea051469e86fb056221bc83151fb871e1b8411482251a22456e0408317056e06c4062806323be1bec3e687230e62457412682491a7e487c16c914183d60d3c87cc27704d1331631282de96bb1f8c4e9c6f923bd1b861148d3886f30dec91342bf8d2e2cec1be8b7684bb1ab46c24229844a06c406880c900c61a7434b80df04520afc0e883791a2a36548b2825d0db236643708d8104ea47f48f58035192a06ac6ad8431032609546c6852312651b8687c82b5017e1ba43f186f922b51b6606886070c36365a12ec2bf027209722f5c27720a10de618880df044a06c45e083790db2346c68991eb1a320ac4127886286f306c45e080df00c6020407e91df0d1a1bd437d81930fe21f3436886eb0e4617f42f583788bfb018c124803f00f117ae06f81b10bd632448f5824f192e0ac443145eb849e274a15fc229044a0afc2f58d1f01fa1a340c791828bd706c415f86e1178208a406f80c900c60adc43182490bd609c45ae80fd23be1a3437c818f03261f8c2fe875b074e0e041a78c971f5a35725aec225019209c485b81b1018a018c8618d1b1a62346416e81eb0c4a186c6948d3308ca174c05f91410dd245e411b45eb8dc206c415f80df056e218c1248bc10272196432683270452089406886970caa17ac8618d1b1a2647ac68c85fd05a6181c69991b30ba63ffc8a085c30bd22daa2f5c1b101be0adc431824901a2018c34b808101fa477c34686fb0df21f343f185fd0dd61d6c1d382d3017e0e04303834f02e630cc5ad85eb16b91b8615f82250452037c0d880631a2a361407e91df0dc21a3437c8c95031e06443f18cc50eb641448fd8d81056648261a78380857f0c4415f51fb84ee018c8fe82951b06356c1568253007e0b2403c91f1a2de1cf2370c2251a2a020411480df03620324031819303b21c1c38a834f0f9a3604370827104ee00ec04a470781fa02048f1817884530e3c114830b070e1c1c18b91f12305472606481e503d647228c1c139044a074c9048dd7230637441f983ff23f548261fb9207880247ee6e984e71bb1460e1128d1f01fa020406f81b101a20314031813d0dea1fc436d870f23f6076c2b284ab0866113c8c18c9ca3f7031406481910326333464e805723e7113c05451f1844a0c2c1c383171a3e03f406f81b100c6063c8f881db20fb41f438951f18d3a08940d5830b070e0c5c09c81d301a203142b291f11bb2139c6e983f307ee37446eb844f095547c62b280d1018a15b46eb83ff0956113c6e851e3a0fa1c12383c38f04520c2c1c382bf861e3612114c38f01be04e411281b100c608a42fe8d150102477c37a86fb0fe21f3436d86d10dd61c1c05f82bf1ab6450e01f825500f10afe06f80c50192018c15f8079007200ec64a8fad014e360c14a919c857f089468a8081071e037c06282bf1b063eb416c8c9504ee232601d91428e0f034434b86590caa19348b391651b32365430581d1064e36149138399237a10546c18d8d23f63ffc2e045fd844a) (q (ReplayFast.packedGroup 6 0x401c10d46d9844a01d48f690b70362018c11382290db2104482dd249055a3672827c0bf228a1b943f8873b2466367413c8d628db3195c03a80d10c1616e43268551039a14022f6d1ed1b620aa4208c0bf0dca1fc439d839d059d08a603990c880eb08940d880d10192018c34e84110bda073403a86070c1a413c1148d151a7236146ca91650102037c36c83a71b060e6439f82771b2e09c430c8d810afa36441a7856b16f11b6611486d900e908a682780d100ea182c2ce8411044a0324031822920b634b46a8808101be485c87292251b8e0e6491181e503d647ea912c0d10c0e182c34b86550c9a1b8430e85c11c3a3ffc22f8e12a42f416c03a8411049a371c90ac6e11c6143960d880bf0dd21f8c39080c90eb6442487251fb84ea36b282dd04f01a201d4305859d044a06c406480630d2e485c82d8d1101be43a48fd8275006a0794218875b010a349a8fdd0b71a3207ac3ad50e98d2e11a423690e8a0b7485c82780d100ea182c2ce86070362018c34b808120b647ec905875b08d211b4912520b81c2038c69f861d1a9947ee06481e503d6482a842d0850dc9416e06f8081242e08a482780d100ea182c2ce86070362018c82d81e70eb6118c92686e10c3a388282dc0df0102485c114904f01a201d4303860d082206c403191fb249a485405f839920b60b3a926c0d10c160324234846d24960e6491181e503d609d435f524b9b9616bc6dd5217845209341249215844a01d492185e501a2181c90a9216a487346c91ac6e11a61485e9148d3ea42b034403a86070c1610448fd8dcb0b5e18646dd83f71b8147ee06886070c161a7434b86550c9a1b8430e85c11af615f47108fff23d615ac70a8db10a46453e1a78b928453413c06880750c1616742f681cd082208a40d8806310aa35048e48ddb0102037c8ad875b049a453a8adc69708d211b46ea8fff1ba5413e03a85ed039a413c15b82ab229f36dc84ac6e11bb9413e03a85ed039a361415686d91b0523260c9856b126901d62f681cd00ea21be43782b905763612437cd99056e378203ac86f0bda073420882250362032403180751b3234cc6ab8de11c66413c04080bf0dca1fc436888c91b6609d40f985fd1afd23261128d33010206c4031904f017e1b9c3f9872d0e06034406280c90d2e0d3c0f5826904ee414c0be85231c2e3ffc2188e0b077209761f98dfa80eb21bc2f681cd0822089434b80751b2a376c696825d1b5a0d3c464846b08de358684a8e12919309746d681eb044a34b404081b101a203240318697017e1b9c3f9872d04de174c921425d844a34b404081b101a2033406480630d2e09d401a81e503e610c46bb8e13049211ac3ad859d0b4a0fb4702407590de17b40e688c900ea453c12e91fb22b609341248d60a3f7073435691c8a2b711c40d88063010202fc37287f10e7607343ad86ad019236746db827104ee17bc165514f8bda073411286ad1a3d01d62f681cd11920e9c23882250362020c03a8d151a3e344468d81eb049a0e648a748c988e221bc11280d101921a5c46490c31a2a456c8d98fff086234948fcc3b9230b0fcc691515b844a06c406880cd0192018c13a91fd23d600d40f28c891a2601fc124875b0b3a16941f68d24919311c443781b100c6020405f86e50fe21b4403a88c91a7217f490f48c988e221bc0d88063010202fc03a86e50fe21b6c2f681cd0d5a02040648d9d04e247f413b88c9193940563568d9c80eb11c443781b100c6020405f86e90fc61c8437387f30ef61b943f886db0bda073406880c90d2e40547ff842d086210cc8ad83b9091241d48fc91fb00ea32940c99184a3f702046c48c950082064c04b40758102018c2d2910900ea0fcc8908ca0a3f3351c8aec3f31a89456e2f68697039a11c40d88063010202fc37387f30ef640547ff86ad1bae41ae1fb8dd2a02b020423886970d5a30f46ea85230ba62e6420f871d86920d44353871c862b0c547dd46e38d2e1b8c6a04c318ba62e62437c5ed039a1044112869701be038406b80e31a2235046a88d571a7e32346a691fd20ea34f4371cd49069e174c2918b988bdb10441148225036203240318ce519de341c04085ed242a1b8c6798275006a07cc676824910de343415c8c310eb6038406b921719e930c606880cd0b3a16941f68cfe90df08a41128ce50822341c06480d10d2e1b8c6798275006a10c4680852319de07cc6768249242a17b404081b100c61a7430586070b3a21bc3ad82ab19ea18746748d050afa15ac51e475ba0d608c2371c2290822341c90a8cef0bda089467280810362034403182b10dc6343430586070b3a1d6c11887250f461bb405f886f81c2038c67a861d1a091d6e1268cf50dc2342a371c22919de0ac42088d07242a08946728081186206c403186970dc6340429185d317321a9c1a4835119d2037c05f86e70fe61dec20f871d87660ed47dd46e381a2032434b8fff086233fc2fbc3b907e633ea208c229044a196432681d1039e0c9c67b8ce519de1044126824919ea33b468591eb19e60d3c3708d0d0bee08ac2fa8b308bef08a40e78cef0822093467a8d0b0dc2089467281d119ee092467691eb19e60d3c2f68081056e33a406f81b100c617dc68686970caa19341378ba90e5a170c3f98fff0dce340423580be8bef073c1148cef0822093467a8d0b0dc2) (ReplayFast.packedGroup 6 0x330c1a78cfb02fe493c0088ca104d209dc05383f71959330e660807523da466a2f5c18f044a01d48f690b7247606c4031822722ba02fc37387f30e5a08a415e817319f6493c8f98007007e330c6ae8c910bd609a28f9c07523da089485b822722ba48ec0d88063017e1b9c3f9872d02e61ba43f18cfb249e05c40c786f923e6073c931926524cf04f467452658322497c65d5263844a01d48f690b70362497c930ccf3190a33b482890f983d243e292fc0630279493e0c98d3d1a6e07a41408268a3e7089c91d822500ea47b485b81b100c6457405f8cc102e633ec0b8818f0dce1fcc39686b906de034406680c90d3a191434b869b0cae074c8f981910326497c0818ca102ae493c93084db07aa10c401b845703ca414400b8277076209a46d252618206191432c8303026d497e67086ad19b9493e06880c501921a5c21680a9194e148c6584ca180be015c1f98ca0a3e701d48f6822706de034406486971aae34f46a883f30dc635141dc843099f701d41b780cd0cb219340f8823b029a0c82660c22500ea47b485b923b0362018c113915d017e1ba43f186f90dca1fc43878cfb24b633046d98d3d249e494403a91ed031e0644663805723e63552660c22719f6496c112807523da42dc91d81b100c6457405f86e70fe61cb41a78cc104d209dc92f4cc1844e33ec92d834f044a01d48f690b7247606c4031915d017e1bac3e6875d07c608a406280cd03ca47b48ae86550c9a08f411d85bd061618946608380a4bf089c67d925b069e089403a91ed216e48ec0d8806322ba02fc37587cd0eba0f8c11480c5019a195432682dd24be18942de525f84820b64185838f070149760f781ed1f75496e03a91ed044a49668619257a36634ca92ac5d3083d47ce06280c923e5494e3568e16a4a348e4926c22500ea47b468c81b100c64932927c07523da34f41128d190362018c64b81930d5a36b4926c1cf19e6477c383837103b148e63568daca2bb0acc91c4cfb80ea47b406880c90d2e10b42219075086633ec6aac3f31b4133ee1138cfb07e61ab46fd4cfba2ba0acc91d822500ea47b485b806319f6073c6968df3249a32c267dc2b32476089403a91ed216e018c6aa8cfb190a3394926c04122413556112807523da42dc91d81b100c60acc05f86e90fc61be46aa9184a477089c1f1807523da08940d8806308de11b423091151a6636cc0008e331c4a41d46f081cf19720d3c6ab8d0d03261c1a912c0fd0279485e2188da4844f08a406886070c3a01d4113920d87ee3882803d21d1aa108a603a8229200e36dc90680b0a00f01d4114900721ea3734906c2271b95472e1b68fbaa1af0acc1a78013002a05fc20b826ea00f089403a91ed216e08a46cd82b30362018c05f8dcb0dd21f8c37c82250452346c03a81b100c6089c6e686ad1b8e073c67a8d5581fa0c3c09d49d38d5a371a114c9d300ea089c1148d5493a708a403a80b11a82401c03a91ed016208a41128d571a2234f41d3834f16fe174c4e9500780ea08a405883951a81274e06880c90d2e35247ff84311a8e0ee48ae46a79ffe384a1a8c6a706a23eea2f8c30b21b5104603a91ed1b3a089485b80d10192018c34b803f03d2005c13583ab0ba6472a114c39d045201d4068860701620e9c20889d323da416c11290b70362018c34b869b200e17c46998db324061b645bb8b7f0546095c82f9057082a389483a8e168be3089403a91ed216e06c403185f0a00f089403a91ed216e06c40318de10be317c412b905e93a7034430382c50586274c86b8de093a70b0c1628a0305860b140688607044a01d48f690d72405104603a80d10452181c05883a723da089434b8411073a2f3c5c08be504c236cc68c8d9d0d5a05dc0b9837d1b5a073c3468cf2882301d48f680d10452181c058905b074e08940d88063073a42dc39f8b8117ca17e49018de08453089403a91ed216e06c406680630d3618342088229016218ac31483a720b6401c13b82a1054607c483a823d047616d41859115017e1cfc37483990fc6347c4e99082a22b445470584671c2d420e6ed81cf19ed401e306822500ea47b485b81b100c61a7436a90072106073c04781ab241a09f490b918319ed485e1cc86d9151e1cfc2fc8d32a41b08940e7807523da06c40318d191b3a33cc0c9839901fa1c1c1be868c8dab018c01f825300f21b543f1873d059648cc13c8d9ca10701d48f68225036203140319007039e48346768d631a2632448418d5d069e1c1a906c075019a1964326916583e24326190823aa00f401c6bb45ed8dca02fa114c075044e01cc864822922ca09f434d8075044e18bc068860b0b72183411291ed216e06c40318e090bda32d423390751c2947ee83a8dd4a2cb01d411390e5a3da36c2114c075044e47b46d8869b00ea089c31791ed22ca0a8c83a80d10c1616e4208860d044a42dc0d88063055208a40e890e523f60e646928d2708ce1cfa114c07501a2182c2dc8227044a47b485b81b100c608a47028e1308ce45128fdc2a90d3601d4113862f23da459415190750c1a089485b81b100c61a5c1d390e507320d3c39f8b7716fe105470a516580ea089c8f6822506260e9c8728d310db236c2872d23b00e91b661cc834f14f9104603a80d1241a1834112807523da42dc0d880630db202c482d82570821401e322865903e2))) (q (ReplayFast.packedGroup 6 0x63c920924d249e374c6a08fff0322064c6ea8ccd193a174c02b841d086602a2927c697069e33745cc8fff217b1ab485e524d9aae3784829834f04ee05fc0088268a483331c6ce523b8d5a384a918c34f0ba6148c292826d04de310c354836d24b948be68385231a01335e71985230bed330670586ad1c0901360b780750362034434b8cc103a2073c026905119ae42ec65d8fff247e1c1e8dc834f0e0e478e686846b1a011c1e03187069977073c0e8816f044a01d48f690b70362018c67f8cbb01fa478a85dd1ed1b4648fc8785051a0a20acc15a8dd3247e3782828d1ed1b3a368c91f915c99af013466081cf03a205bc112807523da42dc0d880d100c61a5c05f86e70fe61c0c3968cbb1ffe48fc6648cd702f2004407e826f2176343266bccc1009a332437487e30df207442a881b102ee0d3c9284cc98dd21f8c37c86e50fe21c3c0e8807523da36749268d3c997733fc6d18dd301fa3322026ccc1039e32ec2f5804d248a355a026c07523da05bc87880bd02e205cc0c78229044a42dc0d880d1018a018c0c88193009a119423591531a02335c6538fad20a235b413b81e904d21cbc8f2c7e30df2497a026c193017a05c40b985f720a632e422f8415081609dc14b8e25171209b46bf804d0e5e43e63f186bca1e31afc2358db2997733040e8807523da17ac65d8d55a2ba498a65dccc103a2073c2f58173031e05bc114822500ea47b485b81b1018a03240318697017e1b9c37487f30fc61c0c396877b0df2334466e8fff1976355c90e8d4921ae174c20d826d0866024c13b80ad191932ee0b88173031e073c114822500ea47b485b81b10322064c92f8cbb190a3eb49304cdd831e351c0c8819319aa32947d6905121f235aa668c22500ea47b485b81b100c602fc37487e30df233cc91791de998305bc114822500ea47b485b81b100c6089c8268cc103a617ac00082b5017e1b9437487f10fc61c3c37c8cd119ba341c8588d5099bb01d48f6816f044e089466081d30bd6000415a8229209a42dc0d886970a4633747ff90591a0133760b7822500ea47b485b81b120b233fa668c22500ea47b485b822902de41340d88063044e33040e985eb00020ad405f86e70fe61cb434b818f02e6334466e8e0499a305cc0c7822500ea47b485b822902de41340d88063044e33040e985eb00020ad405f86e90fc61be437387f30e5a1a5c2918d551ffe35240c8819319ae329c7d68cd120a135560b881b124be33fa660c075045205bc82691ed044e089485b81b100c61a5c0e68411069e0acc05f8d550dce1fcc381872d0bd605e4008826f198238147198fff217933060b78cc0a09b034434b8e19245a381492086a69c33181c91f861d1c0a118c7004d55831e01d48f6816f044e073420882b3069e089485b81b100c61a5c05f86e70fe61cb42f58d551c0a38cc66ecd511ffe06440c98e1319ba32c42e9905104ee09b26aac4111983148c35685f78d2e41322f5c16f00ea03448f244118d2e374c6ed8fff0a463752113c6bf0a4636b20b7ccc10bd6089c03a91ed0d2e05bc2088b990bee07446ce8de1249e174c6ea45f7a1e248e2208c16f21e217ac0d88063082217dc0e8870719ed17de878923b044e089403a91ed216e06c403185f71aaa02fa2fbc4111c3203f42fb4411a1e2089c0b8841103a23554918416f82de43c42f5923b044e089403a91ed216e06c4031926924d602fc9329238a4d743c42f58229044a01d48f690b70362034406286e50dce1fc43f9870f0e0605ec07e8cf719d2074468381db0aca15ac68284af0c4a342a934c16f21e217ac91d8227044a01d48f690b70362018c0bb8e19017e3554932c1d124c7367415a8de09aab01d48f6822501a2032434b81d300020ad46d685231b4a10c41dc8d549c3317ac0d886e90fc61be470c855103a2494692f90829c331ba43f186f90dca1fc438790f1044a06c403181d31c3217dc858c1d92162477a2fbd0f101a2032434b8d070a4634042fb8430a1e317ac91d8227044a01d48f690b70362018c09c81cd210636746f082b5017e1b9c3f9877b249e43c46ea524f8bd60344064869708620fcc1dc8dd082df05bc20881d10822073491cc3e3219d48c620881cd045201d40c7923b044a47b485b81b100c602fc37286e90fe21f8c36886f91c32450e0c9925f228547ce12a886ca287018c6428fad228633b270cc1b100c6499a208c18f0bd648ec1138229044a01d48f690b70362018c6ce8de11a820ad40c88193017e333464e86e71f5a41443f98d6304ee1ae439684108bd717ac6604cd184ee334267dc0d1018a032434e86970d36029c056802100b610c42284cd1844a01d48f690b704d209b40f48d7f0ba648c2663d2391b653306113822501a2032434b925b23f210c22f5c22500ea47b485b923b0362018c113915d017e1ba43f186f90dca1fc438785eb198236cc9288d3c998317ac660822500ea47b485b923b0362018c113915d017e1b9c3f98703069e05e407e83f907ee3864682815701f6336a650c433085917ae112807523da42dc91d81b100c6089c8ae80bf0dce1fcc3968703018a03240c785eb19424644661834f07e605fc00880fb04d2334413b805b014d330e69e8191198d32862f5818f1982089403a91ed216e48ec0d88063044e457405f86e70fe61cb438180c50192) (q (ReplayFast.packedGroup 6 0x89c69b816f0d7d089e6d2808b0d8609d403a81e503e633220bbc17502e605dc11386dd1a0e01341318ddb071a0e24185838f0d1a3542863c607139f18341674263869e098c6d68027004609d236ec6dd08f2013434b8607139e02342168431094e401e01480d28dbb1a6c4e7808d0d2e11fc216869d08620ee422d8021005200d469b8fff0dba148c02680d3013a03b410e8cc3215e0fdc6b88dd7200e3702857c4111ad636ec803c2790625330e8cd86be939f1b74291822702ee05cc026922f1baa0e341c4830b071e1a346a4482f8552439a36ec5230d2e0d3c6618027004600a40678275242d089e0bb817302ea0134031806d044e098c6ed838d07120c2c18d838f1b2a093c36e84790c0e182c306861d0b3a273c6e346dd849e01341c6830b0712018c70e80e3105e1b74709482f9c3a020422f882f1b5a0ac48be482f9c3a117c204808102d21a7434d91871b8e47f46588457035610dc49742638102013434d834f1b5a022c36182711a6e09d46ca8e1303ca07cc15b8d77049200fc1318e1d08f2401a131c06301c6117c3ad80bf0b3a1b9c30587f309061ae48cc8e04844f01b402686970a46330c1318411044e460c4178fff1c29273e07082ab21fd089e0368cc304c6104402683890a4605d404082270d7a1b76046847f01a6181c16b89ce8d7b383c2319142844f098c0368cc30a4605cc0ba90af044e118c69b8e0e84c701b4661852302ee05cc0ba8081009a018c34b83e308da431c8b2848908f2460c2f58dd501ae00ec046842d086210cc1d580970dbe1b743f187f30d7a1b9c00b8263017d460e23c86550c9a20bc1c6860b063617028b2c17502e6148c0368cc307c611b4863869b010205d4291846d2286023434b847f085a1a7421883b908b601b402680d301da0fdc4e78dd6a28701340318dd51c1e038c1c6830b06363634158907183d6093c83880bea18f01b40268697215e11e465d8da5011a10b430390b1894e034a857c06d009a1a7434b869b215e023423f842d1a6e10c46ce83b908b6034c07689cea15f02040b4804d0d3a1a6c6d28dd51c1e022c36182710712038c13a8d8d04ee079412790af1b7a47f416981ab08ae24ec2be8935092a24ba661c52302ea0204026869b069e330c113808b0d8609c413a81e503e634dc6fe8cc908ea401e30380d30c3a351607782a69a6f022c13a80350d2e11fc2184cc980c637f47078d8d1ada120c0718463056e0924305859d0eb5330e1a7816e844b0234069416f88da0f8c291808100c61a5c112848908f232ec6d28d3d0452023421680df007610cc89082ad02de181a65dc4790caa193404586c30c0e182c30c85c0844b148c34e86970d3601d4046847f085a10c401a83b908b6023c1fb8275045101d61fb8e0e809b0344112804d01c2035c07180751a363224694907520c2496a3bcc6251bb91c1e303923f1b76187470046e3997241d471246c5a476385a2f5cddb1bae327429191fa845336b464b8da90a4641d46d2416f9b3618746d44075809a038c06b80df00ea47b434b8d3d191a353483a8d4902de355c2e9822906de401c2918077148108a602680df01ae32340718d4d20ea352403a91ed1a7a05bc6ab85d30d2e3504114834f075e2e646a2840f089e2e22114c04d01be035c64680e31a9a41d46a4807523da34f40b78d570ba602d411290b7019a19643268d410dc60d3c6a881cf19d203f411491651a6d08a6031803f03d21b14137416f809a037c068920b0c0d013603a822501a21a5c0b7804d1a4a3ffc91f925a809b01340b7822500ea47b485b81b101a2018c34b877903a2073c82885eb045232ec7ff8cc319921c0c3f986e70e0e02fa664c17b02fa03f41a78cf69987034403a816f03a2414411291ed216e06c403190f1199202fa114c5eb0ef2073c0e8804d02de089403a91ed216e06c406880630d2e330c1148cd11ffe478c8dc80fd069e2e640bf85f90e0a1f8c37c922b23bd33467058d47222a11940c991528453063c66185eb01a201d40b7877903a241440e7804d045208948f690b7036203140318697017e1b9c3f987030e5a1dec9268cd11ffe413407e817f069e460c6a0504d99ee340466ed0d724a933466e9834f19b9330e2f580d100ea05bc3bc81d120a2073c8f690f119a11de6026816f044a01d48f690b70362034403185eb228641440e68001056a34f467990c70ef205ec38287030fc61fcc37c871121611de603a91ed228617ac068816f20a2000415a8d3d04521afc826804d044a42dc06280c900c6063c6618193192e3eb402b8d5d015200fc12a843300f21b443f887790bf610728a1c5eb00ea08a40b7904d009a08948f690b70362018c34b80bf0dce1fcc381877b249e0734000914302f6004c07e8cff19e63ffc92e5143844a01d48f690b70362018c05f86e70fe61dec02682290d2e49448f98fff2286004c07e925da4aa34028a1c22500ea47b485b81b100c602fc37487e30df2499c0c7822500ea47b485b81b100c602fc37487e30df21b943f886d1228608a28f9c18f02de08a4112807523da42dc0d88d4719fe064c6528fad23e635aa928c18f044a01d48f690b7036234f46798193192e3eb48f98d5ca49f1b9c3f9877b0e5a1c0c85b81b10d2e493c0be817b002649041a78dd31bc23ffc92a8dd4a49f06c406280c90d2e) (ReplayFast.packedGroup 6 0x167e2e88fba8723371c126808b009a018c13a822703ca11d43ad85a51c090c5604582bb017e1ba43f187210dca1fc439d8c43059e45141c8827704e607943ad822f0b46167c18a449b81161b9c3f986b90dca1fc436d842f0102018c8fe827104ea32c413b81e50076103e8cc8095081e05c60b88016885f05bc0269055093610bc3718cc301be035c07185eb0d6e02c2661c49b02de415421786e31bc20ad4046922d037e02040318697017e1b943f886db198602c46db841107ee375c80385ea994309f46504cc382de48b404081bf0936415421786e31bc20ad403180bf0dd21f8c37c86e50fe21c3c02688c923e6375c1c6830b063626e68ef8d048dc706fc0408cc313721ab491682b300c602fc37287f10db61a5c7ff8e0b1b9a0fdc04686970dc63894803c27d08e63286650919893731ab44dc4cc381ae038c35686e2885f4154026842f182b037c07080e323f61ade4648d4c885f126c0b7842f1bc20ad434b90551ffe48b40df808100c602fc37487e322261adc39082b5011a013434b855307ee42147e28473200e10b4218802901a6330c25285f50bde305235bcde11ba6362c35b8dbaa22705bc9168081037e126c2178de1056a018c05f86e90fc61c8437287f10e1e1a5c82a8fff009a232488991f38d2e3ffc026855307ee374c1c4838f03c2351a889d0851c01232604686971191421615a804d00c636446eb81eb0b4a0e341858236885f05bc82a849b037e02041a786ad085d401e239817695370ee4076845a885f10bc06b80e30dc510be6cc81eb05661a5c7ff808d245a018c05f86e70fe61cb413489b91b9a097413e83b91972112421749b98d2e3ffc705808d009a0fdc71288c988e603d4803843089371a5c82a8fff009a193432b8a9b093647b46ce838d0636140224dd11302de2a6c6f09055011a05a434e869723e609d401a81f3086211cc24d82af0572360c6ad8d9123fa32542be81ab1a720954464449b8d2e023413a8035085e10cc218847304e209dc3268fff0caa170c91681bf0102018c34d80bf0dca1fc436d878b233242148fe80a50c56154c90589b9093636442d28e00a41717a42f7911b02e626da6f0c0011bc1444e54d869720aa3ffc0b7922d037e02040318db31b02367415c91f322261c8415c804d071a0c2c127917ea3f7362483a8dc084bb09747054a9ba0aa05bc8f98a9b23da48828f9c08d009a035407080d701c608a413a802701a611cc6e091fd19592a6e0b7836f10de415491681bf0102018c05f86e50fe21b6c3568a9aa33300ec04c5085995a0fdc6524a9b811a020434b8db304e209d413b803503e610bc6bf8433153600fc04c8cb8a0ab05bc2918e17210a369415a922d037e02040319055017e459606f8d48a0ab05bc2918e17210a369415a81bf009a018c37487e30df21c8492990551ba942160b785231c2e48b40df8081233242148b2519981c2035c6de91fd194d1ade12686b6a2fb168c2cf8fbaa2cb018c04586c304ea3634013803503ca07cc15c8d6d04921d6c2ce83ed229141561c6830b22ca41546c6516580c6093c8315143861a3632842c0cb02de148c70b922d037e020403186c304ea36340f982b91ada02fc124803f210942be046847f0d2e10c40148d459a8a181a0b7d0af08f205bc30386191c6142be0b78e1d215e182c0b783f71c0a16bc71850af82de387424183f71c09415618d91df245d362607080d71931330e031872107e636246dc81eb049a08c236ec27b1f751b561fb8dd68d7b0ff46f2416f8a4601340b784790c0e186470a81778d2e1b520b7c16f02ee013434e86970d361b7466186bd011a3ffc2168431006a00a401083b901a6116c04e80ed043a42bc1fb83f31bd51af6661860b0c0e05dc0b786dd0a4606fc040804d0d3a375435e8e0f071248bc07e9055199215f46a488d58ad6235282ac04d071a0c2c34d862f1b7a16c41548d8d03d64152664d0872005330e0bb816f0dba148c0df80810c9a195c241847f0d7a140236ec523037e020436e8607199234dc6614cc9809a37547078da50712038c231808b0d8609c46c682d31b7a09348c346dd810205a434e80cb08ba11fc6ea8e0f1b4a038c36182751b1a07cc6b68249230e36f48fe8ca71a9206ac0c9892a82df148c026869702de11e430382630dab023421880291a89098e23c86070c323852113c08b04ea009c664416f86de013434e86970d3605bc12d82b3044e02347ff847f085a10c4303860b006a00a401083b90c1a034c22d80d5013a03b431785b1043a1b746b58d470daa36ea113c16f0566098c29181bf0102018c9178e0f01c6118c05f86e90fc61c84113860b0b3a0fdc6fe923f1b1a0c5c0f5823684c7148c0bb804d0d3601b413184790c0e18746648d451b4a36f48a180d3010e329c151827d10d5450e6de8da506de1a6c0778d49074e42c665382a3209f09f436c4d458d2e0234858842c99931a6c045827104ea034c0f98d4484c701b41b781bf01020134031869d0d2e1a6c0b7825b0566098c0468fff08fe10b421880d30c0e182c01a802107720354306845b013a03b431785b1043a1b747008d8b1a8e36ec231824d209d1b760df808100c611b41fb8d711b2235346e08249209d098e2918e0f04c6182c1fb8dfd0b5e3852131c523044f383c24183f71bf905be29181bf0102))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc71284a501a549de38382bd24ed4a2e46e88db009a11741b786590c9a4a2c912911524ea36642798317064e2cc2945c36f0cb2193494484f3064e46f41d38b7ea5130dbc6dd8d47074e4a1e1cc8b7ea4ef1a6c303860b094638042d7862ea44b195432686070c16324493b4c378d2e013422e856308ce07ba03ac40f056606f40b7808100c602fc37386e90fe61f8c381872d0ef61be403a8c3703da37f427992251a0130de03a840f056602040de8063017e1ba43f186f902de30bc9418e0922fa30dc80392859bfa13cc6804e09a47e182c2d88e08a507018c9129274a50348fc303861b1c1130de34b816f009a30bc2b18565081e0acc04081bd00c602fc37487e30e421be437387f30e5a1b943f8878b069e0dbc2a8917d03d609bc209900724ea30dc93e86010c1a3f9c93f861909460e9c5b9837b20c609346e5527fa26e341293ec0630b3a1d6c126924aa4eb382c2798d0ca00f06f40409006986f30bc03180bf0dca1fc43c5836f009a19643268c371c42382c03884f319220c9c686831711453886303861d1c23186c7104c378d2e013461785630aca3f9c30684010c0e38b42738e0a985f12042428e0a80eb103c1598081037a018c05f86e70fe61dec396870302de013434b927503da01d42b181ef87f20fdc70885771c1d01d620782b3010206f403180bf0dce1fcc381872d0ef649d40f6816f08ee01d20f6c34f056606f4040852521ae174c20d826f11ba09b4219801103d207bc0f682770d5205e40c7836d01263eec6178c3700b202ba93dc60b0b6218ba93ad2751c2e098c03a52798c0e182c93bc61b0b8149d620782b3010206f403180bf0dd21f8c3b586e70fe61cb4381816f21ae0fdc93852738aee0fe47165271809a018c34b926b0ac60f941fc859d0c1638942bb8e2ca4d711dc2428e24881f05bc935840ea3cf479c04c526b8d2e11f40468431006a09d48cdc47d0812466c35f440f837a05bc026911324d6103c237911508d643c403884f301161b0c8f19167062e35245e08c911b79103e93582bb037a05bc0408063017e1ba43f186f9081e47b438c91f39b4613cc9128cf28e3347b438c919b809a1a5c2b183f907ee47ca38cd1ed08ee466a207d26b057602040de8063017e1ba43f186f902de440c0b8840f22fa1c646fe84f3200e340238cc16f037a0aec0408063017e1ba43f186f922fa149438c517d80c6362c279922519dd1c6615d80630e3202fa0a1c0632172050c67a47198116013434e869704e209d413b81e503e61c642408563044e415238cc6e90fc61c8437287f10e761c6415d8063187e36ec6b5824d007e084411882c9045e0b8c1b1917c881f0aec04081bd00c602fc37487e30e421b943f886d107c6103c6c691491b7a0934118800700f1103e0408063017e103c9368d82a4df364c2bb8d90a4db022c37287f10da2018c13a81f31ab600fc1298078881f0ec403180bf0dd21f8c3b5926c82e3022c0408063017e05bc02691eb23fa09c413a8277004e07940b88c91081e37f2648c69d0d2e12042b180d309ce03d42c0440f8dce1fcc35c86e50fe21b6c04080631ad6329401f840e82e3020403180bf0dce1fcc35c86e50fe21b6c648803f2456363464a83b102e148ae03185a504921d6a648c6e70fe61ae437287f10db602040318d6d19220ec401d817182e20252881c2bb010206f403180bf0dd21f8c3b58da51b02440c6d184f32455440e0319102a4db16941f2526b82de444c1b786590c9a36cc70b808b0d8636649359115082a13cc1938d0d237a03f418b8d57166205cc346526b9b66022c3618d9906de21bc0de808124d6382c27990071a1949ae026869707f20fdc7168e2524d311dc2bb8562a4cf1b943f886d11b66022c3618d990bfa30ca889c485222647b4932c60b0b6236c2889c04d090a06f484292512226497427992171b02366c6799263849a498618b8862a4bb496c6fe8da308be32ec700525b87c6119c2308da51976383a928c2ad056e360a889c04d210a12140de808100c602fc37487e30ed61c848899231249f468c8fd5231890a06f404084f3242e3604915d00719e5485e34d86070c1616bc113862ea3f7018c6c58da31b76022c13a824d03ca08c2889c48500c6444c1d891a307c947ce6d485771b55444e1f18da5197601d2842c697090a158c838c69d0caa1934303860b0c3a186c2e0905589ce1602803c0fd062e436a217ce33056a11bc040804d00c602fc37487e30df210bc6ca838d06160c6c6f9d1df1a0d10be15a846f0b4505be217816f19871a5c7ff8e0507e60fdc6f98fc51c3905be217816f01be3542371cd951c6619543268e050bd7170c18ac5a5175105be0b7842f1c66384c235808102d2013403183151bb6126c6d682b50bd636541c6830b06364304870922e8bd705bc2178e33093636b415a85a381020134031838d1aa20c2c0d9907089370204026806301161b0c6ca8275071a0ae40f281f3061635dc124822f0e4a1e8c37680bf072306cc6a8431582de10bc719846b0102018c0de82bb017e1b9c3f987030e5a0c548f68dad0ba60d3c918826f002205e218ac16f085e38cc2358081037a018c15d80bf0dce1fcc3968d95062a36b42e9834f03d609ba18ac42f1b2a05bc719846b010206f403182bb017e149424d8dc7049a0c5430783911c39) (q (ReplayFast.packedGroup 6 0x353423b911a82db01343a0903f0e822e1c8f6816d02e201d434b8dd31b6e3ffc91f905b237243fa3a0cb870e8205b434b816f009a05c42b1807325460e3418d92a70aee0592953c69d20aa3802951c2bd02e205b45c387410e0e013434b816f0ac64a3403a91b92545481e38781e0970f2e1c838c04d0cb21934818838c970f2e1c2f2816d00ea1a5c6e992071ffe46e25c3c69702de01340b8856300ea37848388b87254b013481f4b8782de01d40b88697009a158c838816d0aca02046c28dd31b6e35047ff84f3242e46740d98dd519ee367487f841501fa07ac92f86f50df61fc43e6870f0e62076c0b9826e8e8301d40b8816f0d2e01342b1816d170e4a7c6f0846523da1224040869d0e820e34185831b254246862c084e71b4633fc15a91a0a547414487f529f809a193432b923f1ba60e3418d92898a2a13f25c3c48902de01340b88075170e37842329183240d49be18890daa40f21bc87f51838d2e158c34e86590c9a0e342c084eb064543fe0b6816f00ea02040318deb9ba613cc67b80fd037642025c3c48902da05c40b7869b02ee2e1c303860b0c5e16bc92582ab1b152e1e0b7817102ee12240b687410ee30134031869b07120e34303860b071e0c2c306862f0b3a16bc9258d8b049a43fa3a0c16d02de01d4903417789121a5c02685630d3a415446d416d82de1a5c02681710ac601d40b683f702ee1d0405883f924dd1d061f1869702de01342b180750c9a1a6c32b86070c1616c4317857709fa460c6ee417787ee05b40b8807502de020403181771bc211bc8708b870ed61f8c37480bf036643f46a0417787ee05b41f1869702de01340b885630ee21d0423383f303de023421883b90c0e05dc6f547718caa1934303860b0b8218646c882ab1b811d061fb816d07c605bc34b804d02e2158c03a80630caa19341fc926f0712181c305838f0c1a16742e08619251236446e083e5049a1dc416787610e814a261d583b12536383a937cdd70aee37620b6c3e30d2e05bc02681710ac601d404080630c9a195c0b6928d07ee49bc6f09115253a0ad495080bf253e37549448e0ea53f174c94f52a182d206cc8a68d4106360e3294fc3b100de0134031869d0dce1ba43f987e30ef61dac20d83e508660fcc2ce823d003e00b401a929101ea16046f5850d07b54a768f686970ac6193432b8da91b3a4a262bb838d063613f2937c69d0c0e18743b3c5150b0105b61f1817100ea05bc040804d00c6236c6f0846f07ee49bc870876b0fc61ba405f81b302da1adc6a4416d80ea0f8c0b888db1bc211bc040804d07ee49bc031816f21c21dac3f186e9017e05b40ba81b30ece1fc436d81690d3a10249449279011e00ec04b841303562622870c697009a158c87083ab076207bc94dc69725330234218526f856a0ae44378d811b22022c07a911ba10e034a870c46f0d2e01342b1806307ca0fe42d2926e975718342f78b8882e301d40b78481090a2eac6e9817121f9296e52b85f514b505c6026807502de12045d58dd3071a0c2c2428de108ba02040318d47036605c48f6831b1b46438467f417182de12045d580751ba6351c0d9804d071a0c2c2428de108fa117404080631b160ae41278171017e43448bf4bab80ea05bc242847707ee375c87e804d00ea05bc23b83f71bae0e3418584851bc2117404080631a9a06cc5d591ed063636a468290e1856a43825d5c3f702de11dc03a8d4d036612146f0847d08ba02040318d910572169412781710eb607ac6d44b89a2362eaa5c3c2af0572360a2f5c69d0d36023c21b8457171217d45c3407582de013432c864d06de01d406a80df01c2035c0718d3f24f20d3c64680870bd64a4c94891531a92351c69c807109e648941938ce91aae4a5e18b92958ba62cc2949c477090238022f5c07501be035c0718c8d010e038469f9279069e035402685eb25224a2483a8d4ca52301bc06945eb82de11f42f5528987c6195432688db0b8635246ab8d390ba60c52207ce0f1c4a174c20752799a7a47f46465277995a47f46d44cd19b6647f465c48db8caa193493c45eb80ea038c06b80e102de11dc9358e0f1b8232b48fe8da9069e174c03b8a1083db1c0c396877b03d9103e1f186550c9a17ac6c8407582de013434b840f069e01d4204808d1ffe11f4216856311b64a44668928d241649dc94485f90bed482e34d848908ca49ec2fb4cd1811a1a5c0b7847d08620ee47ff8de5009a158c014825b02d21a7434d8cd1244a36ec1fe9153011e09f41518d470356064c4a04cd1811a1a5c23e842d1ffe10240b4869d0caa19342fb85c308ca454c700808f094633440d5920b13154a4646d816f00ea1184205527ba4f6181a205c08d0d2e11f421883b9009a102c2b1528f8aee37be1fc83f31bdd236e34b816f009a01d423e8563011a10c41dc842d08663ffc20782b3037a020403180bf0dca1fc436d88db1bca01049468dbb07fa454c13e8098a51b023434b8431077200a4216869b1192034c0768fe4a517100470148db87ee102e1fc83f31bde15dc6f54075881e0d3c0de816f01020134031869700ea11742b18565186e102c6fe807109e6340407e813d0dea1be43f887e30e1e1c140bc8d4903c2064c1cc8ca71b7a021c648440b82de103c03a8c370d2e013422e8563069e11ac22f840b082a2e2446d88dd2516) (ReplayFast.packedGroup 6 0x5dc026908707ee17ec0d983911922351a2fdc3f7091205dc51e80010c9a19640268389071a0c8c1c780750102018c34e8697229e362c69c84f30afa36542b58c0303c217ec84c514f809a0e341858081212f018c15c80bf0dca1ba43f887e30da21c842d1c24f00f2001c117449b8572020403180bf0dd21f8c3909141009a0e241c790970b46126c6d65141809a0e341858063049e08bc83181e7243d425e04080630572425a885c1771a72013451e8001018e032c84380750102018c05f909b0dce064c3f98c950ef647f492a8d80a17b01340bb838d0616020403182b90b4a093c82a4a3d809a05dc1c6830b00ea02040b480630d3a1a5c2428479072228f46c88d4d049e0d4482a82b124ee023c0c981ab1265415690880be947b121423c869d0afa120c03a869707ee38146c58d470ad6093c51e4391837e0e42353cd3d075715ac0f0417782ee0eac6eb80f500ea013434b86a720c237843bc8dd300e23ffc701cdd51bd7034c482c6970116489c48547799bc2361434b86550c9a0f8c2d285c3120a241c06946a782ee0eac6eb8d8500ea1a5c32a864d08ea11e46e985c31bc2169460485e90ef2302a1d5c17700ea013434b86590c9a06f41d5845d0d4e158c84285651bd637947ff84f3064e478c1bc8e0322ce0c5c2fc8b5a9c074a0c37a8d570fe2481a6f2c69708ba01342b191151c023f142bb8de507fe380a6f5c69708ba01342b183e308de44547128cc19f8a4a3a353c6971ad648b4719846f08d61a9c6604d6b88ba1a5c46d86071ffe187470e84691c1d0eae0de81770102013403183ab1bd6421443780bf0dd21f8c3b586f920aa43848be83ab02ee37ac0de808100c6013403a908510de02fc37487e30ed61be482a90e10dca1fc438786d10d2e158c2b286590c9a401c6b584f3064e33a41bc81e09ad7351c0ed85fd031e064c6b58fad1949415634b804d0ac6389493992829bd701d434b86550c9a032c23b8481090a11f493592931b22383c2e185a518122e5c2e983770bd2440c5e58c0b0b430b4c13843ab82ee0eac7109141037a020403181770756388443780bf00ea1a5c2d083e31ffe37ac82a834f217a2e6282ac071009a1ab470e8dad01ea37626f5c1bd0102018c05f86e70fe61dec396870300ea1a5c71292670bee03d41a781eb21ae1064468817d04d210cc049818f04ee02b465c45a190de01d402686970caa19342e18cc10b4216944828c09172e0d3c35685e91b5a35ec60545a18dce1fcc3968703037a01d404086971c663114933834f03d605f40bf8269172e1aac08080ff06da16847dd43ab82ee0eac4378deb198211d4708ce1d0d5a38926f5c6550c9a0f8c2e19141037a020403180bf0dd21f8c39080cb00ea1a5c6f585a5172e0d3c1be86ad1b5a442c11b4deb837a020403180bf0dce1fcc396870300ea1a5c7198c451c4a499c2399253069e07ac5cc817d02fe09a42ea86ab020203fc8e543ab837a05dc040806308fe11e42418e0f1b2238041d882b7017e1ba43f1876b07ca0d462ce8e110c0505de1a883ab08ba1184232845f02ee17da1d5c3ab06a20204031905502ee21bc1fb8deaa0ab12048354e278ed22e1e3f9877a87570d4402683ab08c2119422f90850bed0eae1a88489009a1a7434b83ab0ac642144379055170d376604580d2970f0fdc6c5900719fe13ac9454741811a10b21d5c3510902121443783ab07ee362a1d5c081037a018c05f86e70fe61dec39686e50fe21b6c23e8481019601d41fb8c2f1bfa1d0420e84190ba600245c3435180ea0204031869707ee0d441d983ab1bb6374c0df8fff1baa389c4378de1017e1b9c37487f30fc61dec37c92a3002610046ec84ef027a33da713c6070c3637721d9c69708c6117c6b043ab86a20fdc1d9886f1982450434b8fff010206f403180bf0dce1fcc3bd80750756389c8a7816e875701c404081bd00c602fc37487e30e420eac00a83ed0b3a40fe18682369c4f1b9c3f9877b00ea020481f92668767013434b88db0c0e182c0388fff0c3616746bd83b31b2e06f403a8081009a018c34b82b7017e1b9c3f9877b1c2a36c420c8437069e32d446880ed01a50ece1d98d969af7022c13883b585aa034a1d9c015037a020403182b7017e1d6c37382490fe638546bd87030e5a435c8f58db086a30fdc03a808100c61a5c065845d1c4e376c61e8dd3037e3ffc2418dd510de378405f86e50dce1fc43f986db0e061dec951800900260ecc1da817f02f60d8495383511b394a9e8fe8271193a09dc21b8098a547495420c8d9d086e47f464e514fa4aa48ea81fc6ad1c2636b420c91fd086e32c2713c3f700c601d481f845d010206f443780bf21fe33048a0840108ba401c3568d0709de389a87fc6e70fe61cb438181bd010217dc93390d721fd45066ca86ad1b3143fe37387f30ef61c0c0de845d018e032c03a80810bee499c20c834f086610d421b817d1bf632e40c7805b015140fe0de845d0196020423f84831bfa362c15b80bf0dca1b9c3f887f30db61c0c396877b0e82106400490d7170f368c8fe8271194a09dc04c4741856e031c0658081086610d421b8de5194a47f402d8da3228202aa0b8cd8123fa32520b7c4890d3a15f403a86971c66355c933856b229d05b664e91fd1b3901d6026816f00ea05b406a80df01ae038c6a08c8d010e))) (q (ReplayFast.packedGroup 6 0x48fc6cd91ef1b0649440f58b9924fa02fc2ea8b970dce19e43f985a70e061ef40bf87f9020203fc3ef4e038bd230226f9c60f121535ae6db89d31b9930f634d927a981b37542e98c0c947b1a5c8f78dcd173226e62f48b9a92171a5c60685f5181507be6db86ad1b9905de1588d8282df01d40268697057a05dc03791ed02de11740f789b921761c1c9168a3d1bc211ac35380f501a617e44854a3da45a01d402686970e3a0d3c6f288d1192126e60f7845d07c6119c23686a71192418488a46a78d2e3874707928d0ac507be22e869708c2119422f83b30bee158c91f928d1bf905be0bb804d0d4e05bc0bb91ed00de0af403a808102d20134031869d0d2e07bc51e8389071a0e3c185831b187a1c1c0008d6b056a02fc37487e30df226e407a88c901a6021c48581ab0ba6207c6a48193194d35ae0268da91a7a33cc07a80fd01a61a340438193192d30f604080630e32241c15a80bf0dd21f8c37c89b908ea37ca4dcc063137128f60f7816f02ee47b403782bd00ea02040268063188a1c1c82880bf0dd21f8c37c8e03187a28f46b54e039bae378407a88c91c0528f634b8a3c9ad740546d94c45a52610bc4838b5d18831ab438e4b5d9bae11d46e94907885e389423a8e0a8e3336a423a8da2885f11e42418e0083df05bc0bb91ed010201341f181ef06de0e34185831b0e3238840008b5d01fa3104217929d056a436a38cc1ef02ee01341c6831b02de47b403a808100c61c640008c41085e11dc23e8da91c1e0ad44834c4187c6193432b85510a012d760f78177009a0e3418d816f23da01d404080631a0a33cc46482b51a02241e05f910b170e1b9a38cc3e30c9a195c8d341ef82de05dc8f68075010201340318697120e38846aa80bf0dce1ba43f987e30ef61dac5ae8c411986158c946871903de0ec4885927098830204031817723da05bc4838e211aaa02fc0378075009a1a5c6b58a3d869e234435680d301ea3892483c16f02ee47b40408063120e28f46aa80bf0dce1fcc3bd816f147a05dc8f680750102425c661847708fa49ac8858e0e947b121423c8e1c920f05bc0bb91ed00ea02040268063120e355405f86e70fe61dec51e8b5d9b3a375c6f088c92216375251ec08100c602fc37387f30e5a1c0c0b780750d2e35ac1a78b9907e605fc0be86ad0d5637ec008810101fe31147128fc504d2494c1b685d51f75241e040869708fe11e47078dd71882241c6d4416f82ee01340b786a7837a4a820b7ca3d091205dc8f68081009a1a7434b816f06de0e34185831b07ee1a9c87f800116ba46842b14b5d8102018c6d68b5d056a436287fc04d0d2e48fc702929f0ac51a9e1fb816f02ee01341c6831b06160e241c7836f147a12248f680750d3a1a5c2a886a70afa378491f86071a8e3324704c56b120505be51e817700de01d4040804d00c61a5c1fb9051017e1ba43f186f902de382461e8de11bb6374c7ff8c91120a375261ed1ed00de01d402686970e3a158c941928d18620d3c5cc88d10ba632446fe4c3180c647ca38ec6971c0a36b47198fff069e30c4709416f8102018c51e817707ee414405f86e70fe61dec8f680750d2e43fc0b78c3d1b3a37846e98fff0e3a375287fca3d250205da661c075010238cc6d68cc32216384a0b7c5510d5a05ba47bc43711ed28f60bb91ed010201340318a3d06de0e241c692a1071e0c2c18d83f7229e000435390bd056a02fc37487e30df22d742408df3a3be33fa5aec0631be51a9e04080630d4e0ad405f86e50dd21fc43f1870f0df2477c87f46a780c61a9c6798b5d0e25453e03184850906381467f8d470ad6477c28dc51b03c1442e1d89254885f10bc6d650ff875633a251ec3f7147a06f442384811ba528f61fb817723da28f46aa80750102018c34b80bf0dce1fcc3bd90ff187a36746e98de11ffe12046ea8ddb0e3b174c951871d173143fe0bb91ed147a35540408063017e0fdc24480750d2e1a6c87f86ad217a0d3c5cc85d30bd217d45cd8b970c4e16d4702847d1bf942f66d684811b45425e8f687191b5935ae3569266947b05dc8f680750102018c34b848508fe120c42383f71ba630fc6d18e051bfa241e1a782b3173202fc2ea86ab0dce1fcc381872d02fa05fc008810101fe472c1344847837a06fc6ed437f89121a742b5857d06fd126e6a082b31a790dfe34b8b93180609941bf8d9c82ef013432c864d02ee0e34191849b0bf711742fd884711b613cc6b54847800248b4237846b226e232488a84f31c2517ee22e848908c2460c1d9449b82ee013484380750d2e17ec24d88471b2203d4464906101a63634000808b1216174c6c04847893617ec0bb804d210e193432c838d064601d434b8655108e000451e81b30722353427980f51a8e170c06985a5120d28f60bb80750bf6211c8a78000908f01341c48697108d126e2fd8177009a0e2403a869d0d2e12248c1857d093634e46ca856b1806240c6648607180a17a4000449b872201341c4836f00ea1a5c24d8de1108f181c664824f108d17ee2fd8a3d03660e4423b8d4c947b17ec0bb8a3d0002020485e90971b2211d46c55097809a0e3418590968b47018c2d150bd8bf605dc51e8001009a01d40b4869d0d2e42f46c88d39119236341d8910b056a36048f591fd1ab632540d58255032624ca85eca3d02ee42f400045fb8196) (q (ReplayFast.packedGroup 6 0x45f436e425d837e03fc2c6808100c607bc43780bf0dca1fc439d810102de01d4126842f0f7a09742ce87df0d2e17d42f78b9906ee0b3a3efce0b1fa237ec1ff87de8f7b06fc0f780751b661afc2049103188110be34d8da90c56389412e859d0bde242a12ec08b017e1b943f8873b20aa1d6c18581e506f209cc13b82c8837f03fc2c6808100c607bc43780bf0dd21f8c39086e70fe61cb4381810102de01d41f1842f037e09741a78d851bc209342d2910884bb193432a85c300ea020434b8b9911a205fc0be8b97002203ec0c785f504d2338412e827704fa017c65c86bd81de029a0dfc64d03de19541f185c310de163408080750102018c34b81bf1b0a36746f0824d01161694604875b03ca17a42cbc27304ee45120dfc1ef0b1a0204031886f017e04040df926d1b0106fe03a816f01fe07bc217864d0caa0f8c2e1858d0102018c43780bf0dd21f8c3908101009a09340df822707c61a5c6d9917f0b4a0df45cb41bf80ea05bc07f81ef085e1634040806310de02fc37387f30ef6040406584770b2e09d40df82708b2f36cc80a8cc2885f193432a83e30b861a5c34d8d910c5638942d28e03181507be07f858d02de02040f7842f0b2e49243de86bd1b0a07ac93e8601105f18646ee46bd8102018c05f86e70fe61cb438180ff085e04040b780750d2e0d3c468817f02fa00440c7826904ee09f413c86bd1057018c05f86e90fc61c8437287f10e760934831927d06f646ea3dec0ff0b1a0204031816f0b2e492405f86e90fc61c8437287f10e7607bc217810100ea36446eb824d03d6418c93e830b0c020de44e7459781fe16340f7842f02de01342cb8dd30ee3485c6ce459781fe16340f7842f020205bc03a808100c6196432682ad017e1b9437487f10fc61cec3908fc51b0209342cb860d059e0c7c1bc459781fe10bc303458d837a06cc6a041ef83de16340b79249020201d404080630d2e02fc37387f30e061cb42cb8d85069e23440bf817d0022063c134827704fa09e435ecc952262356a2cbc6e90fc61c8437287f10e7611e4031824d20c64424185859d0c02183430c82cf06f237722c6c16f01fe01d434b86590c9a375c1a7831f07460de45bb41ef87c607bc23c8cbb105636c20f7c10101fe36446d48dd7056e022c13a8271037a06fe0f282770b1904060b78101037e43f2080c16f00ea02040318db7037a06fc6e682bb017e1b9c37487f30fc61c0c396877b0df207bc6dd8143020247b466e8d9a820336dc6e681bd0202360a0f7c16f1b6e06f40408063037e373415d80bf0dd21f8c3b586e70fe61dec07f8dc1009a1a5c2cb91ed03de0fe466192691b89165e6e68dc11ad611dc87041bf82de03fc6e084790c0e18646e540ff82de01d434b86590c9a122407f845d017a1184232845f076617dc90587710b2e3ffc2798dd51b1a06fc889459788c2117c22e86971bfa023421883b90d7906fe1938d0102ef0d3c18b8b2882871a5c87940ff82de03fc87e848902de1a6c07f862b07ee01d404080630d2e050c0bb91ed1aaa1ef40de80bf0dd21f8c37c81bf0c1e1ab45cd871d069e30c20dfc0ff02ee47b46aa808100c601d41fb848902de1a6c31581430f7a06f405f86e70fe61dec396870302d21a5c0df4177828612240b7869b01fe18ac1fb807502ee20bc0de81bb0b2e211a417c0ff10de050c244816f0d3618ac1fb80750102018c4178de11b0a1ef43078df3049a022c2ce91450eb609dc8d7482f81fe21bc0408063017e1ba43f186f90dca1fc439d8143091205bc34d862b07ee01d434b882f0c1e1ab45cd8377059e09348be8d94905f03fc437807507ee12240b7869b0c56050c0bb8d9908021f7e71684ef200e34323dec6971bc2374c6ce860f1ffe303236ec6ad1b2916360408063017e1ba43f1872100ea093482f822f06160de20dfc5f71b66480c86b8b9b092610620bbc6550c9a382c2e18df2828712240b7869b01fe18ac1fb80750102018c6db8dbb1b9a28f40de82bb01161b0c05f8d830dd21f8c37c810193a613cc0a140ff87ee12240b7808102d2013407f838d061604040bb91ed187a0c6c2428483218233fc4178da282ef05bc080804d02ee1dc48ce82ab242e362a0bbc04d071a0c2c0408063090a120c6c58e05049a0aac0df9187017e45ec6d14101809a36ec2419217247e1dc40bb8d9a81ff0fdc244816f00ea020403186970f7a16348f68c3d20b6121423f8483108e30fc6fe8e051ba6368c05f834f0dce2e643f985d50d561c0c396817f0022040407f86dd04d116361fb858d037a06ec4238dd30b2f13cc67b458d87ee1ef43ef816f010201342c68dd31b0a485c1558d9d03d649f4305458d89120fdc3de85e502de01d404080630d2e1a6c15680bf0dce1fcc381872d1c4218bc828834f173205fc1fe801104d209e484b8b970b1a19e42d387bb100a1ebc2cb8b94a12f16bc93e8d8aa0a305bc244869b1c4218bc040806307ee1ef415680bf0dd21f8c39087df1f8a368c03885af07fa0fb41db8da09f8b013490b924e9c430fdc3de86070fbf05bc03a808100c6032c2428483108e362c6e982b7049a02fc37286e90fe21f8c39d87210fbe1674301860d228a0b3c13b837904e20c2c8318da28fbf362c031910923f51ef62f2816f00ea020402680630d2e36dc6dd8c3b037a3ffc24192171b7a) (ReplayFast.packedGroup 6 0x34a4206c08921160634012810507671034069410186a206fc01e8075009a1a7434b83f7020248fc6928089211606349488105081904061a881bf007a181c30d80750202022469841018d2e0d440df803d11b63ffc03883f70c0e186c08082b3010601d40268063244a01dc1d980bf0dca1fc43c58e150c3618341a881bf0bca01d486184131fce38c42b59228837f037c0718d4c807b01d424280770906117406780cb02020acc0418351009a018c34b80bf0dd21f8c37c803d0d4e0fdc6949029031a06fc68246a780ea013403186971a4a40a40c68cff006203dc856440b861608ea0dfc0f7027900f60808083056601d4242807708ba018c05f86e70fe61ae4241847f01960d4401e83f7037e383a01ec08300ea430c02680630d2e34946c58dfd031a07ac20b80f7020a005c01e8cd482030d4403a804d0d3a1a5c08091ed1b523464044908b031a04142059291081b03b40d7440b80ea3464044848307ee05ba1a8c47920c102ee03a804d0d2e347c6ce808901750406026810111b6182c30380710b5e35ec6d8410186a201d4065847f090a120c080816f017a01dc15b81be86a3035c0719276837f021422e8063017e1ba43f1876b07ee0d4487d416f80ea013434b8d250176368a080c075009a1a5c68a80bb1b0102f603a804d0d2e349c6d280bba1ee063203bc1c1038a341c8148d2c80eb013405d80d501c2038c03b80751b12370404390fd08f2446a03ac0770176038c06b80df016e02cc05a80d500ea020402680630d6e0e346a68d49191a0c2c04391fd210e034c69e847508f2351c000910b0efa1f8c37c8721228234e418d91df19d101de05d80e101be34fc0df804d00ea02ec07080d701c604040b78697119202f46f08dd50ba601dc52040bd837e0d3c03a86970179098e6c28de10d2e195432685c31ba6089e2d28c08837f02ec07080df1a7e02ec06b80df24f105be34b8dc11bae389493b834f0d5a2e6470e85d31c1e11f43534101809a040423c90610176038c07081bf1b6e0d3c03a869701aa362404388cf01a5040605d80e301ae038403a86971b82375c93b834f017b282403bc077017705bc952810102de01d434b82270176097405e834f173217e41d38d5701ff0e645bb40bd820202ec91680ff0d2e46e46f08ddb1ffe11bc6f240bb844e040422e804d0e0e02ec037923f215e02f46e984671ba902f622e8607009a42bc03a8697069e098c5cc88d1081a034c2538b8481771c1c35e8227020202ec05e806308161f7c8ad8d851bb6374c12684f319ee03f492f86f50df61fc43e686d10e4601e488480410b3a1b723efc07502de1ef65cf83a3057d102e38386bd044e040422e804d0d2e119c236840b1bb63754660856288170404236846701fe05bc03a834f0f7a102c61b47bd84b61a5c34d8e1320ea0a8c658827d14fd1c1e113810108ba03fc0b780750d2e19643268dd7187a0d3c6c887071c023ffc707846924fe44dc18b832716511c1e08080ff08ce11b4707840b1c391af6080845d01fe05bc0268dc10d7a1c1c85784671b791af60b78db7020201d432c864d0d7a36ec0a184691b8e13cc1d38327057f0de415f46bd820203fc0b7846708da36f42058dc6844f040407f816f00ea1a5c32c864d044e48b412e841d08de11ac878808b0d8610bc6f283a7248a3ffc27983271baa16361cc82be885f1a5c6b0441d8cb219346f08db301161b0c1d38d5707320c7c15f425da1ea3732113c10102de01340f78d9d044e1afc2048469222636b2113c46d24b6466c6d641ef88ba34dc90b925c837f37041138d9a820304040b792a48203040407f816f00ea020403186970b1a06fc8f6905b017e1b9c3f987030e5a1dec0f7825d0f7a10bc6eb8de11ba63ffc6ea89050ba6495420e8013002a10cc0bd826b031e09dc13e8c9d01de02b2217cc4520b616340408697069e2e64468817f02fa10bc00880fb01fa063c134827704fa09e48a986bd209a1ab42e9871d09e637f23dec25d03de03fc2c6808100c604040b781bf23da416c05f86e70fe61dec37287f10db601d434b87bd1bae37848858dd5011a41d42398ca119391ef612e81ef01fe16340408063020205bc0df91ed20b602fc37487e30ed61b9c3f9872d0e0601d434b834f173223440bf817d0026004407d818f04d209dc13e8279085e1af42fa83e48d7b338465c8d7f00ba1af2217c69717321a6c31589b91c4909760f7858d0102018c080816f037e47b482d80bf0dca1fc439d80751b66367482d869707460e5412b9163179907be07f858d0102018c080816f037e47b482d80bf0dce1fcc396870303de09746eb84790c1616c46ee425d80de03fc0b780750102013434b834f11a205fc0be801101f6063c134827704fa09e412e84790c16034c2d880ef1969097666d8cad1ae230f402e80c7014d07be8f68da908f249920dfc0ff0b1a040403a808100c61a5c0f7886f017e1b9437386e90fe21fcc3f186d10e061cb43bd8721037e09742178dd71ba636146f08fff049a375488492550b3a0ebc36ecfd11ba110be03a80ff04b63114437858d01021a5c1a78b9902fe0044134827d22a610bc8b48d98885f16340408075069e05fc0028063049a01e212ec1bf01fe05bc026825d1bae2d741138d9c84bb06fc2c6808100c607bc43780bf0dd21f8c37c825d1b32)))) (q (q (ReplayFast.packedGroup 6 0x21403180bf0dd21f8c39086e50fe21cec36d827700ea430c12682cb20be179c1bc875b046a104c00381e7062e02646768295190926e60318cf50dba360a482c697011201340c680f70066009481489b913a5165e03a8d330d7e346c6938d251a2a02142358597038201dc2798ce48b2f0934070808b00ea430c03180bf0dca1ba43f887e30da21c844828ce5062e415411785e703ca165a482c24d01c201d44828103214a32f2482c071011601d403185fd00f2344c01c804103e600dc1db8d2282df02f401e8075218605bc8f686bf20521c643be915d0d7e1a5c044804d031a03dc81483e3222a01d48618063120a021405f8a9b8dd21f8c37c925f0e0f1c1c686490580c636946808083210120ae6de8d9b0ba637320b7c0bd007a21bc0b79029120e00f405e886f02de1a5c044804d031a03dc018864d20521c641f186570daa102c05e803d10de05bc81492388dab09d4482416f87c6445403a8d331a4e34540b781b71a2105be2d2808500ea346c12680e100c60c3482a40bd807a01d40268697017a05bc415806f187a48fc69280892116063406981050da920ae01e80bd02de20ac0449029009a422c38c8697031a00940828a9a96bb021486d4a9ba4a2013434d860b0c0e034c36a862f0b5e492c6c58907147b498c67f46d58d3a1b52415d25100ea346c6938d251a2a0384126882b09e633940e09260905701d40268d25242e34640f580851a36038403b8d2d21d220aa290c5211f751b5607781ae82df02f436a816e921736349318d00920f07040db8ce88e33037c0708d3e8dab1a5c026902907c6193432b923908174a242b1416f817a01d40b7860b048716c4698416f87c601d432a864d0c16181c2e08619225d02f601e8075009a018c34b80cb019e117423c8485090606fc03b816f2052063401880f7020a09d421680bd1b7637f467f8cd5010a02fc37286e90fe21f8c36886f9214a04ec2058d8a817b032c34b804d02de0634018902908f2033c05e82430b624832216d24920b6366a05ec0cb0d2e013401e816f031a00c413a810501ee40a403a848500ee11e40df845d00c6494405e8083017e1b943f886d107ee06fc6c88cdb214a37020b7c07508f2120c8f0403d80ea430c0268697007a05bc68f8de101120634019842d0ba637547ff84311ba611cc36a442d817605be01e804d0d3a1a5c34d816f120e47b420687190d7e1224046842d08622a6c948490782de01d40268697120e242c0468fff08623494019818c9217241c01e816f009a103448549d380c634346d98d991c16070418b81eb119e1bec3e68723046e16741f649b98d2e0224026818d01ee40a403a90c300c6021423585d31b0233cc18b813b0df61f3437580bf01be34f2485c075009a349469986bf00e2022c080cc910201241e0b78075009a1a5c483808d086200cc1dc87f52309241e0b78697009a241c2b183e3007a21bc3268657121640a4944490b87c6445403a80631a66345469386bf0b4a0ec48f583e51a261dbc0f382490f461c941184907807a05bc02686a7081b1a7434b840c8d7f01d492c416f82de1afc067803d23da1c648148697019601340c680310cb2193486447df99e61a3469e471980ea430c0268d291a6623248d946bf80ea05bc3ef8077019600f4861804d0d2e21bc35f8907121640a40c6803101ee09d438c85d313723ffc4648e00937324140df84751bf9242e69484751a491f7e06580752186013434b847724d611f46948e0f031a174c01882751b511afe01e816f009a1afc4648e108d7f01d403b803d10de032c861804d0d2e1afc814818d006203dc13a890501be331c6ab85d31a911afe22e80cb00ea430c6998d151a4e46cc04291eb23fa09d46898c8903ca035c915416f88ba033c065803d00ea0134031869701c60fdc0b78077121647b48ae87df2052063401880f7048626e42048fff0d7e33fc04180bf139f08ec374830b1acd26e68f680750912430c24385b5198e38dc2e9842f8d5a10ba485c07507ee05bc03b803d10de242a0b7c0cf019601d4861804d185e324423e816f0ba637f2485c0e308ba032c02680630d2e1f7c814818d006203dc13a890508123ffc35f8d8b19fe020c18b9090920b117403a90c300c602f404180bf0dd21f8c37c88cf0ba6363436e8d00919f018c68686dd1b3102f622e80cb00c602f46c08cf3010a0c5c05f90d322ed1f7e071845d019601d486180630d2e34946998fff2366349c8f591fd04e202146898c8904ee02fc01f8437223e02623bec1c11a1a3404383c5d319e51b7618b813a8d6f36cc2d28d808d4f01d469981018d5a34b201ec075009a1a7434b835102020d4403a804d0d3a1a5c35386b70d4e00f41a880750d7a0fdc36e860700ea0134037923f2522400c69282d503111b7635386070c3600f403a804d0cb2193446d807120060afc19390291a611af634e86970d360224043808d1912115c47b8d268d4f0d4403a864d0cae121424186a707ee34a481485008d4f01d424280770906117406780cb06a206fc02680630d2e05bc6928083056640a40c680bf19fe03dc37487e30df204ec35383171b15090e32c864d0642090a1d9c2b71b0100f61a88075009a1a7434b803d0203347c6eb80892116063401281050766120c835403d86a206fc03a804d0d3a1a5c01e81010d6f) (q (ReplayFast.packedGroup 6 0x1c7403380e70d1b47d40f645fb8d2e148c62285f71a8237842b585d3180517de34b834f0d5a2e4c2b58d568b47195432685c3090e10742d185c98d8a37522d1c5a31bb638cc1a785d30dc5168e291843104c6174c6f044318d5a38da20ec6250b910ece01e86970caa193462c8c6118d631f41a785d317323f4c27985c3062a31a203ac35100da02f401e869d0d360ecc1748d2718a234a468880f101ce01d446d80d309e6021c35e857d1a5a115c209856b11f10ece0b783b311b6182c27985af1c620d4434e84f30afa0f8c036803d083a3f4c208852301e20d3c7078d4911aa034a20ec3510d3a13cc2be806d007a1a5c20e834f18c2375c6a080f10ad6240c069441d86a201b401e869711a22e4c06984ef01e231c42b38c6e87670d4405e848509060ecc03a440d9c1e039c6a443b3837e0de6326865702b213da12fcdd701ce35020dfc03d18aa039c637416f9b4a05bc6d9846b1b02019c01e8c5d01e201b405e90b71a7a06fc12f80bf01b2325c04380d284bf36cc2358d8100ce1ba43f1876b248213cc6d183b10d6e0f920dfcdb3007a317480a8dad217a11dc88b416f86a236a401e8c5d01e234646d2806d017a1a7434b8d3d01ce01d484280d30afa36b42918e08817b02f415982b11b0902f61d98d9c80eb120c886848508ba0d4485b80bf00ea0e9406380bd14520b7a05ec45d0906443405f86e70fe61cb43818485018e0b7c16c861b04ee02f41a78ddc817b09a400881eb02fe36342918d948173470430140758dd61f343d0845d1b4a34646d48dad1a7a0136291856b0aad00f6026803d017206fc1c4838d071e0c2c18d8075017a45340b7847d081901d601e804d07120ea412f803d037e01341c6831b06160e241c791ed081a01d40b784850001097e01e81bf009a0e3418d914d017106fe838803c80eb02e403a90c322e6174c8c5416f8d2e0224026818d01ee422c0c79029017205bc34681c31aa105be67481b91a0d02ee24288da817300f402680b9017605bc35380b082df00f405c816f017601341c6831b06160e241c791ed011a1a5c0df908b031a1074206818f01ee11fc3ef82b5000106fe02680b911921a5c7ff807523c105be0268c14817702e405d803d02de43f205dc6971ffe00f403a804d0cb219341c688c9064640a48f040b9807a01d4861804d0d2e02e48f68389071a0e3c185831b04be06fc8b280bb0112422c0c68719031e03dc1a887df0ba6000212fc03d017201341c6831b23da0de412f804d007a40ec1c6425f807a01341c4807521861afc68c82a904ca097c68d84310c0e3324169886a8863193432b91a886f300f405c804d07120de41d4841d8d2e0224026818d01ee00c4845818f007a0e3418d830b07120e3c8f6806f00c610343ef80c708ba020c84d80bf083a33a21bcc03d017201341c6831b061647b403a8d270d7e42dc67283791a36439c22e8467247e34921bcc04d007a0e34185807500c60d44694845f21d902e601e86590c9a02e405d8143a0520c8c8d840bb81be01d468840b9807a013432c864d01760e3405c9029064502e605c80751a4e345415582b10572346c68c8d3323d647f483c83511a26322413b8d29007e17f421b91e6817702ec05ed2a5007902ee01e8075009a018c32c864d071a0c2c19190291a4e345404280bb0bf602fa05dc6e50dd21fc43f186d10e42168a01ec075009a018c34b803d017a347c42a80892052063438c8031006603dc0a18dd51ffe10c46e9845d08fe11cc23e80bb04ea35546ed808303861b5405f414380ea02f442a8d1f0d2e0224026818d01ee0094018803d0e32430c04281431b0a47b46ce842d0ba637842cb837900c6107405f459788ba119c91f8dd2883b018c4e7414380ea02f442a814306f306d46a04143807a02f46db807510aa347c34b8089009a06340828ccd0e32429436887f10dea03dc92f40bd807a01d40268697017a3ffc0a191ed085a1a9c2cb86971ffe02342048075009a0de42fb8d25031a00cc218847d085d0de634b808d009a018c1bc841d031a1c6401980f708621174239847d0daa41a405f46d580c61ba43f186f907ee04f4682437980ea40a41bc46a780de11fc6a28c3c82871a5c05e8fff00ea050c2cbc07708fa4a6c48383b9205213ac6f78d24828700f49288697017a3ffc20480750b2e050c6928d8b01c240a451e4597817a05bc34b808d009a165c0c6803308620fdc239847d1c21165e0b7841d80ea0de61bc91f925350de623e86a682df1a5c7ff8075009a11fc94d803307721fd469183f31a4902f603a90c3017a0de48f686bf20521df405e837923da1afc34b8089009a063408280f7007a1c64814915d02de018c03985971bfa34046d28083083a02fc91686d51c25165e05e837923da1afc34b8089009a063408280f7007a1c64814915d00c601cc0428597017e4454234846b1c661b56273815e8b2f01d486191ed153510768f286e886f305bc05e803d10de165c8148907007a02f40b7886f0b2e1c6481483791216050a1bcc0bd10de00f40b78597011240a438c8697009a063401880f70daa1964326832700ea430c482825b06f20974235841508390de68db8277010a1a5c044804d031a03dc845818f0e3240a403180bf0dca1ba43f887e30db61b4437c88cf13720de491e8095192a01e414a919686f3) (ReplayFast.packedGroup 6 0xd3c59240758072034446d886f222a443404086590c9a073c218924123d60c7c1d282bf0a4635dc70e8d5123fa01d46584101810238946688c331aae01d621b80dd008a448201cc039011609d40138075028a347c69981010072022c13a8027007a051462880f101a601d46998d151a4e347c8fe869d0cb21954326869b0b8634942d2816f064e339418b86d508ae1ab423b8d2c82df193403a86550b8605146998d151a4e347c01c808b04ea009c8fe869d0cb21a6c1bc86bf063e115c18686e2828b00e40458275007a05143628c60828b020403a8039011609d4013827104ee47f48f581bd02de102c0a286c581e2168a0a2c03d028a31aa205c0f5224d051601e8c7d08d63164033814482df06f4040807510de00e40458275004e47f432c864d222a05bc19386c50d7e102c6c68d011c1e329c06e900688171a6c34e91fd08ae022c138827704ea193432a85c3221a079412d840b0dc617ec38cc3171a0a32141be85ea8dc747f412d86d50e0a05c43718d908dab1a5c36a8b588e0b16947008ca50dc710dc2fa8b4a8dab2da42098b48881702046868e2519a230cc70580fd08151b1604081bd02de433a354c5230a4a38cc621915f16d22cbc2e88347869a0d1c3548fba82df193403a9115221a00e40458275004e09c413b91fd23d6096c34e86590d360de435f845702de03c4069831f02aa05642ad81ad074a4644360830d02e2364c6c88d390ada268421b91428d8325b41bb896e8d7f03d435ec47701a50de603a83790d6f00f463e86ab8d5a31d203ac039007a193432b86ab090a120c03a86b718a101d601c86ab0906121401e864d0cae01d463086b786f21402355c08b04ea009c6bd860680eb020403a83510072022c138827723fa47ac12d910d24ba05bc46d80c7011609d42d1c0270a43007c03d440b8762011421b80dd0132005c0bad0f90dbd05be01e8c6b028b00f462c8c6f18ae311c15b8045086e037403bd1f7013100e632a864d007201d42e481bd0376211c6ea8d851b3a378467b84f30ba6170c6e982630b4a05d45d44075828a347c0e0807700ea33920a2c1bd0376211c67b807589e602ea01cd0b7007a19643268075064e05bc2e48521081600e46308dd51b0a378467b80f10ba60c440a24417807a31841f180710d2e104403d8051009e44648c889ac828b00f463080710d2e2cc45ad817312f2446403d40398cb2193419380bd069e00e46c68d011c2e019c0f580fd062e2cc42fa8091a19a08da01cc6590c9a0c9c05e834f0b3e03c401c830d0bf500e61a78697113e228c5948b31082a1c1c2e9841701fa36640f59007028a1bec37c87cd0fc61b043988705002e09a40bc8039012209dc0c780a71971102e290816f0cb2193403a83270caa170c2058dd51b0a374c6f08cf70b4a174c8aa440b8c9a05bc32a85c30a42172432c8075064e0d3c2058d8d1a02385c8a48317165d102e290816f0b9219643268075064e433c20584770b45102e34b864d0cae102a2d1c34f0b3e1a5c35585a316511aae32686550b860c542fdc30f19dd0c5618b8cff1a1a1c1c18a45a3818e033c34e869b1662104c592908f08ad167e01e8c59189a4a5c63e452182de172403a80bd007a31746ce8da51b0233cc6d9806b01e211ac803842f9a7a03648478c96876736cc61c86970caa19346d185c30d6e2cbc5ac8b6906970d341a3852502ef1aa42cf416f8cb2193403a8327007a1a7434d835102ee0ba468f8d2718a234546728d2900d603c418b816f0906034c04383b30d790d163558345069614820bbc3510cb2193403a83270d3a1a6c217816f00e20f8c241860b0b5e05dc648808708ae377434b834f1146234446e88cd0826450a0bbc3510cb21934193869d0d2e1a6c0bb80f101a6021c22b85a31baa10446eb88f71939168e34b834f1146234446e88cd245e104c18b8d8c82ef19643268327007a1a5c62c8c4d18c23f4c0bb442f86a219643268327007a1a7434b869b18ba36746d28d8119e601ac078831702de120c0698087118222d41d9c457082622b20b7c64d0cae02ec280407582de01d42e485a30bf613cc1f183b301e201b42178dd5082237ac6f046a78ad6300a217c4f307c61724353842f069e03c403685d311ba034a353c34f09e60f8c078806d0d2e335c46880d28bef38cc34e85f68bf7193432a85c3076603c43538dd51b0a374c6f087790b4a174c2fd46a78c9a19542e1806d069e1a9c6c68dfd1c2e16945c488d720062df41bd8151165d1a9e1a7864d0caa170c34e86970862158c2758581083a38dc2e98ba922be365a218c34f0862174c35686e28863193432a85c30d3a38cc2918431083a17de2be85f71c49172692b82e88b4705bc03a845d017a42dc2d184f308ee44342e48dd51b1a37f42068e17017e1ba43f18721228646022e4c64d00ea195485b816f0766168c27985c308ee154405e85c91b0a374c6f085a50ba6098c2fdcba902e6424c4db45c9a21a117406381390d2e0d3c2fd85c91732174c6ab80e7017e1b9c3f987030e5a49340be45fb881e49fa2e4c34f0c9a19542e1910d08ba17242e981ed17521fcc37380bf01ce34e42d28d468b9311740638d991aae07ac07380bf0dce1fcc381872d04d209dc829817901f642a22d1c5a307c611d42e4869d0afa117405e85fb1bb636547198d511c3a))) (q (ReplayFast.packedGroup 6 0x1a5c23c85630aee15941d392511b3634f46d5839901ca1ef40ef8b7f082610545b99231089e368c1f88da083bf06f404086590c9a05cc0ef87150f9a1bac05f841524ba470c133c4f3064d036e03381bd01021a7434d82a303561b8c1a781eb0e0a1b8436c8c8d04fa036c5418269082a099a36cc719069e1b8434e81ab0732039436c8b7f12fa09f420a9191200e05546424719807a31548278c468e0b0d3c69f8c9903260e5c4be46e3837a020434b8d9b192e34f40c980db0732077c4cd89930e2a10548ec468d8dd602fa114c06700720e9c92881bd01021b04114834f0daa1ef42918d51073203945bf8415017e1bac3e6875d0d191b560808dc68453023c24482290f791b0634e869b054606ac360834f0daa1b842918d51209e32c2370c69716ee29fc1cc827d19191b5634b8d3f1932371c0c9852313051b0634b8d9b192e34f46d681930732148c4c940ff807a1a5c62e8c5f18aa3f4c1a780fe8d530ccc5c145fb8202365203ac0751b020d3c01c8d830d3a1a5c1d38d3907322ddc29185fb1b291a3618692088203148c3de4075807201d4928869d0d2e0e9c080817d0bf71214208c7670ac505f60758067037a02040ba834f03d617dc37387f30e061cb41348277223a10440c7817d02f203f491745f78b3e37046a68e1d01ca483a2cfc45f017e03a4883441181d644b20bac69d0afa1a5c6cd8d3d1b5a36a40b7c3990a4615ac5e3410180720e9c34e86970cb2193434d84570356040424281458ac61604275832702e1040634d82a30d3a1a5c2be8101069e05d42918983170a2e4c5bb8a7f0126075c64641018d3a15f46cd8c971a7a36b46d48437073215ac5da4075a4a206f4040803d18b231bc62e8c5f00ce03a422f80bf0dd61f343ae834f037a00f434e869718aa05b41cc84850ac648242c0831709d6313201cc039019206c403a8d1f1a4e34540428067056e48d42e48d3323d647f4138827508d6344c6448277003e0114080807701b23442080c03d18a210dc7e58d2880eb00e4064803d0202318403a859f1b3901d608081451bc200e46c28dd5007a318403a83e3018a033432c864d0ba605bc1938cf708224874847869d193a06ac0c985eb862225e2218cdd71baa1a7434d8c9d08ae06ac21b81931349104667b869708220c445ad416f818a073c20b41458202425401c41018072032401e86590c9a0514437816f18d6363408083271a020c5c2188da50b3f1b1413a44319b1a019c70b808103621954326834f03d62cc42fc85e90bea2ccc59782370b7e1c9431287a3081a2a72080c14502de385c080803882df0514437803901921a7432c864d08620c9c0b791eb23fa09d40d586c5010200f434b8c59189a31f462a8c57188e019c18b846b008a064c06c89792242104c4ba416f8cb219342188327028a05bc2cf804f1fbd167e32c864d064e1a740d5859f069e17ac2e991bd074a2dfa2f5cd991aae32e468683170b43064c4b6459f8d2e36cc61c8d81192e33cc69e8317032625d44b6834b12f110c60a7803884c7148c35685f6828b00e43708e150072034430386e106a2032434e86590c9a1a6c1318327086247f4138845705a606ac0a285fb08a30c5c6854145857e05140b986c0886319643268263064e00e41a8807501020314066803d017a05c418a834f0862423c62c4431861a07ac03380d10c1616741a8869d0d36051411b84510e420edc02d87e30e5e09a413b8cfb201e0f7a18ac0c5019a00f48478c5c82e31a7434d845703560c541a7814508620c5c6c88d3902e23252218cce91a0a05c464243159b5234f46c08c9719e610dc0c9831712e1098e01c8b9f04c6148c1d282be84c7073c90a41759962354470e8171832610dc4bf416d8d3a15f401e86971fa631d46378c550ad62e4a0a2c69716622ca42098b2480eb020401c80d1221a236c88a80751baa36146f08dd323920ec42d2814519ee03f40b885d31b3a05b48f58d63008a005c35c87f30ed243ea0b8c14519ee196432683271b0a034446d8de11ba6169432a85c322a905166c280d111b637846e985a50c9a19542e1869d0d2e04e48418d410a46098c2e98d9d02da47f40c981ab135501d6326803901a2236c32a85c3019219640a280750072034446d864d0caa170c886808101921a7432c8431064e167c18a825b23d647f41388275035609dc0f285a10bd6362c6778d3902e2356c1d880fd0326011406c801702ea02522f5c317083a342a2d0c5a1083a365a2d0c3b3083a457a1d9c697165e2d640b98976862b193432a85c30766107418a8d968b3f193432a85c3083a38da218c0750c9a00e406888db0caa170c32c81cf083a0c7c1d282bf0a46365418686a880eb193401c80d111b619542e180c90cb201d40a2cd8d1c2e452408083271a020c5c5978b69069e0ddc2f48da5168216845b54101839e48ea03ac03901a2236c437864d0caa170c88a910d010206c434b865900ea0c9c080808f23fa05141d9831502e2364469c834f0ba6039c3468b98862b0c5c18a834f19e50ece1d98379869e4a520b7c03d18ba0d3c2cf4145a22a02046cc8d0d1c4a355c18b80fd01ce436a080c64d0caa170c88a910d0d3a1a6c22b81ab020205146c88c951a7210dc2f5819306fa25c20a2c69b0d3a115c38c87050da904066cc8d0d1c4a32e40808317086e) (q (ReplayFast.packedGroup 6 0x74e040869708d2148c82f88e916ee2f3413b826104e2367209ec0e5036600f463086970ac613cc2b28cf701fa04f437a87f10e1e1cec0ed82cb031e064c13b911d193905be24281b300ce18042ce84f3046233dc39280fd0f461bf409e4101807a3184035824500f6014c6b140db88be121430686011bba16742d7924681232e041be8b4480eb01d401c9251037a020432c864d074e036c06480911b1a36f470b8d4900ce0e6407292531c26073c1938d01238e0c5c591834f0bf217a46d292370e7d024606d80c900720e9c03a86590c9a04042a881cf064e074c138827502de0a540488d39186a34fc6ab8ce9062e0e5418a409184ee19643268327057e49440de808101220e6407291c7082a0d1c1bc8cef00ca0d321bcd1c700ce0d362f4873e868f36646bf8067048a417a048c6590c9a0c9c15f85251b0630ec6e690b9062a0e4c8de8fbf06ee2c9405285f501220eca18ac2bf0a4a0d1c8e341d38cb2193419383a724a2074c18a8d391a7a355c674831706f10c5615f81bd01020e6407291c7082a1c1c03280bf0dd61f343ae83150ba6401c6c04315837a36646d983172411074e41591ef2409040601c81010da905de34b8b7716fe148c0a2c5d31c65036e01c807524a206f4040803d0d2e036c6358d8d1b7a385c6a48067073203940a292531c2605bc04781770ac6097438a87cd0dd6462405f417788ba0c520a2cdbd1a920e6401e8c6b00d6385c1d3869b1b4a077c1a7808701d62dfc22780d30bd211dc3158b8081b700e41d3807501b605dc080816f028a0e546ab8c351a72196432681d309e60c9c67482bf238e0c5c29283478ba20d1c59141d39aae30d469c86970caa19342e18d470b4a2f2c5be834b17bd051692881bd01021a5c1cc80e503a636648b381450ac6097438a87cd0dd602fc032910d09e633ba0a2cd990caa193434d8477090218ac6c885c30289074e0728399037a020434b806703a611ac05f86e50fe21c3c18a825d0ac50c56033808b08ee09c413b8295218a417c1228d7083a7019c0728399037a020434b81d30ac6097438987150fc61f3437c86eb017e119c93a826981fa1b7212ec56503c1074e033808b24d609c413b829520ae09146bf4101807201d408081710d6d04061d3869d0356074c0808d5083a71a5c1cc81d30202310c65882298326264c4be834b1335074e34b8e331972148c0c9899282ef494401e8c5f1b0634fc12e8dcd00d604046e3913300ce06f40408c9901b202fc37487e30ed6401c8828cf482df022c34d909f04e1036e01c83a700ea05bc0be80db02e303ac37141458c1e2f8206dc03900ea0e9c0b7869d0d360a8c0d581770dda05c401c83a724a21a5c0a284770ac6159406d4145807201d41d3816f0d3a06ac0bb834f0d360a8c37081710d2e1964326814503d6019c1a79251037a020422e848103a61fcc373859f081e38020e9c34f01021cb40f6826904fa32e20bbc69b05461a5c6d98c391a7a325c1cc81931326250c4be899b0a4a0d7c1a6817682fb00f463e8c5d18aa174c1a7928682e300e403a83a70db208a436080ff24a205f41318d9482df494434b86590c9a20ac6c18d9b23de09746e688d917322dfc356837b03da46f46e387f3064e1c7c27991811b7501d603a808b04ea07cc0f2827104ee096c01c9251037a02040b78d8d1b7a35b46a48067048a0e64072905f244607ba0b7c03900ea022c13a81f303ca009c00f816f018a03443058171039e024403d803d18b231548a8917500ce0e6491140918b3a079492881bd1b0633d485c806701fa024209fc7250f461bf409f4171829e074a0b7c69b011609c413a81f3054e0794013827704b649440de8081007a07bc0b7848501a603ac18a8c5e82df0e9c92881bd01021a7434b8171062a03ac0698479090615f488684511b2234e40b78d9488a302040de92510bee1ba43f187210dca1fc439d903f0b3a180c30681011aa235dc072824524650c5601e8c5918aa45448ba80670732417a0b8c03d0d3a1a5c62f8d3f1b8e03ac29180d308f215f46e0856b178e0ddc5c94075807201d40b8803d18d6031406683a71a92423c0ef417180ea031406680390cb219341d38705039e0c9c0b88315069e423c01e8c5918be31546268399062e2c8a0b8c039074e19643268075019a0314068860b0c0e1c140e78327057e167492881bd01021a7434d82a3035605c430c8db1069e168422886ed9a72413c64a445180ce07ac3768451046d1bb60f580670e4a1c843d187e30dda1cbc1378269082a09f48c780be8b43196432683271b0634fc85c85a119311c1601c83a701fe17ee84786c0845308a42fd46d980720e9c6c0822902e901d601c86590c9a01d46de8da5069e0c7c1d19143072a2c8a227c69716ee1a74709855323aa2de20efcda51b7a1a6c858407580ea11e401c9251037a020434b83a703be36046c18d39069e0e6407288c716fe2ddc20a8523017e365437285630fe2159490341df80720e9c03a847924a21a5c03382290ac6159406d80ef03be0d3c36c844f0dc7013c7ed444f8aee00f434b8c5518e245441cc8b7f16ee104c20a8b73200e113c6268c6509e60fc463446d9807201d4033822924a20e9c23c86970ac6159406d81df069e15dc69f8dc50f7a0e5c23c8b7f08262dcc22784a31b7218041f8924a83bf) (ReplayFast.packedGroup 6 0x42dc03a804d1bc2174c6a08db7074e1a6c3158dd70c1e0e745f2404d809a11e44178606809b165c6a081b31b6e03948f6842d0122374c03480bf0dd61f343d08dd7187a12140268dda80ef01d41d3803923da01bc01e807718d6352489981de80ef00e403a83a700ee02dc080813d069e03fc07990d482db07c410e413d81e60e9c8f6806f1b3636cc69e8399211e34f461c869d0d2e06ac1148c96820300e403a83a700ee47b405b813d069e03fc080806f00f61a7434b80c5018e104209ec69b0c561a5c6cd8db3187234f46d483990c1e2f945e7834b170104060ba8263069e371c6a8839902ed02de01c8075074e01dc8f6806f016e11e430386191b620d3c7e480ff8d3a1a5c34d8051009e446402a919108b2260c4c4841312fd02de01c8075074e01dc8f6806f187a031c24285fa80ef47b401e8c5f01fe05f42428c3d0c0e186463c4075807201bc01e86550c9a01d403b80b718c204f405b8dd5007247b46ce80771bc2174c01e8c6101e23504037908f086102de03b8075007201bc01e86550c9a02dc6358101027b099c0b686250b7a08f400f8fca820301d405b816f007a31ac078803900ee385c8f68da5037a355485b8e0f081a119405f813d020105be03280692509040607886e70dd61fcc3e6872d0eba476c080921a827b47b46d2803d18d601bc0f48d6d00a601ea05bc07700ea00e48f690b700de1954326813d01e205bc12e80b704ce05b4312817e816f0d3c05b80f123da3554037869702da183413885d3173207b43f987cb0bfe16740bc4271a0ee355a12ec0f123da01bc217416f807247b485b807500ee04f4037816f04ce03c412e826d8c4a05b2133c47701e21a7434d807b0036013c02a8c9108b21574255425d80de1954326817f8b7a05e6290823c82df00e48f690b700ea01dc09e80f1037a3554037869b02de0d3c0b6862702f205fc240807b0b6a00841f6417fa22a02fc03488d90ba6382a0bcc34f01e201bc37386eb0fe61f34396875d02020b6413b826d23b607a403d80530ba635fa080c0f1037a01bc1c7810082df47b4037869b1b5205bc6d1816d0c4e1b142da823c82df03c48f6806f07de09720b6c0f1074a0b7a09ec1bd23da355401e869718fa317423585d3069e2e6446c81ed0fe61b9c3b480bf037e04f4634816d007a47b462e834f0ba62ebc5d585b518f104f6235803d076204f40b6c62518f104f646c8baf0bde0f9203bc075090a181c30d8ddd00ea1214303861b1c2a00e403a84850c0e186c04883510bca47b485b80db01e20e9416c90e5069e05e403b922906a203c4037908f02dd01de1a782b304ee05b40de80bf0dce1fcc381872d04da476c008800703d205fc209807704ce04f491442679ae20a5c6564179812212140328069102233fc0e79290827b0d3c159816d037a183409e80bf0dca1b9c3f887f30f161c0c396826d23b600440bf81790826075c7f3425da07a36820e9c16f1a9a0374646416f81ce0364656416d88ce117c700413d856603c40de806f017e1bac3e6875d0203482418585210475036e01e8c7880eb00e48f690b700de00f434b884700ea31846ea8d9d1a82376c07884690a46036c6f08d550ba6242420b8dd322161dec3f986e7017e03648478c9c81b7376c2348d4123da0d440488dd704be374c1bf856b00d202fc37587cd0f42155a03ac03900ea384c929803d18d6193432b809109ee05642804075807247b403a83a501b635446d6834f072e05da06dd221069e1ab40bb83971aad01d6423803923da42dc32286970c9a0d4403a80f10122036c080813d074a0b6416f82770c361a3c0b7816d01ce34f46a8834f0a462e745bb833b141105be34b8d4d1c3a36a4291834f072e2dda0b6c0bf0dce1fcc39687031c62148c6d8834f23b600440bf413d8566126c6d68da90a460dfa080c45d08ce386206dc69d0afa01a46d18e051c02351c1a7856b11a50246241923e80eb00f462e834f02d900e603a8d1500ce349c04280391a3e494468d82e9074e34440db839901ca040409e85c91a66022c23580bf0dca1fc439d809101b6417c91982770bce09cc0f2875a812334cc68d8d1f0cb21954326869b0c5634a43078be10122099c2e1413d9a3e345417486590c9a04f423384151a4a099c2c6413d81ca06dc0338085017e1ba43f1876b027a03940db806707321cfc13b91a5007a3144035827d2266322209ec4850c1a1804698859d0b5e43ec6924101807201d468d8d1101ca347c1cc81b7074e34540338d27010a494432c864d1a5a43a405f86e90fc61c8418f91ab061a22a48e240db807a3144079824521c6344a03ac0751b0a00e46db82ab00ce375404086971a8206cc07280db1bc246e405f86e50fe21c3c39d8101073a092c167860d0c1e375c12e8fd4820335040d980811b6e03946c28067055646e405f86e50fe21cec6f083a71baa00f463086971bb6148c09e80f321c604046b181e7073a1d6c16785e7179904f66ed8de11a8236dc34e86970d3618ac6eb857d0ad6183c60240db9b6e350407281b3074e3614155806701020e7412581d31bb6121406d8271017e119c6e9813d03d647243b8413d807a31846eb80f3090a03941558067244605bc306813c84e3121407282ab0dca1fc439d90c681b736dc6a080e50b3e1b9437487f10fc61cec3b580db059d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31341888c5881230134174803900020e340e680b703a206c401e869d0c8a19347e9922f0a4636546d682b10622477c59886fb02e61f344bc8723035204ac831815b157a1a4419c8b6e80eb0134174803900020e340e881cd0d3a1a5c3268657035601d404880bd1359024601c838d03a2073491785231b2a02442f54075807a3f4c09d404d807200041c680c90362073402680750177013c825904900f501d601c8001071a0af403a92430b9101d6000869d007206ac03a838d019206c40e6804d03a203441c390490d2e02ec2e982230c0e0b4c05f898304c2252205fc64d0cae02f605e9190817705e469e40919aa2064c658407580720e340e881cd0d3a1a6c209922f0a4635446ca809119620c441a8819308ae25c2026c03d189a31641888074800300e41b7869d0c8a1a5c32c864d06460134000808b23d647f413a83030356007c0aa816f2322056434880bb05d226244d689671376148c1ae913c8177196432283030176104c4ad89a7067224ba05dc69712be24cc19c89ae8003013401c864d0cb20c8c1b780bb000202fc2a8869d0356191432c8155060a46444c4896706ba44f44dd8159203902fe34e81ab02aa02fc8c88824817f0ba41c8869d035603c40e69087010a1a5c0aa9191135a208c2918d951aa236b465882b102e902ee01c908701e2423a000c0390c9a196419181cd210e1a7434b86550d3606ac05f84f30176170c00085c90ba6360469e8c971b46064c2d2882113561afc2098457134502fe34e81ab009a193432c83230d3602fc6888d2d0b9232241a884571a5215f42b5843702ee268205fc69d007206ac026864d0cb20c8c0e683890d2e02fc0a2817b1aa1051634e81ab0d2e05140bdc523103e05de0aa9190828b032c6d68091028a32c205fc03907220134078864d0cb20c8c0e69087010a034c22e81771a72354469e8c8d00ce0ac429185d304460d4424181d31a9a351c05f843707621bbc20c87610f0505de01c8391009a193432c8323039a421c0bb80390c9a196419181cd210e013407880d30d3a06ac042869702f2174c11183510906074c88681552322260c132909a82f31a5c6c08c97032624cc12390e31ab905de0788391010a148c6ca8dad1962019c158819302eb036484d404d8072193432c8323039a0e24843803d0d3a1a5c6288c5518b2013404591eb23fa41e462b81ab188e05dc16982d1048e064c069893312763f4c2f4848518f9013601e8c5900ce314401c8c550366193432c8323039a0e24843830b010a3174158817502ee021c076804d01a6000422e81790d7e32440df8c69017e43448c041798072000401e8c590d2e19543268fd302f2102c63485c3044d05e601e8c7518aa1a7434b8c6f0afa1a9a0bbc03d18aa314434e869b0356311c09d81931fa6209435f8c6f08ae10dc4d24175807a31746288c5503661a7403a85d3010e032c63e81ab188e0516303819305a6206c40a413b807a3154174869d0d2e06ac62381931359040601e8c5118aa3f4c62b8c4701fa01140c980d9012a05ec36d87f10e0101d601e8c5918ba0ac42e9804d18f900e601e86590c9a1a6c01c8169205201d41d1832111de04046358dd51b7a340490c806b072a2c8c0a291ed1b4a098409d9133054505160808d49020201d46de91ad1b1a0e8c32c864d007240a41908d01243237541ca8b23114e070403282ad057e05a447780e5028a36948db827721ba15542fc8e131c2e072c0f74145a0c6098485a413b94e60ddc5384101807201d409d8039020201ac0a280c500f505be34e869b1f96115a0a2c039020201ac044869d0d2e422c0c6810514ee06ba09dc6590c9a40a419083a3011200f46308c5f189a0ab41ca830f027627c4361824b18b104ee0429029007a317c8a88c4d18aa01940e083990276312407c8145039631d42349080828b00f48148c4d00ca422c0c7907d03b104ee01e8c5d18be30b434b869b13a2041462382a30fea09f45478a8b039629f42ea834518e901de07c813a80eb01d48f6806f007240a40b486590c9a1a6c1d28321031223bc822823b054a01dc00f80ed00f501de03a91ed007a31ac62e80770ba631f2048c1451b5901d601c80751baa00f463090290c9a022434e86970cae02448fe827500621fd40c581cb035e02f60ad84fa812302146a0816910aa06d46c29029016e1964326832711de02f46ce85d31bc20d446eb825f08be02fc37487e30df21c841888091027504f607c90b280eb00e481486590c9a0c9c03a8fdf02030144044869d0d2e477207fc0531fbd02de032806719dd024603380f700221fd411b80d1234501d60b488ef2052022401e8c5918d6315462682b7036e0c5c0268c7d0ba6317413a80310fea072c355404d810a019c01e835118de06fc22f80bf0dd21f8c390804d046e07940f5827518b9013601e859d0c06186c63c4039807247b40268d270b9202446928467076201d48f690b71a3e34440db80911a4a01a468c82b31a36039405f86e90fc61dac1cc806f016e07c485f40b79a360244692806923da346485b8d1304f2090c8c64075809a00e48f685c900ea34c203bc03d18f201d62d8909c809b00e48f690b700de00f434d807500ee31846ea8db71b3a01346f085d3016e03cc03d805100a6013c88c82a1229646444a740b780ee375401c91ed1b3a) (ReplayFast.packedGroup 6 0x19160a884b7044613ec27e84811f9d0806130864483ff07fc1008660905f020c1548a9c905707c411e441f88ce0ec41f28e27083d209629f87a4904702142348450904304bc0ef481b8392061240ac6790d6120464088e69049e3cea408c24b04ae3992401c8030fc920161e88ff29003161c29947ff8c261ff636687ec8ff303e407e8e7c8fe7019484047f18b1e1a1433047eb818e168c11e47e38c1e0b3a3c9c47b0f251f860da90ec8fbf07241c24799882e20343cc840d0bd2175c31a86ae8fbb153405281ae8f971f2c1d447d9890a18223e7c49720011f3628e86948f17150c3c547cb8d2216023e4c0511fb51f1e4c0836716e91f0e2c2850e8f8316142f7850f0b520de43d747bf885220323dec78f10111eee28e87b58a8e15ea3d9c12b03d91c762a5871c8f5b150c35247ab8a86088a3d2c4bf04c91e8e08281848f4317a4358479b8972088a3c9c3bf04851e2e2c0857b07521e2634883a48f0f19a418a47858a421e0e26e87c68efb19a43bdc77109a90f8602f83dc87b30f6401083e08ef3125c3bbc3150d9a1852077c0ef01551dd602d844907720f6a3b8c415063d1dbe33f90088ed714f425c82668ecb1f9c80d4763840a077a3b0c78d0f62148431d84ce8ebf05443aec6870a011d6e175874a8eb31a1c1904751896e089a3a7c4b704cd1d3617582748e971a1c3a2c15106411cfe33886a48e73134420a87ef1f3d1cde3d3856e8e631a1c0a8851109f51cbe3c784d08e5b1f9c7cf47258a0e134408a81ae8e4312e412e471d825a099a38dc2d307510d6617283588e33021404185870bb514ae25a852a8e2b019c3b7910f20de444400682308e1b021423584508433007410c409b8a9a026c069808703551c2e29f825e8e0f1d0494c83b91fc9164e03285931fee41ca381c04300ca036438180770e0b290c36d470383360252380c671043d1bee2a381ae8df3157c25f825c8deb071c08581848de7178422c46f1821e0612377c0f10ddb01547ed46eb83820c5c83946e9897e14ec2ac825c8dcf13ac0b346e58436087417681ec89af017c26b46e38dc6118c2368f7a8dc73e242308f7c8dc3152481943c38a9a02aa1e0c3c3078219821ddc3bb07b51b7623a82428db312dc11146d580aa0f72361c483048503ee1758ffc809303ec02446c181ea331235cc2e713811ade03681cd01a51aae18890728d4f006c7ed438b856207ac0418067222245e41c546998e4616cc87546238c461a92349c5df05491a460e886be823f07447f5404980920bf408f468f87760f7a32ac03b032602ea322c75106a5190618883068c030b941a945fb8876025a2fcc54904cd17de1db83da8bdb00d41ee45eb8cda1a922f3ca430de11756228908c87170e2c11744d789ae0f7a110cfef044117462418fce889f113c19345c99fe214ca2d6c7950a4d0ef61db83de87170c2c1c543bb877a0eec330429d853a1a92192c0790de60c1a18ec31d0ca60c922d0c0670eb5167e03390548b3701c42d64599836a21b227cc4f909f5165e0978fd88b2b0ab4919459388d243ea03bc1b500ed01ee038807a881701c4205458d836a2f022aac07f233114e6158912a8a6f00f47e9453588023fe203cc06300f114ce3338598845f019c117409980fe0262135c08304d5025603f80948837021420d43e580d20f92119c067046508de03382368463019c118423580ce08d20a0c065028110660428418812f01fc04b42ff8cd60bfa26ac66909a9134e33484d289a319a4268426f810609ba20fc085083d133e33484ce8a6326744a845258cce166a290c6670b25143e333859489c71fac3f044e18fd61efa26fc7eb0ee913763f587b289b71fe43c2449b8fc61d2a228c7f10bd9113e3b2876288631d943ac442f8eca1d12216c7650e7110ae3b2870c88531eb43d544178f5a1e6a20ac7ad0f2510463d68788881f1eb4385440d8fb21f221f6c7d90f810ece3ec878687271f643bb43918fb21ed2184c80506110dfe40287c286f320143dd43518ec21e921a7c7a30f9d0d363d1874e86971f343a643478f9a1c5200bc7f3002d0d163f9871a864f200434c431f8ffe1a6218ac7fd0d310c263ee8640802f1ae400b40bb81be018c05d430781fa019485343058a96143a181c67f20690b2e3368692857f03cc7e64295811a10a2057c087015d02ae04380aa84eb19c4183423b80de08ea139c08d085508fe037823e847b01bc11e424180de0902138c08b04e909a6045827284cf19bc26e42658d2e14ca131c6970a69097e34b853684bb1a5c298424380e20fb2054c0870151029e04380a6815b021c05642298cde138a113c66f09bd088e33784da83df19bc27041ed8ce20c120efc6710611074e336868e830f02240c34185811206120c5c089031506f634b85388003102400041b7807a45b20c6c0f321c506260378fa282ff00f463e417d807a31d20bdc03d18dd05e601e8c6a82ef00f46344175807a31920b7c03d18bd051601e8c5c828700f462c413b807a3152080c03d189902fe01e8c46817b00f462840bba2e201e205bc7d90e6d02460de806704d101d63d1875e809b0c44431400180721964326814300720004824904b071a013483c80c904ea007c04281b1039a07448f591fd04ee01ec01e810118990136000804d00ea024401c838d039a1a5c5ad80bb007a)) (q (ReplayFast.packedGroup 6 0x1632599c65f0ca61402002c0e1049a0aac22887f30da2001403c4b319ed60ffc7c14b2f87e60fe47b94b2987fa378a54dc3f907ee3e42547c1eb0b4129fe15891248c8b1a1c32243db8a8a0f6a53bce6f07e239b251ec5df0d4928a6122890e941301ac504816e944f00a400c866f07bd2826067806f00d600a494d800102f1274e7c084011f0527463b6910f0b664444005916a8cb7196c32784fc939f18842e749c18a921d3a4dcce7f036a39ea4dbc6730d5d26b62f080a508b526ae0dd9058934b03340128fc1030d268e4d18e471c72064c72249a3934638f40cb8e4e9347066c0c88e3a93430834292499d822a05724c1c5850a4121ce1fb83fd10e63d0a4c0c53f0e7d21ce014801907bd074e33f81d2827f04fc11b48658d02074a426c84d10ca081c105887292f31504352497785a608724bac06f00da0bac191495f80de257c12b82551e4d257e037806b1cbe094472b473791d21cda4a8c7010549252600f823a92670e5412582ce921f0aac2d0490b8a8206ba484c1e7120f0ae411847819fea090a305c5b5105517fe063860a8a5b14b4367441ba06e08ea1a7c41b0bfe0d3c3c043c789820f1c3304905856208da211c53f08461be2446c315081a175a426c905109a081c4464905841a0824419490380de08f401680d291f312ec1ee48f787a223be2c3852091cf054434388e691db151c2be48e7897e09743c98500905b0f3c29047998aa61e6431d86370bae20b435747998aa61e6447348e98a0a14ce1e88760899718ec265853288830db40498315076611023c2c5e90b0e1e142eb48e78aa6149a472c4dd0fa923761e5822691b70db480f48d98cbe3ff246bc89d023a20a246ac2090a49233e31283a8919b124c308465583661952464c67d03a5231e248856e9183147480448b98a261dba40fc545103d22d67d586b0916318ec0ef811509a522b61e985209153105426748a387a2133a43ec36102e6235c193481f8bba207a40bc08701160b4c40b486f8a8614343a7486d9d9e064c7404863864e10ac0d0481f811a021c2518456903b0324046838d0071204e25a84d0901f0234044853d0972097a011c375004501f601d80788047203c03e802310c603241c28813201a20a440e882906c20b9c436843106aa05cc487913b103d21b61b08326903f023404484bf037a154480b481d810e0224334866b19363474480889d032e04cc6654813a01a2312407c07d10c6204c28b880e9027218c03e881290330c543668610902f177c15148138ede203e1be88c48eab0c541c8852080fb01f41b783a510c601f41be8377115114ae89d86b084030d7c100407d80fa0dd6064819d871a0e9208dc5870a1d01f643180c9070a046c011881906c2199418f886d082e1054431807d01920e1408d8023103222a4464808d010e022408a8157026622c41ba86e90a8a228c4568173096a14ac0ce8ea486eb233c45c81d71e2d046e011881d01920e1403e802310c6023404483610236228c25f81bd06e7154489e411b86c20b9c0468087011205cc7528f0706aa1d543c783311192046c28a85430a8a230447388e5022a12d40cec43909a5046e04380891d4a23b477e819b1d96055c09988cd11cd01f601188630192021c044819d0a2a055c40b8813070a01f408d881d02e621ba08dc089103222a445c817303ae3bf203ec813102e06740ac81570a221454275802310c60234043807d0112231c40f8819101e22c4454817303ae0dcc1ba8ec51d3e3bfc7818e4f0676046c23490aa903f0df443148138046207c4098818903f218c0ce815710fa205c1b08173074a0dbc40f487d85c20b9c17281ed10f9207e1aa84310cca0c9a40bc19d0a06220c0118863116a207c1b086772059067606488830046218c0ce8817103e0e3444188b506fa21b604388d510da3b4c0cb8eac91ab021c044886e902f03240ce874f0046218c0448817070a230440c88b1115205cc1bb85091e11230646083310a12239a460c8d51039205e064819d0e9e008c431838d1182236440b816691b3021c044817306fa21be4378efc91af10c44e448c1903222c40b985091181204e199881291ab05cc460c087011223047664817865a205c0ef88d381fe0ea2466c087011212d428384d111833c040cd8ea6833b03241c6819c881f12bc22b419d874a067409988c8833b220c45181150cca008c43188c1103222c4454836102e612d418f840f082e067429481d70aa215ec45c48c1903a19941b0833111ce12d446088cd0e5d23062bd855106fa44f2451c8b5066223a240ec3311039221e2a98528910702340448349897e097a011c8c10cca0324451900f10c6032c01180870112026c46581a7035604540958541069222c443e88b9116a12d41ae85070e5d0d26332832d110a220c4458887096a141c2688415112a0234045808908263d547878349063d234635181aa919f22c428388b8919b239c28388ec9197021c04485470355232646488a9066e21f2464c331065a2202463c8ed06e222e2460c8a3010e02240d3812b0ede231444e832b10c1228e043808902ae069a404c4e31011218e064838d10c51cbe39787fa8ee31dc42674863874a218a44fc75107963fca437cecb03363a92436c19103263a22431c863201a238a431c8cb0662228a42ac1f90479211e51a83cf144d) (q (ReplayFast.packedGroup 6 0x36a65008335168d31d663a84589b4b0ee41394da38bd226da2fdc4130bf53686248850b0add367609681ae9b3712cc1114d998bde18426cbcd3d065a0cdc59e4d958bd2175c31a86b09397083410589ca9b270da44a94d9186c60da45494d8d8d0a16443304d3d9a7a2f5a053c05701da029a683cd0717a1362e1b5836912993626196833913f536167dc8f9e9b0314f425c8d808f1714643c54d838d06198261ac6651869355e3328d569b03088c3b58d7f87720f826bdc53d0972018402e81ee91530f4426747b791521eda66bc20d041627124acccd7127e0d944ac4d7786c60dac1b489429ae30da41068ff2914714144514d6d87a235926b5c4b50ee1359e1e987609ac727941998ab89a8f0f4c267cd470f22133a6b0c08f04b60a923a1c337143d15e62a285788c7b0c543fd83910e860bfc31e850e9abb0cdc4bd4d5b84563caa5fbc50b17ed2a5e2858a969aaf142c61a4d558d0a0c8a3b8c6690ee134c669888f69aa3128c2be4d4da0060ea22bcc4a30af134de3348d369a9319a46374d47872223ba6a2c33115b934fe33583691a7d346e68d87fa9a830cdc4cb4d3f841a33da686c5870ea9335e1b6836714c931be63787fa900313744004cc399862bec6868bc49987335c6614d338f6e1ee421784151a660bfa69ec32916c534e619c8a1c9a6f142461a4d0b866e342a699c63f09a534c67dc901a887f10fc102808f054934b63b087649a530ca45a64d278666276a62bc33718ad349619a8a309a470ce450b4d1d8676277268dc4dd105934668068b1e9a2b11cc139477b87a61dea689c3bf08f609ca688c33716ad34361948b569a170cd45274d0786522d7a682c9ed065e2b02680c6730cf2307a67fc335127933ee2a9913e99ef161c89a488d8b0e223267ac32d067227fa679d01b0aa6200a677c33913f931d694c847308b5312663a8be69337266c6244ced8cca199c58a4ce986c60d745c14ce597d20cd452f4ce18676277a66ec3391435336e010821e99af0cdc66ac32d1671311e19b8c4699a30cb459d4ccd898200da665c4d5099e0bf42654cc9822a1f72663c33115bd331633d837b0d61330e56b83311565317e62f8adc995b32b456d4cc186622ad2598c6351f3d1c962a687e70f1a1c92568cad1166132f634184f699770f442694cb9848e16a265ac4d3082a1eda658c96506ce2b7a5dfc337177d32b61988ab6994f0dac1b1899e8fdf25ac1b38ae489a31fbc268460788fe181a652cc79203532861e392988347075c0d14c9d8b0a1d5264dc7d30c21326624b86108d5f19e42f786ae982b161c60a4c978aa63e6a609c5e90bea304a64ac5e90bea2c62648c4c30cc1323628184fe9913278c642c333156d31f626181530eb931e61e887610fcd305e03083de981f305c2a98c0e98eb0cd419b8a5c94430ccc5104c71924e0ccc4aa4c6f89ba23da635c50709a92e665cc8b1e889f27641998aac86b30d741ac439f889e0e7a5d5c5e917551fbe20a87ef203531a62f4902298cb2f741948b6698730cdc61c4c6186522dba62fc331157131764de811d18013166332866915f520562f78814932b0dac1b18994930b0d741b589848fc301943f04b8183ae2e02568c35d06d626224b4c96906c22b423c1c7830a1d315e19c8a2093370dac1b1899a98ab04744dd4bcb97962b0c628c36112b13136626836b06c62642626c95d06ce2b5a624c96706ce2b82623c32d167d311616983a29887007c1384c4195c62afc1988b20987f354c717856b1c3d30f67ee86b098770d741b5836312f930e61968b42986f2b2c1b08962986b407c3b24bcb86ce0d6c4ab4b99867627a2598cacf06c2259a1a7c46b069d254634f8950934b050c4d24933855a24ca026c24f00991f8e07487e28c8b14443224b2f81ca428a2c9c1c30b252a6e2448a9a8f332cbc59845fb8bd21e6206ec0dd0bf5282607a92128b2b03942ca49ad80c22f2a20cc45f08311fd60e58b98812f010c04b45f18a9a26b203bc06500ed01ee078807a8aab035c2aa41778d2e062c019908901a24a640e480388287009c1388025019a1fd485b806d00d6040405e80fd00e205dc0148697019e4a640bc8467141201bc0a182ab037600e48a885f1071930be1ae8c2e8223072c0884c338e8209cc25c83b903dd30c61ee8222985f02040418358985b0af41d34c158416143a606c2bd0751302e2c3882c981300c400e821e980b0f7c4e083dc98070c445ef4be58cbe0c8a5f0c47f0c092f7e0f38247045d2f3e0e88562920b07ac4824bcd80ba04da3e3c7c706b60d844c8480187a620025b4c36b06da29ba54dc3f716d1274e07882de8a6b274c73985351ce9274e54d89d28a5b0cec5164111822214b25e5c28f178f07cc10e4bc1897209925dac1cb0f452ebe2c88036975719cc7e186ae9753141c8164419875e10d420c4b9f8b5e1b0a5cdc0df00f12e6623e852f0ac52e5e5cb8b99127e082c4a64b99840e08244b14b97924a24dc1068926947b151c51e4b958d0616f25c9c1f1047d241e2d289068787030c00c83c3014d2e262a681ae970b12d426745738f4e15ca514c1e714512e06810857296ff06d407287f296fb3fdc1f24b77838645aa5b4cf6b07fa3e025adc0711c0d2d6629f8456969701c400c80270e0235a204bc19b01b2025a1edc0290032150c1ed4b49862e) (ReplayFast.packedGroup 6 0x15ec0118788a07b00fc81e47ad8cde1eb2825c24d1f89412601783dc84d307fc13450458b6208f281fd1f1059140f61298078889b1a94226862301ea12b281dc0c501a212b26d2c4731b4940ce1738354a047072c0c2501d855e41743f1501581e20ea228dc1b50a3641ca79fc3111e7d40260fc823aa00f086c0b68e0f85d601740f64015801e00542d044198c2210647075001a0022cdc19b8ab0a0030cc41968ad49ff30af430a4ff782a205927facfed1cd234427f8cea7006e048c0f64fed8b1e0fa42e04feb85d6337666e8ed29fcf199c81686352269202640486b29fbf197c32984fa9fbb17a462f811a9fb304cc0ef4fd59b0a1492694c463038a34a2616c383074117661b78c2c8a1f161c1c8840d0bb2143a46ac5e90ce60e941b787a110161b3446a49818d2e2602382cb6d17c60ca458d46bda06e08fa04bc0f300d6074435e4077812e1c1403b4bc18a7a2f02478d00d11e13f4e037806d06393cfe1878f3e9f9b14f43524fc980da01ac28881649e0301b4035816492231a1c33f89111132230c195885c92eb01b4035815c92231a1c488887b066620ca488c68706720cb441b48b78d0e25d2444c551100521264248889201a2442444c0271e020ce41998889116e0bac76945d98bb2081412d82a09e030ce41998889116e1a144ba4d778b7208f2653d011043d1fbe65387ee8f8319e43e047e3855e1f8a676c5511e011bce05286f292b335dc4ac43138a760c4a3cdc53d0f3527463358cec8d031a04460445580ca2742229c4550d46114a7e2c7230dae01e400382309f8702044d54fb980a640627d7c667203d3e9616880d29f470d8480f4d978a3215ea5fcc5090a162fe2401c803203534e62a9901688b3021c046845899231e6473a40eb9cd23242055c0eb015532b66cb8cac8df3150437c41838a82060a37ccd3904be1be40e580d29b8f1a142e04b5196a2371a7cbc4b9097a1b3a0c1c883030600da6f0c6871bc13df613882a49a4b34945774d239a462b5266ec1f11a212b6666e8ad89ef709841434f5586b6298a189c5590f4905be28589e2817f05bc18980be86af096c0b483569e8718e43594f07811a3c1a790c37706a93c5e13083529bd703146f54313a0f20c4c13e814481bb011c06e4f0fa3260e92784c1c90d9d086601882189e0f0ee401b4f0385a60a9a780c4690dc518061ae86009d5b3ab4537426b8ba609aa77fc03500621a5c367906d01a23bf694d8038878b0f1414a4b518a162d4262cc66b18b13b4e11e8d109d9b12041214ddb86be2722263c6dd0d8618b20c1c541098e060c7668ddb04bd3b362a08d3904ca09cc0c18ff492f31a5c4bc41818302099270eca3b0a0a293a70cce1d1c310d3e2e9834e9d970edc7534ec58dce0572670cdb919c22b5a756cad304c22c7a648c68719213a9e17682ef006d3a960e883889cd30bc47344e1580de385274fcaa10a0a2a62734c2f3006d393e23b84aa9c8f0dec1be8a029c8b06940b3400580ce001270ccb8306fa2d1a685cd0b1c3138f60c081a89c772bc419b8e269c6f38845e24e3382a20c72718c12b03bd38b65788e27066e0ca46e3cdc716ad389e5dd8bc50a0a2f5a5ddc509177538961bb8fa496eb2dd41be8b389c4328ec19a8afa9c3b0dec1bb8b34820f041c08486608de715343794d398a820972685cd0b1a722f5a70ccb0f13c60cec56d4e1789261dda70ac06d019a36a61c4831c9a0b27c46d48d049a4f2b9459082c713d927c64f88d26993717a4800470799362f0a210cfe90e0e10847f64e138d0616fa2edc25b0812176a624cc49163d3846106820b13a9383e2c385d698f331e47cf4c9b866e2be23ffc5e90ffe406a62fc7b1193530363ca902691ab303430944a587a2235224ec4a5093a034a623cc4718bd09fe13f901a8f9f17a43e74e0b8d0619845d7c58f175d366e1e58d9a9c130f540f74e0580c20f74701c035043914a631f85289a7b08243e84d29855a03a482f4a1b94360cc44fb4cf799ee2ee2688c687206109ee2f4827a8fe313043f84d078aa6221c8e8901699a334f45874cc199a20cdc6604cd199a22b62630cc61163d33de6948aee99ab341c582427f9ace1f9a13dc66704f6407c8138cf70fa60dfc30982790bb109ee13d87d30f621f1408d827f0bb122d645a83311a222aca45accd515ad200633388008fa33e7c7dc811a8b5b16b43d74783916a1f42050c0a117111cde2828736850744e408d427b8b0e184c13d82830f061762700c6671a1917662c385d891cb239430a4737892e1cda6fec49711d2326a267c50507a212d4267480190021fea454c505115137ee3338cf69be713ec27e84810ac537be249843c9bd703442554de588fa1d026f0c4c10cc11e563ca85289bbb407c40386b49bb711f41394dd79b321ff48174dd5896a3eba6e9c6370ee1221e25a88869b233644572836514dd349e6e983311a4d374e4eb833b155d374633d86b09b9b0b0c1434dc78a0a2d8a6e2cb57065628ea6e0c339065a27d26dec32d13f12eee2858bba95e32bc4587850515f52bc6285850915e12d462848b509b7727c46d4cda906520cac51249f1866e0ce419689f09b730cdc19c8a18881f021c04680c10196103a6dbcf911e4215ac7cb4db380da01ac0b14d059a0a2b926d8c9db06ca26fa6d6c0ed05b936ae04480870359)))) (q (q (ReplayFast.packedGroup 6 0x37d46bac05b20e135ce244908c9a87177c24486a10cde37d41ec8d0708ae0a941dc8c4307bd341e350866f07b2018422b8ceb87720f7a64fc48908b6327c6f18d130aaa10dc6f34b8186ce2e0266bcf2b04aa39925c2c9db19ae287a3dec7bd170932261fb83ef1cd930fe01a83de906b0cdc41a487f896e360a435c86b10fe0d7c4334b97823a134a349c9af0d2521ae1ae836910d51a4e043808b0d2526be00d802d043d0e7e1ad839e85d30ba4352488d8cce223246bc5e11f8121b64368ec6832f3aa477c81971d9d1dd60cb8eaa8d4f0304353470b897e06f2315c033098a1c2c811825c8ae73614477439b825a1f7217dc2a501da02a20cec19d05fa2e5c46b8b97033a0bec19c832d05fa008c08e81150d421d9c2b989290eea27e217dc19d05fa0bec1cd862b075219b43378bc5100a2f72317c66d0ce218bc682462b833a0bf431588d78ae63702315c19d023a0bf401181150d4219b4315876711ae0cac4bd877516c5235e3b386a10cda24f45278775835e1dd469a8d731ade15ac6ba8171213d1dd633890808c57067417e8573861604540a8815d01e207cc7ed81711a6a35bc6758055191e359421d80768737067408a86a1066a0e6c315811d0ae606bc317c15102e20572315c66d0cde19c471045738cda24f21cdc19d071e0bf417d866d0cde19c46618805135d06760118115187e06741c78c890c5d06763368671187e008c1cd862b15ca1dd40ce857316421c6c4f68a6f04361e2469a47758cde19b43388afb162a0f4408a830b02a20cfc0ae874701e2290c7ed908700aa33e20cec3a506de19b43388767161e19bc57d81150d421924560819d03a207240d4826512d62c140c88d06873719c4336811511ae05840a8814f07360674572439b82c205446a786710cda1d9c587862b07360e5c3ba47678d421d9a3bac66f0cda19c457d8b1507a20e3c44c86a10c92075c4b581af01da35ac58286f91c7a1dd41c28dce99130e3c350866d0ce234140a8816102ba14540b88b0f035e075c4b5462f8c5619bc336867115f62c541e88d431a0a0544377815c8c5719b4338869f07522b946448dbf0a2a2c3c24b8b210c5618ba6dfcdc3073a353a61fcc3f172f0ea408a86a10cda1a7c3388d0502a205740f981710c5635e40d782a719662e5c6a94c899a960e746df4c3f987e0e3c19d833119113b4e84d832299130454336866f0ce2341467089e502a2057407881711fb60b6402a83d104ee33e46a18703193d30fe350866d0ce242742be909519122b6c6829031187d32261d281150d4219c46448383039206a40b88c8718e1322607883a51da642946444ed380d6192c324875f1fb6007c00d90751da53226350857d0ce230fc64450a5871a40c6321864b0cda1924818875f0b6a172a851c3d311dd4256011811502ba05443388d630cde19c48518ab30ce64252851c6771f3e1f9c2998dc0a11b31dc8468e1ea13b008c84e509f89d6057284ec64b0cda19c484883a50e96341284dc1591c51425e2b581b903c115ce337866d0ce22bec58a85150ae62c3a6e2cdc515f515ce24b88e90ae5425682a8abc8c57190c325866d0d3e19c468285cb0b9e40c42d8862aa1270fdc6b4509186de2222847c3fd1b0d42361fb8e069b8b0f4c5774dc18cda19bc3388dc11b8a2bea6e0c66f1b8219bc338908b95660ccc4ef4c8586723212844c50b1465421e07c81409abf35bc3128d5ea10b079c1248232a10719b43388d048047140c08a802302cd272e4f18b07041229a2103c9cb153e081c5235081852e086a011c1152102008a632c33913e9008e28181610d4219b4337867118ca008c578815116a20cac1968a3aa103140c08a86a1099a05c40d790830b022a8c6a18df5099a140c08a86a10cda1a7c338817103e6173c0d790830b022a8c3128d652102327a5cbc19b172d420e336866f0ce22bc408e85050a1226c2840c19b054e2e5a0f9c67100a6087c0f9821b0d3e05c407f82a2a0fb18942e7507ba0f6148283ccd6907ee35ba83bc6d100f141d61f580d298cb19b4337867102a2330a4d7c66d0ce2319458a45ad8cda19bc4dd89b5135e26a42d689a6916b142445a4c7597fa14146084bf78a122fda441c6a10cde1a7c00d802f010e0304065888307be31d425550718cde0ef26d5c4f302c1235e08a86a10cda19bc3388dab11ae240280ec17102cd03a6074901ca0db173c709506b8cf60df41b0852a85070a0c3d0450f857a143a834c5c308360c643305063a08e08ec0fd8ffc820f041c01b506185c23ff27bdc70b176b2ed412e48e586be3dea3b0c7610e5917b600f85ec815f015c05740eb81d600da292c25504ae239429243c5897e0f1281fd03d04a640fa82fc4b720bb1a1c0a884fc9f9b19bc34b8fcca0b714ec2a381868157013c055505980b203ba82bcefd077200e2398c4b70e6116b625a858707a6148420985aca0ab23dc2848d84a0a721bc2a1850d20a3017c1114f3b86fa0b9c1a94be18c362f82751c54b03dd18ce0cd81911d45175e79d840d0bae3654319913a9e77202c18a86310d613b46768824704a23cea768cf2f04963caa645c669203d321e6458d0f0336321a645c1970322322a764cec91d05008e0a8802307513b2676481931da1413e74583f11d19413652a89ed041a27523c4c20704122c52011c06d0b02) (q (ReplayFast.packedGroup 6 0x3a4c0ac8e7f1cf60e7418887e31ff608d22aac4431b49025e23384611d1e3a440468096868b110c7454325a4c239ea16acc8319021a92109c3f909d63a4a108c2471d0107ce3568e8883b716941d6846f07c906965e9850717790606023835f06ca2b0a081c103167e0df45bd410386f60ddc59640bb89da1394330404f978a267c08e8ae4809315040c0404786c60da41ae8a7c8047008c023804f18a5008e336867105a6341405d804f009232fc0118d4e81fb05c47ed8c430549012618580bb009e040c321864b02b2339c1918321064a05c469a8cbf0d4206bc40d8d0f190e0c1c2f3804881770b543e4404f8cda19c416986f70426013c0ae82d3008e013c1098c4b0b3231b484180bb00de040c321864b05aa177c19081a503b6220c11e80fd006a117412141db84721f7a0d2c6430c96084c1698047009e420c1908c4b0b3231b405d806f02060b542ef8c6708c203f44418239034a017438041a58176177c0a3d1ed054903f60da80e70cde19c4043829100ae069462d818f189e020c07e830721b6432c15a871318f6076c08f856b18e5013e1a2815b05a619b43388d0501760d1410985990a0601bc08186a10c86192c32482d50bbe09dc190836f1fb6007c0278055047a1f7c0f98211035e116c40d85550aa207440a3847d04be18bc64388030b5918be1f78cce8aab19243af432580a60c921a2c213068a0b54245c7c902c10d161098164864b19c40f8821e817702ec109c66d0ce20b4c0a88d048423328c67e870319a507ce6558cd90e06340a05dc2d316b5011e02381030cde19c416980bb00ae18ba05dc2d30ce219b4682830b03e609540238291007e01cc13b818f014a122c281815102ba04540d2855503d202ec6878ce7064a038c37540bb84aa00fc336866f0cc62e6c36983450426084417c86cb19c606cc05d46cb8cda19bc33181b5017702ec19b8a310ef628ea2aacd1719e234ec06f832489170b4c338866d1a0a01cc7fb4457836a43aa1d7c47108a10d3e3a189e4808f07cc01f866d0cde09dc02386250c36172c2ce83af1956388c06b834f1b1e16d46ff83f31bd20f6421985550dbe45bc245434f81ae0d3a1d7c66d008e172c30d81f301c60fdc1d78457007e122e12a807888af0fdc20083fd0cde09dc36886d30f3e451c2aa84330922122c21b83d91bce37b46f1847b1fae01c427381470a3e37c40d88556875f167465b8ca30b6a324c1a7c2490bfa1b2c48441f38cda177c1d7845703e6122402383fd0c360d3c2e541f3875e115c14785df12a2115c14783af0d4219b42ef860d008e172c312861b0b3a0d3c6558da708b6388c1f982b503e637fa22bc3af191e035c03f85df054a018c350866d0cde0b5415e8277008e172c312861b1abe35f41fe83f708ca35946b48b4b07b216d421984571ab2155423d82b90db637640d88450875f0a5c1d7872b07fa35d46b2472b875e0a5c849405780ae04da1d7c297057a357c023434f8d4209dc1478d071bd2116c6cf8df907ee0ad46f18c9f0b6a344c36d8d871bce1cac0f5826a83e7344c70683af08720d3a0a3c67105aa177c1da8dd9010e26bc1524103944e00c4321864b028e040c16986710cda3414191823d061604140f98c090066007433785df0b321f7c83c803f04aa0f7c59483fd19652ca6690832519f1289e0f980e301be1bae2cc8d4a828f07cc03986eb028e05723efcd770b6a189a375c6710cda0b4c5138671181207cc60b8033003a1bac6b7866f07be0ff46b246eb8c96192408982d301ee07cc60b8c63006600743378cdf07be011c336861b0b9634bc37586d10bfa1f7a375c66d0b96167437587df8fbe16d484747df87ee2ca2375d07f14860924375908512120c2c3ef8dde9a5f0ff467c4cdf83e6009401583b5182e318c019801d1a06337c36880630cda19bc1ef8de91c3e186c2e58e2307e637fc23d84810b6a383470d8d8f03860ae44114cdf83e600cc00e866d0cde17f40238d8f07be172c2da8de919670fcc6ff4c6381c6037c6a54c17804a00ac321864908161afc0a5850083e7007416a8fdb03e52d6e321864b0cda19c46b94a27829234120f9c1f318da1666312804683e70b4c00e9083029200cc321864b0cda19bc6a183df0b96318c1f78c670b6a0c8a023cd431c3e011c6fa81f305a6420c3378a2707b2128c2cc49518cde0a944a88c169107215441582a48b33192c324875f11061a443a541f3808e177c6fa90711aea007c0308f7c808f07cc6a18e1f0c3a38d41f98e0705a6420c5ad83ff1c52190c32584ef1a120c84023808705220a5c3488daf1af2354c7178083056a09542388598808f07cc65980d705a619c4841830b1a86387c1f98e0708ea2d6c02086430c960b542ef8d090642337c15289af008e102a66fc28f1bb235e40e48255064a34ba0f9cd430c8e190c32582d30bbe387c63b90830c3a07cc0b88cdf0b7a0a94703885507e23b4a4a8c0350042254237bc30b1a09011e0d88d0921d632cc0238cdf0cda19bc33882d304ee1bdc8a38d83079a0f3c5fe8db915e5360e04c855501b2314a66fcd4305aa177c13b81f302e23f6c02882a50036008466f4d738646341266fc1710c8e190c70f8cb319be187420586dd029e16fc684900906161c0c6a94d4385aa12246a183fd18ee3f6c028819d19bd350e6a181711ae6) (ReplayFast.packedGroup 6 0x3a0c0088e3907320aac74380ff1d02079c73e80051d2239fc2b5846300ea3a340d883110c82091c37e86ff20de0d44119859d0f263a3c2918556873339f404087f9000a3a4423180e7029a3a0c0d8926e8023001474880e700ea3a340a68e8301a210041fe8e931d163a5c7e784e70b3a16bc2778e951d3239ec11b82b900223f0c74481c91cf90e5e1cb851a85670e5c0f0422f829a3a0c0028e9101ce0adc00840e781ce39fa03ac0051d2201d44f240df8b3a182203ac0751cf6056400282311d2101d60028e911cfe039c23080751d12072473e8fc3029a3a0c1558e8700ea3a240028e9108c20fdc71c814d1d0603fc740824706220aca03ac0051d220fdc71c80c521c601d47404005800a3a5a048c515095d001673f814d1d06320c64080911d0e0aac072800481230344062862505ba12bc7da903a800b053474180911d2a08dc1178081001639f40e381c91cf63a2406f83170009024604881cf1cf502460e58e7d03a23a240a68e83062e0244002c871000908de23683991d1900160a68e83000a38e40c68a28845f001471c818d1d020534741806703621a3454e85b320de08dc1178e7a846f053474181cd1d120c345ef422f800a38e40c68e81029a3a0c03381b101be1fe40e4822f1d11037e0a68e8303621aaa002c14d1d0608dc74481cd039239ec73e80050b661902002ce97046e3a240e88e95039239fc06f80051d1a0e6473e8081029a3a0c03381b10dae17f474083af0d190e6623884691d320e6474743af829a3a0c15882ab0e45001611b8e89039239f40408e7f01be074474a81cd1cf61fe474b814d1d0606c42368b77000a26ac2d98e8705621b5c74285fd0e123a0211bce97029a3a0c0d880d1018a0adc4318e7b038e073c73e8e951cfe020406f82371d0e18941cb83af0e1e07842b284ae875f053474180670362208c2288e8f08e211b474c8e8d07330efc5cf423790c639ec73f80df038e39f404081cf1d2a3a5c0a68e8303620344062824d073208dc0f08565095e053474182b700ce06c430686190b2a3a641d7873a846f218c73d8e7f01be071c73e8081039e3a540a68e83056e019c0d8870f068e11447e2846d0b3a08dc7464863829a3a0c15b81b11cfe1dee06f804c8e473a147438709851e282230ec61d095d07fe0ff8270846f11a411b46ad81a20314257469981ca39fa2d1c2a904f22cba2d0c0e1207907667458fd11d1905360a685a11d2e1a643568e991cf607642d186c58b6a08f2356c359018a007c7ed85a08d3303142d6414d839a073c7448e95029a1ab20ecce8d08de03143768e8b06160fbc0ec8e908b4304e473d414d829a252412043ab88aa1f84041800f1d0a0f942ce8854827304e40ae40078b421144003907684db0c6c1d5826d1d210eae3778e8b075616d422bc3ef1d190eae362823c8703095474040e381c6425a1a6c3f71d190cf61ce83aa860f3f3c37b42b39cfe039c03582b30b3a169474c8e97059a3a3c19e80f11d0e0aac1ce8bdf060e1c8a19ec47f011a034c0e48e7d010226ac1558be11d0d0ace0f38e7f036a1a6411942ad83f239fc0da81d91d061a640f3890717be08cc74c82ab08f21dec74341d981e639fc0da8aa31fb6076474541f980ea3a2473f81b5048e09447418e870dde03c42d68fdb1d16025c18581d9803e0eb411e859d16fa43aa03ac2ad1d2201d41288e8703431bbc2cf407580d239fc0da846101ce08bc741830f072e0c1c22b86fd219601d41a6871305660d0419e81e103b23a1417c856b03f20684040868d05763a641acc949047906860d087091f5645841ac8381057626da22bc4571cfd0c1e73f80e7036a31fc2d9834706960c1c0ec833d06d6218a117c30f03ce091c15b822f13b71c8c8bc85b32222002c83942ad861e39fc0da82ad1d06079c12382b70d3208ba156c0f31cfe0e5c1b78205036a16b43a68e9704da3a1c1d082ad1d0e09444ed883d040a01a45c28a1f041a0a7c86e885508de16c474c4a8f861e39ea356c6ad1d3128a65ef8e80846f1e4c747413f87a2271a008c1c100ca0c5c006911121b645e40088236801b002c006813e921f020c0f58a29121e3a0412690e31c71092673d831b1d1108c61fa8e9283d307a415882490461289e1fb8e9093cb0fdc71c4951a1d639ea0c4c189129316c474b488387f63a4a40dc2b9103606346018e8090371c8c2d9831121d5084607990e304211f7e2da87eb04851e7e0608fda8ef71674304861b1d2d1d0e03580f101a51cae1fb83f91d2215dc749470188a2003411742b381060acc88846f787fa3a2a375c0f302cd0b36034845f010a039c1f783f51d163a4c02a86ef1d0e1b4c36d84510e1e1cec3248497073a0b3c166824b04a209dc741816d1d011b6e0da81591cf51b2e0428e9707de3a2c3778e870da639fc073846100d206e422886ca8da70aa415582af1d0a3a0c74c81f920891b2e73f856b03720fbc74586ef1d0e039c331c70f0c930e740f0464382b23a4a2d1c5a3018e00d4121862f8b6a3a5a04bc46d012e3a522f3c3f115463a2a2d6c9491fb5167e1f78e8a8217020c54740039f8a0d1c02681d91cf6063c001830d1d12167c0408e7d0216206a2cfc4510b421b440038b9a800708d42cf907f000641da122c245049a3a0471c8599031a3a422ccc24b07ee38e415c85a507ea))) (q (ReplayFast.packedGroup 6 0x19e73f81b901ca3a52006ce7f001a001403381b903663a5473e84f31d1a0b34747852f0d9d019e0338e870dde3a2c0f084ef110507860338e870dde115c745408188fe1d0a033c1f301ce12240fe8e8d02b206c474a857f08c639fc6408c83073a078438786d3057a054427a84f101021144033841b1d05020604088eb1cfa46c41d041fd87ea190a0f9ce7f0ada190a0d0ce7f059a3a3c1f181a11d0e167c035800d00aa1bb478380c703e20acc0ecce8d1d2e39fc1668e8f011a183c157806b08c201a4073800503b21b1c0ac8e7b036a0e7454e88591a9a20f20e2ce8d038a3a0a0ecce7f073a1f8a0e2c599072d07060dc8e7e8377070c0e2824882973a5c0fd86c481bf39ec0e08324812f0fe41ff81d8802300447414003812e3a1c74b80df1cfe03cc71c84790c3206ec74181f31cf6052c155825700c60e7434c86e71d2a145c11b81b9000616742e341f3862216320a5c6eb01bf3a1c30c8479000a052c6d980d301163a1406f81bb1d05037e1258e930c3211e406f81f3073a39fa06fc0df14fd07ce12582ab0d3245e439e82c904f23a040c68e3907fe0fe47458e8d076e2e7a0a5c61908f212bc74385771d2a39fc11b81b903763a0c06f814a837716c4302414b873a1a6400280670556092c48780031d0a38e4045806b01a5025e74b861908f2320c64080f5012e08442d78e391d1a03dc1f9844d1d1503de2568545095d025e74b84790c32182203ac31b03e500ce006802d003600bc0468e8f1d2e119c74685af0f010036002802b004a00cc03a8e8d012e39f4006845d08da119c2308e951d1e3a442978295093a1fd2006c00d1d2a06ec0fe814b1cf60ab407b8e7f036a1fca0fec0250056001406a80e701a611dc748400d812e39f40fe800d061646c2006c00d1d06052c73d81c3055a03dc15b90db01060c5a15bc031056d07f60068e8300623a241cc81fd056f0bcc2ce823c83fb3a2407b814b1cf60e640e182ad0376436a006c2b700ea3a340fe8e990b4a052c73d81c3055a03dc179800d21b507f60a58e7b03860ab407b83590fe606ee018808304e23a12089c5a5048a0052026c1c30099005638a801507c9025e04b846f1d32044c741814b1cf606ec156802b000a0d640fe8743009a38e20fec46f1d3201d4746847f090a11e40fe4097829639ec0898e8306223a1c0898e8300ea3a340a58e7b0aae3a2420580971c72163473f440b9d0e1a6420545578d32044c741840b00ea3a340a58e7b004a00ac002845d08c2034c74880f31c722d2473f446f80ea3a340898e830b4a052c73d846f06220bca237c14b1cf6044c741831108dd0bce03a8e8d029639ec07b80250056001406a80e701a63a4423b84731d2a164c747411382d2052c018823b05e6044a237c0751d1a11bc205c14b1cf602040dd80f7055a436a1d7c4751d210ade0a583111cf501d603a814b1cf6050431780750616052c73d8031047e05061888e8280eb01d42408e95029639ec22e81c308ea3a4407380f7055a11ec5ae8e8e80eb00141d78e9100ea0adc71c407588163a1c34c80330486167415681410b66412c03a440b875e3a44015800508150ebe1d781b11d29123674a83bf89ce09b21d7c0e70066090c2ce84c3029639ec15680f7190632040e1846321b602040068e7d1d06043c1a84141829639ec07b81408733052c54741fd83fa3a421cbce99090a11fc0fe4273a53209cc29f826486b30094015800501aa039c06984791d210d462db85bb0cc10ade012802b01e6449a156c2ad056e3a6415a8317a3da3a12089c4c3022507f674a8e8f07ee07f215bc2ad00620d62156ce8305623a14018827083fb1b2c71c41fb990632040fd81fd01763a4c01a801f0486031c2008fdb1c7109b62008e9280f7120c0028743003601ea135ce8303ce3a34483872722f241bc8ff846f057216940338e7f03b60f94745800f00aa09ac74a80e51d22039c1fa8a9d0db63a4a135ce7f0372444406a8fda842303d4002806b0d4e467c74c86ef1d160634740826b1d06079c108840b1d19084610889070e4e47fc0ed426b800a01ac07a86a7233e3a640728e9508e23f6c010818d1d0216b43ef830b04da3a341568e7a81c70e3c0738e7f0372426407141e59d0a0794119c2b504d5073e73f82cd1d1e11f40468005039e3a1c07892910c363a0c2d28e98839f16740e782330567094474042339056092c74141cf8da6183473f86db0b3a11840738069039e3a040ac882b073a39ec74182cf06221cf439d91790e01073e369860d0b3a39fc1668e8f08c2039c034806b039e08cc74285ff1d32169442a8e82839f11f4046800501a503960d88e8d1cfe11dc07981cf1d261b6c2bb84af1d2e06343128e811d0e094473f86251d0e039430c8e99055e11bc0c68e810c1a03cc034806b000a37647428233810609e48a241cf9546073a117c5a31bb23a120e7d04f0363139c6d5414d876e3a2c74884e7110501d63178e82802339fc73d81b5103500160d8814d1d06001474880e71cfe004474a81cf03a2072c73d8e891cfa1fe415b83170102436c2468396802300147488e7f0ad6118c073814d1d06019c0d880111cf607340e38e891cfa0adc040868d068e0aca008c0051d22118c73f80e700ea3a340a68e830022072474482b7062e08bc2ce87931d1e02143f04011829a) (q (ReplayFast.packedGroup 6 0x13bc0b3400582a23a1c00180d5001638e400286d1207a411c740400582a23a1c0028e95000e0abc1548e9903123a12003c0070b3a0902003c46d0efe000c06a800b1c72018c1f2800f03821142002c00b0dcd000e00180071d220024746800b1c72001473d81c3091900160038e9100123a340058e3909de09b2001c0031d0a022c0048e8d00e20014069800b1c72018c0068699007e3a0c15580091d1a11ec747824d09023a54411873b000e3a442418e990c1e0b3c1c7800500220e247444011801a00fc74182ab0d32002c71c806300123a3423d8e8f09023a54411873b000e3a442418e990c1e24ca001c0071d22000c0048e8d001a00fc74182ab001638e4126869900c6001404181eb021620bc2ce873307fa3a2c1db87930d863a3c74c85d301d209bc1c7837707163a22003c0091d1a001c00884f31371001e0198e8f010a001c006803f1d060aac34c80331d1e02140058e3900c6000c0048e8d049a16747e88e8b00821aea003c003001a00fc74182ab001638e4126869900c6001a019c0091d1a11d40018071001638e4006803f1d061a640028dd91d0a1e4c2ce8555121e3a2c1ff8e9309de139c73d81c31d29000e00180331d21000e0338e95001a00fc74182ab0d32002c71c824d0006037c74480091d1a01c4232845f1d323a3c046811e806700140048e8d00e200cc74c846b009900ce0338e95001a00fc74182ab0d32002c71c824d0006037c74480091d1a01c4019811e80cf00247468071000a118c2348e91009b437c747400380123a342798e9508c611c40018e90801301340058e3907f23a4c03380091cf613ac008c1c11d290026004803f0281002601f8e8300223a4403a800b1c72003412682ab046a41fc368872723fe1a6403c800907c901d62d2800280cf019c026c46708da3a3c0268e9480cf0044748800d007e3a0c15586990226000e0018e98809b00447488477001638e41f9872b068a12aa01fc06f001a002c71c8005007e3a4486f8e8f00ce3a3412b804c80cf00fc748806f000a11d4069802f1d2e16d436e404d807e3a440378005009a3a5423b8dd901a63a1400181a0809b00fc748800d00063a640e082af0762119c0428699001638e40319111221e0f941578699001638e4031870d0da21674415903d1d0100fe74b8067001a1a640058e3900c616d430583bf1d023a5401f825308c6013474c81fb055e08fc0dd87931d1e021435d404d8b6a0014241807a801b3a1c74b804d00ea3a440068e830b6a052a006c00b1c72093c743804d00e2003400280e71d0206347428a7f0e3e44a407181b1044a3a3a0d8c0e71d0206347428e87001a29fc38f912901c601340388e97000a034c42985af03433a642e9885681c707ac158808300ea3a44743804d001638e4031845d090211ec2418e951d1e3a6411980e32435063603a8e911d0e002c71c89ad0ded039e03a8e911d0e0134038800d001638e400280e70da241fc0f489091d0a3a642418dd881cf002c71c80e70bf901d67438e970c4a013423a8c8119060632026ce971906320402680750c4a063616e814d895a03dc7f140e5a2f2241203ac0671d2101367468e97001638e402680750d82289a03ac07505a60044748800b1c720fcc745844b0952150c1ec40759d2e002c71c82dd0c4a289a026ce97001638e4641804d00ea0b74310873f04aa086c7404075801638e416a829907010136746800b1c72289c006845d019e032c74b80050006189435f84731d320b7474a8e8f04ee189403a8e83009a3a043848e850ba614e203ac3b107ca1da43b691290b66039418581bb00ea2542072c23b20120792026c277190624240f3871f2252173c11985eb05263a12006c00b1c720034741804d1d1a02062d28e990006289a026ce970b3a0134748862508ea12bc45c85c6809b002c71c800d1d06039c040848109063a5474c82b908023a4c277804d1cf502060058e390b3a0c1a03dc07101a600bc121400d8b3a3a5c006841d1d2100362ce800512060034033ce8d0023002c4f2400d82960eba005ce9700223a440738e7f001a39ec0da806500ce3a1c369807b1d32002c74685af173e1e4c0a68e8f1d2a208c2b58662801739fc0068e7b00223a4407380671d0e1b4c23081b508aa002c5bf87e100260c2c1f2859d04820502005c0671d0e1b4c0068e7b00223a442308e7f036a039c22a83f51d2601ec74c82cd1d1e11fc005800f22d60f94865859d0c0a1c4c0e7833d1d2901ee0338e8700223a4403d8e8d04623a340088e9103423a0c12281c503b101ee0088e9108ca019c74386d301ce39fc0068e7b036a01941ce81b11d2a15ac0f087170e1e1b1c22887e30106002c1258e850a363a0c185900880cf39fc35380111d22039c0068e7b036a019407880671d32119407f8fdb1d0200840b0807b1d1a1f7c74183110572276c5ef407b80223a440068e7b07c606840fc826a80cf00447488e7f000a01ec0408e8d059a3a3a008c01104223a1a008c06700063a6400680f31fb600843ef801080cf1b4c34c80031d32003473d8e7f01ca3a5423881b51d1a3f2c00f805508aa3a2c0ed83ad1d060f942ce83ab061608fa006c643001a3a4407980e51d2a019c0c68e811cfe01ac002856903e611d41088e8704a2078438b86c7045d07ce0068e910bce3a320f0c6990c91) (ReplayFast.packedGroup 6 0x120e3ef85b5006a08f223fcbeb07a22fc209fc13f1399070e7bc8f510ba63db20dcc1b903863b9223dc47b1e3e159c6db410780d60144083447b8ad236da23cc35d128111de25f84fa88db07341d291e8834f11b40d3446f834e06bc2a08f08821f1bc408780cd0a7e0ebc753446d9216071a234c0f5095d119e67f899e88c719e42a986b288c3125430a445b896e0034288839702620edc1114451803641220e5c5530395105e3ce841708622034228445795463fda0e5c1730395035e6ae895480fb035c03e4455896e1eaa228cf43067911361ec844d031a3e6c2288f6704a23cda228c56b1e4911367bb8f1d0ad63dc2225ca5517ba0cd458a44499a460cdc68e44398dd2156421c4447a00233da21cc4bf0f4a1bd427c4437879a12442038c6b00e6267221ac377239d07fe329864b03fd10964b4835d06d6262a20ec50b156d102e32981ff8cb2197c0ff425f930a102c4b04185830a097a205c98506c22b22087c10f03150f961be9016877f0d7480f4131824a04c401b43b18cde21fa1d7c4250c5508b607a822c875b0a446d640978d06025a1d5c0f10b59060613b81808733152470440bfa14202fa1cbc51120bd0e563418fec871701bc6ec43818bbe3c0a1acc53d0e410d3625b9052838f071c832434980d63ee21a3c4bf0df10d162ef8f7c867b0d6c790432585e2363218bc3b70daa058a183ccc119a90bce23d879309ca0d442cd8e1285d3017480c42d58a8a1602167c05b077211241ee42cd8ca22f92164c3d30a0e1d8215bc13300190ace33287fb205a137431a882c855f142c46387a70f521ec43f48b311059061e25a831f1ad6105c0c38526855b0af42448614855305cc4434015802a403458f82a918690aae33a902c85530aa457b900f15a107862ef82d303c23c0a154cd19002a32945884015802a2c2c2858d18840708e41014015855200544608b1e8553005433f8b1e852b19a439740158a2a1a2412480150aba156c33986650aa2224c44a828112ce224c44a83a507520dbc7d2913f06da29b2140c5470f960e9213fc12d02cd09f628c871c84a705cc606424d872a1f5a01ecff9075100568ea803d002a2c742a1854715ee19a41268ae107520af45688776849b094c55e83310499094e3408b98807b122400a8b1d0afa15142498aea802b005401e8b1e802b005428e82530afe233c34a42538a3a00543dd825315d6266c34a85c5162e2c44135c6670b0a346a129c01504a500f601e85430a8a2bdc575850904f900f601e8015050100f601e866520361fa456887fa807b00542bd850320361fb41c9826b002a23b4588825309122bac1e7827f080e2bdc01e87ac84d717745888aeb04d61a8c00a857a8503140c2bd42798a86365a129c5451aa1005600a84a315d6094c57b827911722c7c13ec27f1621094e33780150aee15642ae886f096e1c7400a8b0304f215dc2ba825312ce044c56781731a561a9213cc0150aea22e458f82530a122bdc2ac855d10de403c3378b030226259c567817305d1005613c850311722c7c284801515ed09e645c8b1f20361f947d585510fee0dbc1d2824884df150c286858084a72c4433385df14da177457586a3079e094c58f826b0b0212242208967201e2bdc136c50904fd09ae281850d04fe2bda129c6a30f9a144c30f8580849b22e458f42499892315c4f4833b15c109166208245168a0cdc5b8424586520cb45f44237846a08dc2f485ef18722c5a11bc237192a17d41968b6a846f30e458e4235846a30a42fa8c2a846b17a42f78c2680c701fc03190ee845b11e430e401381ae00ec03c86d114861dfc03f8063038611b45bb86bb002643ac11683e484671a0c27e40498ac20122118c59104e108be2f48c5f11dd08963c186108427152411142118a1a156437485550afd07f6172835d05fd07ee2c288ac83f3094408d41f3840a38c20f5cfeb01f507a680880fb025e05b20f3c50507a2332a0f2c3d10ef9078610d821f0bbe48020edced71e223acc7738f331e6a10dc03b41d980de192c68841cf8c2e1a920e5c7f7038b201c3a987970a520d520e0c1c112860d6c4a041c186ca0d7c4be403388fa00ca0d8c0711d9506160c2818b039609720c6c18d036228b20ddc43b08723d8a0d8c3cd108d068602f868e831b0f44423418988b614fc94c8452830f10d4812414b9f223dcc1fe8e748213042466641418ab615fc23a84fe8273177c7e6411f976a0d22089c105030d042e6568cd081df335c12782471cb90076018801d0439039e24a861081c717747d940df9c1e03ea06ac6370e5d025e2c783e90b79020602e805302c501d601b8123194d019e1758d10809b0d6c18a403f8bc20a9a019c3b9253100562a18580802311cc22387408013002475d8eb304f23ae2007c0f51fc10036288874e80170984173837d06be0d4a004c0091e9e0a047974009850a09f47964007888e03bc0108d14800b114c2f08fff0a7e116a001c0031cf6002c09c40038006001407a8e91001638e42008e9309de0d32002c0071d1a13bc7498e87000a3a0c155800b1c72093400180d508023a440048097068e16747e24009800e3a342798e9509de3a4c7438e7f037215a40f04007801638e474380051d06001c1098e94800f0aac0058e39049a11b40e0800301aa002c71c80810029001600580051d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x8720cac197019a0b4c037806b0032009c0ca8e63048e087472d419580de00640138255049e087479440cd804a212419080cf018601bc2578921092e033412785cf1e9103361908921004a212424b80c3019e12bc03585cf1ce502a6037806b015220440ee83190b9d02a60a1806f00d6006401380a90e7e273c18780ee81530c840a1806f00d622640f1832b01de230c4e781d8804b02a418b8321015224841ac8827019e0334061802520b6150c1ed854501ee23fc47d866909260f3414f87771e32065478540a986420d644138197018600641b8853b0a860f6c2a2890d11fe23ec05483850e3621da1c2c3cd0cd201ac1b68093088235ac2008e4086e3065c19081430052006448a831905b207744e782d30f5a1cfc35288ff07be21346b64359832e0c840a180290032009c2a383a9062e1c6c43b8915043a0b6410489cf0f5a1a9447f83df1ad90c5e037806b0032009c2e780ef062e087a190c321068b145478043219f9221241998321115e0ce443d8b5100da406c3f387ed0f1a0e4c21b88ab068a15442a982f311663ff429f8316868b406c3f28fab032e475c3fb4321867201c4037806d1fa6019c166875f06de2bc4444431b819e03342b181ba85970b2c13a43198286006401381e3040e087218bc19702860064013873f07520c3e14c821c85e701c40368b3284a70d8412942858bba1cfa0ecc1d90d49078e00c8027043d0776142824f12bd02ce0f180b303b90a7e037806b04ae0a7a16cc19700de01ac00c8027102225dc07742cb8cbe07ba15fc3cb0f3500fe052803e837701c4037806d059a1d720cbc1971c2a06ec19882cb057e2282165c19703760cc470a88bb07a23f2445742bf832e0d6c70a81bb066222ec3328d0d117d06ee0cb900d1c2a3c0406680290032230c1c288df06e20b2c15f83f3037601bc03682d91dd90b2e038806f00da0b2a16cc3111e790b2e79f8eee857f01bc036806b1cc20c44725429f8496398a142c06b12be091c11bc24b1cb1081e2ef873e83b701bc036830f061a3ba20ddc51107bd065e066806f00da065c6d488a4832f23c4199883a8323199c64e41499b1629ac1b68962827f03fc0ae413d9e72093c73341078cba194c32c865f08361702058c511016103c62e785c0816304cc0ef83a901fe059a03bc0771536322473740779ce63dbc1f98f80803f152c1144003800602c407987c9000602c407983eb1fb6006c00f814f2521007e00180b101e60fac2dc848302c2145425585dd003e0eac314401f80060fac05880f302c2145425585dd1fb6006c0b884830b72144c03580d30c52007c03b834505b102c62dc84830c5a0eac03580f107d63f6c00d80d300a208e40b88513016216dc0328107027a0e9416c413d8bbe189a083c319070602ec8e682d881d3081c4e5407f80fe21b2068c6a3035d02c634f862681232bcc1e68ae880ff065c0cd81911d41000e1ac800301e2274c16e8fdb00360fac0358fa500ef0e0c1d2406582a20582001c5b9027e02c41ac8319047216dc2dd85130906019413a800280cb01440ad81071fb60b2c33786a1075203cc2c08e291aa637241ce8e2680070d6409f831b02e20344241851302c2000c07984750121000e18d81610b7202c418c830b0b6e01fc00180651b923c5476d8eeb1ebe0bcc0dd807680ff35e417981da80cb094403f80651a123bcc77b8ef105e610ec3078453145d01fe1288ed51e4a13f417e89ea80cb0194142825100fe0e740da87031dbe3b8c23280e880073aec0018eaf1d663a741ce81b504a204f209fc513090603442dc85bb0b6e0d641d18239061605c41f5815111921d643ad83210c96041c0b085030a22145427382bf08160a7c0048149046e04fc18b81890492342c24285e908990c5e2f18433062e092424282fd04a21ffc537410780a21e7c083435986b20eac1d44359890623248318d04864302c477e42bb885a23920a4c00300fe052476e8ee31d863b5423882bb01b21f8218bcf111dae3b9c03b8eb2846f3af478d87031de1052677a8f231d821c0c77041419e4615b47c9412588ca11c42358f8881a30edc02a806b01a2050409282391fb603040a48036824b0eac06881250283015483884f509e205540a8823f187e40dc34e800c81a301541db848306420eac2978ecd04861e4c2e884c701a208fc61f84b70a220d6427d838d0cfe0c5c099814107420c1c11b8c9702150c5e28889c1062d14be19083ab024b0154241851300d60fac1db83df0b7616e483884b70a220b2c6028133024a14bc81b80370116021c14f800910ce21e419688688a5f02c482b432180aa3f6c1db868700aa01ac0608e6920820c82289c05303e23f6c11d882b0a2640440aa90410a5d156e7b98f8307de3e421c4c0c90711155e2f485d689fb183c78f40eb8d0e13f432d86570cbe03aa2aac2c1058e2aaa042c6670cd22ff2041c08300fe021475b40eb9bc203aa297c6850a5d14e609882268a5f0bac190452986ce0d8459186a91405149e2938b6713f60cec59f45278a4e29541978bdc8a4f0ccc1988a1e8a37146c293896f0666267a293c32f067625ea28dc929127a0cc4496451380a6087a27ccd25177112b61998b44858b297c4ea82c51449127624e836306d6263a24ecad506ce256a246c36106ba25aa242ca91065e0cec53c88651555) (q (ReplayFast.packedGroup 6 0x1f9c3e88205018614442594029859219dc3078f9f0fce1ec401442c987b619dc344810b09f6330c164900087b719dc816900f0cee3e7c3f387b107b518a6103812b068912ce332813320c212ca313c5e91199187e22d858083331e5c5db901f0332375230ec06f178518662c385211b360c2230bc58720f512761e1899687b712741ed44b38b0e1ec488088ef0966237213ec3cf0ae5007e2a381af013e1f7413e851911f2007a308cbbd18162eca307c6890a4d081e34b853b040d182e14f8ffc883317a420c4111822200fa302c36706c625522ffc5e90ffe31a46d18d290c2117f62388c8a893b302c24e410d821a07b22f8c36706b625b22aec519050109fe28c827e819b141c06644bb86be1572012c4a300490ebe29f83ae810b1994042439989760e6203ac075043d0c3e343830e81ab18c406a45eb8a7e3dea070c0e1207d165e2cb87048bcf179c74f45db80e2176c37945e78a122a5a2f1c5e306da0d7c4c445e395060d844a745d78a121f1a2e8cb2306c225ba2e2ca8906da26422ddc5bb131e0db454345bb86ca0d9c4a240c38b76030c3e345bb8b762dcc1b0898e8b770d9c1ad897e8b73177c3d643b59eea3e141f98e768207040c1da45a38666168a297c52f12560db44e145b79b620da41b189c48b672cfc1b18ab88b6304b42a581a88b5f16bc4c3836d150116be1af8361129916b62d6898706ce2dea2d6c35b06c2265a2d1ccf5157d167e099886e8b3b07441c644ad9f4212b4511457d8afa24fc1af89568b37278c28389de8b3332c41b5836313310f6e1e183da8b1b30ec5e541078c96041a2b6cec90c661dd477d450f8b1a27ba235c50f08d511c6238856d132d165e2cb832d198d165e5a08337157513fe25f87a504ba1bd468984fe8b2b1e8c0f645938b260d7c1ae8a608b2729c41b48aac8b1f11b48ab83a489cf139c565835f14d506060c0836506b629c20c0cb2306be29ca023c04703023d54532458d86660cc4501457d86da0d84531457b8ab209e21eac3d50ed515de2f086e08aeb14440ca43a7817e0e9a2b6c36d151915a628c80a88acf1454140455d86da0da44ab45399496284449c81c5148114be1b0835f1249143e1ad836515010dc633887b3025638c432c837089fb14245de44fb865a3512273c35d06d22a0226bc3190b7d134605581ae898f016402e81ae897b0ea41d2857b03b21602062c0c505b912e64f3835d141d129e19c8b18893f2a2c1b68992890b01540b14483894e127c069447186ca0d9c4a6446b951a0d7c5bd444d8a761a920e0c1c1089a0d841b68a7c84e706f41398ffd004300d4010821c88cb2c1c19c8a46809312fc024445b82c205940288fca88ab05840b281291fb5099e133836906ba270a1eac4b9023f14f408f426793b20d7c4df4229818a031c2b141958a920654133822307aa04c20cac5490976065409883d7045111361b381c088170d34205443ba0a2099a21bc34d0a1a102e1ee8454844312e4110418b820a062a110c66f0d2e35ec11043db9a82258a1e1c36706d62b721dac7a117b107f6102811503f90eae1759011032e3ff21d1c10902460c5a1d0caf1065a2d42073c5e901cd07161b0837d1a72154c0b981c4873b143422a41cb86c2072a1c2c55908ed0dc62a386fb147a038c82c80ab1d8a15f21acc0a50a9a06aa1a3c37d1f56458480b8551206605a45e0406f8bd201ba140c8cb05021ed21a2c5470df606a40b881c702bd0c86333875485bf0f2c08a8750859704cc3a642ad826640420f7c1ef059612f425d8217042a00da088c2ad0be103b615082a501da0b7a075c54b04fa04b428c857b022206a2056c0ed0159006600c80ea863b006429c431b8032116a174c01905d104c600c8130850300641404075803201d2084c01902110c6600c8bae862f0064705430f80323fd2179c01921bd0b6600c8fa485ab00647f841838032060a15dc019068d0a7e00c8ea683e7006473441e3803235320eec0190f15076e00c83b48137006404d41d980321a420ddc0192005065e00c859681a700640694037803200da0cac0191f51064e1028dfa829b1c947cf403d8d9a00f20a1c12b0351033e09587dc819b0f4c16486350c6e1edc29040c39ace1cb2054c4a305a901b6036811a80e3178405282a480df1b34287861280db0aec3dc406b86be3c5a014c1f30235009e288876a804b17747f24019a01a0d147e480251086212403780290032141c01286731f3e1f9c3c687ed072601b421b80a900da01ac0ae81151026273c013406f92222124014850700e201bc036806b02ba045406184b30a021544401836f063a064a061c0290a0e134200cc0190053009442e40199e0225d428180cd116e009441b81db00323ff444482f2803303343388018804f21144c08840803302a40cb8143019e030c038806b00520064013821d09ae0b4c0a68076819b140c066819383260cb401288368327009441940cd80de01b418e9091037502a61d48196804b065c1d480cd004a189416c402581520094424832100e201bc0ca849111f615240c9824f10e5064e0128849064202a40ca849111f6153441386a30a7e1a844d28197019a0b4c1e1806f00d607647288e3f0326394a0ecc02510920c840548195092223ec29f806d00d6091c0ec8e4906220c6c46141d9832e03341698019004e) (ReplayFast.packedGroup 6 0x6e40d980631d5e1dec74e41b385720ac47ad4101836606d405e902902010d167c683451ead031e06382dc8a63188c254450f83ee02ea27fc5350bee052a13dc27b192111c66f58fc68803172c23841818cf606020a5c14b07ff10041ff83fb1ce5100673684011edd13f627e8491092e28ba27eca4d092628aa27dc12b02cd13262f187d10b5d12ce49d86651f46284a256c5ff14a5127e21380d2893b39dc1278f4a88eb0f64238c4a900ed11ae02f83de88bf063422ccf1b1e1a3af432a8e6c827b04f467686e308be3e4a09ec13d07e739947338e551c86393415880d906221f821edc34b00ed0e1629c89fc8593234c1644371949628dc4748a508697380c1ef4323a0220bac803815706450d162e98f9886870a0c0e183f3038d0c2623a84688593077c02890151fb502d605a8282827b093c7a283f71e9102d6127813d1e9a174c7a3407d84ae09541278f2680f30d0c3a3834b20fe1b5c5cd807900fa02d47548e9b18063aaa14ac05f00c2077a141ce711cce174c73c427b8f3229da112cf9b1eb2174c7c7421187ee3e520e3cf871efe174c7a941818bd208920a6c2611531040e2488bf481ab19c42e19069208e2362067c669062a0e441e885210c761dc2062c0c5071900fe343851502a20e1200fc12d003d001e003803f16860cec4fe403f8d12149c01f82c90206001c33280cf01aa05340cc8c6f14ea09ec5aa414d8a8a37ec1028e311c020f2c332902722c2161c2f081df1ffa116409782e1021e0c4c0a6828309921a2c184414d829a2ce206ac00702061994067831507220a5419d82c91bf60814718803f0a2a12b481391611c02161c0ef8ffd022a0b8406a868b1f7613240a6c973164e2d3c0b9833c819f0b240818007029a033c0e3414d800e08440a68181166e18dc3458d468303415410840cf819e0602164c1030d12330c623867320a90a5659b90a31671040e01f859f188e001c01f900f02063804111c3cb0739064e0038210807f001c01f8b3d067627e201fc007032600fc11182110d12141c29382839bf640b4102863703be045414a42238422053459e85071a622cfa108cb39067627d201fc193018600fa0c9c6890326330c1648d31188d064e344810b0a16311c01f81931c0206961e580aa832700fc00387650f8a1ec42d980470b0e23bc08d83cb040a176c081c605155e0dac4b7403f8c1e040c0038193034a0cec01f81c70d1237ec10281df022a2d4406ac007205a03544fa4193800e040c01f81c70d123f640c98526838f17c42e841a5967a2cdc59f80cd167100fe0818007007e069419d8e31040a37ec4fd41a5800e00fc0a6c35b0676143a01fcb37007e2cfa081c0070cca040c0d28605062a0e440a641a5a01e1a240859001188e0334661414da002302c6234103800e2cdc59f8aaf007e25bc1b583cf1c0100fe59e80cd201e2ce2019c5210c76134a003c33114420cc400340298116021c1524007807e00a401980c30cee001c0a681990666286482a8bdb0bfa201c0814007807e00cc09581a50a2a1bec0038344834b00cc71882050cee00a4061803f0d12389c7cf87d10fce11ac364403f805200cc0678665034a066401f8bdb132e17a48358b7a807f00cc01480c30bc206940cc81c7007d076e3788594807f19dc5e1803f10162dd43d041a5805200cc06780c30cee076c0d285ad2059076e014803301860f6c0e3c67720a90536014803301860ccc3448a19177634c429340c38a920ada019c03301861a24196824509f609ec53240c38052178401986770d120cb412284fb00de17a440586b106fa2b0a055c511096e084a01fc61d177900ce0198029007e06644ac80c30cee1a2428884b70a92088c1e580aa807f00cc014900f0332011c0614033805206640198029007e030c33b849d20aa3132061c6770d120532019c029007e177428884b70a92088c1e581c7018618b40198578818719dc061862a838f152425b8223079619dc34482110157042c05584fa8187030c24e80ab8a1615ca01fc677201e066401f80aa829b042c5d48cc281570294344810b19860b2466084b5029900fe34980490846076c01f82050155066628a80a8815719dc16487d109f500a6198868905060dc401484b3033202ac2cf866509fa16ec24f8413038d0dc601485150966066405584ac838f17142dd853108e20f4c3c240ab8a2a151c09586fb035202ac0af81c7000f14543748559000e15fa141c3310cca0dc401484b30b3e1fec26e83330d120a0a1b8c029096606641b881c089670cc431741998662066425986890cca13f63fd833309ba0a0e2938a192146285a0ccc283096600a433b81990bae3e7a0ccc6770fce13fc3d8861120aa1ec43088665132e13f40cc8bc889ff1454256c53b0ab213fa141c0290a2a18bc31486770d120ccc25685271c62391c10282828c5f1a2422384b30cee13ec34488b504f912ce2598029073a0f2c2cf862b9c0213ea259c029201e167c31584b28c5b1eb4294c387007112ce1968ac280530cc4259862d00521a2471385030d1204cc3a883cb1c02149a259c4b30d1214a428d462d80521a24285810a8c570d7462844b3866200a4259850706662872259d00f07b70ccc50c42c98d12042c2838cc28187265456d40298cee40b401482c9018616b20ccc78d0332204a061c6771f3e))) (q (ReplayFast.packedGroup 6 0xfc47c0408385f60a8203cc07901062ff2046c5150871020e1e683d117e501e61e783d117d901d61cc853d030a109c619406386da0d944cf4059800e3862024c697089901063339134807b0f4c60040318092127c15d40018592000200ecf6504963d22000c0010ace007438d900d003a0004058812b09f605743ee85cf09de11d200ec0010f66007418082ed043a0164177800108de0e9200ece310003007400085151fed007600083a50a2a0594009c14f07190016286839d076e102a000d00d0002001400e871b0cb23ff40f6805d0025000600286591ffa07b401e80011f5a0ea2000c81d0d2e193432b80011ffe089423e8031074d00f6806801d800a173c06d4001807205e405f904700010016806803d0e36001407d803d042a02b42f0868705d6037c33880b10d1e00740208fea803b021c00e840e80830bac33887f100e900f6002802181be004c07d401d811a030406580f708a5004e0b68066800b00141d4400f81063872002c005001e02b4169837500261e4c00e81df03da3eb40d8802108a50076009800505a602b400780b1014e007402e803d0043008436e403d8f260d2c229401d800a0b4c05380130482003c3c98375015a17744c0838f0ce20bd47fe818b0cbe194c0d8826908a6172c241822d047611b4297838502ca11641418503008230d403c4013800a0b4c1ba800f07d606ec236813f000a0b4c1ba800f07d606ec23680ad0ce2029c009805d06020874287816480270fa41f5868306ea17743388ffd0cbe19740d8841b031218941168e12800b0ea400780b1015a0c2401e800503be07b48238fad0cba06c42298793237e41b2002c0ad0162003c184803d000a1e4c0098fad00ba007201ec01b010e023400ec3bd08a5004e2e687931ffa08ec32f82ed036217ac09782d507ce11a422983ff075a182403183852036070c14187e70fda0ff401e84b2800b003c05880ad0ce21a0c1f583e908d206e47d6805d0602004c347800480270c0402e8fad07d611a4338801d06960c5c22984bf1ffd003e1d48375001e004c0f6865f0ca600c48ac83a480630b4c2c781ba802702c400780ad0bba26041ba803105a6004c02e8205050a172c5e3834b016a120c1168445074a11b40e88c8d076a0d0c06a8c0e816b172c1ed401383be3ff432f8653044a0e942c78126801f0dd401885cd020e003c0308217018d003e08380b106ea00c4056801303da043c14f83af075207b4176821d0cbe194c14f865d172608142e68fad05a20a3c05d86ad001e08b417984f70792140c1e580f1016a09cc24e8c0f1366044e3398fd481e3018c1c286730fa240b449b8361141902ee03b8ceb0a6a180c05d815c8027041c05883750062173405681a100260f7c0cb80c780ee0ea4063846880272e4c10285cd071e008413b80131022018c041901b0fce1fb43f287b106e21b347d5811b1096213c25640838a124222031ca5f1476293c52a82351bf9004e010864f0ca2173408a8b93071e3eb4168828f0c06004c3568469001e0bcc22e84230792044c1e58063093a02d46078bf920361f9c3c684d506662d4a031c385038e0a0c1fc834502ae018c75a8f050caa3c4a009c021051e3eb42f0807719d62d64041853501e2055c2748125027a0fcc1c2801307ee071a0d0c0b1020e0c041ba8123015a19c40d081b305d2065c25f83a90ce23eb406384691942114a0d9c1a109820f1c11283a91f5a003c229410786ea00c4056867103be3ff432f86530d7a04bc112829f020e0ea2093d1590ac5041e1d785510b9a03bc00787d901e208d452d83850ce612c460940f19f0e084473c40d58ce6132481640bb829e13ac24380d280631a0c05d80d503da3ff402e9047024e00c40fb81b30b82186c1d440d58d06041c32e83a9074a186c06a40bb8d0602ec0e781ed00ba049c0fb81f101e1049e3388301074502ee0e78ffc815b403405d80fb1fd602b425480bb01f6404406f8243024e0bac338806706a213942da84fe824f0bac3438671078212dc0938fef05d21e0422885cf06a23554277814a848702ec34382eb01be02b4254867101620eec03b80ad0b9d02ee80680ba844b089428041b99ffa04bc14f40bb815a02c405d81b9052a0dd40f681b10b9a12a40a584ef02b906e61d480bb015a02c4121805d06020a5409181b90ce208543c083c109da13d40b2429587b21002121c5cd0476090a05dc0ad0d0602ec0ef81ed208e19742e785bf237e041a139c9a3049e15b205dc0b1015a12a42e783d9048608ec02e8301024609cc05684a90ce213fc05d8375063109ce2e7807684773ff407782ed047506e606381b880273d247398ebf1de63e040098f92848712a41ec818d09fa3dba112c15709ed076e1f48106839f173c08341b98042090a056c3a905a602b434380fb06463fda056c3a522b202b20d9c6830632170a056c3a905a60dd416b80d308da02b409fc13f03bd02b61d281b907520b5c169837501a602c40d980ad071e19c40e881c91a261c2c2a7873f039e0f64310814b09da139409781230836135c121802101de117a0dcc3a905ae0dd406980b103660e940e881c903721c2c2a7873f07b2188403b41b985a60dd416b80d3078a163c32981d1039209cc3a041b1852a06c20d9c3a905ae19c46f585310956393c23980b10a9e076c3854063844a) (q (ReplayFast.packedGroup 6 0x6e482a819683831a241d041a5834a15ca0ddc24b0f8106e6121832d2115068682a8014832f33bc00a418b8ab24752046c0070002062c1968333011a19cc333844f124e0d848169027068e166a0c5c001011a071c09c8d56811b02c41d7853f011905e61428c34829f199c1068fb6827308441b840b1800e00040e780070162004c102814f0026081400a8dfb027219cc10287d102361ec43e9862703421c6c0dd4139802604e44d781dc829f0dac8914139838209b44ef40b198e20cb419c89288027004c05881390a5a2eda09fc3c306c6258a09cc13f02720cdc058814f027219944b18b070922142c5c0414f829e02c40098005188d053e09c80b1066e258c5798367057104e60a781390162004c34482cb0a4d053e00980b1132e0f0c09c8665188e1cc42a8800517a640846d04139802602c4344813901f6149a09cc0130162265c1e182b9177902c605880fb0026163409f81390026112209cc0b101f604e400986890566342a09cc139027f03ec05841398162001400986650ff613743448ce121460922002c005072d038628f8fd68163001c009c0b101c203ec0a480b101c2004c09c813f01f60ce457483a3162504fe07080fb016204e438d833915d2258c53580930cca2b2c193842d0316098400a41398162004c6ab8a4681c302c400083228163038405880fb027204fc19c895b06c22b1209fc9dd06d624ba09cc0e1016203ec09c8013027e053c212849502f2065c3e987d50fb61ec426d84df08520bca0cbc42501ce2b420bcc6731b3217bc0cb416f92ba0d84563414f81f6097a09cc13f016203ec07080130272053c1b582f9127612547ee8938829f03ec493836113b104fe05880fb01c21c6c142413993c60dac49a40b181c2004c09c81cf01620ccc09f8b24816302c40a74139800204e20a7c14f06c205e209cc1390026071c0e180cd092a05bc19c83332116005411d85fb045e140c15f8ab4832f0e143ea416f802603841a289d70cee00540b7827c8273065c09c81ce832f1c6c0cb413981c2004c0e380cd02720ce4199895506da1c6c53041398026071c0708345124e422c1b689bf188a04e41b789e102de33ca070c01306e603ec0708339051e06e461a428f8566004c1b980fb01c20ce41478b0d07471a2433285cf0952124c3bb82511e690ace28582b2851f355c34480e106720dcc07d8013186a140c1d182d3185a0a3c57843a381d20d2e6fd801481c3004c1b980fb01c2355c1cc40e19aae0e8c13b8013074e0dcc07d838f0cca278c61a87fb09ba1e3c1a58a330cca407c3e987fb09be293434483970b9e12a41f184fd079e233420287771e6a17cc07043a78e360e8e1b9801301f6355c0748dfb14950e66573833914550e162c284dd09c232e43e141cf839e0ce419689f286e7004c000816f18690dc6556836112a90d4608a81888697141c1e988ad126a18ec5cb4343816a30d2184c26f0a32115c1ce4013802600c613983a88027004c18480b1038609bc24480b106460e741e5803106720cb411789fc86130004184834306720d161b5832d12510d0e191908b04da073a191cd891ac50c261848339065a27cc15c89f48613422c15c81cf839e27720e8cd33134105261848c368063235400a40138e36065c009837503b9004e1d2836f0062140c0e883730afe004c22d40318062052461a4031a03600c43f341c186720ccc5588ab304da2ae2018c1c1186900be017803084071644101431d889213e20d7c55108f50416351829b035606bc0828f0885f70bec576431986d60d7449540098b9e0022184c36b06ba261a17dcb0d019a2be2179c50b118e12441e78c0b0aa610f420f8402838314cc0e042ed872e16d468842b98a120f3415c42d7977e2bd20a9c68702a6130c6f942c985920cec41a42c991020ce441f42c5896e144418e42bb8a86191215cc665203e1f9c6e98f9e8563142462642958d1238ea11ece33207208f2147c3970506344c1ea428b8a963672139c15104e614545ea8164851305440ae42858afa12ec1b5847884070bc41014283896e144434381511be509ce28a806484d3140c7fb423b956208ec55b424398ca2aca11dc6731f3e1ff4073418b83160a2a0e1c5a3038508461b5835d12d9074628481c0838f32146de89e282df05bc19c832d038d05be0b783330839073e1998ab0838f142c4fc41c393fe0cb44f541c183820dac1b489468383299c1b6895c8377142c58641b98a162b9a0d0c50b0342252c1b4896083430db40d041b38a162bf20d8c015065a142c5b041a186d629a2076c85501d9065e0008fd90326070469b418b84a20a220a6c14d058906262888750829b15545f48555029904be091812f006d06165dc8be708262f420bcca07141a282c0668a0482db0cbc5b6415797422e2c5d280cd171d053e49b893512620334497414d85862a4a09fc36112e104f660889b503ae2f72093cbfb07a62fba087c10f133e0d845c141258bce2a640678aa48227199c2e4403d807a2fd2087c36706b62632083c5850b5102b66c083d480c7018c5498063015903de1e98cb51159037e1e98c9c81ab037c06a40f199d63fa206fc35f06ca2e0a06aca8506b62a4a063cbff029a2e4205fc3150efa1dc41c884ca81770f4408940b597ee31d2056c36712a5029e2ad80a71ede0fd47b540a787f6) (ReplayFast.packedGroup 6 0x395a069c251048e095472f40cd86b60d7457240b18c6a161c60786b28147199c06f409d8bf20f74113408b87a200ce3338ff30ff60bf426e878f006502062468ad306d6263203dcafb06ba2e4202fc05f14de0d7c569405f86d20d74542403f87a200fa023c6790bde0c54126852a807f199c3fd878f062a0e44290863b114500667ce81031831004e1e58188801300fc06080870036022c01680190d12087402380fb00f6232c009881f05ba0022023c019007e006c016821d01f6011c4358c3500be06c203dc8310672219a023c03f101e0324141403f807e00040238031007d01962a284bc80bf0ce403d82fd1bf63fcc2668a3680bb083403b40478d12017402f8af100be140c00c804700ba019408a82850d1201dc10685e680bf011c00c817880bb00640294047807e006402e83a905020e94281836f0706011c07a80d309420b7202ec0190d120174281805f02a2058408a8af100f70ce4133807701d2083428389c680ef199c31e405f825a4074145405da0361f9c8078019186a099c19c805d0a66299a02ecc3504ce0ce43398d3d0029011e44488ec807f006401080470ce600fc28a801900a633840a88161022a017456c84b50a121ce202ec01900a6338419d85b71a6d011e00c8053052a00640238c3480a7014c111857505e208e46884053a01e0ab43438005002608840e0402f8a8604b4268827e803300640008019005e00d61c4875a805f0064808816501f60854091805d05d619c47f5806702120c5c28980da8053022c04382a2803300640188165006a00a402981b9005e01c405080b0805f006401a802900a60ea4168805f05360a4c1d280d104060414094802e80bf059400c871b006a12a4014900f07b2014c1d283a903720e0c16c83eb00be0a940b8807680bf08c48f68dc680a700d40b2805700a601741444057935e01ec10f4029806a00640b2808100be004c04e83a50026028c16885e1005202040a8836f07060b641f5805701fa057202bc503002617840a888890ebe31f41668057028d028e2f08029054e0a8405180b1a3da0c3a04ec09d05a202a60a8848b1fed02762f0802902a230b415382a1013a028c0b8830f02c60e2c09b842302a5017e0b28035010205446048bcd02c2140c1028fe700be2b44698816e810300dc00985e10156152401483d701d900de1cb83e90a22054460489af010200dc03dc239061d00d600c871b019a05440e7803503720ea415e82d1047a11541c180d30a0601ec0528423024101ee3398f9f0fce1fb4366807b01620bea03dc615092e124c1cc4035839e006438d80130bc200a411e836f070606cc16882d9084600d4281807b01521094155407b80f60ce40d08b0912ca2b340e58b0080f7068403d4035806a1fac7fb41b38bc20a8442a81b2839f0544343801902ca302409c89af075220ac07f8d11059a036c144864b05d1033680783970e62088c7668139002502a62538a5680f7292425c8d5680bf0ce418c403582a234441668fdf20ba3b341f3807a8033059405482c902a2033428a818319c214241e88e291ee60584235805f006a0fa400c4183869a150c076c30f04720c6a066c6891a160594054850b019a33844748764819b1a24685850b059219bc25b85110e6238ac2a88325055e15d418e40a9819a054428a82c903e603b405485470c3d02a6054801281db033428a82c903e61a240c1900f01da073c6704183819a0aec10882250cea08ec81787e70f62060a11dc2b1032108962cc82d70a12033a108c66707a2313416b8707186a17bc1fd88188307260c2cc902c819b1a24108900f1a160334670850720361f9c3c683d1199231aa076c5e100e203b40d9402f805e060a108c689044a088c108422585920334009851103e5088e2a4864483831cc41cb84810a222f3c71985131fed01262a383a9074a0124082873f052e464c0d541658382054428a822301f6019c2898164844707040188689059207fc108cce10ce6415412441cf84da0c720e0c1c105d63ff410a901100ba1a1c3a580670d8a00041c481091d4a08920e0c1c1039e1a240ff871b0d12338414a83d10ce615cc12441f382a204e404081f319b907fe0a88511072e172c17683e905e207cc16281310909073e40b82c883831a242e741b98112022c04388d105490336344831d1a16033467041b383fe34420d8c88b0a0e22120cbc00102ad0126338804905320ea20abc08d0ace023480781b102ae02341cd81b907a2065a0d8c1c7037203340e7415782ae0696807808c82af055c2b3808c8343406c3f686cd07da1f9c3d886730b0a260c6cc85ef07de169a0cbc1b9038234b2090c54d171206ac0908f0882af071c0dc86731752099c1998592814304a40504139806a336a058c667077e055a046c007000202c409c808d032e0cb41998667036502c609c832d002a068433981a5016104e60cb80b103421524339866702721fec813902d09ba140c20e81b10cce37ec17b8618836706cc285893510fa2b220cbc0010422140c05881a10a9219cc0cb832d002a09e413780a90aa2122464d88970979065e10885030162068413c826f015215442448673032e326c0e142118002084419681a10ce600541118572842300040d080b1032e09e428c80a90aa22eac0e141a1842200041968673034206e2108c0010ce6)))) (q (q (ReplayFast.packedGroup 6 0x248c40b88f506b637ec48f40138006004c00b901101f6085c10a8109075605443ad8feb07d23a943ae40178042000a009c0010007403400480030112006c015808710c222744d7820b0026232c414807f061204da009c009201a000c44e8861066a23d44d7889d10c2082c00b80c100363f6c04488e306ba032c064808700260a2c134809b120201e40744013902e2274471835d10c2082c0098046802f244c06580c11246173c25784971e6900160578166800740340048025002e00140018547003e2bec1e8803d15ca00dc074835b15a500de281858102a2116a019c5e90029000e004900d004a005c01887ef00062bec1e88e010029000e047900d0012005c01280310fde27b433385cf1642349c0768b1b0d0a060c57d8c8b07a203a43fd83210fa6140c3c785830c76184c26985e502a204542de85bf012e000c0b140058012403401289ed002e29bc10480050066364407580368067002480689ed14de08241d482bd009d0016004900d004a25ac5b489ed14de082400b8033000a00de4028afa806740340128009002e27b4537820904362c84161827302a5009600b807b201a00f401b80eb0096009418e8009201a00ca012c5df01d6029425180a101e20092025c009201a00f403d801701d638dc6c8804b02420c72025c017033200de004900d007a01ec00b804b003e00dc025407b8012403401e87ef011601ec047c017000b15a4002407b8012403401e87ef19ca173c03d808b811638da03dc017201a01ec18e8493079e08bc124407b8306088a025ce110436058201ec031002f023c01e900d002e012c004866715a6033480782490b0e37ec7009027040a0f2c03d8dc4811f403401e8d0b0012005c572896b03ae1fbc4f6866715a60ddc1248dfb04a20e7a036c3770aa60aa40b98416806733a401981211c4100ce67481211789005e025803d002e403412485870012199c674900f00da388401981211bf6409c1e5831d040a01ee1bf85da80db04145124017a01a00f4685800908ce1fbc00b804b0bbe199c1248dfb064e081410582fd05ee10ac2188a25142a068c6b08e248097403401e8009009627b4537820915ca0b04027cad300da0052025c03d201a00240208d3f049101064ea8335152500f600b900d001200f438d89ed14de082402f834a807b005c8068009007a0ea41d2871b057a0dbc708805f0cce37ec7d7832700ee01045548807085a045414680b1011e242a01ec017201a002438d803d008f05947088dfb00ee031c4dd403d82ca051a00bd00d0012005c59089ed007a403c57d8b0f15e2037a01ec009002e40345908b0f010227b4333877904a20d2a01bcce9006e37ec124403799ca082c0254017802e00dc0238009201a013c52f8bb104160d747f98077199200f2027c009201a012c027835d00f62e8c0768bad0d0a02642a88553173a054407e84768133403400487371745013e004900d0096082c7f98077022a1f7403c404b8cce28ec50a835d077e0c9c01987d3085e0f2c1e98a31022207f43ee4047851616c41cd809f008e04b480680091d46173c2f680190952329c76f82fd1e69011e7d88f96806f013c01b900d1a1600243f7866700960c543fd820b07221e3c04c4037a01a013c0048ce500124034233900d00121fbc3338327086200dc1058012806f40340048a25142a011c1728e25067a296412d817303fe14445228037015a080c0ca40b7841601da027d00d0012013c33380810ff61e3c18a8391016e26c40f389a8816f4034004866701020c541c880b70416305403b80c7823a2ffa05bd00d0012199c04087fb0f1e0c541c88a4f0133079c51d404f802e4034004804f0102004a027d00d071e0024185820b05f2297c1a0893d0e92126c5c39147142a199c193842b062a103480f87d30416293c42f885b041e09dc02787770c26118424784990be6444404c81d502d6067a027c20b057a30b4141851f14ba10647004017a01a002400b8b21009e063c806800914de27b418580ed00be08243338faf062a3fcc05b80dc809f4034004801713da29bc104896b16d20d2a00bd00d0012086c708801702c1012e03b804f1c420cd408e893c802f053c8068009018e017c004900d071e384418581251f5e37ec0c7866700ee0c540208ff3009602dc2c4858b0b0a005c61580dd8fa61ca41618dcd0c2a0a3406e83fd0dbe039412c40178682216c42f8a3b0e92046400b4125a01a002409240c7829e0024806838f0616031a0b2cb691b25045e08e8a3a818f3844333805f00ee045c6fd8315016e059462e8dcd18aa031a0b2ca99023a254a0a7d00d0012086c0a78b2113da29bc161820902ca0b6c0a94165801240340a789ed16420c2c1c7833f0e8e03b483f900f14de0824161866712d62da446d8ff30eee3edc39483fd120a09620b0c2db029a054e2e78f2e829f0024806805f028f3844009c0771fe6045400941179c220d0442d885f13aa24f43a48d7100ee010402581170b12162c00b412984c20b941b48667040217640a7405d86d20172091c55304a504861e98032808f199c0234105841637ea081c50501bd03f628180de81db19e42f783850faa184c12881ba808f0d8c02340e98ee218ec19040df87a223a424b87730a4a101a05fc667017d036e25b83250635034e33383d1017d01f6069807d046e) (q (ReplayFast.packedGroup 6 0x342c00b831f082212441e7843d0812009c80784b7023e009c099809d1a16041c2a98003201e342c18e849113a200f4003806f063e04a420883cf087902760138133063a2744001900f007a0e741e58d7f0dd20274064831f082201bc6f7409d800614a42dc402d876e0f82013c86f201e000c25b8511004e06240b38055013a0edc01682290dd900b627b8cbd0ca607b401e831d005a09ac00b4129982204f42b8403d8fde023401e412585a6173a030c0610139048e1b58e00824311ac0ae411d812e000c0cb802c81fb154c6ee40fb86fa3742065c0d3201a032a069c0d3022a04cc51c80fb149a14140008a23023a24ec1b381e514a5034e07e8a5f01f629340008a23023a24ec1b381df03da08143299035147214140698a52823b03f452f830501f629340008a23147214147188a13040a0d6c08e8a2f079a02fc529411d81fa297c095854d03522e240b885171c8903f607e800114450466333861681af000c06b4025866a0092089c003032502c6001851a809302c40244111800636ea057c0af1641042e0018dc082133bfc8e9821e820f000c1834101800638b207dc8b914be03ec51180fd80063e8207dd00d0002032e0658a5e81e339ac1278f4081d703ac8068b0e81d71a240738b0681d3000c0e340e78006065c08540e580060cac5b840e397d2032417a802514bd037e00180df1592038c50540df81be2caa071c00116f20cbc59540df8656282a06ec5d3002903368049047054101d61958b0480df001c0c28307088e104c630404b809628c2026c08715810096197801a804319b433880468037000c5b380031582280400d8a7b166a0004001802512f6199c5a3802116e201d45a685e1009a01bc5b7407580062d1c16383610cce385a010c003168e00944bd83610cce23140108b4d204e45840668b5702663f640f682170cbe0b84177829f067a01d40b98b5e819b0f4c066402180060e1c70c8b47004a25ec33880dd16c6081c01080e281bb199c00181d716de01341cf839103f1009609587dd00062d340128b6e81b704ac7188547098e1b9200dc00300362cd41af8dfb16dd03363338ff3063e0c8410284151161032e00181c2815f2c4c05786890193000c1224013961e004c52740c7835e05046db40b59e923e542d28f808163000c0ab8322815f000c0ab402986ee00a2056c101027502a62098556813318dc67d409794b2025c04c8be2812f025c5d6409b8cf6154c64d4097983e026c333800316da08d433d837d0d62201c1df809681371c6c04d40a18cf60df467d409f8f7a34e204dcaa7184e2eb404b8129183d013e33d804e8133000c0b6409780022c6a048c5470702131c0f0408f8006149a045c66b077d02260018cc2810f25ec08e8b5680ff000c2ce407b96e2055c5b24079a09a01e43c48e1114dd01e652a87891549019e0b28b6912d5015e2f7867b1f560de440a830d020d014e28e8280809f002c1be8c3c80972bbc1958b4c8093000c4f840478006341201bca2506ee285201ac003032e001a018c14b0dba09ea016c0030b2d00a6335835b0bd2155c1df9027100e458435a8523086900960148b57000223140128a7b0a9604d40f783cb166a1d8c5a3835b0057161c089402987a600045a38b3506b63802012cb35004a00045a34025804a09845b7402586ee00a40128b6680530d7c39a91610c020d4c56082e10f65009600d835f050e0b04500402182ee2d7c0b98d1e8037082450040098a920024527401386562d8a004c2b7161e0cac5b180038012000c01a800100070024001889110a20ce480689188013002417580130036195c0f680010eb6019c11c8ea5025e0fa43af401b80120bac33880130fe2019c1d581e8802707ac004c00300121a0400980178056112a009c0310013000c0108009002e000c024900d201e1c6c2e78025092e004c00d83d909523dbc01680788037028402b830f00e208e413840138006009424b85cf201e00dc05a80130aa2006c1ec84a91ede0f3403c8dd708fd006e2a687dd022a006c4738c0715fe0ce451f40139a02125c2588013183d00960128c248013000c01080090e36005a010c02b201a112a00dc5532026204a004c003009200a40108009201a02d40018149186a407c61287d300363262014c003009200a4023404988ca403460840478006403405a8003001205240234037806e2ff2023cc35180e2e9c4da8bfd096a048a01ec3c3027e265a00fc0cd19d22b4a00bc003003e00ac0188016803f005c01880030d02112a00dc5e9184500168ca8004802f006c00f8016806f28d419c8af28037005c2858003003500b60c68339012100ae1a7833b06722b72012ca5306722c4a00bd00d00062c5401283350cd640340018aa517ba2e9c17283a506de005a014c5110e6208a40544025a01a000c52a40218d2e19bc29e80db0c89007e8068003160e2a7c1b480530685006e2738c34802f080461140138ade1efc35740098cd219ac5794003801240340018013005a006c47180fb040a0874808891f002e244c00f88f506b637ea00fc20511c6012441483611bf5005e004900d0006004c07d8205005a006c10e8017123e046c3d887d30d0a0bac00f8923102e0e243a2401f8bd2039c30988fd057a17840144017802600b480680091236000c00d80fb043a0814471886101da) (ReplayFast.packedGroup 6 0xe940104035809a19b42e380510cda00d404b804d057a0014001866d0ce2039408b80570bde419a028c0350cda009201ac04d0c0638d43368671006a014408e8c1a80a301442f48c1c80a319b4338811c806b17d401a8c20809b008c33686710436172c6bc804b809201e201ec35b06ee154c1938fbd19f603f4218863901ba0d4a012c00514a900560028a18801701bc2ea4005800a00540019062800b013402383a5009a00f4199810700960014075800b00060e342ce81c90b622f044b581c500490136181800a800b22e400580470af60012005c04b0016013480680ae809b013400280510a76062a028c04b01d6403401e83330096021a026c03d00960ccc1978ae5009a012c005803d065e0142026c67d11820132043cafb02062c52028cae315be03b456e404d801600f4197804b15c62b5c56e810301d5010e00e860b042a0b5200ec21710410056005900d0b9e002c01e801504960c34021804d003a03c407f8f5c803b002c00a803d00860134188824b00a220447758155003a043410c401d80a2002c021804d1022438c0288015102203cc00e80c1049600f41888eeb1b9637240058043009a08ac199815903a63da404b83f50d060e547b084f106910146005804300060312026ced110ea03ba021c03d002a0c44123800b0666012c0218ed101de3b9c0aa8f1103be05643b7804d02e23b5c75982a5033603444b5404d9dae3c441d68eb30336069c4b540438086000c1c38043007a0054186824b001603c44e98f5c808700f400a8311049e092c0218eeb01fe3932021c3a5039a000c1c64015802a0e94026401583a60134000804306de095c005803d009602bc33d80150f4217a482140438086013601e83330006074c1c38e191e81010e0008e65007a0cbc02581711d6a01343b7815902b63ba47898ed9036a03e406c819b008616aa026ce65202a39940b88eb5007a012c00283331fb60144789890b1db2066c4b5400b80160004806800b009a01f60998fd90186005c03ace0503110136005900d007a0ccc197804d00ea081c0128bc5096a2f741e8867b17060b9c08c8be680eb01342ef800b201a00f4199832f17ba2f141e886710006389c5eb8e19013e00945f38d4912f2043a026d00d007a0ccc1978bdd178a2a4c25287af22c2013471380d5019d013601e832f201a0ccc549800b01b6267c5c1803d1bb605a40b983130049002e01e804b06660cbc005900d15c9002e026800b201a172a005c00b0e36086a005d005009600f4199807514de01e40058b1480eb000c16985df070203340b8807c809b00f40258333009a40140238b150e3601e4537800b802a046c3d7916100162b4a026c003048200f40258333065e013438d821b201a01e46ad8096809b074c572404b8672013201ec03d117201d4001804b00f70124560407580060bd40008075000e006a03ac8b9007b4034025801b00ca012c01e406580020122025c339009500f6047803d00350136806804b85ea000c088804d0656000c088804b14f60bd40328b5700ea0b4c072810316cd01d61d48110809b0134009404b80060cac1b4804a809b0cac0018567009a25ea032c32b00060194807897a80cb0cac001804d86d6012e5b3810516dd0016096876f009a0cac199800512d6403c3b7828101d62bec01280e916290016096876f009a0ccc1958025000a012c07581c5020d012e44e81dc800b0014096876f009a0ccc195889d00ca0134195812d0ede04a40754005809a0ccc096876f00960cac03a8afb079a063c1ec83a506de001438d80af0926060400a40058126001410d80791d6101d6096876f009a0ccc195889d03ba0134199812d0ede012c19580eb092200940c7867b0aa601d4049800500ce01ec6548471195d01ee8eb8cfa80eb1244195871b015e026c00a404d825a1dbc02680750ede000c0248b670036082c043807b02062d5c807897b06d604bc16f8ff2810f1dbc0018b670036021c4bd900f16ae1c6c1e88d7114f5021e3b7801b00062d9c105818f06d602dc08a889f010d02de00d836b0036000c05b8b66809b04b43b780490006006c2b3897b06d62d9c105813510de0134097413580921dbc001801b0ace25ec1b58115025f012400d800300ee2d9a096d00d025a0cac28a8075067200940018b670a222d5c25a88a916dd04b628a80eb0a2204a60128049162a2bec074c4cf002901d600180e916c500960948333004a000480680748253000c094900d16bd04a600180250672000455a4025800604a459d833b201a0092094c12906660cbc8058bd082530ccc197867f17a1047e0018339065a27da08bc0491401044e08b89ec80eb000c03a8b5e820f000c59a8ad306562852025c0030095039605780e50195039e05286fa817719a4193409d8002005a049caef12d6024c537406f800602ec04e806f067620e205dc06f0662027604e8001000601bc0cb88bd065a223a04ec06f0006229c199883c811b199c193406f80de4034479802510bd01be8068001113624744708c2f0eae103438c8916807b000c0cb806f0d1219cc01e808901ce141c63c406f807a000c0cb81130a12000c0468e31040a00f40cb80bb022500f600181a4804f005c2bd85e1073a143401382cf088610842bf40278006005c2948576802f403c0018027026600f44e8831d013a))) (q (ReplayFast.packedGroup 6 0x104c01c40418a22039c807843706060094001805b1ede0f3c02080dc80b7403c7c88437060613641ee8edf00aa016c7398ebf07f23e0405180d502be13cc06340a383363c7a04dc0cf01a1025609282fe80e70bd4064406d81ae024200ac0150a96151c03280a300e601b462c80890136342a036c0150a9a0c7200ac54d022201942a3854b00e6028c036801506ee036a00ac01501f219a4050902b019501b6051807300ca152c2a680ad012a19a408f806c81b70214036d13f0c6e01b2051c54700ca154c087407382520d6c096406d9f7e00e201bc09701be025c082812901d201b4051803680db03a4094800501b6021c02885490a8a00ec03680c4806f04143338005006e036c01d81730a8601cc06240e9820a013406c80490222028c04b40df8b0a199c032854d0a8e152c07480f301be025433c8553096a07ec07b87af022a3eac80880590d6503ce333858501d203cc07c810706b60642079c0f3023f40ac02c40f38cf2199c67d846306b6201c00a87b103f503a607980dd015a03a425a855306ee19e440482e7205603c2080c0050089039e25b843b186102de0598497016d026e080818680ff039c06e809b01e101c6038835706b100ce019807e821b0f44012404f809e159c00088b9000a043406d404f822a21ba015c02b007100ce019804e819f047c0674135807a008208fc00b00ce0c9c218800300f6042e0858fa680430994010411984c60082089c1bd004104262af8020819b15840104099898a0082032c5410041013629e8020807b12fc01040278d2e0082005c0cf0072009c01089d1001602bc08f902722c20c541d9901f100e00942c3803d009a002c057811f13a21fec27182e7026900f600580af0e3603441bb8065023e177c01286370c7e1acc1aa8e250aa205a412d85d30f4a20945e0854101da042421f8112804f002c057811f0e36274418a839101a20ddc01380eb013200f2013c00b015e1c6c012802711ee0332032c00b015e047c38d80d113a200940328021019e00e41bb901f204e14ac446880722c218e435a85230679019601c800b015e1c6c06889d1004a033c00f8377203e409c446852b100e4584204806480171834019800b13a2407c403800300f603ec06740658d6a18e42a8811906a9013633d8134801704dc02680210102007c0058065027603aa026c13d01da1a5c29f85e1009904f6219813781da04dc012404f8072033c0278134827700e42a9800300f619ec3e7413789260f3c1178038826b000c03d412f800a036a06bc32901ad04b600280508253001404741279c0200e2092c2e505c6027a090c09f065203f208fc01f0e36017a08ec0ed041a03ba08cc1690e15045e38d80168227009418e80ff10020222088c005010d043e00280c481b3001401d404181b203c40e280ac800f001c0204025800e0092086c0070225039600380e481c7001c071401b800e006a04bc007012d00de0038036803f001c00f4009800e0022085c0071d59017e003805e80cf001c0334081800e0202084c0071b89041e0038126820b001c0874063800e018a00cc0070031040e003814c81ff001c3f740fd800e2e0a07cc00717ad03d60038be881e7001c5f640f1800e2d32077c007152903b60038aee81d3001c5dc40e7800e2fd206ec00717dd036e003893c81b3001c4d340d5800e26c2069c007137903460038ae4819f001c56940cd800e2bea065c007168d03160038a4e8183001c43040bd800e2a6205bc007155502ce0038aa0815b001c5c6409f800e2cd204ac0071721024e0038a7a8123001c4cf408f800e2852043c007146101fe0038a6e80d3001c4ea4053800e27b2028c007144901160038a008077001c51d4039800e001452e4035800e2dbc2f48b70806700cc05740078006001a008c25d0041002e1d482d300721a5c010818f00760294148804500a204ec0568145006a02f40be85370a461d040088607036e11740bd81bf02fe01a42b582b50015014601c81710075011600191b480771a7434d8f7d1dfe06aa01cc69d0cb21ecc1d48297021206aa01ac6971bca01fc01c40138aba00d400980050319004e2ae803507b2000402985470aca09dc0c7838f0026173c78d8df701660134389871122de451c0288ebd01b20254022803b1e62234c73640519bee05c4028829b1cda3cc42d08f5e8027004c048817102e901e62b3811080e7154c67d90270c6e1e52037c5110db101962f085450099004e0098a3c80af004c46b405180260a72026c0130d49012629f8020800f019400340358026039c46b8f0f06b100868068021006a001408f800113c100d6002800314360082011c00501a500860028a44802719c4009866d0752011a009c013000a19b43388049021629541e8802118ee1bbc6fa40218042042c33680050ce2012452a83d113da19bc092806f13aa01e43b383691c3a02fa009c10b0cda0014338804914aa0f444f680030cde015c1f18035033a1d9c0098e1d09aa1e441c883931342100c4ea84970046032a01ac03500ae0fa41f5810b0cda0014338804914aa0f44026807300a219bc07a806f0d6e04846fa4057809a014401a86a10c8e015c03781d9172a4754116406f8cda41f202bc10b0cda0014338804914aa0f444f6802100e60674846812513aa01e41b481d080a3000c1ba8020809b) (q (ReplayFast.packedGroup 5 0xbd400f866b0ff61e3c01283d3006a00ac17e80088043048400ac129002a04b200ec67b0a5617a401c40158202007400a835b02220014718803b040a00941e9802a802b0d6c00e838700b2005c00a802102060b6c6da86b902d2050a010c35b002a02940128085011a1ae4218816900e206b418087b2803b002c068807b003e316481391610215005e00b80468037000c065400d8096003200cc1690aa204d200bc00500a2005c0348365007619a417a801b06f60c9c218808f05ce01ac01c4017800a00ec33482f5003601441bd867b0182177c021808f004a0d6c00b8019016244fc35c887d0aa205a40248099004100662a680a5025606b40b486b8802f007404380bb07a610c479d825b0056081471880828023000c04f400d8cd60c9c217800301290026333852b0c6e32ea003c303001a403c0038205004a004400b80c301fe0022008c0010a22001c25b8139002201840c44011800e000409c89af0606003438d85cf0a22403c012813103ee07d40f8801111a600c41e5804c8023384c05c83b0801b001c00680c3026601d2006c303000e0814012805f001337ec01c4007800e12241378303001a001c00c8011201e3f640058025015600241e584970072048c06940119fb200340038489060600941378019002202dc05583cb1ae100460758497015d00361818025096e3f64288802d001a0f2c1e78213063900367ec802d001a0044181900f01fe3fcc012400d9fb20c0c807802d01fe0094006801680230c0c80780ff004a0044020811c8023403c05583cb060603fc008402d9fb200b438d8036800f0c0c003800100f9003605583cb024d001e02a800d000e12a4016c303022e009401683cb079e03b4077835100b9001e18180250cce016c00b8007005e026a003c303002e0e741e5802500f2199c18e8007088201b202dc39d08a20772006c00d0a920adc02ac30301560f2c8078025009b00e40408e00806f0c0c05583cb005b009402f8126801b0034181900f005a062408a8133009a019c01b404d8606045c2e74037804a00dc020c3cf024d00de08e807701d900b6181900f004a0f2c016809d0002018c093402d8796403c0168303004a017c08b800b06d600e411780d2805b0f2c1818011824e0092006c303004a000c25b8037009a403c288800d00de0adc7c880e7005a0f2c22883b90bda3e0400883f9019a042473981550466025c02080ff0321010604b81e3047e180c05a4037806e03842888f811f22029c1fc83b907ba0154739403786060094001804100b6000409982b704ea076c01b405b9f163cd418180250006016c08e811704de01fc01c405b8606) (ReplayFast.packedGroup 4 0x201a001c00a8003001a18340198009000600040054003801e000c1b5812e8007000c335901f100e00240068005074a01141b7867b0f4200e2007c00f0012004c3358005018a023c1ae808b204e000c4039161008a02841f289c900ca0062007c2f500be003c012866b062a0e4408d8038801f01e4012820d017a0bd402f803f01650036002800d0012004438d801500a601a41b4803b004a012c08680be801b005400480110e36003c027805300d20da4006401580020022008c02301c9002600b80e30072004400480d90cd217a404880fd20d6006a008c009025e005406c80390cd217a40048105203e201c6628011064e10c480f880706ee155c29586b5081218e42a8833d02d205cc08880490231005606c8039001219a42f48015003a041480f8807198a004200ec0fd002b00e400485e90cd2041480f80bb0f0e201c218840d01f6006c0048039020a407c40385e906ee1e846ca80a90d6a18e42048551067a05a401e81128013000c00a82f50112005c00a82f5003e04940108059001219ac00e8093040200e200ec059065219ac00e400980b2005c00a82f5003e19ac004801d81ea0074065400980b2005c010801500e60ca400480f100ae009c01480388013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42200 : (runProg 6 (evenMask 217) (s42200,get4 s42200 0) p42200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h80 h84 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5100 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1836 36),Z5786,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6636,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4264,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z5229 u93 93) u114 114),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z6887,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4584,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1322,Z5392,Z1322,Z1322⟩,⟨(R u107 Z2241 107),Z6212,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3441,(R Z7303 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z629,(R Z4969 u93 93),Z629,Z629⟩,⟨Z1574,(R Z5518 u93 93),Z1574,Z1574⟩,⟨(R (R Z2506 u80 80) u128 128),Z6404,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3668,(R Z7825 u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u114 114),(R (R Z5123 u84 84) u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1898,(R (R Z5857 u114 114) u117 117),Z1898,Z1898⟩,⟨Z2917,(R Z6684 u52 52),Z2917,Z2917⟩⟩,⟨⟨Z291,(R Z4314 u93 93),Z291,Z291⟩,⟨(R Z1124 u94 94),Z5296,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,Z6072,Z2064,Z2064⟩,⟨(R u126 Z3205 126),Z6918,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4722,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1390 u92 92),Z5415,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2306,Z6262,Z2306,Z2306⟩,⟨Z3501,(R (R Z7484 u52 52) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z677 u46 46),Z5005,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5569 u93 93),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2629,Z6464,Z2629,Z2629⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4146 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5168 u84 84) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5934,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6723,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4356 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,Z5325,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6112 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,(R Z7034 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4923 u93 93),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5438,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u126 Z2384 126),(R Z6316 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3551,(R Z7603 u52 52),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R Z5058 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5613 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6516,Z2663,Z2663⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5193,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z5996,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),Z6809,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4415 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5348 u117 117),Z1235,Z1235⟩,⟨Z2187,Z6168,Z2187,Z2187⟩,⟨Z3376,(R Z7170 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4945,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u62 Z1510 62),(R Z5490 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2440 107),Z6360,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3613,(R Z7716 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z783 u12 12),(R Z5080 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5644,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),Z6600,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5107 u84 84) u93 93),Z877,Z877⟩,⟨Z1871,(R Z5828 u117 117),Z1871,Z1871⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6648 u52 52),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4286,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u54 54),Z5237,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2030,Z6040,Z2030,Z2030⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4633 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5398,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u36 Z2256 36),(R Z6226 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3451,Z7366,Z3451,Z3451⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4975 u93 93) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5538 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2515 57),Z6420,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z5140 u84 84),Z922,Z922⟩,⟨Z1919,Z5866,Z1919,Z1919⟩,⟨(R Z2926 u128 128),(R Z6694 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z295,Z4320,Z295,Z295⟩,⟨(R u7 Z1132 7),(R Z5308 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u100 100),Z6081,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 Z3229 63),(R Z6932 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4906 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1395 28),(R Z5423 u93 93),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6276,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3509,Z7496,Z3509,Z3509⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5019,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5577 u93 93) u117 117),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6476,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R Z5173 u84 84),Z973,Z973⟩,⟨Z1957,Z5960,Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6750,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4371 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R Z5333 u93 93),Z1203,Z1203⟩,⟨Z2138,Z6128,Z2138,Z2138⟩,⟨Z3331,Z7055,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z522 76),Z4929,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1455,Z5459,Z1455,Z1455⟩,⟨(R u126 Z2391 126),(R Z6328 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3582,(R Z7625 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u71 Z745 71),(R Z5065 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5626 u114 114),Z1706,Z1706⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z6526 u52 52),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5201,Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z6004,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6837 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4440,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1254 57),(R Z5367 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2221 107),(R Z6176 u80 80),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3385,(R Z7225 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z599,Z4949,Z599,Z599⟩,⟨(R u62 Z1518 62),(R Z5499 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2461,Z6374,Z2461,Z2461⟩,⟨Z3644,(R Z7728 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5084 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),Z5650,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u63 Z2827 63),Z6610,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3918 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R (R (R Z5111 u84 84) u93 93) u117 117),Z885,Z885⟩,⟨Z1877,(R Z5841 u114 114),Z1877,Z1877⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6660,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z259,(R Z4292 u114 114),Z259,Z259⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨(R u36 Z2041 36),Z6048,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6896,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1349 28),(R (R Z5404 u114 114) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6236 u80 80),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3470,(R (R Z7409 u52 52) u80 80),Z3470,Z3470⟩⟩,⟨⟨Z653,Z4981,Z653,Z653⟩,⟨Z1608,(R Z5549 u93 93),Z1608,Z1608⟩,⟨(R u121 Z2548 121),Z6432,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7844 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5146 u84 84),Z940,Z940⟩,⟨(R Z1923 u117 117),Z5886,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2933 57),(R Z6704 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4332,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z5316,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u100 100),Z6092,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6951,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4911 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1401 28),(R (R Z5427 u93 93) u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2342,(R Z6288 u52 52),Z2342,Z2342⟩,⟨Z3522,(R Z7544 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z705,Z5040,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5584 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z6488 u52 52),Z2646,Z2646⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4168 u84 84) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z981 28),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1971,Z5968,Z1971,Z1971⟩,⟨(R u121 Z2956 121),Z6766,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4392 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R Z5337 u93 93),Z1222,Z1222⟩,⟨(R Z2159 u46 46),Z6140,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,(R Z7069 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4934,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1464,Z5466,Z1464,Z1464⟩,⟨Z2401,(R Z6340 u80 80),Z2401,Z2401⟩,⟨Z3589,(R Z7665 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5069 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1726 36),Z5630,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2731,Z6572,Z2731,Z2731⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4224,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5208 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6016,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6872 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4462,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z5375,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),Z6186,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3412,(R Z7270 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z606,Z4955,Z606,Z606⟩,⟨Z1554,Z5506,Z1554,Z1554⟩,⟨(R (R Z2478 u46 46) u64 64),Z6384,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,Z7811,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R Z5089 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1820 36),(R Z5738 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2833 63),Z6618,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z911 u84 84),(R Z5117 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1893,Z5850,Z1893,Z1893⟩,⟨Z2910,Z6676,Z2910,Z2910⟩⟩,⟨⟨Z270,Z4306,Z270,Z270⟩,⟨Z1115,Z5275,Z1115,Z1115⟩,⟨Z2050,Z6060,Z2050,Z2050⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6900,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z450,(R Z4688 u114 114),Z450,Z450⟩,⟨Z1378,Z5409,Z1378,Z1378⟩,⟨(R u76 Z2281 76),Z6248,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3488,(R Z7463 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z658,Z4986,Z658,Z658⟩,⟨Z1614,(R (R Z5562 u93 93) u117 117),Z1614,Z1614⟩,⟨(R Z2585 u54 54),Z6448,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3738,(R Z7851 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,(R Z4131 u84 84),Z35,Z35⟩,⟨Z958,(R Z5154 u84 84),Z958,Z958⟩,⟨Z1931,Z5906,Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6713,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4344,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5321 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6100,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z6980 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z493,(R (R Z4917 u84 84) u117 117),Z493,Z493⟩,⟨(R u28 Z1409 28),Z5433,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2347,(R Z6300 u80 80),Z2347,Z2347⟩,⟨Z3534,(R Z7576 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z714 7),Z5048,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6504,Z2658,Z2658⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4179 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z993 u52 52),(R Z5185 u84 84),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1975,Z5980,Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z6795,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4405 u93 93) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5344,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2180,Z6150,Z2180,Z2180⟩,⟨Z3357,(R Z7105 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z581 76),Z4939,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1472 u61 61),Z5483,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2428 107),Z6350,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3596,(R Z7685 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5074 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5639 u114 114) u117 117),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6588,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4248,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,Z5219,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z6024 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6883 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4528,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1299 28),Z5379,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u107 Z2237 107),Z6202,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3425,(R Z7293 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z620,(R Z4962 u117 117),Z620,Z620⟩,⟨Z1558,(R Z5514 u93 93),Z1558,Z1558⟩,⟨(R Z2501 u128 128),(R Z6394 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3661,(R Z7817 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z5095 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1827 36),(R Z5770 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2839 63),Z6626,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5102 u84 84) u93 93),Z859,Z859⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5819 u117 117),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6640,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4272,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1087,(R (R Z5231 u93 93) u117 117),Z1087,Z1087⟩,⟨(R u71 Z2022 71),Z6032,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6888,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4624,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5393 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨Z3443,(R Z7304 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z632,(R Z4971 u93 93),Z632,Z632⟩,⟨Z1585,(R Z5519 u93 93),Z1585,Z1585⟩,⟨Z2507,Z6408,Z2507,Z2507⟩,⟨Z3670,(R Z7828 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4105 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5124 u84 84),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1899,(R (R Z5858 u114 114) u117 117),Z1899,Z1899⟩,⟨Z2920,Z6686,Z2920,Z2920⟩⟩,⟨⟨Z292,(R Z4316 u93 93),Z292,Z292⟩,⟨(R Z1126 u94 94),(R Z5298 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,Z6074,Z2070,Z2070⟩,⟨(R u126 Z3207 126),Z6919,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4724,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1391 u92 92),(R Z5418 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,Z6264,Z2310,Z2310⟩,⟨Z3503,(R (R Z7486 u52 52) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z678 u46 46),Z5007,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5570 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2631,Z6468,Z2631,Z2631⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4150 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u87 87),(R Z5169 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1951,Z5942,Z1951,Z1951⟩,⟨(R u121 Z2949 121),(R Z6729 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,(R Z5327 u93 93),Z1195,Z1195⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6116,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3324,(R Z7051 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4924,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5439 u117 117),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 Z2386 126),(R Z6318 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,Z7605,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5059 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5614,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z6518,Z2665,Z2665⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4189,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,(R Z5194 u93 93),Z1034,Z1034⟩,⟨(R u7 Z1986 7),Z5998,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2965,Z6813,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z341 7),(R Z4416 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5349,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z6170,Z2188,Z2188⟩,⟨Z3378,(R Z7172 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4946 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 Z1513 62),Z5492,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2451 u127 127),Z6368,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3619,Z7718,Z3619,Z3619⟩⟩,⟨⟨(R Z784 u12 12),(R Z5081 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R (R Z2821 u114 114) u117 117),Z6602,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R (R Z5108 u84 84) u93 93),Z879,Z879⟩,⟨Z1873,Z5829,Z1873,Z1873⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6652,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4288,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u54 54),Z5239,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u36 Z2031 36),(R Z6042 u80 80),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u28 Z3081 28),Z6893,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4636 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5399 u117 117),Z1341,Z1341⟩,⟨(R u36 Z2259 36),(R Z6228 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3456,Z7372,Z3456,Z3456⟩⟩,⟨⟨(R Z650 u93 93),(R Z4976 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5539 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2516 57),Z6424,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3689,(R Z7835 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4121 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z5141 u84 84),Z926,Z926⟩,⟨(R Z1920 u117 117),(R Z5869 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2928 u128 128),(R Z6696 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z296,Z4326,Z296,Z296⟩,⟨(R u7 Z1135 7),Z5310,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u100 100),Z6082,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z3230 63),(R Z6933 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4907 u84 84) u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1396 28),(R Z5424 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6280,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,(R Z7499 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5031,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1659,(R Z5578 u93 93),Z1659,Z1659⟩,⟨(R Z2638 u52 52),Z6480,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4165 u84 84) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z975 28),(R (R Z5174 u84 84) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1961,Z5962,Z1961,Z1961⟩,⟨(R u121 Z2953 121),Z6755,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4372 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,(R (R Z5334 u93 93) u114 114),Z1205,Z1205⟩,⟨Z2145,Z6133,Z2145,Z2145⟩,⟨Z3333,Z7059,Z3333,Z3333⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4930,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1458,(R Z5460 u117 117),Z1458,Z1458⟩,⟨(R u126 Z2393 126),(R Z6330 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3583,(R Z7630 u52 52),Z3583,Z3583⟩⟩,⟨⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z5627,Z1712,Z1712⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z6528 u52 52),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5202 u114 114),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6854 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R Z5369 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2222 107),Z6178,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3386,(R Z7246 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z602,Z4950,Z602,Z602⟩,⟨(R u62 Z1519 62),Z5500,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2463,Z6376,Z2463,Z2463⟩,⟨Z3645,(R Z7801 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z5085 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z5712,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2828,Z6612,Z2828,Z2828⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4052 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R (R Z5112 u84 84) u93 93),Z887,Z887⟩,⟨Z1879,Z5844,Z1879,Z1879⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6664,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z267,(R Z4298 u117 117),Z267,Z267⟩,⟨Z1106,Z5245,Z1106,Z1106⟩,⟨(R u36 Z2042 36),Z6050,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3121 u92 92),Z6897,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z436,Z4668,Z436,Z436⟩,⟨(R u28 Z1351 28),(R Z5405 u114 114),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u107 Z2274 107),Z6240,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3471,(R (R Z7421 u52 52) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z654,Z4983,Z654,Z654⟩,⟨Z1609,(R Z5559 u93 93),Z1609,Z1609⟩,⟨(R (R Z2581 u52 52) u54 54),Z6436,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3713,(R Z7846 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4126 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z5150 u84 84),Z941,Z941⟩,⟨Z1924,Z5890,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z6708,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4338,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5317,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z6094 u52 52),Z2083,Z2083⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6957 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4913 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1403 28),(R Z5428 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨Z3524,(R Z7555 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5043 u114 114) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z5598,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2647,Z6492,Z2647,Z2647⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4172 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R (R Z5180 u84 84) u114 114),Z982,Z982⟩,⟨Z1972,(R Z5970 u80 80),Z1972,Z1972⟩,⟨(R u121 Z2957 121),(R Z6780 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4393 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1223,(R Z5338 u93 93),Z1223,Z1223⟩,⟨(R Z2161 u46 46),Z6142,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R Z7073 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z535 107),Z4935,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1469 u61 61),(R Z5469 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2404 63),(R (R Z6342 u52 52) u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3591,(R Z7671 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z754 u80 80),(R Z5070 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1729,(R Z5632 u114 114),Z1729,Z1729⟩,⟨Z2735,Z6576,Z2735,Z2735⟩,Z3827⟩⟩,⟨⟨⟨Z141,(R Z4230 u114 114),Z141,Z141⟩,⟨(R (R Z1074 u93 93) u117 117),Z5209,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z6018,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6876 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4463,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5376 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),Z6188,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3413,(R Z7285 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z609,Z4956,Z609,Z609⟩,⟨Z1555,(R Z5510 u93 93),Z1555,Z1555⟩,⟨(R (R Z2480 u46 46) u64 64),Z6386,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3653,(R Z7813 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),(R Z5091 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),(R Z5741 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2834 63),Z6620,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5119 u84 84),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1894,(R (R Z5853 u114 114) u117 117),Z1894,Z1894⟩,⟨Z2911,Z6678,Z2911,Z2911⟩⟩,⟨⟨Z288,Z4307,Z288,Z288⟩,⟨Z1118,(R Z5286 u114 114),Z1118,Z1118⟩,⟨Z2054,Z6065,Z2054,Z2054⟩,⟨(R u126 Z3197 126),(R Z6902 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z458,Z4704,Z458,Z458⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨(R u76 Z2284 76),Z6252,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3489,(R (R Z7466 u52 52) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z663,(R Z4987 u117 117),Z663,Z663⟩,⟨(R u28 Z1618 28),(R Z5563 u93 93),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6452,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3739,(R Z7852 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4138 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5155 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1937,Z5910,Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6715,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4346 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5322,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6104,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,(R Z6990 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R Z514 u12 12),(R Z4918 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1412 28),Z5435,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 Z2377 126),(R Z6302 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3545,(R Z7586 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),(R Z5052 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6508,Z2659,Z2659⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4181 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5187 u84 84) u117 117),Z1023,Z1023⟩,⟨Z1976,Z5982,Z1976,Z1976⟩,⟨(R u121 Z2961 121),Z6801,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4406 u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5345,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨Z3372,(R Z7126 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z587 76),Z4941,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1504 62),(R Z5484 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2432 107),Z6352,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3609,(R Z7687 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R Z780 u12 12),(R Z5075 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u100 100),(R Z5640 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6592,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4254,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1078,Z5220,Z1078,Z1078⟩,⟨(R u71 Z2016 71),Z6026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6884,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4546,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1300 28),Z5380,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u107 Z2238 107),Z6204,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3427,(R Z7294 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z621,Z4964,Z621,Z621⟩,⟨(R u63 Z1560 63),(R (R Z5515 u93 93) u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6396 u52 52),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3663,Z7818,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5096 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1829 36),Z5772,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2840 63),Z6628,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5104 u84 84) u93 93),Z864,Z864⟩,⟨(R (R u36 Z1841 36) u52 52),Z5820,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6644,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4276,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5233 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6036,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4630,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5395,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u36 Z2253 36),Z6216,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3445,(R Z7330 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z646 u93 93),(R Z4972 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5534 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u57 Z2509 57),Z6416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3672,(R Z7830 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4108 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨Z1902,(R Z5860 u114 114),Z1902,Z1902⟩,⟨Z2923,Z6688,Z2923,Z2923⟩⟩,⟨⟨Z293,Z4318,Z293,Z293⟩,⟨(R Z1127 u94 94),(R Z5301 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,Z6076,Z2071,Z2071⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6923,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4904 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1392 u92 92),(R Z5420 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2313,Z6268,Z2313,Z2313⟩,⟨Z3505,(R (R Z7488 u52 52) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z5008 u117 117),Z683,Z683⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5574 u93 93) u114 114),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2632,Z6472,Z2632,Z2632⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4158 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5170 u84 84),Z971,Z971⟩,⟨Z1952,Z5950,Z1952,Z1952⟩,⟨(R u121 Z2950 121),Z6732,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4364,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R Z5329 u93 93),Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z6120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R Z7053 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z519 u43 43),Z4926,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1449,Z5440,Z1449,Z1449⟩,⟨(R u126 Z2388 126),(R Z6320 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,(R Z7616 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),(R Z5060 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5615,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,Z6520,Z2697,Z2697⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4190,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5195,Z1038,Z1038⟩,⟨(R u7 Z1987 7),Z6000,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6816 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4428,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5350,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2217 107),Z6172,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3382,(R (R Z7200 u52 52) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4947,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u62 Z1515 62),(R Z5496 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2454,Z6370,Z2454,Z2454⟩,⟨Z3620,(R Z7725 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5082 u84 84) u114 114),Z811,Z811⟩,⟨(R Z1791 u43 43),(R Z5647 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2825,Z6604,Z2825,Z2825⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R (R Z5109 u84 84) u93 93) u114 114),Z882,Z882⟩,⟨Z1874,(R Z5832 u117 117),Z1874,Z1874⟩,⟨Z2878,Z6654,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4290 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u54 54),(R Z5241 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u36 Z2035 36),(R Z6044 u80 80),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6894,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1346 28),Z5400,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 Z2269 107),Z6232,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3458,(R Z7375 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z651 u93 93),(R Z4977 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5540 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6428,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R Z7838 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5142 u84 84) u114 114),Z935,Z935⟩,⟨(R Z1921 u117 117),Z5874,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2929 u128 128),Z6700,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z297,Z4328,Z297,Z297⟩,⟨(R u7 Z1137 7),(R Z5313 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),Z6084,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 Z3231 63),(R Z6937 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4908 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1398 28),(R (R Z5425 u93 93) u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2334,Z6284,Z2334,Z2334⟩,⟨Z3519,(R Z7510 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R Z703 u94 94),(R Z5032 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5579 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6484,Z2642,Z2642⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4166 u84 84) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R Z5175 u84 84),Z976,Z976⟩,⟨Z1962,Z5964,Z1962,Z1962⟩,⟨(R u121 Z2954 121),(R Z6762 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4380 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1206,(R Z5335 u93 93),Z1206,Z1206⟩,⟨Z2151,Z6136,Z2151,Z2151⟩,⟨Z3335,Z7064,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z525 76),(R Z4931 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1459,Z5462,Z1459,Z1459⟩,⟨(R u126 Z2394 126),(R Z6332 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3585,(R Z7632 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5067 u84 84) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1723 36),(R Z5628 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6532,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4201,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5204 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z6010,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6861 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4444,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),Z5370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2223 107),Z6180,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3388,Z7257,Z3388,Z3388⟩⟩,⟨⟨Z603,(R Z4952 u93 93),Z603,Z603⟩,⟨(R u62 Z1520 62),Z5501,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2472,Z6380,Z2472,Z2472⟩,⟨Z3647,(R Z7806 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),(R Z5086 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1814 u100 100),Z5715,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,Z6614,Z2829,Z2829⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4056,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R (R Z5113 u84 84) u93 93),Z895,Z895⟩,⟨Z1885,(R Z5847 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6668 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z268,(R Z4300 u117 117),Z268,Z268⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨Z2044,Z6052,Z2044,Z2044⟩,⟨(R (R Z3123 u92 92) u128 128),Z6898,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z440,(R Z4686 u114 114),Z440,Z440⟩,⟨Z1352,(R Z5406 u114 114),Z1352,Z1352⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6244,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3472,(R (R Z7442 u52 52) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z655,Z4984,Z655,Z655⟩,⟨(R u28 Z1611 28),(R (R Z5560 u93 93) u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6440,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3733,(R Z7848 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4128 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R Z5151 u84 84) u114 114),Z942,Z942⟩,⟨Z1925,(R Z5894 u80 80),Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R Z6710 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4340,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5319,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z6096 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6969 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z485,(R Z4914 u84 84),Z485,Z485⟩,⟨(R u28 Z1405 28),(R Z5429 u93 93),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2345,(R Z6294 u80 80),Z2345,Z2345⟩,⟨Z3527,(R Z7559 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z710 7),(R Z5045 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z5601,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2649,Z6497,Z2649,Z2649⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4173 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z984 28),(R (R Z5181 u84 84) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1973,(R Z5972 u80 80),Z1973,Z1973⟩,⟨(R u121 Z2958 121),(R (R Z6791 u52 52) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4396 u93 93),Z334,Z334⟩,⟨Z1224,Z5341,Z1224,Z1224⟩,⟨(R Z2162 u46 46),Z6144,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,(R (R Z7080 u52 52) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z574 76),Z4937,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1470 u61 61),Z5470,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2415 63),(R (R Z6344 u52 52) u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3593,Z7674,Z3593,Z3593⟩⟩,⟨⟨Z762,(R Z5071 u84 84),Z762,Z762⟩,⟨Z1743,(R Z5634 u117 117),Z1743,Z1743⟩,⟨Z2738,Z6580,Z2738,Z2738⟩,Z3828⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4232 u114 114),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5212,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2010 71),Z6020,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z6879 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4464,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨(R u107 Z2235 107),Z6192,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3422,(R Z7290 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z615,Z4958,Z615,Z615⟩,⟨Z1556,(R Z5511 u93 93),Z1556,Z1556⟩,⟨Z2482,Z6390,Z2482,Z2482⟩,⟨Z3654,(R Z7815 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z845 65),(R Z5092 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1823 36),Z5750,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2836 63),(R Z6622 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5120 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1895,(R Z5854 u114 114),Z1895,Z1895⟩,⟨Z2914,Z6680,Z2914,Z2914⟩⟩,⟨⟨Z289,Z4308,Z289,Z289⟩,⟨Z1121,(R Z5288 u117 117),Z1121,Z1121⟩,⟨Z2058,Z6068,Z2058,Z2058⟩,⟨(R u126 Z3198 126),(R Z6915 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z459,(R Z4715 u117 117),Z459,Z459⟩,⟨(R Z1388 u92 92),(R Z5412 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2287 76),Z6257,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3498,(R Z7467 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z675 u46 46),Z4988,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1623 28),(R Z5564 u93 93),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2613,Z6460,Z2613,Z2613⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4139 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5165 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5918,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z6716 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4347 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5323 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6108,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7014 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4919 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5436,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u126 Z2380 126),(R Z6304 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z7597,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),Z5054,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5611 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,Z6512,Z2660,Z2660⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R (R Z5188 u84 84) u117 117),Z1025,Z1025⟩,⟨Z1977,Z5984,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z6804 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4408 u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5346 u114 114),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2185,Z6160,Z2185,Z2185⟩,⟨Z3373,(R Z7143 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4942,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u62 Z1507 62),Z5485,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u107 Z2434 107),Z6356,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3610,(R Z7703 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R Z781 u12 12),(R Z5077 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5641 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z2812 126),(R Z6596 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3833⟩⟩,⟨⟨⟨Z194,Z4256,Z194,Z194⟩,⟨Z1079,(R Z5222 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6028,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),Z5390,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u107 Z2239 107),Z6206,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3428,(R Z7298 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z623,(R Z4966 u93 93),Z623,Z623⟩,⟨(R u63 Z1566 63),(R Z5516 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6398,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3665,Z7820,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5098 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1831 36),(R Z5777 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2842 63),Z6632,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R (R Z5105 u84 84) u93 93),Z875,Z875⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5826 u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6646 u52 52),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4284,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u54 54),Z5236,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2024,Z6038,Z2024,Z2024⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6890,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4632,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),(R Z5397 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2254,Z6224,Z2254,Z2254⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩,⟨⟨Z647,(R (R Z4973 u93 93) u114 114),Z647,Z647⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5537 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,(R Z7832 u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R Z5138 u84 84),Z919,Z919⟩,⟨Z1908,(R Z5864 u117 117),Z1908,Z1908⟩,⟨(R Z2925 u128 128),Z6692,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z294,Z4319,Z294,Z294⟩,⟨(R Z1128 u94 94),Z5305,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z6080,Z2072,Z2072⟩,⟨(R u63 Z3228 63),Z6928,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z476,(R Z4905 u84 84),Z476,Z476⟩,⟨Z1393,(R Z5421 u93 93),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6272,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,Z7490,Z3506,Z3506⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5010,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5575 u93 93) u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2634 u52 52),Z6474,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4160 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z972 28),(R (R Z5172 u84 84) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,Z5956,Z1954,Z1954⟩,⟨(R u121 Z2951 121),(R Z6733 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4369 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1200,(R Z5330 u93 93),Z1200,Z1200⟩,⟨(R u121 Z2128 121),Z6124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7054,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z520 76),Z4927,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1450,Z5441,Z1450,Z1450⟩,⟨(R u126 Z2390 126),(R Z6324 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3581,(R Z7621 u52 52),Z3581,Z3581⟩⟩,⟨⟨(R u71 Z742 71),(R Z5063 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6524,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4192,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z5198,Z1041,Z1041⟩,⟨(R u7 Z1990 7),Z6002,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6827 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4432,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5366,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2220 107),(R Z6174 u80 80),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3384,(R Z7213 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4948 u117 117),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u62 Z1516 62),(R Z5497 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2459,Z6372,Z2459,Z2459⟩,⟨Z3642,Z7726,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z5083 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1802 107),(R Z5648 u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2826,Z6606,Z2826,Z2826⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3914,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z884,(R (R Z5110 u84 84) u93 93),Z884,Z884⟩,⟨Z1876,(R Z5833 u117 117),Z1876,Z1876⟩,⟨Z2888,Z6656,Z2888,Z2888⟩⟩,⟨⟨Z247,(R Z4291 u114 114),Z247,Z247⟩,⟨Z1103,(R Z5243 u117 117),Z1103,Z1103⟩,⟨Z2038,Z6046,Z2038,Z2038⟩,⟨(R (R Z3119 u92 92) u128 128),Z6895,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1347 28),Z5401,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u107 Z2271 107),(R Z6234 u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3469,Z7384,Z3469,Z3469⟩⟩,⟨⟨Z652,Z4980,Z652,Z652⟩,⟨Z1606,(R Z5548 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6430,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,(R Z7840 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4123 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z5145 u84 84),Z938,Z938⟩,⟨(R Z1922 u117 117),Z5878,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2930 u128 128),(R Z6702 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z298,Z4330,Z298,Z298⟩,⟨(R u7 Z1139 7),Z5314,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u100 100),Z6089,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6944 u52 52) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4910 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1399 28),(R Z5426 u93 93),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2336,(R Z6286 u52 52),Z2336,Z2336⟩,⟨Z3521,(R Z7520 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5034,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5581 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,(R Z6486 u52 52),Z2645,Z2645⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4167 u84 84) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),(R Z5176 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1963,Z5966,Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z6764 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4390 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1207,(R (R Z5336 u93 93) u117 117),Z1207,Z1207⟩,⟨(R Z2157 u46 46),Z6138,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,(R Z7068 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4933 u117 117),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1461,Z5465,Z1461,Z1461⟩,⟨Z2396,(R Z6334 u80 80),Z2396,Z2396⟩,⟨Z3586,(R Z7641 u52 52),Z3586,Z3586⟩⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1724 36),Z5629,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z6570,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4221,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5206,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6012,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6867 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4456 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2224 107),Z6184,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3390,Z7258,Z3390,Z3390⟩⟩,⟨⟨Z605,Z4953,Z605,Z605⟩,⟨Z1553,(R Z5504 u117 117),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z6382,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,(R Z7810 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5088 u84 84) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1819 36),Z5736,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2830 63),Z6616,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4060,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R Z5116 u84 84),Z907,Z907⟩,⟨Z1888,(R Z5848 u117 117),Z1888,Z1888⟩,⟨Z2908,Z6672,Z2908,Z2908⟩⟩,⟨⟨Z269,Z4304,Z269,Z269⟩,⟨Z1114,Z5270,Z1114,Z1114⟩,⟨(R u36 Z2047 36),Z6056,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6899 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z446,(R Z4687 u114 114),Z446,Z446⟩,⟨Z1358,(R Z5408 u117 117),Z1358,Z1358⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6246,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3473,(R Z7457 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z657,(R Z4985 u114 114),Z657,Z657⟩,⟨(R u28 Z1612 28),(R Z5561 u93 93),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z6444 u52 52),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3735,(R Z7849 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5153 u84 84) u117 117),Z943,Z943⟩,⟨Z1928,Z5898,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z6712 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4342,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5320,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6098,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨Z491,(R (R Z4915 u84 84) u114 114),Z491,Z491⟩,⟨(R u28 Z1407 28),Z5432,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2346,(R Z6296 u80 80),Z2346,Z2346⟩,⟨Z3531,Z7560,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),(R Z5047 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5602 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6500,Z2655,Z2655⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4176 u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),(R Z5184 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1974,Z5976,Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z6793,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4404 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,Z5342,Z1228,Z1228⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨Z3355,(R Z7093 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z576 76),(R Z4938 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1471 u61 61),Z5471,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2423 u43 43),(R Z6348 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3594,(R Z7683 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z774,(R Z5073 u84 84),Z774,Z774⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6584,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4246,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1076,(R Z5216 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z6022 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6881 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨(R u28 Z1290 28),(R Z5378 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u107 Z2236 107),Z6200,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3424,(R Z7292 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z618,Z4961,Z618,Z618⟩,⟨(R u63 Z1557 63),(R Z5513 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2485,Z6392,Z2485,Z2485⟩,⟨Z3656,Z7816,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R Z5094 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1825 36),(R Z5768 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2837,(R Z6624 u52 52),Z2837,Z2837⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5121 u84 84) u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1897,(R Z5855 u114 114),Z1897,Z1897⟩,⟨Z2916,(R Z6682 u52 52),Z2916,Z2916⟩⟩,⟨⟨Z290,(R Z4313 u93 93),Z290,Z290⟩,⟨(R Z1123 u94 94),(R Z5292 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,Z6070,Z2059,Z2059⟩,⟨(R u126 Z3204 126),(R Z6917 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4716 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1389 u92 92),(R Z5413 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨Z3500,(R (R Z7481 u52 52) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z676 u46 46),Z4989,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1630 u64 64),(R (R Z5568 u93 93) u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2626,Z6462,Z2626,Z2626⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R Z5166 u84 84) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5926,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6718,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4354 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1187,Z5324,Z1187,Z1187⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6110 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,(R Z7029 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R (R Z516 u12 12) u43 43),Z4921,(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5437 u114 114),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u126 Z2382 126),(R Z6308 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z5057 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5612,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6514,Z2661,Z2661⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4183 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R Z5190 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1981 7),Z5988,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6807,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4414 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5347,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2186,(R Z6162 u52 52),Z2186,Z2186⟩,⟨Z3375,(R Z7165 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4944,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u62 Z1509 62),Z5486,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2438 107),Z6358,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3611,(R Z7710 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z782,(R Z5078 u84 84),Z782,Z782⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5643 u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z2813 126),Z6598,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4260 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1081,(R Z5227 u93 93),Z1081,Z1081⟩,⟨(R u71 Z2019 71),Z6029,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6886 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4582,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1313,(R Z5391 u114 114),Z1313,Z1313⟩,⟨(R u107 Z2240 107),Z6208,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3430,(R Z7301 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z625,(R Z4968 u93 93),Z625,Z625⟩,⟨(R u63 Z1568 63),(R (R Z5517 u93 93) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6400,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3666,(R Z7821 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z854 65),(R Z5099 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1833 36),(R Z5784 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2848,Z6634,Z2848,Z2848⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42200 ok42200)
