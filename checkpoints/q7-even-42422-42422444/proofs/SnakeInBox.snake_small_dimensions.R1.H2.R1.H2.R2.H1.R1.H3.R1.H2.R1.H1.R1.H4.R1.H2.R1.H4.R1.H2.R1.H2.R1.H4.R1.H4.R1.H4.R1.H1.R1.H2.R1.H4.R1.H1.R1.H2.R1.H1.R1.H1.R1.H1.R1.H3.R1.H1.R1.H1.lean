import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136349643374616) (lf 155653) (lf 155653)) (node (lf 161635054764071) (lf 8412679166894570913844) (lf 161635054764071) (lf 161635054764071)) (node (lf 1695823) (lf 122054917750792) (lf 1695823) (lf 1695823)) (lf 132507192074417)) (node (node (lf 1695889) (lf 8043591149838238384156) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 8855464078357723643962) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 6272640665065582018582) (lf 122610110881991) (lf 122610110881991)) (lf 2105595)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 9150666050922397696102) (lf 4228341791) (lf 4228341791)) (lf 193519952724000) (lf 3162411)) (node (node (lf 18143888187405) (lf 126455380754476) (lf 18143888187405) (lf 18143888187405)) (node (lf 15637995717) (lf 1130507971080994852) (lf 15637995717) (lf 15637995717)) (lf 16712016103) (lf 3408225))) (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 8855491096656953032756) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 6493920523659648335884) (lf 16040845519) (lf 16040845519)) (lf 974931)) (node (node (lf 9731940489) (lf 7822257242551085383708) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 8855419052257054507084) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 1044931877552914464) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 2214797335) (lf 116560715481146) (lf 2214797335) (lf 2214797335)) (node (lf 6644359235) (lf 1130514566540247052) (lf 6644359235) (lf 6644359235)) (lf 57731139018789) (lf 3473717)) (node (node (lf 10671579287) (lf 8855392013067104190508) (lf 10671579287) (lf 10671579287)) (node (lf 15638143113) (lf 1130512369530224682) (lf 15638143113) (lf 15638143113)) (lf 9224444023324234498250) (lf 3391851))) (node (node (node (lf 1188963496839159812) (lf 8486529178191163850776) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 24741897609229) (lf 125358553464916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 999889286625263628) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 14161207443) (lf 9150548916650155622428) (lf 14161207443) (lf 14161207443)) (node (lf 3557187605) (lf 8855419056655101018196) (lf 3557187605) (lf 3557187605)) (node (lf 136903762043033) (lf 7674701309857208188966) (lf 136903762043033) (lf 136903762043033)) (lf 3293453)) (node (node (lf 972861642219094152) (lf 136353669906516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289283) (lf 1130493676490096662) (lf 117111747289283) (lf 117111747289283)) (lf 57731273252903) (lf 3260743)) (node (node (lf 6644129827) (lf 9150638997438796218412) (lf 6644129827) (lf 6644129827)) (node (lf 12175328519692063703115) (lf 138003609010238) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1957999) (lf 3375481))) (node (node (node (lf 112710479093893) (lf 131951865233436) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 128658162139236) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 891794094777696276) (lf 46734814781461) (lf 46734814781461)) (lf 16577781975)) (node (node (lf 86321931657349) (lf 1409068) (lf 86321931657349) (lf 86321931657349)) (node (lf 11584825526706189451290) (lf 9150611998930776129622) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1126021967331868874) (lf 8781587036667273412678) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293467)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (node (lf 1468220762757849154) (lf 138003608715290) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 8781695141208057757862) (lf 3375445)) (node (node (lf 99517413499043) (lf 8855274923874838855732) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 1130534362850115672) (lf 44535388921869) (lf 44535388921869)) (lf 1080995317913796814) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 8412490000317058220056) (lf 548883) (lf 548883)) (node (lf 15436406946) (lf 8412697181293080428596) (lf 15436406946) (lf 15436406946)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (lf 132507057856689)) (node (node (lf 113261375897744) (lf 8855247889082935050268) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040452267) (lf 8855491099955487916090) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 747682203089240090) (lf 122609976631495) (lf 122609976631495)) (lf 140754267570412)) (node (node (lf 1252047977422446610) (lf 136351522422836) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105015844126878) (lf 1130514566271811592) (lf 105015844126878) (lf 105015844126878)) (lf 7181492323) (lf 3309867)) (node (node (lf 86321998758028) (lf 8486340038001930223660) (lf 86321998758028) (lf 86321998758028)) (node (lf 14027382921) (lf 1130534359360454692) (lf 14027382921) (lf 14027382921)) (lf 16712081641) (lf 3514795))) (node (node (node (lf 4630814725) (lf 8633995044390051610648) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965261) (lf 7453151215494289850380) (lf 7583965261) (lf 7583965261)) (lf 679987)) (node (node (lf 14026940553) (lf 8486340029205837201436) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 9150611993433217990732) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901719) (lf 122059347279904) (lf 8120901719) (lf 8120901719)) (lf 3482023)) (node (node (lf 5972893719) (lf 128655343566906) (lf 5972893719) (lf 5972893719)) (node (lf 15235326147) (lf 1130534357749841932) (lf 15235326147) (lf 15235326147)) (lf 1603338648727093284) (lf 3440955)) (node (node (lf 14966579351) (lf 8412697176895033917484) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874094915720) (lf 138003608846378) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 9224444022773874507946) (lf 3162479))) (node (node (node (lf 10268844169) (lf 8855491081263790243864) (lf 10268844169) (lf 10268844169)) (node (lf 11068316686594672508964) (lf 136353669906516) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5704933395) (lf 7674593209172499939340) (lf 5704933395) (lf 5704933395)) (lf 2040053)) (node (node (lf 1220629) (lf 9150566931048665137180) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 8855464092651374805076) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711884953) (lf 8560226090190170095654) (lf 16711884953) (lf 16711884953)) (lf 3260687)) (node (node (lf 50029859676187) (lf 125358956118106) (lf 50029859676187) (lf 50029859676187)) (node (lf 15369609413) (lf 1130507970141470742) (lf 15369609413) (lf 15369609413)) (lf 108203214782563847118798886) (lf 3195211)) (node (node (lf 15235063971) (lf 117659824472116) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1130534361507938372) (lf 120410282221763) (lf 120410282221763)) (lf 7584210991) (lf 3473785))) (node (node (node (lf 918820095555379332) (lf 6862963500321660567580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 7674755343157132083220) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121032793)) (node (node (lf 117108257235077) (lf 117659287601196) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078634) (lf 8855464095949909688410) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245099727) (lf 8781695125257353756746) (lf 122610245099727) (lf 122610245099727)) (lf 3211553)) (node (node (lf 120407194820755) (lf 7896017206044386557996) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027736550504854511682) (lf 138000118136864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1908841) (lf 3490133)) (node (node (lf 125906229502117) (lf 8412634130898297126964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495239061920104460) (lf 630578716770140168) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1080995317645164718) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 8855247886883911794712) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 9150566944242804670516) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 8781541966586139164680) (lf 14027448519) (lf 14027448519)) (lf 141303419117745)) (node (node (lf 3288473613) (lf 116558702215196) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8486457149184428113996) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 7674593216869081333786) (lf 135804653068439) (lf 135804653068439)) (lf 25636552766)) (node (node (lf 963857191877664914) (lf 1753174) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2097342) (lf 1130484879725854732) (lf 2097342) (lf 2097342)) (lf 15369789603) (lf 3178801)) (node (node (lf 10537304204) (lf 8043699245025388494892) (lf 10537304204) (lf 10537304204)) (node (lf 15638077637) (lf 1130512369261789222) (lf 15638077637) (lf 15638077637)) (lf 1630363545429098570) (lf 3457381))) (node (node (node (lf 10000375941) (lf 9150539907251877609496) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064430763) (lf 117661435084876) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448525) (lf 8559955859918876213260) (lf 14027448525) (lf 14027448525)) (lf 2007251)) (node (node (lf 1543675923) (lf 8633995046589074866204) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9150639015030982262860) (lf 3959857203) (lf 3959857203)) (node (lf 5973385241) (lf 7231889378995314442276) (lf 5973385241) (lf 5973385241)) (lf 3227913)) (node (node (lf 2214797321) (lf 128656551526476) (lf 2214797321) (lf 2214797321)) (node (lf 8338874188302428700867) (lf 1130507970007253012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9003074085041039229124) (lf 3244351)) (node (node (lf 2214830105) (lf 9150566939844758159404) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 1130514568956166192) (lf 50033081294923) (lf 50033081294923)) (lf 15906726061) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 98966515908636) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 128657222615126) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 7674611223571009454092) (lf 14295916739) (lf 14295916739)) (lf 2023543)) (node (node (lf 46732801155093) (lf 9150611967044938924060) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566751380) (lf 9150621005030519259220) (lf 134152566751380) (lf 134152566751380)) (node (lf 190221619183690) (lf 7969930285327948841008) (lf 190221619183690) (lf 190221619183690)) (lf 3211543)) (node (node (lf 50031738740763) (lf 136354072559706) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369543813) (lf 138003608682518) (lf 15369543813) (lf 15369543813)) (lf 135805324288199) (lf 3440973)) (node (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 1130534361642156102) (lf 129207314768067) (lf 129207314768067)) (lf 110620845065368920025317422) (lf 3375485))) (node (node (node (lf 253969) (lf 8412490002516081475612) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 8633995063081749282874) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1071978767037874196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315284712)) (node (node (lf 117110136348821) (lf 128654404042796) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227823600260169882) (lf 9150621008329054142554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610177982622) (lf 1044957173837004888) (lf 122610177982622) (lf 122610177982622)) (lf 3195173)) (node (node (lf 981871590655615122) (lf 8633886968994110799916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14430101703) (lf 138001997414432) (lf 14430101703) (lf 14430101703)) (lf 66528037642341) (lf 3490135)) (node (node (lf 1026919682631049378) (lf 9150503893848021368884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724082829) (lf 7969660047360073564168) (lf 114912724082829) (lf 114912724082829)) (lf 62129856913457) (lf 98966247473176)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (node (lf 10994736881380318601250) (lf 9150611980239078457396) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14966972619) (lf 666609712812425228) (lf 14966972619) (lf 14966972619)) (lf 9445818464107209818288)) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 8043744298613848326220) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 936839987327189024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105585)) (node (node (lf 1253401) (lf 1917034) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1130494775330652172) (lf 4765294659) (lf 4765294659)) (lf 15772442819) (lf 3309873)) (node (node (lf 4228128799) (lf 9150503889449974857772) (lf 4228128799) (lf 4228128799)) (node (lf 15637979273) (lf 138003608813606) (lf 15637979273) (lf 15637979273)) (lf 131407411962059) (lf 3178857))) (node (node (node (lf 13221666949) (lf 8412697165899917639704) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 128656551526476) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 747674506507845644) (lf 14027432081) (lf 14027432081)) (lf 2023635)) (node (node (lf 12013707411) (lf 8634031075386093895708) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8634040113371674230868) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043093) (lf 8781532974780047196196) (lf 136903762043093) (lf 136903762043093)) (lf 3178765)) (node (node (lf 84122774184073) (lf 119860995244116) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940561512599404548) (lf 138003608666132) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003074085041038983332) (lf 3195205)) (node (node (lf 2617548835) (lf 8634112148975479734316) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1130534360165761072) (lf 58829979639883) (lf 58829979639883)) (lf 15906676941) (lf 3482023))) (node (node (node (lf 112709673787525) (lf 116558702215196) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 126458467762266) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 675621310113693716) (lf 14430134419) (lf 14430134419)) (lf 974951)) (node (node (lf 117108257235091) (lf 8855491083462813499420) (lf 117108257235091) (lf 117108257235091)) (node (lf 20938391576) (lf 8486484176279750525014) (lf 20938391576) (lf 20938391576)) (node (lf 122610245066955) (lf 999917877686108228) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 10404369013426501156891) (lf 128658296356966) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 125908377182341) (lf 1130494776270176282) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941383) (lf 3178833)) (node (node (lf 55528894275619) (lf 8043618184630142189620) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053962173263995074) (lf 1130534361910591562) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 132507192058063) (lf 3473789))) (node (node (node (lf 647215) (lf 98966515908636) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 9150548933142830039098) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 972859988789952534) (lf 48934106488855) (lf 48934106488855)) (lf 2056427)) (node (node (lf 7822230220957885309074) (lf 112162266251316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074925) (lf 9150621013826612281444) (lf 4094074925) (lf 4094074925)) (lf 5973352481) (lf 3227943)) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 138004682096672) (lf 127008023109831) (lf 127008023109831)) (lf 136904835916005) (lf 3473755)) (node (node (lf 1026919682631049348) (lf 8486457135990288580660) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 936861435992506508) (lf 999881589775319048) (lf 936861435992506508) (lf 936861435992506508)) (lf 1657386792662138928) (lf 117657945423896))))) (node (node (node (node (node (lf 286725) (lf 94568200896536) (lf 286725) (lf 286725)) (node (lf 1324114368627269666) (lf 8634040095779488186420) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5436465227) (lf 1044909887320227848) (lf 5436465227) (lf 5436465227)) (lf 141303419363537)) (node (node (lf 1433759) (lf 8412526031313100505116) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 9150611983537613340730) (lf 16040468655) (lf 16040468655)) (node (lf 135804653084887) (lf 7674593214670058078230) (lf 135804653084887) (lf 135804653084887)) (lf 2056429)) (node (node (lf 1252017190694215698) (lf 126455917625396) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1432179320012783646) (lf 9150666053121420951658) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1859683) (lf 3195179)) (node (node (lf 10478020865789331144716) (lf 128654404042796) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13356277897) (lf 1130512369127571492) (lf 13356277897) (lf 13356277897)) (lf 136905372803301) (lf 3440993))) (node (node (node (lf 4630585349) (lf 7896125281440327368728) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 9150639001836842729524) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 7010429357724455305228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974899)) (node (node (lf 11879456909) (lf 7896044218846057807900) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 9150566957436944203852) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 1071953475719790624) (lf 5973401685) (lf 5973401685)) (lf 3293443)) (node (node (lf 48930482233367) (lf 117660227125306) (lf 48930482233367) (lf 48930482233367)) (node (lf 13356277955) (lf 1130517865075179532) (lf 13356277955) (lf 13356277955)) (lf 1603338648727339076) (lf 3522869)) (node (node (lf 12819095707) (lf 9150539918246993887276) (lf 12819095707) (lf 12819095707)) (node (lf 1044953874766020804) (lf 1130514568553513002) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 9224444023324234498218) (lf 3441003))) (node (node (node (lf 145136608681988) (lf 8634103130781108699160) (lf 145136608681988) (lf 145136608681988)) (node (lf 33538124898317) (lf 126458065109076) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 8560027917512914272268) (lf 5839167571) (lf 5839167571)) (lf 1859763)) (node (node (lf 12013756563) (lf 8412697168098940895260) (lf 12013756563) (lf 12013756563)) (node (lf 4094074917) (lf 9150566961834990714964) (lf 4094074917) (lf 4094074917)) (node (lf 16711885013) (lf 7453376409769309945894) (lf 16711885013) (lf 16711885013)) (lf 3162383)) (node (node (lf 118757524684936) (lf 119861129461846) (lf 118757524684936) (lf 118757524684936)) (node (lf 125907840311491) (lf 1130494776001740822) (lf 125907840311491) (lf 125907840311491)) (lf 65428391780423) (lf 3293511)) (node (node (lf 11208532131) (lf 9150666019036560490540) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519692063694914) (lf 1130534361105285182) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 62129856929895) (lf 3408249))) (node (node (node (lf 112711552835717) (lf 136349911810076) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 131956697071716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 122055723057172) (lf 48933972254741) (lf 48933972254741)) (lf 136356019618006)) (node (node (lf 99516339658901) (lf 102266124582956) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911276715) (lf 8855491115348650704982) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868826) (lf 1044957172629045318) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490077)) (node (node (lf 102814874558611) (lf 6862999537914772619308) (lf 102814874558611) (lf 102814874558611)) (node (lf 1468229558850871362) (lf 1130534358689366042) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 9076843046387410583718) (lf 3391829)) (node (node (lf 125905692565667) (lf 9150422829054728552500) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 138004280361064) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913796782) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 7896017195049270280216) (lf 548899) (lf 548899)) (node (lf 15436464295) (lf 8486484157588052852788) (lf 15436464295) (lf 15436464295)) (node (lf 7449731147) (lf 8781397851398063046664) (lf 7449731147) (lf 7449731147)) (lf 132507057660081)) (node (node (lf 1187857) (lf 9150395794262824747036) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 9150639005135377612858) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 891797393312579610) (lf 118211661586583) (lf 118211661586583)) (lf 7986864191)) (node (node (lf 118207768879251) (lf 1523770) (lf 118207768879251) (lf 118207768879251)) (node (lf 17248542897) (lf 1130522262853320712) (lf 17248542897) (lf 17248542897)) (lf 15504023779) (lf 3391789)) (node (node (lf 10537353364) (lf 9150422824656682041388) (lf 10537353364) (lf 10537353364)) (node (lf 14564253833) (lf 1130496976098770982) (lf 14564253833) (lf 14564253833)) (lf 1117024664621465828) (lf 3375461))) (node (node (node (lf 9463472261) (lf 9150503878454858579992) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436448785) (lf 7674512144379207122956) (lf 5436448785) (lf 5436448785)) (lf 1666396739890462770)) (node (node (lf 14027202705) (lf 8633913981795782049820) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 8634112166567665778764) (lf 16174686353) (lf 16174686353)) (node (lf 5973401625) (lf 1044949469739221024) (lf 5973401625) (lf 5973401625)) (lf 3514795)) (node (node (lf 2214797333) (lf 131953878499386) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 1130485979774369812) (lf 13624729795) (lf 13624729795)) (lf 125909316706469) (lf 3473723)) (node (node (lf 14966841503) (lf 8486484153190006341676) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874766020744) (lf 1130534359763107882) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 16175177963) (lf 3285391))) (node (node (node (lf 83572548509828) (lf 9150638986443679940632) (lf 83572548509828) (lf 83572548509828)) (node (lf 11068316686594672508940) (lf 119861129461846) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6107619411) (lf 8560036924712169029644) (lf 6107619411) (lf 6107619411)) (lf 2007269)) (node (node (lf 46732801122323) (lf 8486529180390187106332) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363464594523139899412) (lf 9150611997831264501844) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1117012018962530456) (lf 8781587019075087368230) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3293455)) (node (node (lf 32437539397651) (lf 126458467762266) (lf 32437539397651) (lf 32437539397651)) (node (lf 13758931077) (lf 1130512368188047382) (lf 13758931077) (lf 13758931077)) (lf 128108608643271) (lf 3342667)) (node (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 1130514570432561222) (lf 129206375243971) (lf 129206375243971)) (lf 7449960551) (lf 3506553))) (node (node (node (lf 918828891648401540) (lf 7527046286976412385308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 8560199058696801173524) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1693419988264484952)) (node (node (lf 117110136316053) (lf 119858310889516) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998078618) (lf 9150612001129799385178) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245099679) (lf 8560262142076933308496) (lf 122610245099679) (lf 122610245099679)) (lf 3244321)) (node (node (lf 120409073901723) (lf 8043591158634331406380) (lf 120409073901723) (lf 120409073901723)) (node (lf 13893165251) (lf 138000520839200) (lf 13893165251) (lf 13893165251)) (lf 62129454243941) (lf 3539285)) (node (node (lf 125905692565637) (lf 8486421107193269551156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 6124949611188743929864) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1076488969238724782) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 9150395792063801491480) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833058) (lf 8486529193584326639668) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14966989007) (lf 8560262102494514708488) (lf 14966989007) (lf 14966989007)) (lf 9445818464107210014928)) (node (node (lf 5435957261) (lf 117658213859356) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 8634031101774372962380) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 7010528444612839030810) (lf 135804116066455) (lf 135804116066455)) (lf 25636487230)) (node (node (lf 117657945956498) (lf 1785946) (lf 117657945956498) (lf 117657945956498)) (node (lf 17181425840) (lf 1130485979237498892) (lf 17181425840) (lf 17181425840)) (lf 15772475619) (lf 3211569)) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 14027366537) (lf 1130514568285077542) (lf 14027366537) (lf 14027366537)) (lf 1630363545429098538) (lf 3506533))) (node (node (node (lf 11074117765) (lf 8412679151501408124952) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 119860458373196) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132505178595533) (lf 8781316788803793485836) (lf 132505178595533) (lf 132505178595533)) (lf 2007219)) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 9150666036628746534988) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 7305793448880598712356) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 48930482233353) (lf 131955086458956) (lf 48930482233353) (lf 48930482233353)) (node (lf 1613893) (lf 1130512368053829652) (lf 1613893) (lf 1613893)) (lf 9003074085041039229092) (lf 3309887)) (node (node (lf 2214830097) (lf 8486529189186280128556) (lf 2214830097) (lf 2214830097)) (node (lf 58829174317131) (lf 1130517867491098672) (lf 58829174317131) (lf 58829174317131)) (lf 16175177957) (lf 3408241))) (node (node (node (lf 9887652997286160605188) (lf 1277980) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318390292621) (lf 131955757547606) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 8560181039900245147660) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 46732801187861) (lf 8634112140179386712092) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 8855491114249139077204) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 190221619183642) (lf 8560262124484747264048) (lf 190221619183642) (lf 190221619183642)) (lf 3227927)) (node (node (lf 50031738707987) (lf 126459138850916) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377247941) (lf 1130534358420930582) (lf 125908377247941) (lf 125908377247941)) (lf 135805324288167) (lf 3457357)) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300482) (lf 1130517869235929162) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507192090855) (lf 3391869))) (node (node (node (lf 385041) (lf 8486276978811053899804) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 8412670162993851039802) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 8781695095570539806740) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315284696)) (node (node (lf 117110136283269) (lf 131952938975276) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124085) (lf 8855491117547673960538) (lf 4094124085) (lf 4094124085)) (node (lf 122610177917086) (lf 8781695132953935151192) (lf 122610177917086) (lf 122610177917086)) (lf 3227941)) (node (node (lf 981886983952629915) (lf 9150395803058917769260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15503843527) (lf 138002265882656) (lf 15503843527) (lf 15503843527)) (lf 1621357445551800420) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 7896161325630509187124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 675614713043927048) (lf 112713566560397) (lf 112713566560397)) (lf 62129856716849) (lf 1245208)))) (node (node (node (node (lf 106663500726404) (lf 126454038577176) (lf 106663500726404) (lf 106663500726404)) (node (lf 96218878664867) (lf 8634112153373526245428) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 6051198665889813790732) (lf 16040714443) (lf 16040714443)) (lf 9445818464106941382832)) (node (node (lf 3288604689) (lf 128653330300956) (lf 3288604689) (lf 3288604689)) (node (lf 1369155862660497424) (lf 8486466156383682871372) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076770979996205891734) (lf 1044926379994693664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075)) (node (node (lf 18143619768341) (lf 1966192) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 1130496974353940492) (lf 5033730115) (lf 5033730115)) (lf 15772442787) (lf 3326257)) (node (node (lf 2080595991) (lf 8043735273822407524396) (lf 2080595991) (lf 2080595991)) (node (lf 15638143185) (lf 1130534359494672422) (lf 15638143185) (lf 15638143185)) (lf 131407411962027) (lf 3228009))) (node (node (node (lf 13221798021) (lf 8486484142194890063896) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 136353133035596) (lf 33538393350187) (lf 33538393350187)) (node (lf 132505178579089) (lf 891789696731185164) (lf 132505178579089) (lf 132505178579089)) (lf 2023603)) (node (node (lf 14161191059) (lf 8855392004271011168284) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8855401042256591503444) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 999910178957115428) (lf 119311441764505) (lf 119311441764505)) (lf 3195149)) (node (node (lf 119307280507017) (lf 126458065109076) (lf 119307280507017) (lf 119307280507017)) (node (lf 13758931139) (lf 1130534358286712852) (lf 13758931139) (lf 13758931139)) (lf 1892455) (lf 3162439)) (node (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1130512370872401982) (lf 58829979607107) (lf 58829979607107)) (lf 15906676909) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 128657491050586) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 6125012668180596998164) (lf 14698569923) (lf 14698569923)) (lf 974935)) (node (node (lf 99516339626131) (lf 9150638988642703196188) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 8634058128869695373398) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8560199086184591867974) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 10404369013426501148690) (lf 131956831289446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8412670172895966150788) (lf 1130496975293464602) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143297191) (lf 3211601)) (node (node (lf 55528894341157) (lf 8412553066105004310580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398212802) (lf 138003609157712) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507192058031) (lf 3506557))) (node (node (node (lf 1216014783430770704) (lf 6862999529118679597084) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 7449600047) (lf 8486484160886587736122) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557713788998) (lf 122055857274902) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056411)) (node (node (lf 7822230218758660702340) (lf 116560312827956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074909) (lf 9150639028225121796196) (lf 4094074909) (lf 4094074909)) (lf 23623041104) (lf 3260711)) (node (node (lf 18143888236557) (lf 117659287601196) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035945575865442498) (lf 1130494776941264932) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 15638257893) (lf 3490139)) (node (node (lf 161631296610338) (lf 8634031088580233429044) (lf 161631296610338) (lf 161631296610338)) (node (lf 1062963875027697804) (lf 8559964864919107715080) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1657386792661942320) (lf 119856968712216))))) (node (node (node (node (node (lf 548869) (lf 7527046284777389129752) (lf 548869) (lf 548869)) (node (lf 11678310562) (lf 8855401024664405458996) (lf 11678310562) (lf 11678310562)) (node (lf 5436465223) (lf 1071931485487104008) (lf 5436465223) (lf 5436465223)) (lf 141303419363505)) (node (node (lf 1695903) (lf 8486313007608072929308) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 8634112156672061128762) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881943) (lf 7674611229068567592982) (lf 122610110881943) (lf 122610110881943)) (lf 2105589)) (node (node (lf 10256777031044749778962) (lf 128654940913716) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819325103) (lf 1130485978969063432) (lf 12819325103) (lf 12819325103)) (lf 6913040483) (lf 3244331)) (node (node (lf 10478020867438799912972) (lf 131952938975276) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14564335815) (lf 1130514568150859812) (lf 14564335815) (lf 14564335815)) (lf 16175145189) (lf 3473761))) (node (node (node (lf 1409392645) (lf 8412634115505134338072) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 9150666023434607001652) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (lf 811091)) (node (node (lf 14026940557) (lf 8043618171436002656284) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 8486529206778466173004) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 122058944577568) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 1677910025) (lf 119859250413626) (lf 1677910025) (lf 1677910025)) (node (lf 13624713411) (lf 138003608600588) (lf 13624713411) (lf 13624713411)) (lf 1603338648727339044) (lf 3277113)) (node (node (lf 14966579355) (lf 8043744281021662281772) (lf 14966579355) (lf 14966579355)) (node (lf 972891882010476680) (lf 1130517867088445482) (lf 972891882010476680) (lf 972891882010476680)) (lf 9224444023324234301610) (lf 3457387))) (node (node (node (lf 145137145552900) (lf 9150611964845915668504) (lf 145137145552900) (lf 145137145552900)) (node (lf 33538393350181) (lf 128657088397396) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 6272640659568023879692) (lf 6107603027) (lf 6107603027)) (lf 1728691)) (node (node (lf 14161240211) (lf 8634058096983858167836) (lf 14161240211) (lf 14161240211)) (node (lf 4094074901) (lf 8486529211176512684116) (lf 4094074901) (lf 4094074901)) (node (lf 14564368537) (lf 8560199068592405823526) (lf 14564368537) (lf 14564368537)) (lf 3211535)) (node (node (lf 118757524668552) (lf 131955757547606) (lf 118757524668552) (lf 118757524668552)) (node (lf 125908377182403) (lf 1130496975025029142) (lf 125908377182403) (lf 125908377182403)) (lf 61029808136231) (lf 3342663)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 1130512371275055172) (lf 120410416455883) (lf 120410416455883)) (lf 7584211051) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 6641602571436743295004) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 136354743648356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 7453367392674450538516) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2039929)) (node (node (lf 117108525703317) (lf 112161729380396) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276699) (lf 9150639020528540401750) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331803290) (lf 1071978770393317446) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522845)) (node (node (lf 120407060603027) (lf 7527082324569524437036) (lf 120407060603027) (lf 120407060603027)) (node (lf 1468229559387742274) (lf 137999715434528) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 9076870068535266164902) (lf 3424597)) (node (node (lf 125906229436579) (lf 7822338320538517733428) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 138004683014254) (lf 44535388872717) (lf 44535388872717)) (lf 8855513644349823500462) (lf 3441023)))) (node (node (node (node (lf 1161964990027153412) (lf 8412526029114077249560) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 126455515504802) (lf 8634058110177997701172) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731143) (lf 7010528434717234380808) (lf 7449731143) (lf 7449731143)) (lf 141303419314353)) (node (node (lf 1140957193) (lf 102265050841116) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 7896161338824648720460) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 6272640667264605274138) (lf 135804653068487) (lf 135804653068487)) (lf 25636552814)) (node (node (lf 118208171548823) (lf 1671244) (lf 118208171548823) (lf 118208171548823)) (node (lf 1556656) (lf 138003608567816) (lf 1556656) (lf 1556656)) (lf 15772459235) (lf 3457325)) (node (node (lf 10537353356) (lf 7822338316140471222316) (lf 10537353356) (lf 10537353356)) (node (lf 15637995657) (lf 1130500274633703462) (lf 15637995657) (lf 15637995657)) (lf 1925227) (lf 3391845))) (node (node (node (lf 11074084997) (lf 8412670144302153367576) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654370) (lf 131953878499386) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7583965201) (lf 7969660049559096819724) (lf 7583965201) (lf 7583965201)) (lf 2023669)) (node (node (lf 936845489248239752) (lf 8855274910680699322396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1080961229026328720) (lf 8855473095452583051340) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882073) (lf 1071971067906097184) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 1677893641) (lf 116561923440716) (lf 1677893641) (lf 1677893641)) (node (lf 14161633475) (lf 1130494775867523092) (lf 14161633475) (lf 14161633475)) (lf 128108474179749) (lf 3506491)) (node (node (lf 999903581552459926) (lf 8634058105779951190060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044953874766004360) (lf 1130507971886301232) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 15906726117) (lf 3309935))) (node (node (node (lf 1155085) (lf 9150666008041444212760) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 125358687682646) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430150867) (lf 8781397853597086302220) (lf 14430150867) (lf 14430150867)) (lf 2007253)) (node (node (lf 29139004497941) (lf 8634103132980131954716) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8634112170965712289876) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1044957170481561638) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 50029725442067) (lf 128657491050586) (lf 50029725442067) (lf 50029725442067)) (node (lf 15369674949) (lf 1130514567211335702) (lf 15369674949) (lf 15369674949)) (lf 128108608643239) (lf 3375437)) (node (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 1130517868967493702) (lf 129207314784459) (lf 129207314784459)) (lf 7449960527) (lf 3187075))) (node (node (node (lf 918828892453732493) (lf 7822194192156302082076) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109380) (lf 999913476418306068) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141303956185305)) (node (node (lf 99516339626117) (lf 125355869110316) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 8634112174264247173210) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610177982670) (lf 8781623070961850581072) (lf 122610177982670) (lf 122610177982670)) (lf 3277089)) (node (node (lf 120409073868947) (lf 8412526040109193527340) (lf 120409073868947) (lf 120409073868947)) (node (lf 14430036163) (lf 138001460477984) (lf 14430036163) (lf 14430036163)) (lf 66527500755045) (lf 3359063)) (node (node (lf 125906229436549) (lf 8633995059783214399540) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920055308) (lf 5534689829625983565832) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1974385) (lf 8412417942723020161048)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 8634103146174271488052) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 16040730831) (lf 5534689831825006821388) (lf 16040730831) (lf 16040730831)) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 119857237147676) (lf 2214731785) (lf 2214731785)) (node (lf 1369121227842879504) (lf 8855392030659290234956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798002144061571270) (lf 765703198936973344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249018097)) (node (node (lf 117658348617879) (lf 1867876) (lf 117658348617879) (lf 117658348617879)) (node (lf 2097328) (lf 137998104789004) (lf 2097328) (lf 2097328)) (lf 15504007363) (lf 3244337)) (node (node (lf 2214846491) (lf 8486421102795223040044) (lf 2214846491) (lf 2214846491)) (node (lf 15638143173) (lf 1130517866820010022) (lf 15638143173) (lf 15638143173)) (lf 1630363545428901930) (lf 3424615))) (node (node (node (lf 13221601413) (lf 8486466127796380549144) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 125358016593996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16174948559) (lf 6125012663782550487052) (lf 16174948559) (lf 16174948559)) (lf 2056439)) (node (node (lf 10134659219) (lf 8043735265026314502172) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8043744303011894837332) (lf 12148170915) (lf 12148170915)) (node (lf 8120901657) (lf 7674728330355460833316) (lf 8120901657) (lf 8120901657)) (lf 3293449)) (node (node (lf 5972959257) (lf 136353133035596) (lf 5972959257) (lf 5972959257)) (node (lf 55531042086981) (lf 1130514567077117972) (lf 55531042086981) (lf 55531042086981)) (lf 9003056068993060733092) (lf 3350935)) (node (node (lf 10625473221738958618640) (lf 8634103141776224976940) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 50032947060803) (lf 1130522265537675312) (lf 50032947060803) (lf 50032947060803)) (lf 16175177933) (lf 3441009))) (node (node (node (lf 9887797112474236461060) (lf 102265050841116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 95119232770189) (lf 136353804124246) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 8781541968785162420236) (lf 14698602707) (lf 14698602707)) (lf 8121147495)) (node (node (lf 86321931657363) (lf 8855473069064303984668) (lf 86321931657363) (lf 86321931657363)) (node (lf 134152566636692) (lf 9150639019429028773972) (lf 134152566636692) (lf 134152566636692)) (node (lf 190221619118106) (lf 8781623053369664536624) (lf 190221619118106) (lf 190221619118106)) (lf 3277079)) (node (node (lf 10404224882845128286226) (lf 131956697071716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 117111747289221) (lf 137999044313114) (lf 117111747289221) (lf 117111747289221)) (lf 128108608413863) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576194228418) (lf 1130522267282505802) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132507192090831) (lf 3416479))) (node (node (node (lf 647185) (lf 8633850931400998748188) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 8634031091878768312378) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070629994644) (lf 747680004065984534) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1121531563521933528)) (node (node (lf 6641530511650192507012) (lf 1474612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124077) (lf 9150639022727563657306) (lf 4094124077) (lf 4094124077)) (node (lf 122609909481630) (lf 1071984269562069096) (lf 122609909481630) (lf 122609909481630)) (lf 3162407)) (node (node (lf 981886983952621714) (lf 102266124582956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15503909063) (lf 138002668584992) (lf 15503909063) (lf 15503909063)) (lf 1621361844068098150) (lf 3391835)) (node (node (lf 1026919682161262724) (lf 8043735278220454035508) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724033677) (lf 6124994647185017716744) (lf 114912724033677) (lf 114912724033677)) (lf 62129454063665) (lf 112160387203096)))) (node (node (node (node (lf 1089541) (lf 128653061865496) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 8855473082258443518004) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 6124985642184786214924) (lf 14966972615) (lf 14966972615)) (lf 9445818463007429755056)) (node (node (lf 5436088337) (lf 131951865233436) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660481040) (lf 8486484170782192386124) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076798002144061472918) (lf 855777391849848864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 1677910037) (lf 2031736) (lf 1677910037) (lf 1677910037)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (lf 1876069) (lf 3391797)) (node (node (lf 4228112411) (lf 8486457131592242069548) (lf 4228112411) (lf 4228112411)) (node (lf 14564335753) (lf 1130500274902138922) (lf 14564335753) (lf 14564335753)) (lf 131407411765419) (lf 3309929))) (node (node (node (lf 1122313) (lf 8634058094784834912280) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 117661971955796) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 936825693675978764) (lf 16174948497) (lf 16174948497)) (lf 2056419)) (node (node (lf 10403111059) (lf 9150539909450900865052) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 8486484175180238897236) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711885015) (lf 999913477492047908) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 84122707067016) (lf 128657088397396) (lf 84122707067016) (lf 84122707067016)) (node (lf 14295802051) (lf 1130488178931875862) (lf 14295802051) (lf 14295802051)) (lf 61029942616135) (lf 3211591)) (node (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500821782594) (lf 1130514569895690302) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 15906480301) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 131956025983066) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 7305604288900155785236) (lf 14698569875) (lf 14698569875)) (lf 16712130791)) (node (node (lf 117108525670547) (lf 9150666010240467468316) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638710399003) (lf 8855419057754612645974) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 8781560015069509140550) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630279) (lf 1130500273828397082) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310) (lf 3244369)) (node (node (lf 10773132750418740527108) (lf 8486340042399976734772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1130531063778312272) (lf 1679437) (lf 1679437)) (lf 131407411994831) (lf 3539325))) (node (node (node (lf 1302673) (lf 7527082315773431414812) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 8634058113476532584506) (lf 11879702699) (lf 11879702699)) (node (lf 12618104419557713788950) (lf 1044917583901622294) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056379)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 9150666049822886068324) (lf 4094009373) (lf 4094009373)) (lf 23623041056) (lf 3309863)) (node (node (lf 15944730714125) (lf 119858310889516) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027382981) (lf 1130496975964553252) (lf 14027382981) (lf 14027382981)) (lf 136905372803303) (lf 3318163)) (node (node (lf 1324114368627269666) (lf 8855392017465150701620) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1062962225558880396) (lf 936823494652723208) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1657386792259289136) (lf 125354526933016))))) (node (node (node (node (node (lf 286739) (lf 8043555118842196099096) (lf 286739) (lf 286739)) (node (lf 126455515504802) (lf 9150548929844295155764) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449747535) (lf 7010510420318724866056) (lf 7449747535) (lf 7449747535)) (lf 132507191877809)) (node (node (lf 1695919) (lf 8633886960198017777692) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8855473085556978401338) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415303) (lf 8560262110191096102934) (lf 135804250415303) (lf 135804250415303)) (lf 2105581)) (node (node (lf 1252047977422454807) (lf 131953475846196) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325087) (lf 137997836353544) (lf 12819325087) (lf 12819325087)) (lf 7181475939) (lf 3260715)) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638077639) (lf 138003608797220) (lf 15638077639) (lf 15638077639)) (lf 16712016101) (lf 3490145))) (node (node (node (lf 4630683653) (lf 8486421091800106762264) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465229) (lf 7305577262904345001996) (lf 5436465229) (lf 5436465229)) (lf 811059)) (node (node (lf 11879456905) (lf 8412553052910864777244) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 8634103159368411021388) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603545) (lf 1044943972181000224) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 48929945346057) (lf 125356808634426) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161584323) (lf 1130531059214909452) (lf 14161584323) (lf 14161584323)) (lf 1603336999258325028) (lf 3359035)) (node (node (lf 12819095703) (lf 8412679162496524402732) (lf 12819095703) (lf 12819095703)) (node (lf 1044949476048404616) (lf 1130522265135022122) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 9224435015574619766954) (lf 3506539))) (node (node (node (lf 145137145610249) (lf 8634112137980363456536) (lf 145137145610249) (lf 145137145610249)) (node (lf 33538124849165) (lf 131955623329876) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933443) (lf 7010510422517748121612) (lf 5704933443) (lf 5704933443)) (lf 9224480056518695862450)) (node (node (lf 7748434236364146507923) (lf 8855419025868775440412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 8634103163766457532500) (lf 3557072917) (lf 3557072917)) (node (lf 136903762026649) (lf 8781559997477323096102) (lf 136903762026649) (lf 136903762026649)) (lf 3244303)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 14295867589) (lf 1130500273559961622) (lf 14295867589) (lf 14295867589)) (lf 108203214782563847118798918) (lf 3162443)) (node (node (lf 12013838499) (lf 112162266251316) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 138003609059396) (lf 129206509478091) (lf 129206509478091)) (lf 7584211047) (lf 3449251))) (node (node (node (lf 774704907479523460) (lf 94568469331996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 128658296356966) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 7674728321559367811092) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147497)) (node (node (lf 99516071190661) (lf 116559775957036) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 8634103167064992415834) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020317460381850) (lf 8781695123058330501190) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178785)) (node (node (lf 120409073885339) (lf 7822230229749414133804) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468229559387799623) (lf 137999849668640) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 9076870067985174806694) (lf 3473749)) (node (node (lf 99517413499013) (lf 8043699249423435006004) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104516) (lf 5460866824533992112136) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1080995317913600174) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 8633886957998994522136) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8855419039062914973748) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 7674611221371986198536) (lf 14027448523) (lf 14027448523)) (lf 132506789224625)) (node (node (lf 2214731789) (lf 112160655638556) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8043735291414593568844) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 7010510430214329516058) (lf 122609976533143) (lf 122609976533143)) (lf 210014640652350)) (node (node (lf 86871620378770) (lf 1736788) (lf 86871620378770) (lf 86871620378770)) (node (lf 17181425840) (lf 1103463281961631756) (lf 17181425840) (lf 17181425840)) (lf 15369789635) (lf 3522861)) (node (node (lf 86321998758028) (lf 7896125292435443646508) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564335813) (lf 1130507971215212582) (lf 14564335813) (lf 14564335813)) (lf 61030076604459) (lf 3424613))) (node (node (node (lf 13221568645) (lf 8634031073187070640152) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438178) (lf 116561923440716) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12396716465226540220432) (lf 999880490532110348) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007267)) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9150621000632472748108) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1071984262045827104) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 5972893717) (lf 119860458373196) (lf 5972893717) (lf 5972893717)) (node (lf 15235375299) (lf 1130496974890811412) (lf 15235375299) (lf 15235375299)) (lf 130307497435301) (lf 3522875)) (node (node (lf 2214846493) (lf 8855419034664868462636) (lf 2214846493) (lf 2214846493)) (node (lf 1663051) (lf 1130512369932877872) (lf 1663051) (lf 1663051)) (lf 15906726093) (lf 3342703))) (node (node (node (lf 42333143932933) (lf 94568469331996) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068316686594672459788) (lf 126458199326806) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14698586323) (lf 7010528436916257636364) (lf 14698586323) (lf 14698586323)) (lf 2007221)) (node (node (lf 46731190542357) (lf 8855464061865049227292) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566751396) (lf 8855473099850629562452) (lf 134152566751396) (lf 134152566751396)) (node (lf 50033349713947) (lf 7674701312056231444522) (lf 50033349713947) (lf 50033349713947)) (lf 3162391)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295801989) (lf 1130517865746268182) (lf 14295801989) (lf 14295801989)) (lf 131407277777063) (lf 3391821)) (node (node (lf 15235080355) (lf 126455917625396) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 138003609075782) (lf 129207314800843) (lf 129207314800843)) (lf 7449960495) (lf 3219847))) (node (node (node (lf 918828892453707908) (lf 7895981168451274506268) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449485359) (lf 8486421110491804434490) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109332) (lf 999917874464882708) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9445854497302812360920)) (node (node (lf 117108525670533) (lf 126455380754476) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126002723126591642) (lf 8855473103149164445786) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1004422578034032798) (lf 8781695128555888640080) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326241)) (node (node (lf 837756402579759250) (lf 8486313016404165951532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15503777987) (lf 138001863180320) (lf 15503777987) (lf 15503777987)) (lf 66528037642343) (lf 3424599)) (node (node (lf 810742502000967812) (lf 8855355988668131672116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 666607513789169672) (lf 114912724082885) (lf 114912724082885)) (lf 62129856913489) (lf 9150287705672744402968)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318609451) (lf 8855464075059188760628) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13893198023) (lf 5682263784414951669772) (lf 13893198023) (lf 13893198023)) (lf 8892402629997261095088)) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 9150539935839179931724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8191327264458147414166) (lf 855775192826560544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105593)) (node (node (lf 117658348609682) (lf 1884262) (lf 117658348609682) (lf 117658348609682)) (node (lf 1597507) (lf 1130493675819008012) (lf 1597507) (lf 1597507)) (lf 15504007331) (lf 3260721)) (node (node (lf 2214846487) (lf 8855355984270085161004) (lf 2214846487) (lf 2214846487)) (node (lf 14564237449) (lf 1130522264866586662) (lf 14564237449) (lf 14564237449)) (lf 1630361895557480490) (lf 3457383))) (node (node (node (lf 11074183301) (lf 8634040080386325397528) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 7305604284502109274124) (lf 16174948557) (lf 16174948557)) (lf 2023651)) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 8412679184486756958292) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 999906880422182948) (lf 14564384981) (lf 14564384981)) (lf 3326217)) (node (node (lf 5972893705) (lf 117661971955796) (lf 5972893705) (lf 5972893705)) (node (lf 55531042021381) (lf 134705073782804) (lf 55531042021381) (lf 55531042021381)) (lf 9003074083391570215076) (lf 3547567)) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 138003608895536) (lf 58829979623499) (lf 58829979623499)) (lf 16175177901) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 112160655638556) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 125358956118106) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 8781695091172493295628) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 99516071190675) (lf 9150620974244193681436) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120606745) (lf 9150666041026793046100) (lf 8120606745) (lf 8120606745)) (node (lf 1558295504352788506) (lf 999913479639531588) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293463)) (node (node (lf 10404368998033204142098) (lf 136354743648356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 125907840311429) (lf 1130493676758532122) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526599) (lf 3539277)) (node (node (lf 1351717) (lf 7822257255745224917044) (lf 1351717) (lf 1351717)) (node (lf 1053962173398221003) (lf 138003609108554) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192090799) (lf 3441021))) (node (node (node (lf 647199) (lf 9150359765465805717532) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 8855392020763685584954) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 891795194289324054) (lf 1761367) (lf 1761367)) (lf 1153058410180968664)) (node (node (lf 7822122132367603810436) (lf 102266661453876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124061) (lf 9150666044325327929434) (lf 4094124061) (lf 4094124061)) (lf 1004422578034032798) (lf 3211559)) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 16846143520) (lf 127008023044291) (lf 127008023044291)) (lf 132506789404901) (lf 3440987)) (node (node (lf 8412526040113556504708) (lf 8412670159695316156468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062963875027697860) (lf 7969669054559328321544) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1657386792662138960) (lf 116558433779736)))) (node (node (node (node (lf 872488965) (lf 131951596797976) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 9150620987438333214772) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 6272559594774731063308) (lf 16040714439) (lf 16040714439)) (lf 974947)) (node (node (lf 5436219409) (lf 136349911810076) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 8634058123372137234508) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 936845484885409824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907)) (node (node (lf 18143619768329) (lf 112162668904506) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570617411) (lf 1130512367516958732) (lf 5570617411) (lf 5570617411)) (lf 57731139264581) (lf 3424565)) (node (node (lf 4228112407) (lf 8634031084182186917932) (lf 4228112407) (lf 4228112407)) (node (lf 15638077577) (lf 1130507971483648042) (lf 15638077577) (lf 15638077577)) (lf 129207851638955) (lf 3359083))) (node (node (node (lf 1188963496839159812) (lf 8855419023669752184856) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 33538124898341) (lf 119860995244116) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080978823360118928) (lf 7969732107153134878732) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056371)) (node (node (lf 12013723795) (lf 8634040082585348653084) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8634058127770183745620) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 7674611237864660615206) (lf 14564384921) (lf 14564384921)) (lf 3260685)) (node (node (lf 118757524684948) (lf 131955623329876) (lf 118757524684948) (lf 118757524684948)) (node (lf 15369543875) (lf 137998775877654) (lf 15369543875) (lf 15369543875)) (lf 61029942616103) (lf 3227975)) (node (node (lf 3422904355) (lf 8855491092258906521644) (lf 3422904355) (lf 3422904355)) (node (lf 12175328513094859710530) (lf 1130517868430622782) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 136354072559706) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8043744303020015894674) (lf 747678904554356756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775)) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 8634103164865969160278) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 8560226107782356140102) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 102815008792731) (lf 136355146301546) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630687883331) (lf 1130507970409906202) (lf 56630687883331) (lf 56630687883331)) (lf 9076870068535266394278) (lf 3342673)) (node (node (lf 10773348923200854310916) (lf 8633913994989921583156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1130534362313244752) (lf 44535388921925) (lf 44535388921925)) (lf 131407411994799) (lf 3359103))) (node (node (node (lf 1433745) (lf 7822230220953321111580) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8855419042361449857082) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 1071939182068498454) (lf 119311441748167) (lf 119311441748167)) (lf 3113020)) (node (node (lf 7822230220957885309060) (lf 119858847760436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564735) (lf 9150639029324633423974) (lf 1564735) (lf 1564735)) (lf 23622975520) (lf 3326247)) (node (node (lf 33537051025429) (lf 125355869110316) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564253893) (lf 1130500274499485732) (lf 14564253893) (lf 14564253893)) (lf 16175145191) (lf 3375457)) (node (node (lf 161635054706722) (lf 9150539922645040398388) (lf 161635054706722) (lf 161635054706722)) (node (lf 1062963875027648652) (lf 972852292208558088) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 132507192074449) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p28740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x373e6f686dc8e131df43844b7f8cf219f45bf8dcf17393a2614185ea9ceb071473a4e87835212140884e81833a3a023a2c7350e893a1633c867d04a608c2741c6010bcd3a0618181550e6639fe3be86e09cfb07140f74e7b8d8a01ea73cc2830c2539de19f8d1a9ceb19e433e8251046538be71781b49ce70b7c0aa4e718166040a737c44b09a539b633c867d1cd139ae04a86eb832e06d40818ded0dd5385e05182571c2d39a60e582850469399e384800d0d471df43514e6584fe0812731c67f0f861f543e94e618c0e179a72fc5c10acd1aae35587689cbb09fc6c84e5b8fc61dd63ea87748f8b1f1c3e24e598d9601ea72bc2ff062139567288e551b591dc63b887890fd11d8e3ea87629cab068c729c1ab16c1394634083109c9f0f6c5de471384321c1438187bf0f9e1be43898dfd0a760a6c2f685e09c9b196c3484e4b977a102c5e14e4983460c22723c02300853916340830e9c871f843ef8d329c8305445b04e3f85220c5271ec415011138ee21084f29c730c740064e0f8142383a71bc07d1b3136860c98b69032a065c5ad8da11689371e03d8dc70e051c063e687009c6b028402546a18cf619e45d18d3f17411a6e137807b0d8e1a8437c86c30d361c446fe85c7053538ce0de8545040538c63df86f89c5f1bac716c7bf0d6138ae08f81b49c5301ec6f581088e4f1f843934e27810a0c22712c67b0cf234fc1eb8b1f07e22f32711c7031be20a5a710c67914d2171c5334d13972615145e546bb8f9e1aea3ddc711053518ae315867f1a261eea70fce1b0d2138766998e1b8cfe344c3ef4e199a021e2a70bc03300cd38560de8dfd042a1bdc709c7cf0e0537a66f486f89bef10746fb4e11806a01aa707c02b00cd383633e86790b8a2a126dcc40f1b713796205840d17951a966f28dfd0dfa1bd43528b090e8637ea6f2c67d0cf619e45ac8b930b1e0c745428aed06c60544353c74500f61a9c36646f58dea1bf434d86a50d5a1d0c6f24e0b8d8e01ea704c07b0d861b1c34d86a10d5a1cfc6f2cde50085381e03d83630d8e38163df873e9c0709541184e018dfa1df43a14dff836e08d26fec1bd03f937ee18e83629b7319ec33c8db89bef19ec6fb4df98a8a0d8a6fbc48f09ed2ec633d8679081610345d88d3f175d37d669f8bce9b1702bc0598d8b16b537ce01f800102050a6614c807a9be31f3c3894def881e02226f3cde700f537b63df86d29bd71b4c6f4c7bf0d8d379e3648d3b02050a6636582990e331a9438c4de5800a0d8a6f1c58f129937862c78b4c9bbf172c4b74ddd8f9a1b3a6edc021012a047c6cdc03f00f6366c35646df8f561b7a6ecc1bb07ea0fc45e48bd900520c6c0064dd78336040a6eac7cd0de9374e33e83089ba31f3c36d4dcf838a08d26e6c6810629372e20c84f29b931f3439d4dc78f9e1b126dacdb50d95371604484011b8706d403d8d9b0dcd362e0d18d8a9b831a8435880469b7f1b543d586fa9b7b040c01f8dbb8d9e1f3435641f98cfa19e40fc4db987e20f5a6dbc6d7037a36d60fd8db38d4a1bf26d8cdad03562f926d7c7e30f431f543d04dad8cfa1a046d5cda7062936a633e8da785020c226d2c6fd00f61a943654da18cfa19ec6d041f9850e08c20f8c1f1002207e26d1c1bd03f5368605e81749b3f0a5403d8d9d8e22366e3e686c2967705dc0bc817b16762ca46ccc03100cd365e5e88d3f17b1365603e807f0611364e1458d91838608123dbc5f90d531aa43db4d8f8ca61a3c681cd030cd5363621283f69b1719f433d81749b1319341a3846c9b0f07340e786469b0b192426185810cdd1aae35587ca9b0706c427e4d8180ba0ffa699c6530d211c763ea871c89ff19fc27f8d330fa535ae32486951ad535fe0e4801a9afb13f422187831af71d942334d798b12184a699c7d50f0112ee326844d09760394237471f8cfe34cc38f4d778cbe12f46bac6970ce7192433947bd8f7a18aa3b2c7c70ec935ce324857d0cba19c26b8c77b0f121cb26b7c7610ee71f843b94d6d8ee61f843e04d6b8afa19ba6b4c47b1acf1d843b6c7e10ed9359633e82eb05da0ae41174d638f8e1c7a6b0c2ab054602226afc05d0319357631e862f0d11356e143822c9ab30a141174d578b720d4c1fb4d558b5e0f341fb4d538d1a17dc3ef87e10f6135463358d4f89f635363e287c70f05352e325846c9a93071c0e282ee9a8f0bac17781c51a8b0a1c1174d43891e12240634d41814e012a166c2cd017203d224ec32b093934fe20b832b07b50b3e32782ce9a7b1bd43e6871085df19f41774d3b8f561b522a5c54b0aa2191a69cc2b3059d34de2948d358cfe1e3c699c7c70fad07260e381c90c8d34c620c83da9a5f197c2764d2d850634ae21080889a5318dc32084988cef1a5c33b4d278cba19d2692c6490ced348e39d87cd0eb1348606b81e10035347e14185e8893b105c1e94497893a18e424b44f1864a347a276c4f1010a13b268fc3ef081e0f4a68ec45708b2191431882cf1a3707b40f2801a9a330edc68bc4d11a2b19fc3b98d138fc21f42688c2890461343e1db85949a1b1f0c3c6c7d50f19342e33f870d0f721f62684c5bd0d11341e1db84d69a0b156c1064d038f8234063f087de99ff03140b84cfd8c8218e42b1855d19f70a341024cf988a2114c00d4811898a2042106c1cb050a083267bc44b09a1) (q (ReplayFast.packedGroup 6 0x2ea2735ce6b07b53ace1ee83d6965f2da40bc8b2e9d372d145898b411c6e2d5e0dd8b569d23047c0824b5b8d7e39b45b181930daa3a4c03d86c30f9a1b9c7488b6916b63a6c36187cd0d5a373435f8e6d02ee385c5be8eaf8042010a748c6d51d22395435f8e6d16c6064c749807b0d8a1f3c38186db05be3acc10982371d5e002418e815516e605dc0bc817b166a38dc5904eb38d7e020c0db82049d5f1afc7368b6303261b54749807b0d8e1efc39f80831d5b0d8c29d820a9d5307040df862a9d43163c1e14e9b97523a5e35f8e6d03263a5a5adc6bf1cda2da474f8b5b03262c6c0bd8ba91d2f06a47158b449d2709cc74b4e9196c61b5435f8e6d03260214041867b0cf20f6c7498bab04f63a42749cb630d7e064c04182731d2301ec735c6c70f7e1cfc18b80191d2a0d8a5b1c6d506ba1afc7368e9f032610342028bb916c62eac6d88be517be36e45e181a916520b7c5bc8b5302f62d7e08f8eae8dab0d746e686bf010a020c01e867b0cf2179c74986070daa10242028bd30e770f6c19283a68dab1cec0428679010617ac29d86bf1cda19ec36a8b5f06c60c5c18e83db16e52d7e0c9873f0f7e1b1c03d827316d11b5604281930d7e39b474f80830cf217ac29d873b0cf62d7c39f87410f7e1eac36386d500f609cc5ad8ba9035213b45a284771ca7047c059810496bf19ec1b3836308ee0c742768e6a8e773a7c39d8e5316bd1cee5bf80850cf2020c2f5853b032619ec39d81ab169e047c0598e9106c61d043d586d51d513a460028eac8e77021404186790bd614ec09880470d5a1f3439d8363063a39aa747c6791d350eee13982df0012002c0ad83bb043139ae042867b0cf22f5c69f83db179e0c5c1b14e4f9a7e2f5a6f9c6bf1cda2e7c042867b0cf200840dd800d042a0c5c2c78e4e9bcb047c7354bb99bca2f442048bd8969f2f040d48b488d971b0c03d46c18d621efc38a829a8d7f2ee435f8085010619e45a785eb0a761b0433e8b77012a3a3c3658bb71be606dc0de8e908d97021433c80830bce17ac33d863d0c6a1b2c303856317b634fc2018bd69d1f064c03d86c70f7e1be404186790cfa1b3c6fe8e8e9d2308d45d44e83812e02645b5860716e9367603d8d9d0535369669f8bba8d7f1afc0d386c1177209dc5e04bb98d822e625a7c6bf034e2d3c5b0cb6104f209ec5c74b61973609dc5e14b4f8d822f945a786bf034e1b0474f867b0cf22e645e08b6117722ea416f8da51bf3102c2068df59bea2f5a6d2cbb9175206f40c980850cf619e403d86c50d8e1f3c3df87030e7e08642c78bd71a7e0f6c5e783171bf12ee60c98085010619ec33c867d046a00640e283db170e2f5c010840b171b01ec5aac6c30f9a1ab40214b4f8d822cf604a8b768d7f1b0435f8b508d9f36940fe46cb810a020c33c8e828d831afc0d48b430d963a7c59e81ab169209dc59f809503260214041867b0cf21b040fe853b169e17ac5a38b530a8a2d2c69f8b4d081601ec36186c50f9a1f3c35c87030d9e2d1416f858f04312d3e340873185220c4a365c0830cf219f40db81bd046a2d12360c1ab0d020c4c0d486bf167e025474f8b3d168606ac5a4827703261bf43be86cb00f61be43df87050d820214041867b0c7a18d433c86cf168a06f416f82190b9a2d4c2f585e70c02181c2b18b4f1a7e100c5a646cf9d3e06a459e8b3f012a020c33c867d04623a1411b8bb916251afe0c980830d7e1b3c5c6827716aa3adc0468ea11d222c5437c8e850f7e2da43988eb29d6f09dc0c98eb5824a36f2746c67b0cf2102c2068e8c9d430bfc7224b559d3e2d526f9c26b010a020c33c85eb0bce14ec2f68bad83fa34f414d4b8d8d7e2dfe5bb8b5d83562db25acc1bd05be2d5e11b82128d9f2d9c35fc6bf03562e6408f80951d3e064c75286cf1be62d745ab8e7516b22d6a367c1931d4a047c04a80b31ce239ac36786d502f61f343d586ad0d921bec7518b7f023e02540c98ea1162e39d458d8b5984e236f235fc11f012a3a7c0c986bf1d4a2d645af8bad016639c473586cf02ee05ec3e68b1d0d5a010470b802117012d660c986bf023e0254596c2771b791afe0808e9f035a047c04a819301062d645c780b31ce21afc73586d3163205dc0bc87bf165a1cc471b8b8d171609cc759c2df06052e3611b8e8504aa2e345bd826d1d63008414a803f1c5a1c5235fce9f16b2047c04a8193010619e433e817b036a3abc37682df0f562e2c35f8231046e007c0294eaf81663aac0aa4ead9d3e2d7c0598101035a047c04a81930cf6010435687cd0d9e3aa2755c67b0dba1efc3698ea9820a3a9e23b84ec9d47008401f4bb9803e2ee26f9c11f012a3a7c0c98085010619e40dc8dbd1be609e43be8b630dfa3a8a752c11f012a09ac6de4ea383fe14ec2f54bb982f6014a5d8cbab1cea2e225bfc193010a020c33c8b7f037a09c403d8203176214ec2f58bb89d43047c04a8193010a020c33c8dbd007e09ac1388279000600845bf81ff1d0a14ec2f58baa9d3f068c7284e9d810a020c33c840908162f3c5f28e9b8ab617aa74cc58f17ad1ba637481b49d2f09ec5d54e958a76081a749c085010619e42a785ea9d23020c33c867d1b4607ec6ff8b689b7b37cc3be86fd03f6001c0018dbc9d1f37fc5d44df38d6a1b5c6f94de99bd20802746cb731a7e2dc2745c60f0559) (ReplayFast.packedGroup 6 0x2d8c736819316ba2c4c03d46d58d420f040d481ab035a052c0c980850cf619e433e86d50dd21d1c69f8de11c9602cc16f8a7d02b6173436e8b790f7e047c3698e708e8f2f445b88bb9080e05ec71246e98daa1a8404180850d7e052c1e081ab16c606a40d68dcd032601f433d867900f61b0c36287cd0f9e1ab436d87030e921b343748d3f0e8e02cc0ad82df16da2ef408f8dd88e8f2d245a683bb1d411ba65dd82df16651b563508083010a1afc0a583c103562d8c0d48e6d16ba38aa350c083010a1afc0a583c103562d8c0d48e6d1d1e2e843588bbb05be2d5a1e0c1ad02961afc7368193010a020c36a8b3116c6069c6d8827516d22d146c5811f0782055c36d87cf0dd10f0635f8e6d16621b54041808502962d8c6d8827516d2069c5a2811f1b9a1a846cb81ad00fa05dc597817b1636385c0188b7d00d200841ee803f0d5a1f343a385cf07812cc636a86bf1b9a052c6cb81ad1cda064c33d867900f61b143e786db0e922cc40d38db11672055c00480b316962d1469f8ea116992ce633c867b167234fc6e68b3b032601ec36287cf0e921b0c3e686ad035a2d0459f8b73024a37665a78ea0968319e433d8d3f02ee064c03d86c50f9e1d2436187cd0d5a06b46e6817b1682047c5a78ea11642385c6ed8b84969f00140204b3982ee052c6e6819316e22d2c0bd8b38967705dc35f8e6d03262da45a2817b1636385c6ed8b7c96631b143e787490e061b6c0c9867b0cf22cc40ac815700122ea416f8bbb178634fc7508bbc9663064c03e867b0cf205dc5d486cd16762eec5b68d3f02f205ec5de8b31163a163c01883c107ba01a259dc67b0cf219f416f8b331be629f2366cb7917862cec16f823702b6001c109469f8d9a01ea1d8c2df0b1e133c10b82190d160bf475441ad82961afc0c98085010619ec33c81ad035606a41d88b63169e37643588d3f1d1e392c16f8de116be1a7a6f0cb5308162d32358c1a90356052c35f8e6d03262dc45a586b10166047c7554dd99cda2e847478b5c96c72d8c139827517763a3c5e14b639cda2e7c5d08e8f1d252d3e1d881ad035206ac0a586bf1cda064c04280830cf619e403d86c50f9e1b6c38186b11a7e3a3c5898b4f02aa001c05982191bc22d4a5a7c1ad07622c4c36387bf0da606ac0c9867b02a60b7c5a74b138d861f3437386bf1cda3a5c5b446b196962e845dd80b31ce50ec60d681a9029e2c4c03c8b5707621a7e7468b7887631afc736814b16ba01e40a781771b9a021403e817902f60ec4203840b1c4a2d3459a8b21023e385c71b8b85046e00840dd82130e0a1efc3588040876305ec03c814d029e19e433e8b5b16762ca420183b9076208dc12b8bdf14e2085c5c48dd90e0a1efc34f4b5d8d42102c5d54b578296373435f8e6d010a020c7478b7116962e8408f8b331b821c12589c1ad035206ac35f8e6d16c62c4c595ce931d892c4e0d681ab03522d8c0a78177029637340c9807d0cf619e403d86c50d8e1f3c3df86db0e061d243698e2b166634fc5898b7916ba2dcc1dd858f077e085c1ee8051046e01b458a4b13829a053c0bb81a91b9a1afc73681930cf605e40bd8ec116562c4c70b8e9a966705dc5b8817902f62ccc58f8e171c6e2d5c5c14e2b8d7e39b40c9807b0d8e1efc3698b69168a047c7384b6382ee052c6e686bf1cda064c04280831d1e2dc45a58ba1177605ec1398b39963e385c6ed8b82835b052c74f86bf1cda064c5d48d9716c606b436a8db104ea01ec36187cd0dce2ce45a88e2b16ed2ce674f86bf1cda052c6cb819317522d8c0d686d51b6209d403d86c50f9e1c0c33d867902ee053c59c8bce96c71afc0a58d971cda2ea40c9867b0cf2069c5e082df04e601ec5b186c50f9e1b6c38186d502aa001c10c8bcf17ca37ce69f8e989b2f19ec33c8bcf1d3a393a5b1c1770d7e39b40a58ba9034e2f0413982df032619ec33c807b0d8a1f3c38186d5179e2f9459ccb771a7e05e40bd8bd716722c942c78e37046e085a5adc67b0cf2365a36ac14b0d7e02140418e8f179d052e72a8b5b0daa1afc736867b0cf219f40a58b6314fa37cc0d58b9f178639ac2c78bbc9be719ec0a586790cfa2d8c53e8ebb0daa0d7474f863d0c6a06b46d885cb0b8a29ec53f8b818afe15725b1c14b1d762d6c0c98b8116c606ac5ae8b5f16912d8e75d8b630daa064c6f98ec300f537ce5c08ebf01663af25c0cebb0daa05345c081ab1d8637ca0a5c14b1d762d6c5b186d51d3e1afc73681931d923b2c03d8ec71d713b2e75d81930d861b143e687cf0d5a1b6c0ab800101662cfc09880409d93052c75d8b5b16c61b5435f8e6d0326054c75f807b1d863b1e0d58ec5973e09d45e14ec38d7e39b474f8eb9835a3ae46d84ebf96b6064c33d86c70f7e1b4c75f81ab169f2d745a78ec19d4e3a4275fc6c30f9a1b9c5ad819316fe38ac75ecb511d772d6c08081a7169d39ae35f8e6d16c6064c5ad86d517862e7c13a807b010a020c33d86791cd5052e0a58b8103561b545c08db10d7e39b46f98eb984ea2ea26f9cb81034e37340bb8b5b16c6064c03d86c30f9a1ab45bf817b16822c9470b8ddb170d2d0658981311c2e3a8c5a04b8182ee2d6c5b186d51b9a1afc7368193173e2f0c5b6827502f205ec03d8b31163a1b1470b8e370f9e2e0411b869d0e0637ca75bceb702b602cc5a84eb785be))) (q (q (ReplayFast.packedGroup 6 0x7c029c14d00a52d2e13d819d00f61b1c3df873f00e619ec5d18b8b17122e846fb841d16962d125c4c0730cf60c742a28369168211dc5d2841309ed2cf60a486b100e619e433e8bd9167a2ee41dc8df716a602cc5bc8a2b029e379259ecbab1cda0bfc5b0819d00e619ec03d86c30d8e1f343df86ad0e7e2cf45e88df7083a2d4c5a5c4f7016611dc7144b3d863a01cc33d86790cfa0d840218477003e008427b8b291712021c7014b398d8e1efc37c8bab1cda2e6c17f8b6117621b560dc81fa8d6301cc1d846a186ba2e8c35886a0876319ec71d431b816638a20a4c67b0cf205241d88d3f179e1b5418d823d17822d2c5f280730cfa2ce413a840d037a1b762a286ce847b0c6c0ce82df04790c6e0468099063508f65f282750cf219ec69f8bcf081a01ec36187cd0d721b745db8e09167a2f6c6dc840f047a2c9259ec6810d0619e433e84250be618642e58a888dbb19e433d8d3f17ca2f3c206827500f61b0c3e686c70f7e1cfc37c86dd0d8a1f3c381875900e609fc5ab8bdb167a0d8c29d8207036e172c10c4b3d84ea19ec33c831700160f6410c83dd0b8a10ba36ecbe504ea2f3c7198b988dab05245f286790cf60ec469f8bcf081a2ea47368b9904f2151436e86d51782067459e46dd97520ec404b86dd04fa2eda59ec6790cf634fc7048bce87632cf41d84b878ace2dfe2a28a848d3709f474243b182922f945eb840b00e619f41d88bc10daa2ea42c7869b16732ce45cc469b82922f9436a8ba9028e19e433e8b6f176e1a6c720892896df01cc6d446d580e619f41438308876305245f2840b033a09ec03d86c50f9e1b6c38186d51cda2ea42c782df0762086400381548dab05245f2840b033a09ec03d86c50f9e1c0c5cc86d51752163c16f81bd04311b565cc814917ca102c0ce827b00f61b545db8b6f0be617c45ed8be316fe0e1c5e74b7f881606745bec27b00f61b1c3df86f90a8a08025b7c27b1b391b5636287cf0d3a1b0c3e686b90cf219f413e8e85046208d45928237036e007c1dac6d500a60ed40a6c14d001908f611e8b6e96e310e40444b6f9d661b525b2cb67026206d25afc309177d2d7605183fe96af103c59dc0ab01112ce614583088e2736c45e146dd80e6022c04b808d01322ea4044840f17663a1459146d5803e015a0a9c5451c110526039867b0cf2054c0a48d3f08360f5c36a83db179e0f745d48317064a2f1c01186dd17b636e4592808d0e26099c141828d176e2e6411e81bd04262cce0218e2d0e091c4e20d86791672179a36ec099080a1b74133828f178206745c646dd880a026433c85e70bd617b429d842f1a460d8a0a4c1530cf22f5c0a484150dba099c141828d051e0a245db8b9917822ea404b81bd033a2ccc5e78b3b07721c4a59dc07b0d861f341be86ad1c8e2f1a599c4150cf21024367853b0a8217842ff8be28dbb052420a8bd702a601cc33c85e70c0e2edc36e8ba9169609a404b86790bd614ec5998bcf1d1e2e640de8dfd0d9e1be41dc87bf0e0a0862599c097081238220a4cbd717b60264201814904ce0a34147828917322f045d4819d00f61b1c3df86f91b4505265eb8bdb08062cec0a48ba916962cca5aac29b1a7a368a599cbd700e619f442a8b329683100c6fd48558cf217ac29d8403013209cc03d86c50d8e1f3c3df86db0e061cfc37c83bb06c62f3c7478dfd1731052633c85e70bda2f6c04c815300e61a0c33e8e6d046208d45cc8237038a02241548bb704ca09ac14c805b0292215259dcbd717b62d0459d8bc0969706545bb4b41883e2f3c18e8081080602640a98679033a12645d4827300f61b0c36286c70f9a1f3c3df87590e061cfc1b1853b0bc617b421783dd076e0f7c1f08217178e2c9411b8e10893319e433e8e6d046a2e640e2827709322e1a59fc07b0d861f343ac842e967701cc6e94b398cf619e43a383d68dbb1a0c33c867d046208d404481c50db92cd623b811902212c860db800b037a0d8c74a8b928dd305dc040817902f62cd46cc8b2082a705440a98b39051e1ba45e04b3980e619f43748b3386122f02598c30917791ba603986830cf219f416f8ba91cda0a2411886d5046a2e645eb81b7038a09dc5c3802116622f6c20a86e8966319e404c84030d9e01ec29d86c50bd61f3c20f869d1c722f3a589cdb500f51d1e21d80888dd3179c04486070dbb029413246d58cfa19e41448235003219ec20d83da8d7f17ac29d86ce8d4319e433e8ba317a639b414480990d411ac620a863d0c6a19e473682890bce17ac2ff85628d4308d45c981c504ee2e1424cc07b00422d52039c0731ca90fd61c28498878319e42f38e8f175e181c5e6431b964a36e45ed414b973a181c5d2407382960254350814b012a023458a809916ea36e45b986bf1cda2da41e08b790b1e19ec33c867d16da01cc16f831b14fa2dbc1da83f514e11a8617f8b7e80e7052c04a808d162a02645ba8db916e61afc7368b6907822de42c7809716d601cc5b682df16ee06a459f80b30d4239745b246a1804206ec73382188783052c04a8085010619e474185e68297052c72a41ad85be056a0a5c1ad02961afc0c98085010619ec33c867d078206ac0d48b630d421b543588d3f0dba1ba436d87cf0d8a01ec6f08e4b05be29f45af85cd16f11ba60ab815901660b7c5a446dd8106021435f814b0356) (ReplayFast.packedGroup 6 0xc5c21785c706c50536202814d06c615145cc414d80a60014004831d0082055c0d88b7282932f04202819d02922d8403d86c50f9e1b6c35084770dce014c039814c8dcf067403d86c50f9e1b6c043805309323ada350c6c70f7e1cfc36287cf0db61b0c3e686ad033a1014029836106ce0014004804102b6055c16f8b39036215145b34149833a10140a4807b04ee2e620a4c41b010e101433c86c50d8e1f3c3df86db0e7e05241b1853b0bc618045f185411731053608b819d010e19e433e8015015e02d411a815b02ae0b7c5974149833a014c004831d02b60b7c350405380e605240a680530116025404b809916da2dac1408b750d4b104c044454380f637ac08241bf862e0c740df8bd2876b001402141c18cfa06541848b6c80a7014c35f8148837f19ec33c83da80a701cc043867d029a052420e805306122eea029c073010e19f40a6814908262d7c6e6814d0292106404380730cfa2cc40e081bf029a0524210871300a609d420e84130802020404386810d0619e433e831d0b1e0ed4542853d0a86171c54486130b12081c54581b71a6608643ef87050fc21efc3e0873f0cd612a41b043b58c7a18d429d855d168215fc39e82ad0f9e08dc38182168383052420c8087029a01cc33e8b31080205340a484210e26014c13a815100f61b1c3df873f0db906fe0a6814908421c4c0298275083210742008147007a18f431a8567037e070468986a483830524210814d0e2619e433e8b4c837f05340a484210e26014c13a84190802021c039867d02a2053c03d86c30d8e1f343df86e70e7e2d942a28b411661014e6e68087029a01cc33e80531cda0c245cf4053829a05242108713083210742098401010e18f431a8567037e0ed40e080530d362e2c13c8b891b421a9a029c053032a2c520e0c683009a0f841fd81c0876b19e433e8ba31a2608c470682a7150d070633c867d14e2172c53741bf829a0524210871308020204043807302a2053c0e081bf00a61a6c5c5827916d204c46e24053829a052421087130832100458d8053163107060a6814908421c4c20c840117462e4c029c27900a506fe00f831d07c2015435e87bf0e7e0ed20a6c14900e619e433e814d0116025404b808d01322dac59e82df037e2d0c5a38e2516e607045bc8b4d8b1e28aa5a1c413083a2f320dfc14d012a023404c8b15012e2dac59e82df011601cc0df8b47168636e45ba4b4784fe02220dfc149083206fa5a1c35d0c7a18d433c867d1642159c5b98b7916ce163c5bf4b3d96d21a6c58a4b2396461a6c5d24b218c7a18d433c8b46837f053404c808d012e01d40a48087082610843588bd317662c8c18e869b174a0b7c2c78b21037e1f3c39e8eac837f1b6c38181be96430d7431e86350cf219f45c38b94829b19ec0a480731b96053258bc67b0cf20f6c19283d70d0609fc5ab8b5d011105360a480730cf6053420084f28dd30a3474741c18c7a18d433c82830bce17ac34e8b42829b0534139819d029201cc33d807b0d8a1b1c3e787bf0db61c0c36981c10dd206fc5e58df7083a2d3427b80b308ee1204082812717a91ba60e086e88d7f19ec58b431f8cf601cc18f84f708ee2f4435f8481016604140938be08dd319ec0a48073063e13ca35fcbd11bee2d4a18dc19d06351a2e33c86be863f10742108bd083830534139819d00f61b1c3df873f0d8a1f3c38186db05be0524039867b16f606fc0e084f708ee0d8438186db0012002c18f815504260bf468b41c1829a09cc0ce807b0d8a1f3c36d870316f606fc59e86c70f7e1cfc16f80871642084c11b8087033a01ec36387bf0e7e1b143e786db1d5a00240aa86e916e506fe16f8273033a133c2c78219042e001c0e081bf0d16055417e862a967b0534139819d00f61b1c3df86f9167a368c5c94b7b829201cc33d8b3d1c762f625a3c2830bce17ac5a1c6010ac52cf60a68273033a01ec36387bf0e7e1b143e787030db605241dd83b48d63104c2108bde829b0524358814c962f01cc27946b18cf601cc6e5414d829201cc358814d0d3a2ee20a6cb3d04f606740a480730cf601ec36387bf0e7e1b4c0a68e6d17461b745d08df7083a2d1427b80b308ee12040828127174d1b7618e83b58cf63a9c1b0414d967a09ec0ce81491696014c0a68149033a09ec03d86c70f7e1b4c1da80730cf62e446fb841d168613dc0598477090204140938b96876b09ec03d86c70f7e1b4c36187cd0e2201cc33d86790cfa0ed404384f708ee1b746fb8481168e2c5c119823705292c5e36387bf0df22c5a5a3cbb5168e049c08346dd8d8e1efc37c86c30f9a1c4413d86790cfa2ebc36e823704662c5e0db81fa8dbb09ec14a43b580e619ec33c867d046208dc1da86c30f9a1c4413d8295175d053613d819d00f61b1c3df86f906ba05345c98d130401053603d86c70f7e1cfc039867b063a053436e808709ee11dc1b046dd8d861f3435686790cfa08d40e28eaf16f5053618e807b0d8e1efc39f80730cf619e433e854506d211dc27b8087046a06dc367405380f6052403986790cfa09f473a869b046208d411b81b700a61a740a68bca8d3b19ec1dac41d09e5053636287cf0d3a1b0c3e686b917062c7c01083b480a701ec36287cf0d3a1b0c3e686b9029a008436e8b9316320c74029414d8d8a1f3c34e86c30f9a1ae45c28b17063a)) (q (ReplayFast.packedGroup 6 0x14c1d883bc8383052c200827f06ba10240df8b5702b22ee20dfcb1717a5052e2008405080e100c5ad86e9162e2f2a082c05704fe01cc0e0805704fe01cc33e830902960c7c02b827f1cda0a440298073037e0f045b1807b0d8e1efc369810516762efa0dfcb43037e0ef45df8411177506fe20a841f1799052e02b827f00e619f4184831f00ae09fc736805300e608f40a58b2b00f61b143e787490d160ed20a5c2910cf2179c2f58159029614ec5df81bf093309cc703423d863e015c7368499165601ec11e8bbf08262f0211ec6c50f9e1d2418f849900ae39b402986c3047a104c20c86b107762f4a24cc421082a2f6a1dacb9f177e1c4c5ab83bb17790c7e02b827f00e6070402b827f00e619f418483b500ae09fc039849916c601ec36387bf0da61ae40828bc10d3a2eea082ce6d00a601cc33d86790cfa0ef427b831f162e041416f8a7d0b1e1a745e5410588ee2e842478481168a2e9c059812702090ef633d86790cfa2f3c5d48be51a7e0ef235cc6e90d7e2f3a24cc3b500ae39b4029807309322cac03d86c50f9e1d243458b9f0e260eec58b8bbc8d171b1c3df873f0d8a1f3c3a486db00ae39b402980730cf608f427b8477162e0d843458009035908f60298be5175208f41dd8bd689330d7402b827f1cda19e42f386010d7e2f04212803d0cf619e45d488550e762f5a1dac05704fe01cc33e830907690eee18e8ea0876b12641da819d077610745dd43b589320ed45dd841d17810ed602b8e6d076a2cac03d8499084a014c33d86810d0619e433e86b90d9a0b7c53e858f0b8a172c53f8a7b0c2615545e7841917951b365d4841d1741126602b827f00e612640e0c19d0381126602b8e6d076a2cac029807b0d8a1f3c3a486cd17821c4c20c8bbd063a1262366c0571cda0ed4595807b0d8e1efc39f86c50f9e1b6c13f80530d860b7c0ad80091d591b0e7368ba908321a2e36387bf0e7e39b436e8ba2876b10841da83bb833a2f021dac42100ae39b41dd83b500f50eee21080571cda014c36186c50f9a1f3c35686db17822a145d443b5978209cc5d4405780e619f46d38056846337a403d414984e2368a02bc05300e619ec33c805702922efc05583b50802056472582311b490ed602b8149177e02ac02980730cf62f045b68413032a056427b8b61046211dc03d8bbb0d8e37dc3df8b490da6394a118c713171e19ec31e86350cf219f41ae85450ace2bb453d80890b8a09f45778b9f054208444d541598cf20a0c730414980ae01cc33d8149080213cc33d867902b237e45f24159880219e414185e70c0e2f6a0a4c14900ae1afc029867b0c7a18d433c867d010e104c20e842108321ac45a18b9517a6159c2a28aed0b1e17145a58aef054e08c20a4cb99033a015c0a483b516c201ec029867b0cf219f4345835d1a7e05641dd83bd85be3a6453e43bb80e62f6c5d480ab029905660ce807b0d8a1f3c3a487030db6014c5ef8b3916b602ac16f81bd07760ef40ac821307ba01440bb823700da2ca2345cb6100ae014c039867b0c7a18d433c867d0ace2f3c345854515da29ec16f85c5175229c4577468b8d8a1f3c38186db033a014c5ef8b3901560b7c3668158876b01cc33c82830bce181c3ac8b95174a09dc0de868a8293015c0a48b61076a2f3c2088bda876b18f431a835d0ace2e640ce807b0d8e1efc37c808700a619ec33c867d17ca151453d82df175237fc1014149810e067402b841b082a107c5e98b95179a0c7413b807b0d8e1efc39f83630cf214ec2a085e30c022f7202bc05702920ec620086be829305245c7805700e619ec2798053083a108420c8bbb0e262ef42a2831d168212640abc73d02a71f3c3a4414980ae01cc0a48405080e100c1d88b5a8293015c039867b029213ca0a6c27d011105260ce8057083a108420c8b6100f61b1c3df873f02922e4436e8b928293067403d86c50f9e1d2438186c30f9a1ab431a84210c7a10742b3841900a605245e5814d076a0ef20a4c19d00f61b1c3df873f0d8a1f3c36d86c30f9a1ab402980730cf619f40a482df02b629ec0578009000202cc2a2836100822cd45a94149833a01ec0a98b3880af05240ab80571781055e33d8679080637d202bc057029229bc5b08bcf033a01ec36287cf0db61b0c3e686ad033a014c0ab86e7150b0b7c0ad800100851b9e33c867b1a7e1b143e7874900a61b9a538c27d0eb129be33c82830bd614ec5cc819d04ee1f7e03d86c30f9a1ab402180030d9d1d6633c867d04620aa6154808880af015c5e044999d420ef45cf83e10d362c7202bc4010292014c0ce805716c201ec24c8bce8dcf2f5c5d483bd0d360f8459246b98d8a1f3c38186db033a2d6c59c83bb0d71126633c867b1a7e1b143e7874902ae1ae40ce8401010e014c24c46b98d8a1f3c3a486db033a1004040805316b62ce41de82df07ba0f7c1f0815917922ca40bb86a1806a01a224cc49917ae3a845d441578d861f3435683b480af067420080870cf219f420d841f17962e4413b807b0d861b143e687cf0d721b6c3818749029a0ef400283bb17421a6c1188b1f046e015a0a6c27701020f741ef83e1178a2c7c34d803517422d64035414997820d740a48b2116c210140ce807b080a0d7459086c70f7e1cfc36287cf0db61b0c3e687590d5a067433d867917ca05341eb83db07ba) (ReplayFast.packedGroup 6 0x1a543384d2188aa138a07fc0b702dd03e607f800f01f1345e1a485309a270d1c23a4c6b8c8214c25f2c44f1b112f8e187867105fe19443474be1889e11b25efc6970d112f762d5868897b7148c5ecc78f0f452f5e34a868897ab16cc30e4bd3814a01aa5e8c6430a6d2f3e3b48732979b197c3394bcb868e11ca5e4c7630f1a148c3128464978f113c2394bc58b0a14c25e1c2b305a52f060328190977f0acc1684bbd8e1a1d2c2ca4bbb889a11c25dcc34d08e92ede2e0868c976b1c0c5d9c77d0b2d2ec61a98536975f193c3444bab844a0bba5d4c5c50b292e9e28685a0974b0f342704ba38f0213ea5d0c16709c52e7e1a68d4a973b144400d4b9b888a2e666bd8776972f1a643444b9581de11ca5c9c5110a1e006a5c8c74b0e192e3e21284fa971712bc23380c903210aa622784e085430a841544b8981e20b4a5c3c0d303052e162b8866a97070a9c18a4b7f844a168a393c70d05621c9c1704b7b9cc619aa5bcc22505d12dde1128b7585660ba25b9c2b105c12dbe0e2822e96db19ac5b5c7c50f452da6283859696cf111426b4b65850e0b9c7244b63801e07ba35dc6bb0e792d8618e8b5f86c601ce039804296bb008c5adc09700852d6628985a096af09b4181ce590d360c0a5aac02306c62d4e039804096a300ac0344b4d834202f40b74b4b8b7a0ff25a4c5ef0a7a17425a2c19f02050d6e296835b072a11ba5a1c10f022e12140a24b3d83e207cc15a82d0967719a42ba4a858b5a2a120b9c16f02e6031427047d5847206ec3ea4b3984ee067458946c58a361b122abc5570ab2191a59ac74506c10ed613982df076900fe0ca803e96630ab4597c69906212cae20e837a8e3f1c7c1654b29834e0222592c6ad1baa0522591c1a9021d2c862d785a6963f1434298461185061804156460b8c22182c344415585be06740aa4b1d860e0222543c1ab150d2c6e1858688963303dc07f80b9059d2c5e25b844d1b112c5618c8360961b17540444b0b816a045a01fc01f02f600fa584c00b06c52c1e2108a7c960b09ac29f85f10ba12a1e1478d2a950b14342d34a7f8b56169a1cccc6b0732319212dc25b0d1129f614785e894f71a1c18a4a719a9207ba537c4770a760dea4d5c54110ab0c641b147e1834e1f7605a810e8fb70a3c3ecc41f01111f5e21b861c8fab09a471182148fa716bc34447d19bba1ba2194c2950f7a1c52193c329064e191a382c0410de736ec37441dd83ba1bcc38247cf8e661f363c384fa8f8f047c37447bf9c020d8a3dece2d0085015e20480568f7309ac5aa47af81ce34823d6c26d05350c6e13b831a8f571a646b947a98cfa351a267c197099d1e960cb8e908f3f065c752479d880a0d8a3cdc2711c291e5e21483e6897b192425e47958f8e1ef23c8c7c70f291dbe3e3876e8f1f1f1c3c747138faa1c4a3a7c7d50e9d1c2e3ea870a8f131efc3cd46f38f7e1bca365c7cd0d951cde3e687a88e5f1cdc39747238e6e1c8a387c7370e1d1b9639b86e48f0f1e243c3477b8f121dea3b4c7890ed11d563c487548dc71e24371477d8f721e923afc7b90f2d1d4e3dc87528eb31ee43c8474b8fc21e7a39ac7350f5d1d2639a875e8e7f1df43d6473b8efa1e72392c7ab0e491bb63d586ec8e731f3c39c46f18f9e1bc233fc7dd0cfd1cce3ed867e8e271f4c33f470d8fa219fa381c7d90cfd1bf63eb867e807f025401f46f985be067413983028dd302cc6eb46e78cba361236ec6491a4d0b3601b82cc8cef192433b45338c9614ca169c64f05a5168e33c85a285d719f4175466f8c9219ba237c64d08dd138e33d84e28b4f19e42d344e58cf61392273c67b09cd138633d84e08a63192c29845398c9614e229ac64b0a6914de325853688eb193423a44718c9a11c2236c64d08d911ce32684728b4b19e42d245a98cf216a22d0c6790b410b4632782d085ab193c16a46718c9219c233ac6490ce90bc633e82f085db19f417642e98cfa0ba20dfc3af037d1b6e32e8d6a8da7193c69c405380a62c2a366c05316111b260298b068d8f014c582403f9c5e00fa362c51900351b0e3dc870c897b12f432f866e8d7f37c438146b9805638d2358c4f309ea1154273469b8efa1cca11ec0971d6907e673f86fc837f3944140867d0612021433c86b103f20a9c2f38db10d3606ac0298b0d047a06fc31e86350abe0e342b346b19caa3944140867d0612069c0d5819316a22ddc5cc8ba9024209c46db8e708d471cd43a5469d805a3502345c43707ed1a0e0298b0c847b1a0c11e83fa801b003435186fc899f02c408d8102878310845a343bd86ea126a1dacdc704310ec614485ea863f133c315423d87260ff203dc6c900f506fe0df85cb1c4107060558411011106fe33d867914b2299c1db8a3682b302ac35241058be610ba039cdc90d59014e0298e5480af1a9c5a040539b9a2dbc0e0807300a6015c04b808d013205640df867b0cf2041458e87131b72378c5de41058cfa19ec02981050383015c04b809516d6015c0468095167906fe33d863d0c6a19e433e8bb3177e2f7c59182df14fa2f6c2c785cb17a629ec69f8419037e159a0acc1c1082a056472241c180ae0264046809700a619ec33e8bb3177e0414591414b8be60a6a02bc0571b99041616f892480af01cc14880571cda09fc0828401029607041e0823d0e26102c59d81be847b)))) (q (q (q (ReplayFast.packedGroup 6 0x52a6ffc4131bfd01ce04c8072969310345a4423d84d608f202bc09900ad1ee604b87b89e1f16c47874ebb8b8a3aea1b3c40d06cd3a2e0558e8a8faf16d43eb47ad81361eb21ddc409077538ce13a8e329e4700ec7914f15834a3c525c1c69917053aae2d88eaa9ed715ac6cb4f0d851a375a5d3c5ad174d136e0d284da8a9b15347864f698b6e16ac2da8f551ed20204036806b1eb2004c1ec4f698b6e16ac2da8f5507ae0f547ac801300dd3d567aa8f6500d53d9e1eb83d5089e0c942394f658022004c7b1c22f010e0f527b0c5090b2d3d7e2a28ed69ebb189426b4f5b82ce13927acc1671eaf138c32282ee9eab01fc040822f00320f527a9c4211ea30a240444f4f8a122ed27a6c42909f53d2e17383129e9315c46814f4783b6093278fc1671e3d3d163b984d697232e445d44f439a1609327a0c4b708d93cfe23686390cdd3cf625f84969e7709fc1054f39802a003c0fa4f378386082279ac50d0b5a14ca596c11f16593cce15982ea9e630c641b24b0b822a2c2c0a24f2f814a01b2796c41b051216742f24ed796be3b5a795c421035613ca794c03701f92fc619a8de497db0bec17e89728dd704b45fb811d17e104be0968129025e2fb226dc0c509b5023e09080b302f6023c3754f27837209dc0fd4b5181422d42792c86b10e20cd44364f2384a214b4790c1c503e53c7e22784e281ff069407f43278c8e0c9c28bc5170035340e3298d030d193c762578b7a9e371a6430c4f1985de0c226acc1cb1ab13c5e098809500813c5620c84dd09e53c4e2d7851907961682788c84f10ba076c42845e38aba198408b45e18bc2021c2f14f0f844a097a786c6370c5e18f43208d871e1709fc1034f099b9e056a783c03500cd3b4e2a28ed29e0b11142324f0383723b62780cdd30a013bfe26684ee9dfb174c2b04efb811a067c5964ef98a623bde32084729deb142c29846ab8d5611926fec1bd0d9d1b361388dfc837f06fc3664ef38a1614ca778c6410c6e126a777c1530ded322e28285228acb1a6476045618aca18dc2b04c3b832e305200fc01f1b3530de61b8c8b02fa30ea61bc18102f230da776c6530d193bae1e685a09dd316f403283fe9dcf076c2944ee58b6a16ac1ea4b5f8016000c5af4ee38b6614c235dc6bb00a93b8632f8e9699eb110c2324b5586322d52672c5c71aa52fce0948bf298b304845f64bef97e604745f7412d826204b40928c5899c733d4671853f19c933d62a0854519e91f363e687e89dbf059c0c54bd18b7607a45e882ce9dbb16ec29c4edb8a16158a624c17b18912d3e0688d8a8e831acc3a08b4f06c13b6613586ce9daf1bd40fe4ed583723b4e13c81fc9da311b407d47bd8f7a1d72767c5551c053b36040807f0bd53b2e19283d29b8706646e144db89b605d2764cd8704093b1e0cd80b302113b1626e849c8c3709c410146178c2e1a1c30d448b8182122c08b4ec386b200dc29b45998836166419783d4905b1c0c3be8590901b203441687ed01a222da416c0cd01a620b2406c80d1106033c4fb4ec18cfa1a2275fc6550cd53af628385229d7736c431286210b223ae66d7868c9b6336c426844618c4a118429343ed85fa0fb275bc18d031600c40354eb3879a0ff2748c50b1d213ab63aa87929d57143410f85a287db0144381875307d92f6e2e2850717b61642754c2b701be0b4a753c5c30a121642752c5bd00ca0982750c33f06a2006a74fc03500dd3a761878e9b852217e274cc65d1d2f1a5c3384e958d2e131c3394e938ec21db423e4e918af614c2747c69706211f3e21487ce9d1b374c27e4e858ed21192741c5b30d1139fe1db8cf69a4f349c73ac0eb0c8a13142374e738b821a3a738c7131cdb1f0c735c6530cd5398e32182ce9cc303240c743bd8cc20ef272ac0511ca719fc37281829c9f141c2924e4b8962392622284669c8f110c25384669acf11f46b384668ed71c8c3b54e458e061aa42fb47b78f6e1c0a721c77d0b252d862048b609c8314241088b910b2538e670d868e9c6f119c3b0877309a538d635584669c5f1114715cd7b0df935d65e784648c0f181c18a44c18cbe13046ba4e2584fe380a342c5cb0e261f8c6fa41d18d0a1a040e881d30c8d388e34286810572388632381d305dd385667b84a90eea38363c084fc9c07070c1034dff89ea01f421f415788120c741b4815707853366205831d0a8a0da21b3c54506cd329666c84f9194932a627c8ca89bf3028c129806a9bef068c173816e9beb19643474df384fa09446f8c1c5045937ae72187c09bd311545d04de58a0e149a6f1c3e107be30926f0c5f91bb71aa43e44b5396a60d82093cc2d024e3052039c40500e60d9a3eac58f0fa9376601b80fa9baf156c1034dd38f0e1cca6e6c2870111372e2d785a2816302c40598c16842706ec12082128d7f0a942de805f04c10a5613482950d7e084a6e3c269037608e410a4dc5881a14f41b14dbb834202f408b4db985ce356a6dbc5931b6b0bfc10782e89b631dec3f487790efa17142c88da98c3e1a3212cc259014601aa6d2c5cd0d19242648389090ae224026d1c3df09f53686680868c9b3b132433b4d7d894635f26ccce571a8d365e28285249b17110c25184669b0b1e342924d6b89fa352e3c387e89a8f110c2518e4d08ce1d943f24d3981c60b42695c33d0035349e07582d09a47) (ReplayFast.packedGroup 6 0xabc1754fa98f423e9e3d985f69f4b28844fd8a0d14363df472d8fa18cb2171c3464f9f93ea3e7675d89fc9f2b141c7bc859705f61e9c7c488c69f1f1dd467b4f1b8cba157246cc8d901a62b4a45dcf1b074522d645a8ebb11753e362e285cb159d3dfe2e28f7e9f17086c5e74c6f8cd611146374f898ef63df622284d09adb111426884af1ada39aa7bdc01b05763dde22c86469e9711147a58b669ee328345118445095e13447a5cd6f08c90c2e283830b0a453c6e1d384c9009531be6b684d097af19245eb4bb38a0e2ecc3bc4bcf843a1a64153825307b60c947a58bcf17bf19f45cb83ff0c6610ec58e82ea979f0a9c129867d00be02245cb83070c660baa129c43308363c6a10dc21b04a529e6257846a94c72c2c0a1421b94f20f141e48065178206340b28161179e086c13e8a6300352f3e11a8089038a0a941324ae38c922f7a53cc06514ef059c0c64a63806e0992456c4371dd1228e34c830e86172f642cb4253841e0ebc12984e31a4218c4320845d0616228c57188ad114219ec10783af0d1231bc34b8a8b15aa2b4c55c8ac709523e8a456c9d710fe27ec4fe82f71721228e129830b09c6117432086311a420f2433d83af14f229dc5718bcf041e1a2434b8a6305e60bec45188a7115a22bc2518f498b8a3d22531cf791722298a53bcae30cf6083c1d786890d2e31bc7b88a071f3e3de453b8bbc95c71a645c24a7984a60c2c271845d0c8218e46908a7915c63dda694c7690f9639aa571c8ab0d321a5c5718c6f87922f3e4228d2900352b8e1e28c6d1cd23dec57185670abe0e1c1c083fe95c72b8c63780d3179d31be2518c6e9ef72b8c1e28c6d1cd20fcc1f8806301fa3dec2af85690e661da46c580d311b6118c7384f7b95c62f3c069846318dd2f3e5e78d8a95c72b8c5728adf095e3e8a7bbc631170b19ec3444a7988ba19043188f6f1406196c1e4867b041e128c34486990d2e29e451181c507ea2e12694c1c507e92e165108a150e2615c47cc4b6d8b8a363a5a6cf7917222bf2545cf7917222b22544c03b07fd0c2e33d84e30c621a2432282eb0442087422e830a94f30ebc00d88451f263db438687130e961f0c53c8a211406285432984a5170929e67bc85958b2a29de2e28a1691833934501430b87920f14183830b1182006a4f1c7e70d1d2306044806304ca00b421c80ac908b0d5c0f585368e4f1c9c53a46ab8b8e37d224fc2a71e350fd61a4853684a7094c26f8147041e0ebc24f86ab07de3dec5a688451182278c45084371d220fd434b8a7715a62b545668ab90ade12a465249e390fe27ec4eb82f71d223d3c4fc48c1908a3dec7c78f8b078a3e347c28b4d0d560fbc26f8147075e278c21b869707ea3a441078a89118229e417982fb115a22bc45485c50ade340a53cc20f11822a2c7be48c1895e128c4608a7905f61c9a544ce9115122db4637c8d911b6318e469856f19492db65448a8b81a62a2c7c4853895170e6c63743f587ea18dc29883870736125a544c4a1095e128c57284971a520e1c2984a73894219d24f1c8451ef61aac1f7820f075e10dc74889d10d2e29cc39789e3095e2a2417b888518c62a0e3298a8295133e744ee4a838ade2db2539cb9113a521167bd86ab075e051c107843714e6051c1078fa11512211417982fb0d2e229c4568f77115d21160a3820f1ef2211406986970e4e1bf43818a830eca1df42578f9508cd2a2654488ab85e60bec4554a89828e1a5c54584af14c21c9c5448fa38ae239c27d0c9d10d2e0b844f184af1f3f1cbc7b98f758a0e15c47ba85968e5f222417b89e085c319fc381872f0efa0b827cec56f17522dae5b58ebe9f1309441864f8797b214927bdc6ab078a10e47c346ab875e0ffc7c486ab0692051c1078a739f0622847bd8f790e4e29ca355cf8907fe0f241a486aa9f331f0c3354f958c4a165a355c4df0d55211639388a6901b0a2430b46ab86660ebc34c86971f2a1944355880d05e60bec45688ab115e229c2b88bda901b1a5c7c78f8b169a0ccc0a3820f108a3e047cc8f79101a3e6e5e7846a9f332a2c7cbc2d70fe52a2e3938a8a9f0304fc1cb813c908b128425784b1027e21147bc884a8d571a5c34c8333041e3dc425789091f0219ac31286aa9f2b3e3c0e8823504fa006c79c82649f1308840b683ff07923e227c9c9f71ef227ea7c4c34b0035127e7c4849e9f230a2430a449f878a3e347c2831087eb0fd424f4f8f8022003c11a808302dd3e3603f807d046a00540b74f8b816e03f27becf7d0e4e22aa7c4c253078a0f240b682211f0e006c21c834b07fd094e1e2805f04a53e1e10e816b0111228617982fb114129de38687270e962ea453b4f85850e068c0444f7b9ef629d27c1c9f710fe275c4fd850705ee2ed27c0cf71095e194c33587c30f421c4c2cb8f6e9eff172c50e4f7d8e4e1c34456874b17513dee17987269ef3141c5da4f778ae22ea42578f7596d639aa66bc2fb01a6394a652c5c71a0531b614485e684a7094c7ba81691b9a0c32631cba91111118e2508c6d09f232942318c6298db31b466b42e18b2e189c28382e113b53dd61298df706193dce4ed82f71105281e25784a3140d3dc64f18f6c9edf277c17b888693c7222c17b89e29edb28945c88a2298db118c636435b80760d6a5a1c1a916850ed60ce83b48e8302643a0414b813e)) (q (ReplayFast.packedGroup 6 0xf6a467cf8f0f85231632e8566918719842b3483999ee20e245accf908da11bc19288ad81ba006a455cf7f1b1d22a65108a231eea286a396ca831d4d1ca66f58e6a8b2b0f6c20783fe843713f46a6866a82eb0d545ca4029805202dc5e54029868e362423984c501e9003610d800d00ca1654014872902ea0632394c015002e08d404383da8053020c04280288e4f1dd45d1471d802e004c07d4595801a086c7c587270e3a165410783af0e5224e475d893e8e530ebc3968729075e253c5d487a30f8a12bc453c9e31f76252a396c0651a7e0ebc39788d513ae2ba428384af0b2e1e8c3e28d7b1cd61104221856d05ae2b74577883f097e2362393c71d0e4e19f41d78ae315ae3aec56147278e3a19f410783af15c6229c4a8872d17521c9c7df48a78cfa2b8c1d788a70e5a165c2838ba915f9229e33e8ae312a11c7638e893d00ca0ebc397894c8e3b19f4453871d15c62b5238ec2211a7e111433e83af15c62c0c7be87770ef61d943f48fa115fe1c7425084b10946212c5728f3d0cc22f04085849501c2115c00d48a795c62bd2452c46b08ca0b1c230471d8e4e119a2cac21d041e0ebc2ca88a11f5a229438e86d5075e1cb42cb850917523eec50e472b9f72289238ec9f514221c7450745958cfa083c1d7814f0e562b8c45485950f421cb43d989f713fa27fc2b888a68b2b165c2838594915328245088a0f0ae22ea4453874b0f611cb603283af0f4e1dec39648a78b8a2f6c2fb8333084a3ba2395c67d075e2b8c395414f843a053a170cbb31431053e0a782e0914b2a2c69f83af0e563ec47d248a18cfa192c5cb472b941a1cac4fd472f888a3df43bb876517151cb65b3814703191cae511872997321c9e0648bc085c30194153849f04a60fbc21d8bdf02be02220a7c41b0bce0f6c19288ac801b086c69f820f075e003445a814f05c21c9c45082fb05e6229439485090a0e22a44538fb1118e22ba393c72b0e5e0ebc3938ebb05c11cae39382e1041e0ebc4628f8317663dca394c5971f121e9a393c9d905ee2202170c8ab1edd053e10d800d1a7e083c1d782e111ba1c9c4ed88cf1186053c5c88860829f2e442b485871256053c5b987290e561cb43e2877d0ef62d9c26b8ad70882112c7358f611576128456788d98cc21252467cf7917222b2446788d91501276e10783af1722253a4ebcf7917222ba2393c00d05c2275c44d820f075e276c0a78b730e5a1dec5b3872693b73ebc53a49d78436253246ec8b5086e127a46cc14f16ce35c45b948b588360a2401442e1801a086c10783af05c2275c4fa887f13f6053c3868bb50ee63d72170c21b001a0b84462820f075e0f7445a8f6d1f7a3edc71748c58b0a230e4448235010e0f6c19783250a6122d67348d3f041e0ebc4e888b51f7a230c462865d0af23b6a462cb91143a27847b0814f0f4e1dec5b348c39722283a45ac6950b06222411a827d1f2122260e981c50a650b8610783af1f061c343b988891ef20b844ed8a09029e220a444c9df141a221c0a78b66805308d400c83da801b086c10783af1f163eb4461800d00521b5417d88b511711b564fa8f9d13f500a601486d51112231446acba90b8a23263298eb8918b0bec46288c7888a12bc7be8d7b0eed222636a8e2f0e3b3eec5d487a30f8a3aec50584af13c51b5636a82fb1192236a36acfb9144500a601486d505f6231c46c46d587ba28846d288888053289417d88dc801b3e2c461820f075e00340148b91127900a61d78ad3041e3eec7c6400d9f2a3e2c10d8fad1186083c1d78fb311aa2e441d78fbb001a1114257802908ce034c63140298ec21dcc7be400d8ca6231457680d3095e171c2b78f7513c61f0c3e4871d0ec61d7c233846b0c4a18a422384490a920b2c13b81b90daa00a400649e38ade3afa46ac3af11b23f0406988c7918e278c7dd88d49f832e644a74fb3841e0ebc7d98b911f822bd27e1c6410c6e12527e0cf7d0ef63eec3f48fa115fd3ece1d78b0315ee23740698fbe93c719642e58f611f661df417f89e29f67111428486591ec21e8c3d387950ef60abc7d98b669f7f11147be87770ef21d943be84691ec20ccc7488b009f2b3e2c10783af1f7a3e544fd8b9113f93ef64448b91110d3e561d7820f1f163eb410d88c31eda0f747db8f949f770d247484fb7972236927d1c66b08ca15a419985309b4b283c32984af1efa1dec3ba87e90f023bb46d284fd09f6173c0d781b3167d3e561d78e2e9eeb171c2b78d8e9c5f3e947b883331d2135be314846698df33dc6b78d8a91873eb47c5821b041e0ebc4614b9b8ae217e25a6c5690ab92a2e20d85e6942f128424a48c3942e31bc4618a8b05f622d2461cb9b169a23242578ebb118535ee3b282c508cd230e7ba88c291933aec4644b4d85f6034c5a68bb50dfa12bc3128d7a97372e6c7ca88ce97370bec0698b4d1ef212bc5cd8ae898df291446c8e2f118a236c63788cc9c5f0bec0698f9f095e38bc7d18ae69f3f3ebc57a48d995e623645818b999efa11142578b98942f3edc7cf8a171f7212bc7ba8ebb14113ee675d8a10942f283c50b8bb397663df27dbca23142a288450689fb18df194c257857118dd3eb634b8fac9f6b0bfc7d9c14705d53ec62bc850b1e352e6e5cd8f7c9deb15e477a4faf9a2a3df27d6c67d0c921a227c6cf8d159e196475c8f609f57) (ReplayFast.packedGroup 6 0x22ce21b88b291b710dc6bc48b38afe184a2bec4250b82184a185c30b1eb215f442c857d148a15f44fa8b83075e22cc50583d5081e106c4c088db05f61c0c3be89651485236e4b389f905fa2652459c57d170622ca469c78f0a4a15a474b48b3875e22ca45fc3e9049e109445f48b391660bec33f87330e1e1d544bc8a2f00a20fa42128a4103b620b44ed824f0b8215a445fc2910c2d22ce4b389e513ee0bf4028882d0e6617042e5875513f20fa4212857f0db71a64309457d86163d642be88b31135119617c81db066a22fc46d87330dfa1da43c785270c4a141423288d309421b6a45fc7330dfa34dc3b4878f0ada149c4698625117e1192459c8a117060c2c7ac857d10a20ebc7ac88b305f2223c120889691673d6443347578c763a5a120c3350e661bf47bc87550f1e0fac1208bf08afb2e0c2be8a0b07aa106c207869911b915f65c1857d0eae0ebc17d898314720144399875507d60cd45304757875e25c417e88a118c515f618589f5170622cc2be8a0b0eae0f52500c965137926ce55789958e061df44b249938d2a160c3094757881e106c4c082fb0eae1c0c3be8a1d075e259451b49818aee2b3c2b08e5d0c2d1d5e20d840f05f60ebc381877d12ca1a643098577130115f6459830b170615f23a8c0d305f60fac3a887570eca1b942348b870882051c271457d942615f417d80d30d322874381877d0e661da433f8723075e25944c981db13b60b2c2b4862908ce12846928a3a93272aa46b98aa48afb0bec34c87030efa0ebc2be8a01136e25946b989b28afb1c0c3be89f5075e264c4cc882d12ca17044ca857d1506184c1978ac294270bec33f872301a61ccc3b483af1426286451a8a1d9eae01445b34a1983b6276c1658629142f19a42334a1385f61a644bf897714030cd450048b3914222ca505c01900262f6a4b2c5090b961642468c9cd11a20cd44b28a018a0e1ccc37e882d0eaa1e3c2e083e7169a148a459c8b3170619f446583af0e661d545eb8a1913e225cc19a805107d5232e5eb8bec83bb232c468896503b927a62b48e730c2507760ee8f78919725b432982fd095e1c4c3428e710fc6284c2b4868f0b821572459c30b13ea2e0c16d83af11661a64760863305d20bfc465862f0c5a23440ee896585fa237a468c96505fa27a441685c11701232e4b688b78ca60bf470f41dd866a1ccc37e882d0eaa1e3c13a83eb17e2014402781bb03ba084a459c6991d82237c318862d0c5e0bf450e8a17141521c67aa8a7690d7192434a8ec086172e0c69a8bb31eaa0c2c4358871116629dc45c48b3841e0ebc34c8a8b10da22dc17c8f7890e32e0c7aa8a7710fd21ae1858b831a6a2ecc107886b05f622cc6ac820f13ea0ebc438486b875e2e0c1078d3517660c2c43548b3933e2a4c6a68ac690e30bec7bc8f4f177a2b142e08ae490d7259c17e8f9286172e0c69a8bb31ab2083c4fa83af0d322804545830b10d6236c44388751162233417c81db066a1ccc3818d370ed21d642b488a5094219da435c69915162cdc459887116d23de43d182f90f1e21ac7888bf090e321c417c8bb5177a3d3c28185c11506232a459c8b311a22f6443b4d718f1e2fc259bc87d10ca220c19a8b690f461e9c3c7875517e20fac1238d7a86171a645458a01170634d45d98d59041e27d41d7830b110e21d445888cd05f2076c19a867f0e6634dc38787550ad209241f38291084a1872545c1671d8218c4271430b841e0ebc1858ec10c6218b431784e302ce2a2c7bc8b6905f21e8c792878f1d7a15a42b6856310e52a2e43882f91e9e2ef472f88ca8617083c76086310c5a18bc271816711060c2c2b4856d0ac62212500cb831a6a2ecc7b28f55041e19f40bb80fd14022a2c59b82fb0cfa2b8c6b84b37841e0ebc06982fb0d323de433e8ae31d8226dc5548051161d2a2e1d78d8f13ea0ebc5458ae317d92a2e5de8bb51ef217042818a8b15062862500c6991ab2083c4fa83af1402034c59b8ec09b4b076c5f84a019402363e4b882fd18c5280646f82fd177a2ed47bc85c10a062a2c4618561140215a42528e709af72ef45da8f790b82140c4418a8b02ce159c31c84e297b3141c19a8b6903b62f642934d7193822ac457d8d4d83b601447a14d35802a005c7b14c6392e228544f68bdf866a0144399875507d52ece7b28bb300322f6e1978325179707bc29b4bb38036074c0e28ba98b0a14ca5cac03300d12dce5b982ca971715b475f4b738c5211a25b3c14719ad2d3621285690c252bf62918d0d1cd52ba65f88ead07d52b962bf856093d72f2473649e993d227ac2e5882c959f142c2bb85328c33103c20d861895933a8429848d988ba05b427148bf8942129446c88be9587103c1ea48d988aa2362545ca151e9e284a541c57d1e352a0634a8a758b123492512c33519e9282e50585691ce10c2e43e8883066a0c2a50ecf79177a2ed43898a010b82172c30f87c3094a284c5a6866a94172ef45da8f790b82140c2848a1313fb19842ae49f58656105c1ea49e1874600bc1d549d7883617aa12dc00d13ae094e33e8699054e097c130825304b60f6c319801705de277e17481a302e1275e00689d693b7141c4eccd350a49275e1e2867d172e1afc318863309c60ba40b58305011120b6283882c818b0cb4062801a91bb161430948d587de103c2368451089e))) (q (q (ReplayFast.packedGroup 6 0x22411788a5860e0ba2435c04f0b6a1a640a7800d0c26094e2b4886a829f16d40a78bcf04a5053e15385b5029d186645085b50d3200341d789ff13ee141c39787930c3227e2450c00d009e0f5c1ec801900260c94207841b11f602043d3806b03ee2904517897903b632f465b888387ca3102435ca410f4625e23d3c5b7093d1e566a78e6a8f2723242c8475192ca15b45b5472f92ca36bc31642e19d0a1e4a120c8cf0cd5061617c81db197232cc65a8cb11a6e09d46e28b490e7e1d0a006c04f001a16d41ec83d71a7e0614109c013064a103c04081dd8b1222ea0c2c04f001a16d42d985b7075e061410988b1142a3dc419a89ec830b0ebc027800d0b6e16cc2da83d9064a004c00c81f7030a0b8412088c7154607744d842418f2a25f417c8241146515f6102856685c31cbc3d341859202220c4f8897314220b8419a8241047e32da006c86b030a013c00688a1075e084c45889048a3f194c7be84af1ada1dec3ba85690fd21e04160c68d0afa13ea109c9ad141a2b9c57a82f903b6194c25782130e661c0c3a887690eb20b0445284610a3e18aa3a8c9ad141a2bd417c87509163096c4e082f91f3d061643588a1030918b62e586590d190c2e2228d74830b06140278d3f075e003418588b10f4e18b4463cf7d0ef61ccc45cc2f9130d18b634c89b105f2076c41689db0b82172c2b48d5d15e21594316855c8f4f26dc17c87a691630ebc39787950d320ebc458897d05f21e8c416856d0b8222cc4a548b1895e0f5c207841b0c2615a473587a30f86264419a8bc88e5f096c4a4430b93aa1a641d7830b0e5e220e47f8795888a141c3298f7d0eee1de43bd87950efa1fa41578b691b6a34ca397c653075e220c5048f7d1ada1cbc3bd856907e21fa45db861286171a641d783d7081e106c30985691202141c6b689e7095e0c2a3d1c2f90f4518662e088b284b73df44638d1483bb0be4120400d809e1a641538619001a0f5a0a7c14f1d49003612d800d1d4906160ee8185009e0ebc45882fb0e1a1dcc7be8a5a8427084c0ed86fd1ac61e3c3b282cb0c4e18a450b852491630ebc506897105fa3eba109cb9913590776027817704b607720c2c18502ee013c109825b1172228434c82fb01a60ebc45886fd1ac6232c7bc882d03b6083c2e089db059615a415786130c2a0ba420783071ac1232e1d782fb0cfa2b8c3d348bf828e0bb2458c69905f6034c1d788b1105a17041d782fb0e1a1d2c34c88da916322c43d348b985f6034c1d786fd0e1a1d943a588b90b82164431284af08cd22e634c867d0ea215a43098615081e0a8c6b0860b07b60c1c3198019045e0ba2458c9a918de269c2c484bc8f4f3ebc57547a383b6276a3a8c4af1ce1084e0bb804f07ae0f6404380850032005c0b88213045e0bbc232c6330ac9084e02781dd87ae106c207849e830b05dc027867d03ba084c12d818511961a641d78994830b19f402781dd042605dc12d88cb0309112654589d6842705dc69f83af07ae0f640438085081e106c00c8017065e05c434c849f1aca282c1178f190c7623420eec177009e0ebc34c81dd04b611242838a1305fa084c50c859084270bf43d3877b042511260bb804f03ba096c0c282fd114225b20c2c04f075e1c343b988a1030907760bb8d3f05b60ebc1eb83d9010e0214207841b0032005c197849f045e05c450582ef05da18ec17f81dc86170cd457e42139efa25aa0c2cf7d1411013e027830b0b6a16cc2db868715ca06141098a931172267c0288ac703b60be438186c31c7e093a109c30b0b6e16d4572804f04262162223c6c30ea61df412783e90b220a4421282478b82185a109c185009e0c2c17d85b50b660ebc520821303b628bc0288703105a276c36187530b8215a445f42438f461e3c6cb42138b6e25e20c2c8fb009f0c2c2da89f50b6616dc1d78ae5009e0614466888710ea119445841858b6a16cc2db8687030a363c06982fb1306076c10987030e661bf43ac87691ac60b2c31386290a4a119c2b484a10cd23494558421385f62f7a0c2caa7142a26d402880d305f6335c39981470ed234846c58ade809f0ebc121804f05f2084c120830b0b6616dc2da8ae5112e084c121804f061616dc2da8ae51ed2014406982f911b20ebc381873319ae1b0c3a986e3028e0fa40c284e31eae065404e832d041e35647b283d51e9e092c12680fd08023c0c60e4213861616dc2da8ae5042616d442b42138486013c18585b50b660ebc51a81db01a60be47bc86fd041e358c16582af0c460ba417f8e1e83b318a4165404f861616dc2da8ae5009e0c2c2db8866809f07641098335009e090a109c30b0b6e16d44bb41d9861616dc2d9897e809f0b6c1d780d305f61d440278335105a1c0c7bc87330b9e1d643b48bf108d2076410984470892399a121c30b0b660ebc59b8901158a0cd4120824716d2090c11f8ae8848f0cd43d187a70f1e1d545f8824707d52cde557830a95cb21c47ac4ac58b6a23e2557c5b711bd2a9629c853306ae2e72545ce790c392a0e744861c94ef059c27186410c8a1ea429b83f30319298632187a8946f35bc16548db91b622cc500430b86160f1434c85650c62138c0b58a1d9ac20c524cac995105928662e088b31bbd284e41686fd0b821f1445984af1716240a4cac5c11166170446d85cb143d237633083750929) (ReplayFast.packedGroup 6 0x109427d84a108da11d43208645030e1ea45d8404d8c320134125880505f226b44d789910b8a10a441e89a509760b5c403483d89521f363e68eec900b201441e85c5132b386c776483f85220bfc186483d82ee2a8438687331a021e1c41e8add0952393477684fd09f609ec2e682d70856370a41ec4bb05ae20fa402c99305ae20f2125c24b05f22654402824b05f22612402cebb076e264c16b8804932b00a4125499381ca131423a49338d0e00cc12c8312903b194c2e3856f1aa5092e3868d011dda092c3a885c5076e24ca125c70d1c3a0bfc68088d514d23e847488a66809b077430c85b91aae0ff4212806111e2013452d8a5d0b8a092c3d88d011dd9092e2fb8569115a14c2026c81d009a0be416282d71006261407285c518e1013602687030e1a38743a886c31a020bfc776830d0b8a163c148824b1309207603085b90ca6207417c89bf115a1b9429889b90ad2339240ec73305ae1e1c40e84fb01ca128423a49718af2197477a86870ce125b62d98bd6915b1904288850f115a11ca36ec5c5076e343c36e8591041e0bfc31282ed028e341a4b2c53114c214e2478c6e50bc119b623a84730cda31aa46ac6870621233622684b908d922ee2e3856f0bed22c61a688ca83bb077420c8f1509e6221e04181ab1ac9077615f81dc910724640a783af03ba07dc44189a11d76266a441c91903ba0be41d78751147d1b962dc8fba87af192c2dc8ec0865b3aec39789ba83bb077478f8919029e25f41d78ebb1309077678f8d3f12320ebc17c832d03ba0f5c20d8fb10ea21c0c3be896514b10776325867d0b720d4c0ba86890a6219b446a846d08ea0ffc0c381dc865b053c48c8f1f05f20ebc381867f0efa1aa4391875114ba17145c886e50b220f642818627065a0c9423980c90596075c11c85350ad217e23a8c70d0ee61c0c3be84d509a2051c31286210b2e387c10788cc8dcb2c5c0ba85b906a614c42b485c514be292c371c4a91a0505d632081748dbb17142c8861f0d1d18a637e87031ac61b0c165824d009a39822c0c0c9031515f62c08e988a4f160436e4447894613ea193c42900a20fa2109c32f0a6107de7ac88710b7229da0eec6410c8a0cb43d483d90b7214da0c2c67d00360ae419341838e1a19642e38da082eb0d4c23985b90c861444197894907b602dc042840f02ea05c20a7c14f042624120a7c00d12da0f5c20d840f0f4e00344b683d9064a0c5c009801907ae106c2078081010e34fc109814f00d607dc117818303ba270457d8ab103b606144418cbc8307084c59782ff1c3a00a617c8982801b003422784e3028e3c7c109864d075e00a42b285b7088e221c4f6897105fa060a223c64d0aca16dc78f844705f60be443a44479e3e226c22784e3028e19342b285b7089e0ebc51c87330dc61d5445d88f084870be40ed8526842700341098695098629d2109c24313aa1b944b683d70836103c3d386e512da090c006844707b20cb4192847301ca004c0a783d7010e0cbc20d840f010234fc1d7857d165e0bfc4c988b504260be445889bc8427141c37e87030e1a1df43b986291402076c109457d80322aa44db8aeb0ea20be42be8d190cc2112c57049938afe012c1d344478dca25b4121899307b2005c1eb808502e2053c00c832f083634fc1d7896b088e1d424c9c2fb11af0be443b44478e261c0c4d987e30efa2804223862d11ad25ce0a382ff0d22396c26a48b78e1a3d1445ac8b115e11d463978af884871b944b683d9002600641eb841b081e090c69f800d075e094c45b88b5094227343a889030afe185c7328560916f0f5c04383d90032106c20787a7065e005c0428d3f075e05c46b2896b05fe22c44b788b7110925b6480800c92d7252431d85670afa356414582ec82eb05d400d832507fe061c239494985de351417542438dca003448083d9064a0cb4121847301ca3e5a40cc2d71031090e480825307ae103c20d87a707b20064043822f065e005c0428d3f02e20bbc31d857d075e2454121891692031934475c5b50ac918a631484d091b7076c47548d18c52084a467c147119b0bfc176482d8c860ba2293c6fd0427358c3c782cb0426149a372c00d1e3e20b4428882d0dca00343268aaf0ac91b961d7800d089e138c0a3864d0aca16d417e87030cfe1d4c37288f911770bf445d482d801a233478f88528487172c12182c31059233600682fb0c9a15942da85b30b6e113c2718147075e1c0c33f87530dca2334486844711c123364bf88bb1469111e17d87030a0e1e8c02881db0ad2111a121c56d04862592014c00d089e3c7c01484e2919716cc28585770a6123261998de4918f198432341838e6601443718755030500a62da8347005210dc239803107fd22ee028818387d6060c109c333019211ca027c7770fca13547da8d32801b0034027893c829f16cc505404f809e16d47d6814e809f053c0278d3f07ae084c1ec48b18b9625946d78df4914316cc4c9486b8b12348a0a7c14f0c33192c24fc5b30ac9119639789f884a716cc1eb83d9081e106c24f8a0a829f228430c804f0b6a1a640a7800d1a7e21ac20d83db00320cbc45d82530876119445848bb860a0a2417486331d81094e2da85eb04a61a6430e82ab1cca22c431d856290d7013c2da8699029e21ac207843b07b6159400c863311620c14151830e9163)) (q (ReplayFast.packedGroup 6 0x119428f86e7076e12bc2228f7d17321c9c3bd8775084e10ac3f487811a663bb427e85cf0256370a373c4af088a27bc2e28eed0fc61b563b187751361147e2d9869911f20edc28f4465809a27941db84650daa15ec46585b311820d4419f814712e21b9c26a82e90ef60bfc3f48d32926727ec4f68445095e194c4cc8a21085213ec40e87810f061dfc50d87630eea1f14680850b0af6119c7828fa3110634cc0648333028e0bfc29a8933031d266625785b30d32230428f814711061ddc3ba87650f02368c78249978b662f12460c5850b6612e6454896505720aec75040cb86f2032c25c89508d0b33ec4fe44b9809a1a1417c89a3133227041db84b91efa16cc2c286990e5e1de44de87531d222b3c1998351067e0f9c4cb84251a921874309815f0bb23582342c68514d61ccc3bd8a3b115b0edc7be4685809a2302065c0cb1225118e3428a9c84b7071445640cb86f2118c06588f100520edc12d49b58a1614d2065c17705b612bc22287330e1a1da43bd8d0108ce220c32980cb1c3e1a3413d8e8093671dd444149b188ce03244d0c18b028e220a4cec37513f926362d98ace8d0b1a142e585091b6d25ce2d9853888c7118c0268a45076e194c3a88ebb0e5e0be44d0899d0b6616144658acf06a20cfc4cb89710dce35244b982e888c701344c682f90e1a340454986531c3e1a3431682ff0b8a2a4454a88cb0b660d442318ace8e4f1c9c26847678ea61d9a478c2f912ed230656a89af152d22de2228d06916b18846ba48a98dd61ea42994883888a134a1bcc3790dd616e41a4853714e2018401b818e86f316e40b384d708be0de468b44d78b72004c03083570b290de622f83790692135a279c66109e61224210856689af16e429b84639cfa07bc15c82e886f30d241bc845f8a22143c4cb4379860a057c0b3864b0b72159422f853703de364c00c859500ba061c04488f108c60de4461446385fe15a40b3864b0b721594026843107ee0ebc78a84d7116a118c44144d7875e059c4548f15075e059c0a389191106135c48d8f75122d22d623186d489af22d422284d7116e1de417c877d14011bae3218511129104be09786ea88bf117c0b388c1110e16e427a8349134d26b67268a54934f104c1e283f6918316e453b8f5a801b0034443800d1157106427a445f8692117a444c4431ae920465608e6f15751b9e4448996844f25c417441d583aa089c044466d831636ec09f445f8b72013433686e50cc6117a336c0190026143c5e5445f8b72165422f80610dce265a22fc6410c8a117c29b81630f5101361a6804c830b192c0c2432d865a0edc4e8444b8e4e39ba026c04d089e3c7c0b3846d09ce221c20c84b709e9013e07882d0809b013402784a108da19042c3866d06b31a1c298404f809a013c2b484c30cda05d6236868718d5013e02683590986161c678404d8af201344d381751156039407780f1009e190c15c844b03de14d2225c453101615a446081ef05fe235429b404f809a269c0ba88ab01e20394229880b135a11b402788ff11f219d4482404f940a27bc4088a0f1442196c22583b71c2a013c3b7812108f926be1db87509183114c73587c11a0223045b68e4d140926b64558441009a269c0788175120e241447f88f9076e36c2405c4b50952202a455c4730c8a0b4402689a708ea05d42508907120a23fc47c88cd11f91cae148830c84b3096418a4453944628444f883b70e5505d64d385b908a605d429885390c86143c4554175934e0f5c22989ad08da1b9407880ef0b720e6c1fb83ff02ea061c3318bb11c4607ba4d6c5b90c8219142288bb111571ea40c3859488a716e4026847508e61284320864508a2114c3728bb10a621ea42ca8569073601841fb83af018a346c0e282e905fe22a645488ab0e5526a62e28d02934f16cc2c2899f8a621904288850f08e60374077801a933725c4175499792e2006c0b1894892e30ae415d801a919b10a41db832c8b2b16541fe48ad84fa08ba026c04d089e3c7c0b384e70832221c27a88ad1e811f362e284290f9922b61a98805864a0f523c2c5c51dd90d662768359119901361a6804c89730edc3a88ebb05f2270a1acc359068a13b42268d2f097211bc06e801b0dcf192c33e82b90a22191a026c04d0af213b233ac3b71d7519b626185871e7d15e62268f40865b1c9c67b404d869a01320c2c6610309092e28485cb1b6e37d2026c24b009a077617c897c809b092c026861903ba0cb42bc85c50cda196c70d868c8cdb15e42e28a5f119a2a6421487030e1a1aa468085f70bf615a4148869717c515e657a8a9f0e1a1ccc2148d010f0e3e8427d8aed094215e432e8ef50d0e19ba196caf315ee1c34680862d12e22bba0eec1dd057e16e41eb83fd00c2297c456866d1762061c538424b809a077430c867505f200a4125832d1d760edc4bb432d932e270c1db86970dce0cb2125c67d0b72355c12584250f021e143bf87a10d52340440285c50d1a1a4c2fb861f05fe15a42c98531041e20b2402cae3138519d630c87030e1a1ccc3be8d010ee61e1c12586750ea218b41db88050b8a1a34349861f1323188417f859309a622fe10788be900b2acc4b88aac8ceb1ccc3c3870d1a0229a47d08805085213fc27d84a1026a11b423a863901ca212c42385790ce9201655889711555092e2dc8d5707fa) (ReplayFast.packedGroup 6 0x51c7d5475785d20bbc17f81471c3e188426947279cde233c72646eb88523c0236ac7130daa1f8c6d446e78e261c343f187730e96141c2e2869313221a3236ec1d7059d1b56389870d0fc61dcc3a586931106164c17f88be848b141c2fc823b048a3e1c27946959496196c34685c514b519c632d8a4c8c53076c31445778cb62722263c0e5098e11ba27fc5b517ad13ce283859289af19f471089488983059c43884e4897b059c5d084e7110e22aa24fc7030a0e390a231c16708c5117e1a38992889710c45b844479ae21bf2213c18b031a00c407d4359851a3b220c2c4431d25032e04084f4809b032c0b3844b06b2109c22580cb009a06141ac81670dd6192c33e845f0cbe130422a84e90c8e139c15d844688bf1a5c0b3888709ea106427386390b0e19c2225c0cb088b059c23243d78182044a196c085087d0a4e1d78d8c81970a4c33280cb0e4e0cb42dc8fbb0526199406582b3009a34e41eb894d09722b4c566882f0ade171c25a8d0287af16e47dd83d7127216e415984af129e229c3e187c10f423404125894a87af16e47dd8349097224fc75d83af07ee109440e893a865b0a4c33280cb009a0cb44a684b912790cb6325849f009a0a4c33280cb065a253c2e2893907ae10a449743d7895e094c41e82b308a6192c33e89431296117c36a411b823613f2196c04d0526199406584b90dcd0a4e26b829307ae1a5c4af429389ae0a4c065872709ae0a4c06582b315ea013456a8ab1160610a469c884b096213fc5d14293809a0a4c2c3832d141a2afc1598697097a0b4456d80c91b310cb62c3804d05260cb434a85b3097a1b744fd8a031182128c0a389b305810cb62c3804d052611144f689fb144210a434b8d9d097a203c50184b1065911161598587009a29a42228a9308521a5c25e82cf0cee2ae43d484a1028e112a222c2b30b0e111416782d10cee1ea406484a1028e38da26bc4d712a20a4c27988fe85831e043f182c089e7013449c82b30b0e1a5c25e82d101920c4417f8d471285135e026857707ae135c34b80cb12820acc69c83d70d2e1a642dc8fbb069213cc75d85c5075e0ecc1fb84250bee15a422f853089e72c04426862d09621fa42798787171d15de026875701961de454b83b70aed1de63ab80cb0c961dfc24f87788eff3aec1db8a3a8ef30acc69c8ab3109a0edc7be87770eca0c2e1858e4a8eaf0a4c02685870eae19f43bc896d13a51de675d83b7138d1d5e34b82b30ce20b3c33b86510f5212840a3831105fe1a443f1877509fe13541db8a2e8e4f161436e45779d761cbc56b85770db91b9e4968675127d1b76159845308be16cc46089970a66058c73b46d58cc2347432344b9888a0acc25784b90eee1f944418d33028e0bfc79944b98eca12e22e7c3af06660fda279c62d0e5e1f8c1d7876309e60fda2bbcad10aee2b5a27fc4450da912e6185846688cb0acc231c7a90da5114e07681ed05a50c2e06482d08527013415f829308ca0c2c0b387571292062c00880151b3a03ea223c3d5002603ec0c5430b888e0be44c1844705f20c2c15f829312fa0edc75d89850cfa25b2223c30b009a0afc149846508c61a5c1eb87130dfa1e043b284b908a6111c27f8abe888f12e422986fd0eca1c4c3c08697097a0f5c22384ff89fe19da25cc70d0ee61a5c25e814709722afc7378ab88973051c386877311061c4c3c0870d1a021a5c25e84b9088f2bcc56d8429088d147e3bb87651e09118e185804d057e0a4c34b84650e1a1c4c68087730eda1d2c3c084bd08c6114c28f89390dba173a28fc8ad0a3e250a231c14708c61b9c1db84d48dcf3a5c316865d1579118e34b84bd028e22dc25c851f1d2e18ec32e84628a3f128c221865b0d1a11ec31685c10b8a0d747d88aee89731a5c25e85b31286128c160c65b0581118e1258ad88617013415f829308ca1a5c1eb8a390d2e0f5c478869707ae12e474c8463028e28bc3868d010a3e17141858fa115390c2e3868d010616194434644b98d2e0f5c22981471d32118e478870d0e9612e43ab846289731ccc3bd87130fc612e22e7c9af1581147e3168aac89ff12842648a39148a111423380d11e9a2122279c3331e0912e63a88883076e18b4548430b8dfa1d94222830b0d0e19bc250858108cd0c2e185896488cb161c1ac44538b661a542c188a90c7619c2213c5870b720d244b243e78386158a185c33314e60c2a1d9c7b30f621e84680868d0d26187c6db437986920fda1acc29313aa0134065816706f20f9c14988fb095e274c1d989a90ad2062c0c684b900620d621d9c9ed0852207427d8a1b0efe15ec68084b91a661a1c72b43598d0e0962149c37901960f9c1ac88b905b629ac536870d0e961c4c3f187b31476261c21485c509fe1a4c34685fb0332187c1498b57076616421acc04d01960de41f3835905f2239c2578983130a1f344bb435982ce1bac0268427095e1bf43b2818b031a0324018846b08ce01ac199862101462dec18a856906b1109e52287130fc61e1452343e782ce23020fbc41907a906160b381f709c9032e065818511fd094e45d8ddb13c50616065842714460de44f883b7009a27fc2298f7d0b6623043978779028e057c0b18a1f0ea6142c4658acf04a60ccc1a8833f1d423d2c1f381c3140e32a427981848857142c4ce442786f2032c02681771266))))) (q (q (q (ReplayFast.packedGroup 6 0xed2176c2250a1a16c42d385a308360fcc21382ed02be022414f830c884f0c1458e43f99a3e29f418643f380b60a9413043b996de2dd21d9c49b16461252189c33112e10c2e283859085cb2db412c82b985fe1cc2157c6530f861f8c4f4866a84b317146f08e6a84871e347d3423f8cb6024434641d58cb629520c7c08109ed0136262866c801b0034026891480ab12bc520404f90322732006c91904860b94185800d009e0abc32281671bd2139c27481d5031e032402a84bb047e076c17c82cb0e421d646f283331e8101563228de909d2059c273818f075e141c15d82b906261e4c3978f490b820acc4e7805513a50756027825903a90cde34c8a1c84b3059c0c580c911c20abc0ed82f90e3d075602782b311be013c15d82b3001a059c3198427031603840c681d5120e23ac34c82590ac90c4e250846f08da03bc695430b8486013c32284bd05cb003447089130f460b5c334830a8487013c15988f480ab1a64319856505760ae4321863b01de006c1bb896b0aba0b943048312801b00344c3800d009e0abc159850700aa191412189d4831f11cc0c783f31ecd0c7e33086470a2a145a124c5b5068e1a2a122c16705d502463b8847c809f2464027809104920912185cf4902ee0be43898751135e387474687810772066427d809d036a10bc3a486ee8493238432981db05f21c4c33f87511c3a1f8c38782ff0d1a0c342c78444847f0b5c40141d58b8a08fa027c04f11e902460ea80911225075612481d5122509264898245009e059c175830b11c20bfc124430b82ce12f4220800d061612a450389f286170bfc0c580c906161f8c3b1846711f50c2e72688fc84930be470e4245809e003402a82450616193422689d5063e051c4c381db05f21bf4399877b0492134a18fc2eb05de135c17f820f0ca219843488e1f0fc60be43d089c1137a172c279430b848a0034027831f028e27541858a54863f0bac17f89ad0fc61c4c45c89d48617133418f42498c4a2342122c00d048a297c048c1670f5225241778d590121091602a800d14be075622784bc809f013c02a890f08c612e448941d38dba093202ac055001a0134532405580aa00344c3409182ce0bbc0e9801905d60c1c6f4845509d2139c0ea8d5f07a90156122830b01220abc00684c705f2076c33f870d0e461dcc16580c9049201544d08af480ab076c17c87030eb219fc39182cb08c205dc28384470c56196452f80550ea2163c36a424983b60be433f87230596032476f4091848a0c2c00683f914d600340bb84c705f21c4c38683b30fc61dcc3a5824b00aa083c3ab8a5e80ab076c17c87030eb2379419b870d0e9619fc38787a30a0e164c7a382490b8a024402a86bd0f1215d2263c00d13a911962da88b2888b0a4412443f982ce0bbc10782eb05fe275417c87130c521f8c3118690876726bc22381db14210c2e0068245056634e41d986d30f52051c44187770eca0c2c41043b3801a11144a84245801a250211fc571047e1c4c38689db0f661d2c2fc823909e508fe12287b30f1a1e84727823f09e50c7e45c87330ef639bc52f424d8cd6343472741dd8ede11f20a7c061032100366bb804d001a053c3388464829f003402681dd076613b40a78a5b14a21c343b987130fc639bc67b8727028e0c7c10786270c52260a0a7c67d0a0e053c37389af0ea20c7c52984ff1461053e52583f90e061b0c3ac87130fc61e0426382bf0cfa196c346869514ba13fc0a7892f03e2236c6f28cbb07c60f7c2c784fb049a12ac40343f989aa1a5c38987e31cae0fe226ac67d0a0e1c4c37e87e309aa13fc2bb89af0ea218b418f8a9b131e19740ed88d28aef1c0c3ac8577134a2ad46d28a988aef24bc49c83350946222226ac7130fc6141c26a86e70ea20c7c52944d58d2a29721d9c167097a191417582ff001a1c4c3f18e4d14a2059c17582ff0e261f8c726870d0e960bbc107824b09e617141d987ab149d077600681dd0aee119634b8e571c3d0776006869708ca059c18882ff03ba1c4c3f18580801b35dc026800d09aa273417c897e89ab1a5c02682b308ca0b440a3816701e20c4417f8a570ce21a443f18775110639bc55b40299ad61a42006c00d0052077447a82f911c1131e74a8639098d077634b8649009a0acc23282cf05a2051c0eb80f1030e3b04188831505fe17ec0ee85bf0c123a5c32886910fc61dd4737888309aa0edc54645fb87f21f8c3ba888314890fe67268a5083bb19f427f8697062a0a4418882ff03ba0ecc3f18775110620421d9ce4d14a5077675d85c5075e1a4c1d985fb0fc610943c688c907f100a6006802903b91ac62518a248b03393452544c1862a15a474d41dd83ba272a014c00d0d2e192402682b308ca0b3c168818703ae03240788ec106220c5417f8291098200a42df86091d2e194434887e30f1a16045f889388b032a646cc8a8e805319f427f802914b9130656d8d99157d00a628385c50d260ecc3f185fb0f1a1e842128de50b220ccc1d783f8801b1a5c324804d0cfa059c25e84651d821904322844f05de0bac18380290b7e130400686b101023ada014c30705fe3564107816708ca19f46af84ff1b9a0f147ad8a87083a23143bc8029140627ec2c08d468ef31de42e285cb1efe0be44dd477989e636bc349431f8e1a1dcc38987e30cb63934737831f05fe) (q (ReplayFast.packedGroup 6 0x1514206839d185a19a42ba87991b92375446749ed873e30aa0a5c9ed0e2a052a4f6c545081a381471888cf86c620be0058ed2900b027c13c892e8ea70fbc402474d880a20bc615471b80e214fc36686ff0e6a1b042c6858f18521c6c69f46cf8712309a360c5f104d62c142038c2b185e1b3c00181bd183e0a1c41786c117cd1b3e2f8853f04d62eb2171c5f10a7e09ac3678e59053206dc0de873f046e307c2e88db91ab6163417189488e370fac26e8c2e891730ac29d826b16222c3c3ef8405080e309c6198c2f18321e7c60a81a906ea122a384c23d1829122e08b848b017e155a2cbcc15024e36f226ccf1507d7305c1adc19518310c8645f8c1e83ef0c746148319184a0c5c0828c3104de17cc04f84050d3e396459f87350e120f740fb85d10a76151460e8c2f119e13641ad8c1b1b8e08ee1068c1e83ef0c7418c8321013e10141f5874d0ea61d2c381859704760a62082c14b04de101438a87110e36381439b87491b8a2d240828317063a16341ee8c2903ee30ba360c6c100850e360de838d1da6309a4f4c5ef0be230ac6108281038112362a28319081a0da202dc05b0321121e01b80f688ff121c23f8646891312242468d868f7b1ef45ff812518f11ef609b8bf287cb378c63343e387ca31a41f18c2a87cb0f941ef8c288eb702643de8886820f047c08343bf883e3c342ad801906f503f61ef88870b1e1d6c0a983be807300e407e488787be221a4f3c16b1e652316321859b1e3104b609688c517dd279622688c693c70df429849d7869226f24a6c34912991406214850093ab0cd453c44678886129423349d1869a15e214ac09f0529273631d86430ab9272e2a08c1082fb05f461c49c38d322f520bdcc3702f5270660d8521184926fe2dc8aa4937b16e429849bb86a63bdc3ab416f802e116c273816f09c126e60728bc0844326dc1108226936f006c0b6899a86830d041e48b4a9367089478789b184c6028c03449918da62efc01b8990935f0bf438949a38c96193c4d149ad8d3a0c524d4c41b14f920ae214882a934b0f1c2d0421d843a0ba24d1c25703e11aee326890e86c3024c1b083e10d7522f645e80d11115268621e861c8bb7176c30a49998a26168a4c8c225045607ca4c7c20b1e7618524c3c2910a0d2616326868881ff139c07f84e093072f247cc497f8ace361c499406f806201ba4bbc5bb03d23bca4b6c5bb0a6525ae1a9846c92cb0f347ad495f884210645ac466d834a19b24abc0970bea23024aac64d1709024632b8d5080d7110c32d8e4d09460242015c02b00d5254e0198bd292a333d42218d688d27144c349494d8b7214e24a5c5d316b1250e0c08179186924e613b820092670a2c102492f881a3d7a478c8f1198a336c2a28ce891e323c4661853d198d23c62a0853f19b905ee0bd8c2691d723ac60e417b98c205ec62e48eb98b605ec62f48db984a3074613840d03720c643a048d391a2255c4b0856b12b9234646889550ade254a468c56d0ae2256a0d1c121026204d45fb417383460b9c0b948cf88323b2a464cded16892016207880482df06940b7411583520452462c12b025a316214ac1bb04720a52460c269053507d601681f503de16ec29848bf83960a1410248b9882e0cac1bd48b78d4e0d8c459c00b0d9d22b619281f69157101c27d480f8b5a203a454c5b704bd229e1e684e6911302d4089420b851a082a443c403085d21c625c801b01ae0b42426c443094a34a4233484b96f6187c4ec42438b8a090c72747598b8e365c3ac878d0f270bfc3d98e9c8efb18ec16747598d5638647b545078a0e1d643be87930a4921267d485908ecf128c3cb876719e908a6114821d0019041604f8104908b07bc5df8d5a905f02a40d586a486c3102418e8360903316746364811814a103c1f8806900260f4a407c50d0b45201e1a685bb1d21200e289877e8f9b10340dc87408f7f0ebc2d047b1888611ea3d5c34d132d1e8e71a866a8f2713cc0eb820f04bd1e262db8699054e18523c2c76319e91e062dd8ef70a6d1dfe2d88b7e8ef70d34748477983561594184414b84de052a349c5ab0d251dde0328b4a8ee316f442247578b722ec23a8c5af1d651b9e2dd86e68e8315143df8ed28e63047c3a08d3b0f4a00240008b528e5f0a9414f80888e4f0bdc5154723856e0b42390ca830c251c7e1328263053e08d2387c03500720622050c6390c76031a035c0a100d51bbe28783450a611b9e28881e30a651b760c8818d016e376236ac03901f51b0e00d816313351af622b833089d307b4274451f8a3e3df234ac34508a211ca349c5d30b451a2e3308f768cff16cc5d446719d9a185a336c1ab05d5197613e82830b4518b613e822c897b143429984bd0c5700ec2984629838a08ca311c1a1017a043a2fdc01516c516fe192801a8b27163c10a45818c8a0b42189c6450c860c4a0c7c07d031d15de14785ea8a2f0f241fb416588ba059428b81f709cd145e2718165003513a668d84b909d113fe2e58e4089ab16cc11984d5174d13a606d82d089af398c29944d58b4e175c11644d38a66190c287851105a6131e06d801a897b14342d38e7d0a6512e615a82b7003512562f5861688fb0a34103446382ca139a0aec15d08c303540c4445582ba0622222c0e305a90fce2578a26817302e405d864683ab194c0ea43b5837a) (ReplayFast.packedGroup 6 0xa9411782a10bcd0a9660e8271183e09dc61182a505ce005c007897104f609e4619801500222c44587859b185e0efc22c8f7b0922031a1dfca0d08ba13da152cc1d04d63084008826704f609dc611808904e2307c00a82a51ab509ee60e827904770b646194107880e103461581c1184d00260cf81b9023e136c2a686ad1c5a37246ee8107020611dc004827b18660efc61384050f3a280c29d823a8a9b06e402044db833e06e400280010042040c60d86d91bda38943a2853b0f3a309c2ad8c3304f7101c13d8e0a893306f40dc8b390292305c7188a03185e067c60a80bd1402011a242cb25183d0c0613e8a1c84eb30946138319080a06e4008841904ea30cc60c8301014e281c5a3814d0502307460f8c230a8a066424c430184ea30cc60c8c27184a2f9c180853b0a8a0e9679d8c1c860310140dc813116a909d620c8c27184a10940088283140e0e9c1d28c190c02004420c8283140e2f9c20281b904ea14ec5aa8119023e3054242811484eb008c20281b91e5a2c1c60f8c23033209cc5c64217850638f20a8c6ff1baa1d143568363000a011202bc27f055a08dc2e0854d06ba2c445878419042a30a45a0873d1c26054c2c985530d9e307c13a858f0776015c10b82db060205446118c1709b625fa367c41918522d043a286b7037209447578c1a8b27083410381b7983e06dc23cc2750b2508560dc80110a7608045f38479183a09fc712820d0112081c1568c1b183e108420c81b7046e00846198c2904ea163c599821488f300442a28d2d186508064fd8c18824736cc366409b824630b2008c09b185606e400841ff8de6011a0dcc09d183100460088c27013630ac50c89f117cd00464fe809b185610140088c1d032606e46168c19013a30bc0d581a5184602c413b8e0b1bce381408f8be707420e5c61889ab184906e660c809b09f230aa04dc201144230c450d8be70022307404d8c15034e308c3678938813711e450d8be70402026c6108a211862004460e8101027e1a7460d81b90d9e07fa23cca1b073a2f9a100c6ff0e8a28846188a1b17ce004460e839d07120e4c6168c27184a1504798847913f9026e5108c3114362f9c60c8011183a064c135809b073a0e241c98c2d184e30942a08319116e080437f8c2f0e8a06a41b2847918291b3e2a086ce9443286c1cf8be693fb27f460a4a1f870e309a50ec2511d15286e50c8095812a306250ccc2f002230740c981a90356305450c8c22840301e40088c1d0a82080250ccb2d1831285e04d8c188f8f30c4619873b84de1cea008c9fd00211cc60928be6836b048460c4011802230645f38c15023e1f1a008c07d010608146c8801113e6012c61389fd182a306c09f81b50e6127f60d48c2e8e631cc461147c7983230bc0d487c7182927e620684070d5e309a3e3cbe7012a011c61786ad034a37743e38c168ae72f9c611826d012a15cc60d80211d6208dc11c8c1f03963414106822f184e14ec2ce8b6118511f6e12882ac8e7717c414d471b86fa30922b9ce5d0619025e0448dcd05160a0460f8c1d184206f42b980970e363b6239ac41d185d1cc60d58c2e839f107c1bd407384ea30cc1348c2100e6073a392c1a7022d1bb601087990d5a372416c8c330a7a2d04374cc29083230ba16cc421185d06d61ce8c2b1832065c0908405013a1cc460e81b505b237b45018c1f039601ec13683c19cca308216ccc19032e040c0588c2f00f60694136827b184230cc05383c0836b306404e8121032e34ec37687250dd206d416c82fb1ca51cc60dc827716251bc60a486ff0e8a11e479846af870a30aa2b9c5410a7e309c3ed8c3287df021c04189f8813f0a1460f827f18420a346198267010e020c04f84070be61a7c73d87351ba217442c78c29185e13dc26684dd182e02c40d64007833e382c7148e31000e080a14cc28b029630720efc26704fe30740de82031b7e3b1a039c55b184e153c618808b010201f403f807317ce02a45038c2b1832308420285f504d208e44fe829880e706ec0eb855b184e153c618853b01160204010804316c21ab435786b518521c0403986f10e32308413482391b8e077c14b858d138217d41928c2b07de0f52039c0ab1856020403e80210a7615cc6138a1b00e515ce60c80ab185600843cc853b03ae1ab435a8dd50e76186c60e855b0aaa30cc61885ef0ae613e44e0837f1859186e0dd861a839f029c5f38c19015630ac045807f142e30740e78a19040d073e04580a717ce306450b8c1d00fe1cc461381cf040d1cc660c80a717ce02ac615808b010201f43988a1b88ee27e627a8c2e839f022c0538be7015630ac60c8a17183a07340e7801901022c44587837b08fe27e250ccb11161e100c2028c29184e30bc24488b8942f065c1388eb4942b046408f8a13821e3052508c26904723ac2507c48f185d04ce0458c2b01520e1460c8be7185a04cc0234a0d83561674505c4e709ed282675a8c1c940f029c0444a05833209b43654a0384e6382a500c119026e3a1c61649fd832e06546178c15182e02f427c813b985a04ec74349fb874227e627c8c2c93ef308404f826f0be6083414b8239183d27ce1c48c2b13e30e2c61689ef89f23062467cc1f1836308412e823911d91d363a68c2e8f33026402144d98e762cea0fbc79d168207dc61484d9185d15d61cf8c310be2))) (q (q (ReplayFast.packedGroup 6 0x30ac05580a9183230845f38149823e15ca063c00b0006051c2b480a1051a16a460a819b00f709ec057807b1a7606d2050c0a1139a157432080c682671c6446041078bda17cc5838c328137008c0dc875b085e30a41ee8ec480071cd4005809b1a761acc4f98be7000630740838c210266049c1bf8b5d184904ce50b8046820f0054008813304fe041c0a4400393e62f9c04d8d3b0d661b5c6d9827b032a000c61080750265000e13d8003008506565ad8003800607ea04dc00b182a026c081c1971831026e0058c15015e040c398838b01363062099c00b182a09ec0578017032a0a0c13f828104fa30cc60e8c23183e067c0998e0b037230ac1c28387186214fc3668db307121b5c5f38127168906560058c1504f602bc0088089140e022c5f38c19023e065c6f341499bae30ca099cded1c62042453786cc81831164370400b802e04cc61980c10016309c0e78c2e8017002c0998c33051a30741448c1f0292002c0998c33051a307405e8c17051e308c1448c1f05be06f41418c21142e0654043827b015e005c37b8e311c263744705821902b610242c682028183002c0998c33051a30741448c1f037a0a0c6108a17051e308c04380bd182e030405f827b16222c3c29d8557184e06740fc81fc8267002c0998c2104fa09fc60f8c1d05361bdc171853b0d990b8e14d86f7001604cc610827f183a09f460f82e31c66309a171c00b017a02fc0438017076a0dea14dc0bd182e002c0998c210502308c13e8c1f05be09fc60e81bd032a021c13d80af002e384c6e8821902b616342c78203899a0f6c6144133801604cc60e828b0e5504ce6178133080e27e4206854d185630b4613853b06fa0e241c38c2517ce30c42f88b5d09b21ad2099ca17032a002c06080bf04f6005c72c87191b6604cc611820317ce30643d685f10be627b46184203832a09ec0058087002e080c5be8c268407123c1bd853b0fbd04ce50b808700fe0a1c1718c1f186206f41c68ed317ce04cc6134195817a0faa099c01116222c3c04b848f1862152c1bd400b9832080c61382f11866004409980890016101c6178c2b091e112c21e8dfe801702f460b81950406309c14d8c29017e002c29d83b51171002e1508c1d017a305c13d8011026602240458e590e7e01ec36f8203184e0a6c61482f11866002c61180c1017e02bc00b8b11161e37f460f830905b6056c26683db0b1a167c2e8864713d2124c618855106f5080e1788c33002204cc044808b0542307405e8c1704f615142068202853702f405f829b184e0d6c1dacd43185d0d6e1d78011026602f40608a0b185d0a6e1788c33054230742a2829a85e300440058c23017a030405f8b11161e0bc41ad88c50c8d0d6e0998011017a02fc0058c2305e23c646178491077d0bc6099800b1846030405f80bd002e2c4458785770bce14ec2ab8c27053630a42e68ee50ef10a6e00881330112022c1508c1d017a305c13d840904070d6c45b41ad8e6a309a099c1ad0265025604a8be6835b06e41014133817a305c1ad84010542307413d8e591c1636cc70282d9186604cc20b8c270a8a20bc2008362826709ec20082a1183a0b646198e0b1c0a30a4617841d184e15146fd400b80160b6409986df001616a405e8c1705fe0a8460e80c1017e00540088b11161e06b429d8557184e067460f829b185d06760ce827b015e005c0de82df1bfa1b340ad84090dee13346148e1307b6163410c429b85e2166c2ce864709ce1a6a0d6c011011204cc36f800b0b5202f460b819d05fe0a8460e80c1017e02bc00b8015053630bc1da8c290b320bc46988c1f099a06b21dac017001630bc0e78c270b5202f460b827b033a0a8460e80bf01820044044829b0d3e1a8c18e85eb00222c44587858d0786133434d86470b360ed234dc49109ed173627183da8b3316342ce83b5876a307a14dcc2f00222c4458781cf184e1014615829b081230a214dc5e908761664323849109e9073e24781ce8267002c2d480bd182e067406080bf04f62c44587807b185e04cc2028403184e30a42478557117104ce05f800b0d6602f460b819d04f60a8460e85a900f600442008089185e1c5c37d82ff002a30ac0ac8c21053617b40998c27081230a42f4853b0d9a307c2ce82f08b53004404581b901121054615400b8022002c107c08b03720224101cc2b082630ba005cc33017a305c0ce82a1183a09ec107854d1cb2382c6d98e050b5211dc5078c270a8a0da400582028b5330bc1508c1d017a305c13d819d0a9a382c7028e591b66005c5958c270b27151458482028a9b02fc05e840d081630bc6138c291a8622e2107cc33017a14ec2a686370cc2083c17f8017001e005461785530832257c2d485b1133608b22a9c01109e9083e05e8c1705fe0a8460e80bf04f60054178820f183d153661980bd182e067417f82a1183a030405f827b015e005c00a8b11161e191c28982f1183e06f416f854d0432163c614855300f61b7c0ad84cd1a6230ba2a9c0170022100420383d5089630aa2a6c27b015e1c1c70986df1cf6056c206840b099a309c69f8c2885e30bac11a420f833a0bfc10782df0d9a0bc45158e310b9a382a26dce5908b31a6c37c427b84ce0054102827a836b06d408142a5802a081a150c015040909ee13380150022307413c826b04e230cc6108c1f04f6) (ReplayFast.packedGroup 6 0x30640c78c1d0a82066c04580a701523084615826b080a06d609d8c3b116d066e0c78153186600440da81bb033630820ddcc1d13e6054c61980110376022420a814b185506ee0ac8c3113e6309c2a0815318663064144828f183e308c3668d3d0f5906d60ac8c3102a630cc008819d184217d4615841501120a3c186419d82a630cc008819b8506065616c8088805f00bc025418f82a6082c619415b941e30520a9c1591862054c29e89f3184d054e4f9815318560e4c0ad818f11b6306a0c7c153185627cc613840d0726309418c83630e8636cc0ad8c1d015200442ba8c21031e1b3460f418f829a09f412884350559056e0ad820d183e3cec79b8c2104ba306c11c88ee82b727cc613840d02b2054c6158393184a0c641b18e050b82306400180110ac2056c01681c3003614542f18c151cba22fc6c981971842307c6118a171405056e2e0815913e615840a98c2b072626d445f81591862054c61583931382306c4f98c27081a309418c83630e7a384c0548011183e233c0dd8b4704fe103c21a8c29055a08dc23c415393de30b44f98c2702b230c40828c210bde06e41cb8c2502a63814617875d04ea221c6144159873e0804615413b9832000c27c813b185d055e2a7820a82a7101442a414b984e30740a5823a82a330842fa8a17083e105c6198c29040e070c0e58c1b0faa307a07ecf3b083a2c445878c2101fa0dec244820881fb06e400c831706460cac6128c290806083423e8c1f186617cc07e41499b821c52091ca11183d041e50b8003002238b40238119021e049a04dc425142e122a01ecc2500461094250803d020e1d6c61483ad0d6e1d24250826b142e22e41c08c25185e123c60a81091846041c11e80770336026c60b4109982a067c2cb40a18a1a14da03acc310bfe105403a8c1d0212028203acc3107360e7c0a28c1900ea30845f3800300221e7c509410980fe153c2f440b18e122f9a050c011051a022203ac0110015011650b8c21037230ac008803d00020564617400197ce285c61081b9185601d40018011050609fc13e8c33183a307c29f86cd0dfe1d140008c271b8a0d9c0a8831908ee04646128111071e049a000cbe7142e308413f8c1d050630cc29f827d183e1b346ea86ad037230ac000807b02320114011871a80f7000c0088a0f0221000660a8a17184209fc60e8283186614fc13e8c1f0d9a375435686fb1a760a046118125168a00040224079940a3062038c37d184a008c1c38c310822004404481c10896022c61089f5008630642f8858d0d5a1ad439b87190d821eb46114007800e30ba005c0ab042d001e008800705060562003cc1917ce30840388c1d00162f9c0038148801730645f38071183a100400880070112002c78a8c290812309c2ad843d14f9002e00880070162305c00582db061101c603a807700f23ad2005c077080213d47958477099a3c243d24007851a1e7c60e40038006309c0508c17000e10246178f151851001e0038c2f031e01ea003c19d02b630740018c270016305413d815300e2055c6198545000e308c14082871842307c14c86cd18561bfc3a28cd9091a30a42788c2480e306740ad8c1d0006309c0058c15015e01c450b8c21050609f40848c33183e1b5c2a2812282af06740058c1504f602bc0ca4153833a002c60a827b015e054c0ab8c33032b0a3c611819f1c51055e0a980a1182e30bc26e8c29099a06740ad8c1d0006309c0058c1504f6151400381571846163c1438c1e82a70674617800b182a02bc0388a1718420a0c13e81091866307c3688153032906760ad8c1d185e000c613801108ee01ec50b818f1842021c141827d09de30cc60f85450d9a3bbc0ca407b80163054081800b00f630520adcc2f05420a1460f828d186609ec13f8c21142e002c60a828b1846067c34f86a3032a021c05780111832056c23b84f6832b028460b8003184e133426e83bb1851063e008808b037202242098c2a82b704842a140c78a8a030635388b306d10286060819d1866028460e800b182a066c13d8011050616a40638a071d6a2f9a063c19d0475030661080c1014230740018c27001630540638c23031e1d340ad418f9842285c0ce8c33001630540cd827b015e00447148477185e108427a40c78182285c0ce8c33014230740058c150336000c613827b002a00440da8e7b0636031c0ca815308ee307c16d8c2f05b208d4044858d0b3a30a418e83c3099a063a0dac003184e002c60a8011080210140448c2b0152056e5f3879f183103060ce8c33001630540cd80af00220a3c1448c23183e0b7c060815b099a38ec617419d833a308450b81b4833b06740438003184e028460e8545001630540cd80af002209f41408c1f1846077c16f84771c6630bc37b8dd11dfe056a0cec19d036b000c613840d001630540cd827b0d3e1d1472c8db30142164c60e419d8022083a050c0150142067450b8f0b18410676050819d036a0a141458c1f018e308a0dac0a1054906760018c27002a103423e8c328143005449980150142285c1e040a18016305461180a11862153c6198003184e10340cd827b015e38a423b83ef185e00540638c1f032a0b6c1168e690b62257c2a94195801630540cd827b0605031e0058c15033609ec26d40a1828e000c613800b182a00442b480a1051a031c20084050112)) (q (ReplayFast.packedGroup 6 0x2f9c0008043185638b40118c25000a309c1bf81068047008c3cc404380820014613800100163074135813b17ce285c0218e0b1c5a0112021c043000a309c208801101120a3c03c8c22808730cc0028c27000204ec5f38a17070e0e140838c310e2a1cea020c005184e00040058c1d04d604ec5f38a170022100402180570212049c6118dcd183e0254615807518660df4612802300820e1c3568c311baa14fc3664095985e00040058c1d04d6285c09d8be70086015c0848c23080e2a1c6194075985e00040058c1d04d6285c09d8be70086015c0848a871845015e6178005184e1204357813b17ce01dc0028c270002002c60e84031852026c45c404596ba1c6a021c005184e000c0088a0f022d00160018011008601dc02281950009010e0058c1d008630ac02b800104d604ec5f38a171dad015e2a28056800b01d42048005185101d60218c2b0002002c60e826b142e030406380578a8201d46194005808630ac0088def008630ac000800b183a09ac09d8be7142e24bc61980750512150460f86cd0dfe37543a286ad06ca00145ad40458002002c60e813b0161010e1ae80010016307409d8be7002220140a58c3300863d4460f40438016307409d8be700022014619835d0296010c611828f008a040c5948c14808b002c60e81bd080a00041358a171625010e0058c1d037a1014000826b142e2c4c202813b17ce00040058c1d04d6285c0018011033e30540fd86ff1baa1ab45ad8047000a046408884771669002e005828d186600040218c2b050a307c1458c2304ce285c09d8be70006004402b8c1b008a309c61780fd0a760dd408b8c15033e027a022c0450a763cda022c105008a30c2021c00b00020a2c611828d1866099c50b813b17ce010c2f88c31070e0e446138c25081a008c5c6807983323062021c285183e0a2c6118a17008601e438888c080f3285c03c4043851a30cc1428c1f02762f9c50b840d184e0df40214057804208e41944043984a2d7409986b48017002c61580110d4a30ba005c001052200440058c310112010c0a88c27020a08ea021cc3100860dcc61340438a7604ec5f380010bea285c0828c33083617746148b410e861c644ab829d183e08dc6ac400b8002002c61380430a76153c619826f008b17cc0228a1702762f9c3cc801d000a008c010879d184a306c3a1852d03861c640f98237052d01163568dc903ed010e000829102762f9c0088e03183600843cc86b50e3227dc11d80888017155407e8c2e800330840008c310086002c60e85551e75002e0228c2b1842002c09d8be70022015c60d8095183e1b346ea86ad029a022414182811866308c2038498829b308439a8042812b01146158c2100860004618813b17ce00440a6807b1e46105c2f68c251852008c3ad4057808a30ac61080430016004402b86ad1baa186c76a8c1f1866107c0a6405782762f9c0108798808b30840218001070e30c2021c0011862309c02180751866015c60e8391184a0c6420687410f9a06f460d8301183d010e0218011008a053460f4045984e002c615804518522d043a18db300ae1b3460e4057808600445a340459856015c0218011168e3074613800b008a30cc04a8819183d0256202813b17ce06e41388ed680f709f43ed4057808600445a38c1d1856309c0008c310c0230cc022c27902762f9c0dc892e8087002c6138043185606e4022841b02a501163748401184e002c09d8be7008630ac0dc8b5f0dea30cc7698c1d000230c45888b0f075e108c02b860d0c121a22021c0010016021c618813b17ce01d4307840f18660ab4614804300460e446124043846e011460e804318360c0460f858f0f35011602286ad0e02399445f81b6808b04ec5f38f171831010e18e87cc8017002c60e8001186200440218601054630cc2a2807a8087002c60e80011862010c30882ad18660a0413e8545184e307c6118001186204ec5f383871856101c022404380220a7c021807b984e30bc20e8088808700040058c1d008630ac6188215185d01162428498808730c403a8c330a8a287a005c53b1e750006000853b074a0004008853f0a8230cc61382830fb100060058c330ad204ec5f380110086011460e856104f202540a68089183e000414086cd184637543568047023201ec60a8127033e27e41184045808604ec5f38011168e0dcc6138e5d183601140c7404380860e920c7c13b17ce00845b08c29081e1bb46154043801630cc09d8be7002209e404a814d0112307c00086cd1baa1ab40218c27081a3b5a021c13b17ce011c0218119004601ec612837f024d025613c813b17ce100404a8ed70359025609d80948017004400582831856063c044415398522d043a286b702a5063e20d8c29083e309c5a087450d6e06e40a941599cba306a0a9c13b17ce000c0088047142a306209dc13b02a6067461041538276063c29d89f3184e054c619800300220564615841507260224612828d05120c6460e8c1f073a1b3461686ff0de21d1460a8365032b11dc08b41598276054c6198159186200442fa81bb051a065209dc0a91856066c09d8c148337066c60e80a91856029c610808b13e6309c0ac8c31183206d41348320836b065c20286cb0bea1eea0cdc9f3184e02a46158405014e3084045818f0a76306413581b4831f27cc61381591862) (ReplayFast.packedGroup 6 0xe962138226872339c437e8f9b1ac61484099438d910613f40bc8e4884af038c16a8b8304ae051209ec0e305aa2e0c12b813c87170bd4389438987a216821c3c0650319045e2e28116870b17742ef80888703113418f437d9826049464341a383463ba20b8c171018e028c5e142e185222e6a0dbc335036e187c31082e10a450b9e2de806504c5045e35489870bf10166453816d174a0f342d582e7022e1694543843b00b20fea1bdc225105a00821bcc36905ce229a1b4c5af079a00742d28513160d05ce5d289650c820f3400e817309c90d9e0b1846086cb03b426343638ad61d621b0cbfb026231f21adc1250242300a1acc1e90b76135a190c0f106422e2219ccda706210ca62d885a2864b16d402043238b720de2190c64508e50c7603285bd04c90c6e078858108e50c662e185f6860714142b585228603113c67f42f185ea0bdc43b42e38c8618ec31f86450ac60d644e641279b76049a16fc97505fa223216cc4330e8d0a962dc83531df105d62c3834d098605d433740e985f603a2134c2690bed0a8631c84c3173d01162628044853f14440e18532853b17bc2fa8cd481d3065406980e885371a7453d42998da21ce419c429799f211ca145c40d1c0d0a1606c8470850719ec323818188ba116c00d4025804a06041b0427f864a0d2440783d484f739746c9830c84f332bc6538545193509d679480390a6d09c6010841b0efd09b6040807d090613d2135c5b10a36088c2d1426987be1642133cb8f1aa90976179886884af00b459e423d99c633320bfc17f0e2508ee11d823d1042129440b423d894e12cc52a423b902a28f42568a48847333b42f88cd08463020c03e81a71661086619d8516842f247410ac4af121d083e31d86430abd06661fd8f0707ed01c60cc82a9098a0f540388f66841b25ac3208756841713146894207898a2f92101c4290bf908062e9846483ff12bc72441fd8dce2b22067c38713c503360fe88bd019e03344ff41fd90621fbc069881283f707ec64f85f1195907ee2fa85ef194503a63b582ca817f02fc39240d981b203a400d41f98cb61a320fbc64d13c905be1e4816e82cb00540b2419b898a066a0efc4051629073e15388a88397106c40c41c18b5a2c7a0dec5ab129505960078164837700dc6bf400984ae00220dcc4350b6617641b98980836f0cd42578982836b22d478e41ad81ca13145dc41a3852210942fe419f8d320aac2d98585134106763258e82833703a41a7847083332f843a982a8832f0bf437e419581a611aa0c7c18f1602172c581418f8b8a171c57f401f811a007a0aacb451b9e05520adc1990e51056617e80511a16093a0a9c0bf057905461a48996829b169c2d082890bd1052e2fd8f288293142c463413b893602d41d9413385620bcc1654127805604f2050c5ad0141048e45f85a2823f358445141178d8a29fa088c2fd05ee262a084c5c509e5041e2c28f34820b09440168df3177e39f2081c27304ee325207ecb9303d2010a063c0b702e101a601880688183117422d8d1a816316bc77540ad803208b411982891e2502ae29e847a814b146c00e40a3802a003c0f9409f8b620894131409b885217da04bc67917b9025634c85b7054e1872045c5d7161901e619a852280ef0d5423940758c4238aa039c3751db501c600b801301e9016e214881c80af015c63d81251801015e098812117f1011e0d187bc808b0d342388641132d010e2dd853680831a645d7403d81aa2f02011c1ab09e900862d882250b4d00761e68b208023079c07982d280170fdc1fe80a500cd00260518b970559001e01a85be800b17842f4841b0b4d000e2d78b588003002c60e8005182a04ec5f38c19023e001c000808b00060024610826904da307c61181cb008e008c35687d1182d00260058c1d000e001460a80010012307c039815880130024611800b183a001460a813b17ce306408f80010116000c0e58023182e1c1400e8021183609444224009800202ac615800b183a001460a813b00122f9a005c007000609dc1388c23183e002c60b81911bed002e0028c15000204ec5f38c19023e022c0ff4007801604ec0208001015a010c6148c190022309c0028c1500fe2f9c01e8c1d00e2001a021c005182a04ec2058006807b001460a813b17ce047c0208c21001600446138001011601fc0218c1b03863b3c7868c311866052401e4043800a305409d8be7023e0104610800101163a8c09186b50e320104610800b0022309c000808b041a34142aa87c68083002c03b8005182a0004045813b17ce02ac6158a090022309c2038c2f1866156c07e403d8002022c39d4011800a305409d8405081a30ac003c0071865002e0028c1502762f9c0928005182a040c0088c1d0002022c09d8be70016366a011cdf700b636e2008c005182a0004045813b17ce30640cb8eb48017008460d81c3000201fc102400980123062002cc2f0276000c5a14001800a309c39a8023008630ac0058c1d000204ec5f38011007a30540cf8c23185e37345438c1f186617cc3dc403d807a000c0088116807b00146138375008a308c0218c2b00820014613813b17ce00040058c1d142e004402b8c2f09022a1c61681271866025c0238c31070200f202bc005141e309a022c023000a309c0cf815a80470104000800b183a09ac50b8e0b0276)))) (q (q (q (ReplayFast.packedGroup 6 0x640558807050a3e5c247420585f62272055c01906720814372848f077202aa102c019067215a423e8247040a0ecc1dcc56f122d0ece00c80ab091d08162dd86e70a1608121a7c0190cca242219cc2d70ae22452180c5c510790b5e00c891a858f0dd4373850b0d0a01ca125c145016a050a10ec21d0111081610280cf0ac101c6154840f00e1091e20a85e6842322e41f541f3869a25ca0dfc34707fd05ae0b581bf09ca191433641bf82d6139a0dcc2b307822efa00ccb83003105f631982e282f715b448b413d82f61504475894302fa3222080c5b3086e25341a487d71c2e0ffa029c6550a45006602980190b6615a408080bf08a6134c0f28471002e13a2080c019001a04041a740bf8c860ad415b80559d42265a029c019001a014c08085690d3204f402a8413067a0b5a029c053003204042b4800d0d3202fc19c85b5086e1f5c5d78721010a369c72840bf82020b5a029c019017e00640068211003200340dc40198cd215a400c8053069a25cc3d585110c8619042d985690dde14540f7819b09f1006603385690202014c34c80550c9a194c33287130fc60b1c33e81bf0566349c5df86d301e6037c79081f30f520ee4174801906020c1412381bb080e0aac6b083df0cc506fe2a688e080ab16d421b84490491014e02982c70d3219f4080819d00a9019e42982fd11c1014e12581bf0d3204042b483b30b66263c0298066876712942b688ed05fa2172125c1bf0e1a1d2c38987e302020b1c1d9819f00da16cc34c8569131e014c48c88e1122e092c27b8643057609d21d9c91911c2243c429855b0a9d06fe34c81010ad216d421b87d70e42184c155841b0331019e2a18550806700cc0334055885e0152029c19f0b6615a426b81ed03ca11c400b88710096010431e867b00a6265c1ec838f037d0d3e20689171232242c27f88e086730e4422342c787221042108c40d058d06e608086990ad216d421b87d70e42021419c4101820206e4108833d81e20c6c168834f067a12e2108c101037208441d944139326039470881908767049c27c424592e209121b2c645056e0eca157c2cf05aa03b425c425786ca0b4a0dcc2110202003409e82570b6606e4465898d08260cfc7088455081a19a412b85b308ca1a6418882ff0e260aba232c2110202003409e8257037216cc20985691196263419f8e1108ca11560f28d1b06ca1152232c50b0b66033c4c688cb06a21a640f7829f0c0e158212bc101001a095c1c8c8e105ea242a12bc211088e0e4209ec07f00fa0204184811e817f1a6469c813d04ae0c4425f80be888f1ccc3b489190aaa243a1c8c21102020034163c6691232242c487890d11ea24541c882c7088d0a8e25c836505a10846080869908ca1704372800d12322384485821105ea127c48a42119216246410888e081470b3c16880a3090d0406429854b08220bf417b88e302020acc15182ce82031a642b486d3061e364c1838101066d0a8e15185691cba2dbc080855d1ac10f9e1f38cfc8abb0c1c5ba455b85fa1ccc3b48555921a155422389148aab075c16a890d122a03244ea455385fa0bdc4b14433898a2f82123c56905fe0c1c182868f080e091a0ecc0d305f61bf42198d6303b1152e2a588b10dca232c4c68e9f029613dc47040738cc201ca27bc85311ea243c27b890c8a97152c4704551909e0bec46f454d8a9a24622a5c54b1232153e334854d89f2150c37e87650f1e07c42b4854d121e1314015885311ea245448681db00a230fa015cf2f005515362a68f11112e2fc4447454d91ea245448683350329152e2a1869908ca17044ca454385f20bf443c45238cae293a252c8ef05fa217a130c26104bd126e24d84a48a431704776451783ca33e2093c4bb01ca0644093818a870319341c0451587860b4227ccf9711e913de02880d3000113ce6ba8f9b0886034c4e443b981060c1c1dc44f1830205a427344ef85fa0be443d44db85ee0bd442744d9868626f21fdc05f07f5131e0198037032112ce1a989bc895b0bec38944a783021382252c96f05ea0bf44ee800d1109126e17c82f305f62624006887289330bf47cd44938b5a1dea055c93f12b625140558860891f240c2b78906891b143c28883c2891716ec0fe44898106121603e82ac89032354298447d80fe021c21f4479878611ca13ec22f04fa2032238c5691d422e4c29840978d32025a235c5d51d95116625784b50fed0a161a684c5050906fe34081bf17a9115e05c814080cf019c70b867084c32e5413042858ad21bbc29886410a220a12224c4490c250eb64d384f4854b15a43778353054a14c406cc51101b100ae74f802b075910ee19a8f9a88670bec0698e2a885f15b4211c4af1275107e00c801303e50b5e027856d12060b5c3ff43df896e0dc41ef416182c23ada206c40d05f20bcc47144178d320c52209c6990ad235842ed808888231a6472b8e1c881b23dc17a88de819701f4065440b8b56174c3094409896a12a43fc4407886a10f404444038f0a1f8a200c33319e90fbe25784a9126d0fae35c83a687bf0eac4f0804a878703cc1e1435588a233e406c835508e90f6e27a81a509cd04062ec83730ac101ae080806a8787037c00d40ab8cce19a406984431b161d84680876d01563bb21e0c7af059d0c7e22b831e877f02dc07b43bb87a200821dac5c50135) (ReplayFast.packedGroup 6 0x1ac4524417b80a6349c08887330f0e295444f882101cf12ac6c14053859e193c329805309ee05ec16a80e707de091c5bd8019032a025c468417b80a639d4167405389ee014c48a82470dfa1d94486890f0476289448840538ca60b3c029824705aa1c4c07987c3032a134c335405389ee2454123817b09a6014a27bc4f7059d13fe29b8687072113de32182b7056a3a8429b8687017e0e42279c5d30d2606f445f849d0ac10cb603e832c89df2004274c4b11281112e22583fe89b72e4c14144d98b0a25ca269c409100212ac4a341ff8fee07fc3fd44bd878e0222252c8e5013623ca06bc0d701ce006a0b8c2b305de22940b84441925624844938441123d123e17b848d90ba21640db8856890f15ec4bb448585ee224223ec1e500a911ce1a680a087df0fbc4a384a3128101565c9805488d315a40e0801888cf2b846c58aca86d70dac00d4465857600c404f445b8116168a1b5c18106d50e26362838900350c663d9831885270c64149872c88a710840a6430b8bee109418543678a2626720dfc5b5086e06fa1a1c343003501e619a836700f10d9633084b706ea0d9409b44518302138a1e8c16708b60f4427343c38c8a0f0a224c07f010217a2119c59d04650dae1e8833086570cac1b5814c888f26c412f44418ae206da200c5af164210042d043eb81160faa217c6790fa502b615984b9015a190c21184b8885705bc00d442387962c821d4c36d07510e763438e0f073a0e5c1ff441b82be0c1c79943e5859e0b5417184b716310f8e15781e103ce0a8a178c3cb150904461788111115d094e214825286fb1a5468d4087810e0204156424f80a2093a18fc6790a260c7a1b0c5ab0c390c7e345831f003507de1f183e518c904de33c851303ed04a61be813702522fea098c35b02620d84604853d181504c61ad8131024a31dc2a08c74882700142d14401851208b21f5c6c50b450f9e34b831487bf1df474b43618a7e272a1adc35b06c1014e0298b7a84b7094412d43d98c8218e41f343c5847233cc66985f319d50f0e32183308767021c71343098356008c043830887230c541888da705021212185c78d0f423af42e7830a80eb01d45bd43778cae12a45bd43678c4a11a21abc1e9069d0c062bd8300869f16e41678643056e0ad429b834306ae006a1a2c1e917a20b3c19f83510971031e17788a5018d0ce60da8d1b05ad0a96106896b06a60a9423a431d8b0a2532008c1e9069a004218dc4b9059d03be18d834504a9037607780dd1725068e0d1831c85eb25e4724897c85c718ec1b2836d09710b7e2dd85330c86114c26940fd8eae12344dd40119d5203f40218643002101de3228076836f12bc0db40918952024216bc1b5137d07ce2c281f280e715ec03942c785ea13ba0dac50f09b1055625781b4816702cc0aa42bb8b6226ca142c5ad0979095627482ae84232224391811282cb19843218165097107f60eb824c82cb0ddc2b34077856a0f0c03b84b8827712d440b407186ea1984226813b1775006600c828506720b5c2dd85690a1625dc77981fd00e205940b182bb05de09541b384f882cb00642b482d7067225dc1088165120e0bcc49541658ad20ce416b8977058e16ec28581fd00e21b94748833f02ca0ccc403821105be0d3c1798929123e248c1718924869f23f448288f911fe0b8e1db876685bf23ec179892085af084416b800d07210b5e0338210853b216417e88e6848f136c16f4239853a08e2108c2d70ade245c1088247067206b41718070848f0b5c2b78917048e0ce4372845905ae1f3c486424789f20ce41a682d70ade091c42989170fe612d40d886e50dd62432190c5c503f1058603e8160860301cc67d842a85c713140758bb8854b037c2288d1a848f03c4190847303da145a110ca63034e050a0cac64f0ad20b8c1b784b88157154c43282f510f501c61238019091e0b5c123807104420a940ca880711f2214405588de854b0d3c123c2d70ade245c19c82210dca0b5c7cb89d1069a13145f08669121a244448c88cd1225088600c8285048e006433283d90549017e2de83ff07ee018c02f83c504410a961238851054a0ecc123890505ae15a417e88f911be10a4163830111f90ece12380190cca0ecc1ecc6e512110ece16b8247054a19a442886fd0eca15a447d88f90156237c2dd82c71d22100447e40ab885202aa152c247069d08862138220848f091c146c2fb10a5091e00c828504230844372833884230b5c332890d042e1f3a0ecc441097e23720cac34d0ad22c5c37285b91aae0ffc15282108157142c2b483ed066614d474881d70d0e38fc0ac4071867201c400c86e5050901c60558019067210942b4819500e20b5c2b7828d0936091c0ec890507660bf443e867511010a363868773069a15e44888913121a39fc48c407180e227446ff4247885601cc14682468783034c23343b3860225a20ecc2fb05f221bc1808874832b006423e824705ae15bc19c80ab084a15a40ec819505f6150c43341d9920a273c180842b1391065600c847d048e0b5c2b78339084a15a41d9842b1486108c44c80190e661da42b481d9032a075c19989b505090ece1e083b311260c0444d43b3895e0eca1e0ca45060228f21d9c7330ed213cc06981d90666119c0eb89b5149d02ae00c8569067202ac16382858772246a055c3390b76)) (q (ReplayFast.packedGroup 6 0x6542684021879a00841bd864100b105ce1128b7904e21afc213416583e60bd20a3c20513a504de1e685af089e2c5c1a382a9114e06941d64123844a2ddc1b4817280e3190428c851b04ce01641a589b680a7220c0bc84fc805714744868053005601a62b88019048a246a015c053000e075c091802b00d22e0c48d842904862462034cd271706246c038865310a61fcc25a806880e3194c3868b7b1a0212d41a78365081100ae02981231a4e001c0eb8071123600ac033813680e3019c3298b7b1a6e1c4c1bb84a1096a0d14199881700e2206a015c0531a4e194c00381d70d3216ac4aa802b02e22dec4ec84b50a0a206a091c48d000e075c091813705fa051c0db8b8304ba24fc2148242828f06dc4734137800e075c09b412380a6001c0a381e702460acc5d58225177e02dc1df87af018e1b141dd412380a6051c00381e103ce2e0c0eb819b036e194c332870316f6276435483ef0a0614142d8864f1236290c04d831f0b82048c0b24147891a014c0d782b3177e264406482ef028e06dc14e8e5511cd06be00381d7048e34dc19a890e82f72efc4c882b3018d05c6123899102e1014e48680530ae2001c48d8b8303e101a617e866b0f921f2c35487870136080c28088ab04de06ba029c853000e075c029806905f604de4ed891880d3001c0eb8053120a393c3c687b303e20ed419b405390a6001c0eb805305f6212c69b89d90dfa128419983350c4e358c16580c908ea243a029c653000e014c03481f11e72240c5c1891b08521e546a984a90b8223f4401826b057a04da034c00703ae14ec6cb878d0f660c640f84053836e23ea015c57f09e5004e25489c8800f01d448a8013000e2432009c02b05d9001e03480530cca00ac0098075036e246c00387b50f8a05ea0cdc48d05ee11020bdc6d300ea39ac25a84a90336349c0bd87f88337123c4904069802600c614688f4805700ac5c180528057004c146885105fa2e0c46f40138026014c13a80130cca014c5c180750ca639c43898f1d096a1ecc48d80070fea349c4964007859e0adc15a86d305aa026c10185c1052229ec132825f00d200c445f8006802708ec486802b123615c40db819b121a10a473883771c8a12842e085c509f2243c4888919089a0ef409b801304d6042c15e419b921a246c21485711ce21bf439983771c8a12843c787550b8217144708571036e066c773890f12220ccc2bc419b885213e442888fb11fa24141f68327089a0dd41de81370a260ccc1d7819b1186042c0e68313057900ae5c18699121a08ec38987330eaa00ac2b480190cd2102c0de85d30b560b0421283af06ce0fa4474805110b500ae486823b036e39c41bb84a10afe00ac47081cf09f2214447d88fd00a211341ba83bd164e066c0be810b07010d163f18fa084770d1411d434f9f421ffa1a2c9170e261f8c7d0833686330c6419bcb83123508ee03a84110cca162c4698053123639c438984a10f6600ac18c823b039e243218cc8f9085222ec48142f5938a0bdc43c42f381020cda176c5711235073e42981db00a2310a029c6650da6014a086c10d039d0b7e00784f0857719ec19242b183d20b7a150c519084505d6150817480b301641bc81728013268c00440358562242a009c225057600d4232800f00262f1c176864313be2eaa176c02104e20f4a163c7a70b82141a13ac56d0ae200642b4891b0f12174c48b42698cda13d212ec931036e24f2034c0690e3d001e1c48b510c76190c15b85a1093a001c40885670b160e9a12bc5c504d109163278096847723cc47785c7094903762d582ab0d3205845c28d61011618bc06e41cf89d63cf20d9c5bf094d06562e087be80d300c403441558a1a16b42d3846b101d04462e287b6820f048436440b9817209d2055c0ab058e0bec12e40dd879e168203ac10700ea01e406e8257035a3e5a06ec0dd08e6041e3328217020e037606e81cf1236246448681110475041e06e807500f2044405082ed020e0ccc10a81951216243c179815481bb01d403c81110cca03740d9824513a206b42694245801a09120d9c665042e01d406e800d00f210340d942c5881a3c7206ec0a1069a085408880790ca60374122c40d1ce10376088807900ea041c0508333032a19ac3e187c10ec6340473880dd058a0be417a419593a639ac0ca89c6846b0d4419f86c2839f263411a81ce81bb02840b383d10e1e091417f86908087010c06e878084af27440d6880a846b16143c48095082a0ec20cac7c90d521f0c3a7823480eb0654487819500f20444332885311ea0bec069821700e908ee329866b1bb60ed20d9c1111ce106be0d981af1b3d07ce17d82f31119065603c8111069a07cc05081950476246c4868853122e24642568429063108ee47c8907120a240c27c84290b8614242198849076e23fa04fc09f05f60be4436409f92ce0bf443f4035857600d404f4199879a02c40a68449082a066211ac79701360ebc2e08ba680d3111c034807f046901e61a286d300f106562bd89b480f3065426c80790476190c287851104ad08ee27f819580f20cfc12a40798da619941a7805380a613dc16a817b0192091c48a80790cd2243c21d890c80f3032437e878f0eca243c03c890c82f70b5469380f307c904462b48f350031014e02984f702f60444399876905aa03242338a551476) (ReplayFast.packedGroup 6 0x2b0c3a98212828f19e40a3814f0c0606720a7c5b30d3218520a3c6790c96182a06ec361092901660e280dd0b6a10dc02c8f2102a21614286827c81bb03742638f2081bb16140e2814f038200ec19f80dd12a6051c114840708aa07ba0a3c5850d32051a06ec585029e07040e2815f046a37cc06e861682bf071430c8d5a829f00343144147838a08b46f986290bae16ac30a413b89520902013c4430cb2128c0fc8069047e1f8c3f287e90ec61dbc3c38d8b08f613f401384cf06be0a6208dc4a3088607e411f87e30fd21d8c3c3811b1c8d04ae22c8820820b00ec19f81c504a2041434e80d703dd049e31184bf1b75041e08386c682471a642d98bae823f07ec6558caf0be63282055c0ab06d504765c983f4822f03e449a80cd03ed04461a6899e807b06d401e810881db16ec07641098dce006c0f582d681db028438f40e58b7614440f1853680870d4c02140d988520292037ce0f00dd01162d985850f56011437780d881c719ac3e486a905250386286841281bb34442cd823309a902b628680b0814b13ec6a58fa080df01bc0a2408b8b56022c309408597da235a041c4430cb6020c09581211acd020e22184fd1afa1e0c08e81dc80ef16bc05583cb066101c61e5877680d3100c0fc40618b56116a02ec083010a17aa02cc0611511014e0328bc1014a0632015c4530b41004e009805300d20082009c02b0d320084009833d0c9e10bc192890f0032246431f8653095e074a015c2ed0056014e0108013067a0422015c02100260cf428e802b08b2008428e80130ca6246c2b8866b00ee1f0c3e487c112321e343ba86a91a0216bc02981d70a52149419985030c4a05e40268059121601c402e80ac80e31ddc1e583e280b3106c4c8805900e22c844d48b74815b0e2c4be4053859e0b5407680ad03460cec157404d88723602015c0e3088a018c5e08b3c8043004c015856d009a00842b48b830d32006418a891701ba13ca026c2ed005713e4009802b01ca12ec026402b821200ac0098b8300ca26e45e0818d0192246c487805306661ddc10a884d1e2a194c08880e10f4623f40ec89028223194c7358b7b0f461f0c16186251b0900ae27c80130056049c084c90f036e2432015c4f90056117c00940e19cd61f24354875f0f861e3432985051b2e322c45d8f750b8e15242a38f271c02077a03bce6b05ca17143e187c90d0e1aa4185402b80560ccc029405d9cd61f24354872901620bfc2e082e10619014e487821513d500ae00981090056014c070402b89f2004c084806301c200ac0c8818b00ba058c0af86c500e201dc08883f8805703840098063021216bc06a86c500ee044408b802b07960ff40c382eb01560f0a08bc013060a0c1c044805d089504462d783c7082a0fda084c013001a038648786530589031e6d5831081570dbc19540a5816e1b5204fc71d0daa165204bc39507363ba203bcf131b9608ac00d4071870a0162031c0e1029d01662d78dcb0b4208a425e40538b5e1a646ae8053060e0bcc18385af084e022c4d24053812e18cc34c830f05d60aac0af85af0d32357404589a5023d00c63e587871e9900ae0de86c28027004c2b8891b002615b4015802180321a641008916802700ac02980131a4e2c5c20480130042014c693891900562c5c329824d03ae1b4c03b40138042014c015806305b624040188059162e004c2548a5111260bec038403180a600ac031890105b60084738809f028d008601580530042194c28e80311a4e2c5c0bd80779216214c17b8b7b06ee04ea018c02b00a6008427c80310942018c1058d890c8a031c1aa40638056014c0b28b1706ee244202cc4a9162e294a029c2150042014c329802b1cd61f0c3e487cb0ec61dd43c38031123209345bd81d70da6091c2de81a5022e0162029c21500a5016649f894f071a2182029c0311cd61f0c010802b00b2243c3298b7b1cd61f2c3c387c30eea1d8c0298063044a0a840dc40639cd61f0c3ba876300ee0bdc0318a2880ef39ac3e18775111a225444182dd0e51014e4298d8300a500c6329803116f5018e724817f1105014e3fd81ff0fee014c3f540598a3a05c4389402180c60b6c0158021120204dc5f289191236128403b402180c60b6c02c80211236243c257809f923201de73587c90d521f0c3d08653049a171412c8109052a17da010c05900c600ac28e80210566048c3698bbf1322028c20f80a501ad008610a802b00c6008402cc063005616d415d85650d76016425786531232093478e82c311e901662da85650c62016459740718b8a276c088849f052a3912010c021079a05ac2d786531cd62dec3e187cb013e2f243c38071066602c40cc81951aa9018e015816f0ca6073c0318077026e2f9448c82cf094207f2031c02b0156018c0d782470b7a07840f381170f9239ac1f984af0909079e393889a83c328b417b889c835f194c33281e680c7073c01580ab02de0f340f881af00c6078425c818101fe0b420f8c6530cca091c0f3c21716f5073e329802b09f2059478e8207121d02ae5c1802b057602ac329802b0cca2dec2508be5042d0736625854518a506f61158226818f08ac06341af8246018c0b7831a834b16f41538437058d066e16c83fa832b10e41c2405f8b7a017c15984310872109c4f3821c80bf086402f406380c60d2c3a841799dda))) (q (q (ReplayFast.packedGroup 6 0x94c48d4025807601a4014802503ca012c1ac802b00e600143f9835b020e01f405a8055010e347c033862d101e006448e4067807600a4002802503ca012c3f9835b05a207b41ac806701b600342d6847080cf00ec0348029000a00ac012807303ca012c3f9835b00fa0d6468e80a9020e02d402a80871a3e019c32580710a1a11fc098891680ab0b441ac8d1d015200940f281ed0d32067c02a8d61018e036c21a808b00e102d6091848880fb0c5448e89170d3215bc48d404b86b2012c16887dd0fc208c4186404b86b2190c15b80bf021e3a8403e804b0a61019e68e80a9004a07b400282e305a2032405d80db016a1fcc095835902520334199890f00ce3e6a066c469123902ee01281e5000a3a841d48d1a815312dc5cf402980d200ec3f981d5122202a425580ef069a214c0d8802905fe02ec07980df1726120205dc2d105aa0adc1be40a9922204ac041c083121d01a601d83590fe63a6474b86970cee05d477083df0c7618dc25081d703da079416880c913ae02a42d98055132e105c06d8333071e0a4445085c100d202ec4bd8a3d0932224a05dc2c102361c2c448829d049e25e2054c0c9018a3664488403b81361fcc74b867702ea3b8431b80a9170619fc4cb803b072e17ec07d8113025902a633b84a11dc205d474c80a90fe6031404180bb139103165178a4701b2290a05dc09f122102a62dc83490a6218dc74b809a813f12c432d8b4f013e1d8c0908e0c813f06145a740718da62efc3d480b700e1026e27c891c81230d3423440858cae0d4c2348091027610941d78d5680bb1c9409f40498d560ae42fc402f8c4604541eb84e2805b1b4c5df8d1b016e2522015c02503860c0479b80259dc2253403a891c800b0094002802b0a723b74016804a8057009401585bb005e0124025c68714f60c4414082ac805f00bc016c0a714f500ae1cb834d06a20e0c1c98333004a00144a680751e6a3b8423b85331de600ac3218b931f863bc44ae80b5017a22b408582d30d7200bc0c4807f0102033406b85e5018a0e62015cef3053e0822012c00509b219fc1c18351072e3bc45c9810b033e012a002c025000a16cc015827b00e600b43258b9300aa3b8c0a881c507260e0c0cf89c3009601741f5810d02a9017634c805d062236b458d4025800a16cc015802d17263b8c1c986da800b02ec297852b067e0d2404f802b04f601cc7708ea102c6346c00281c50b4612fc02483930706009400c827b013608f4708827b115a03e447840258b4638440c7895d04f6009409c8497115a03d40544025831e257423b802511e20f540438659061a064417f80851c710096012893501ca0f8462a8541189903160c480d701ee00940e683e11566170c5584005817600ac75081c50a5e14ac13d8073018a0a3c00240c5805602ec750827b0a5e14ac03981c5000a178432e830c8177027c015802d172605c424585310176012421f808714f502ee016809f009200ac5c9848b0a621a1c25f83a306e20db400d81c5074a0e4204dc95d0936006438987b31236243405d809a81530314674409f805600b45c9809f053614c204fc02b005a012c054808100fe1a7413d80731dc20e0c1a4834d067e3a841cb852f1a36071436a844901c209fc084804b089202a435c847711e213e406a402b805a027c1c18397012a14ac297834d06920e4c13d80731dc200ac025869d089203b4084c95d08b20f144ad40ed805a012c224869d04f603b448d8459078903b64b0811f078a03b409a882b01ed03b6277823881af04f443140d5831e03d4012c27901ee339c639802518ad00ae1c18393002e005413d810b00923cf407680d501ae052c350802b115a178448b88f101f2063c07a80c481f3006407b891b121a171c1f08c56805700ac20c8ecb09d61cbc044821f04c103de6648cef0a8a337a07ac93501ca10a44b040ed82163e02072cccb0a823382062ccef18ae0f8451d4095813e0e4c00b8015005a067c04a802f10e217ea04fc09f0216005425f827b038201cc0168ee1014217ec0fa8b830a063bc41ae891d0ca6006448d80bb1dda1f943c88547122d02ee2e385c512b1028600b801510e1027e0e08017005a3b8435c804b0d3a0204054809f0bf616ec1ff83d513a21b7427c8116813f01f403f81c1002e00545e884b9045e0b4418680b71e31025e1ed84ec80e303e407b80370da5019607c80f5017611b2031c29f19f50086010891480a70604231801a809b078c0f584da8087346c03c403d807a01c4296877703c607ac1ab8bc1070e02dc0628043012e3b42021c03d070e01c429687771dd20e7c20785bb012e0134021872f0342050a021c3871d4a3e14186403d86ae00f42dd804317820e1c05b805300c60472029cbc1070e02dc03285bb00a6027c072816701d901c60da8109178202dc1c3403d80ca14341ab8071096625b401e86dc80e314343b88bc1070e02dc03882e70142088c1a140718a5a01c40b1417b8cba09820bcc5bb044a0382088c585022104062c2810082e731f463f8019031d05c65c989bc82df1334276416b80561382042c08517da222a0b2c50d0ee20894178897102e5057e0f48078828f051c0af89c282c707ac0f1801a82bf057c3028310825704ac22c84e880d328c40348a2e82bf16cc0a386da82a7071c0a9414f9be618520a3c5b3028e) (ReplayFast.packedGroup 6 0x168c0e285a1079e3a841438071014a25c43368283011209b427a80050922092c0234015802a16b4286869914fa26a401a802302d5005603f81c1067e005428685ad00e23cd400e85d5028e2a140e281811d4226dc02984e709c203fc0618169017a13d404a8283090604bc0a087f2803b007c00e8035879e1084272401f803e008e03f8f350c72191422e84df01820134142401f8b5a14340b583cf003b347c186401b810206ac6ca8eab0111005628685ad00e23cd40da83cd015a007414481c50302006c4538ba5002a05b42108f530802066c0a6400983820cfc286849312261a5c2d680711e6a007c039800906e60dfc0678383004607140c0801b006a083c01c845104d237cc034891b07de0f1201ccdbb016e0b440a080a6806b01fc33d859d0aae030c27340238382244c00f8009070614341bf8073067e275c249880f0ab201fc489850d0b5a01c433d8023006a191c25c80a6806b3cd406080a6804701fc28685ad00e23cd433d80230c8a1174060804d028a02840b08a62804701fc32381c9097225c415e815308ad007e2d680630169002603f850d0b5a275c79a83d902fa19ec0338efd0ac217742ef801f007e124c34b81c10666075c1f7802300121a7458d8105140e0ba404f84870916057442988f5121e00d407440239e6a0f640be867b00ce15842ee84930d2e0fbc2e081c1061a008c2718dbb00720b447c080a6807f0eac1968b0b14c6011a00fc5611e6a0f640be867b00ce177405c81c10942170424986970996007c27181271f0200e60e0833f0a1a0ccc79a80c9016e122c68d803902ce10343868f9b1a0207e449b401f80fe05f433d8f3507b2019c24984cb023215842d68efd039607041cb838f0942177c2ee850d0c8e194429d83330b1a137427a80230352064c04f830d046e122c00480af122200fc00f8951121d00fe043879b04ee324c64e8c0d007e313a043c0870116301c647803f192d022e13981031902023c6464087988a09cc623401f8116021c202801f18722fac04e8e08803f024c00f8e0b180e23245fa4087810e32446248c9881171e6c0458c0f18a2333c77d8c848117101445b809d011502e604b84e0806716142d9831d086e054437283490a1a00cc1ff40b5917e266203fc64b0c92193c03f40b38782243a058c027000502a62c18d9d0b06013a053c0270fe5029646c81b28143192c05c409f89120c3204cc69707be01744d640838b0a16cc007807d09ad003e00780a08103178453e828f02f20eca03fc021123901de48d83b9123901ae112816501050176264803a8097130c01d402780ba23d40138d770986012c488405d8232026a02ac07f010210f415580dc80771a5c69285890075012619d80768077246c02a8fa10fce1aa42e3869709823492013c6971a4a162448d86971a4a161c48a869700aa349401385c7066615a4181878b0f1a34043d98048804f1a5c5e689110d2e19cc31c8d25004e01542c3805d05860d8c236803a80bb01542e386971a4a15a433986511c721c4c3c940558a4e245a013c697179a2a0404c80a500aa01740698893004e227202ec09f121d0156052809f15021a5c339863b01920b4431a85271a4a2f34324805d00d628f452388150b0e12ac52080c506c6342402a406b81922a0402e80a501321a5c5e680d100d6205a052c09f01322a0406485271486034c068889900ba206a04fc6970ce618e4064846e81331a5c339863b01920b4447a405d8d2e19cc31d8bcd1d1e088418a813f00ba0a040538dbb034e003c23082ad070e37e478c406b81a20324013881f1d1e0bfc035813e804f128c7d085c7014a1f8c214878d004e3dac164818280bb1a5c02e8310812312a4488408d9be6264412d408b811602640498be881172ff40468c3c810f330465f8c8301663242041c50d06520384224817a80d31a64034406580ca11d203ac20d00e9011e02387f280c7055c0314015802a0b7a03ec1ed08f901a60348f3480830d4c67c8478802706ec0e882628007000c26184c51001000e0018013123500a61ee80068027004c00c85ab0cf21a644c24013896e131440b802900261314250807d0b661eac31e804109f101f632b866b0f861fb43718795135e170421287a7101100a62628029067a1fc2014c4c5057e00a42d9811080071314250865300fa020c33587c11a02000c043808b06423e8441486e5108d022e1a684b7098a128441188370b721b940718834810f000c1a684a10ca6020c33587c11a0201f425b84c5038215ec3fc850d0dc63e842e088270162021441d40038026128432980830cd61f0468087c30eea01f425b84c5104a20cc37183211f4217044218841000604dc1d78838810713142b880910ff901f626284a100fa020c2b887fc810710a43ca407d894210a41a684690f2901c6315853280d316ac0a7880e80cf192c0a4405591ea23840ed8914809f009474b865f12221fcc01286770942130c041404b91ea027c487403b9b322902012c025005b2474015c013122900a6009804e804b00ec01281b504aa00a434c8100805300ec1ac802506720adc03481b5129a079412a8349038200b412387f310a606c402580291222374c07340298692070437285e1000a0d6c0b98469024a063c602402580d200ec48680291a3a00ac03980a90256009405f891d122e)) (q (ReplayFast.packedGroup 5 0x24740158003000201e40f281ed0ad211a419f8871009d000e00380050ca6000c33587c5032e2382003c005000200ac03c81e503da001c00b807d0012246a002c0050121002600289110056000403c81ed03ca001c19f84691cd61f2c3c387c10eda0c5c32986e30b92171c7a6800901de1e5410d842d02b60a2c3d8890e8013217c3728856800f0a8c429400580560014000807903ca0c040f680071a4e003c04188711d422e4c48d836d0d7a0ebc3328217122e1cb448c400780321fcc48c84b5122e172c6814005800201e40f283010cca001408c84b5122e00942b48585194a246a002c50d0b5a000403c81e5060234740f687f31a4e003c04188711d4211c448d804906da1af405583af122635b4496805b1275000e000815f00550006010800502ee029c47a800911c2000c0228033033e243c486800700da034c028800080070024470800511ea0bec32980a70cca000c48780d30e261bf43e187650166244425f800b121a1b9403b82170cd5002e0bb83dd00520144037800182960002001c00911c2001447a82fb0ca6029c00184c500ea24340eb8e1f107e0562004c00511ea0bec5c1891b0016201c004400b800a23d417d800b121a1c343a587130f662e0c48d86fd0eca358c0bb800703c6075c2dd890f0166034c4888b7302660b2c51b83011216189c334806b04ae2462005cb831236001447a82fb0dca00260c18916800b214c3328021014e23d432981ad121e085c002866b1e3a0be44708b83007a246c018890c800b15a400c84690b5a0ccc0048913000a01fc5c240038096000c01680b10035000e48e802b00fe000c58b84ed002a004c1a386e50b720a9400880fd0cc607940f6804119f20a5c005832f036a0b341d086830c8d006e2dc801500260d1c2368d1300ca19047614015923a082c0758021123a000c4898b17010a2442009c33d068e264c04d400380061b94016400380262f941cd80150792000c1a38bc70036007406f8043123900760588be48037162c15d8026802b0c8c124858a80270d1c1038b1700261ae400d8015074d006e2278b1708620fc404b82a880272f94001802700fe113c1a38bc70cf62c5c07880f301be198c00d85bd00be2ebc1a080130855006e1a38bc701e603c41038be5037e006c6a0839d0629006e1a38bc701e6037c0b88b1717ca081c01788d306b6000a00ac44f11720aa420e80968013147c78283af0ec22e9c6808520800b244c00485ad0a1a00542d18f3503820cfc0e28071000a26dc6f9830c800b3cd42d6850d002a168c0e280710b420f3c1438699000a37c400d8b6508a1001603f81c1067e3cd42d6850d002a) (ReplayFast.packedGroup 3 0x800300ba029a001c0010d2e0c440008d7700ba0844001800506121fcc003809900ad001e00080031aee0174108800506121fcc01d83a100ad001600082b30076130c02e8bbf0da600dc00283bf05de1a5c4d687f31aee0f9c03d80cb00ad0016000805d0d2e1b4c4d687f31aee001c002816f00ad001e5df80db05661b4c1778d49000e0004369808d07cd000e000803b098601742be80a910d616240018b830c7618dc1ef80a300b20024183806100190026000858900ba35dc18480990fe6084402b400780023a842c381c105620032002c1671225000e34c80548003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28740 : (runProg 6 (evenMask 217) (s28740,get4 s28740 0) p28740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h46 h47 h48 h54 h58 h63 h64 h69 h80 h84 h91 h94 h96 h100 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4129 u20 20) u27 27) u84 84) u91 91)
  have u67 := (R (R (R (R Z4130 u20 20) u27 27) u84 84) u91 91)
  have u5 := (R (R (R (R Z4131 u20 20) u27 27) u84 84) u91 91)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4766 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z942 u3 3) u20 20) u27 27),Z5384,(R (R (R Z942 u3 3) u20 20) u27 27),(R (R (R Z942 u3 3) u20 20) u27 27)⟩,⟨Z1977,(R (R Z6790 u47 47) u80 80),Z1977,Z1977⟩,Z2911⟩,⟨⟨(R u71 Z322 71),Z4944,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5574,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,Z7215,Z2220,Z2220⟩,(R u126 Z3195 126)⟩,⟨⟨Z493,(R (R Z5082 u20 20) u84 84),Z493,Z493⟩,⟨(R u63 Z1569 63),Z5866,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R u48 (R Z2480 u46 46) 48) u64 64),Z3517⟩,⟨⟨Z663,(R (R Z5217 u27 27) u91 91),Z663,Z663⟩,⟨(R u100 Z1847 100),Z6368,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u100 Z2700 100),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4811 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,Z5412,Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6890,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),Z4969,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z5729,Z1212,Z1212⟩,⟨Z2242,(R Z7442 u80 80),Z2242,Z2242⟩,Z3322⟩,⟨⟨(R u28 Z552 28),(R (R Z5105 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1675 1),Z6080,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2576,Z3568⟩,⟨⟨(R u71 Z742 71),Z5274,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1864 100),Z6468,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2766,Z3803⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4889,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1082,(R (R Z5467 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2083,(R Z6956 u47 47),Z2083,Z2083⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z428 65),Z5027,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1291 28),Z5765,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2278,Z7600,Z2278,Z2278⟩,Z3378⟩,⟨⟨(R Z596 u92 92),(R (R Z5155 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1743,Z6180,Z1743,Z1743⟩,Z2623,Z3647⟩,⟨⟨(R u1 Z830 1),Z5308,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1895 u5 5),(R Z6592 u47 47),(R Z1895 u5 5),(R Z1895 u5 5)⟩,Z2825,Z3858⟩⟩,⟨⟨⟨Z291,(R (R Z4918 u20 20) u84 84),Z291,Z291⟩,⟨(R Z1126 u94 94),(R (R Z5495 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,(R Z7075 u80 80),Z2145,Z2145⟩,(R u121 Z3058 121)⟩,⟨⟨Z477,(R (R (R (R Z5058 u20 20) u27 27) u84 84) u91 91),Z477,Z477⟩,⟨(R Z1472 u61 61),Z5805,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2342 u110 110),Z7826,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3447⟩,⟨⟨Z629,(R (R Z5190 u20 20) u84 84),Z629,Z629⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z6284 u47 47),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2662,Z3707⟩,⟨⟨Z895,Z5337,Z895,Z895⟩,⟨Z1928,Z6700,Z1928,Z1928⟩,(R Z2872 u127 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5391,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2917⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4949,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1171 71),Z5581,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,(R Z7294 u80 80),Z2226,Z2226⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z5086 u20 20) u84 84),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6008,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u57 Z2518 57),Z3524⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5230,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1851 100),Z6400,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u100 Z2709 100),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4855,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R (R Z5423 u27 27) u91 91),Z1064,Z1064⟩,⟨(R u48 Z2044 48),Z6895,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),Z4974,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,Z5741,Z1224,Z1224⟩,⟨(R u48 Z2248 48),(R (R Z7476 u47 47) u80 80),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3335⟩,⟨⟨(R u28 Z556 28),(R (R Z5111 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1695 65),Z6100,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2586 u54 54) u58 58),Z3593⟩,⟨⟨(R u71 Z749 71),Z5286,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1868 100),(R Z6484 u47 47),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2771,Z3818⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4898,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1098 u54 54),(R (R Z5471 u27 27) u91 91),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2093 57),Z6966,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z440,Z5034,Z440,Z440⟩,⟨Z1305,Z5776,Z1305,Z1305⟩,⟨(R u100 Z2288 100),Z7625,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3386⟩,⟨⟨Z603,(R (R Z5166 u20 20) u84 84),Z603,Z603⟩,⟨(R u100 Z1750 100),Z6200,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2635,Z3663⟩,⟨⟨(R u65 Z847 65),(R (R Z5318 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6628,Z1902,Z1902⟩,(R u63 Z2834 63),Z3862⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4923,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1132 7),(R (R Z5503 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7158,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u28 Z3091 28)⟩,⟨⟨Z481,(R (R Z5064 u20 20) u84 84),Z481,Z481⟩,⟨(R Z1495 u94 94),Z5825,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2438,Z7842,Z2438,Z2438⟩,Z3470⟩,⟨⟨Z638,Z5199,Z638,Z638⟩,⟨(R Z1791 u3 3),(R Z6304 u80 80),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2666,Z3713⟩,⟨⟨Z908,Z5367,Z908,Z908⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6716 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2876 u127 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4796,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5395,Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z6868,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2924⟩,⟨⟨(R u7 Z337 7),(R (R Z4956 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5712,Z1182,Z1182⟩,⟨Z2234,Z7327,Z2234,Z2234⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z541 u67 67),(R (R (R (R Z5093 u20 20) u27 27) u84 84) u91 91),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z6032,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,(R u121 Z2542 121),Z3545⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5260,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1856 100),Z6424,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R Z2740 u54 54) u61 61),Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u69 69),(R (R Z5455 u27 27) u91 91),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u100 Z2057 100),Z6899,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z389 1),Z5008,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5748,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2255 48),Z7504,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3353⟩,⟨⟨(R u28 Z563 28),(R (R Z5144 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1706,Z6136,Z1706,Z1706⟩,Z2607,Z3609⟩,⟨⟨(R u48 Z771 48),Z5290,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1873,Z6512,Z1873,Z1873⟩,(R u126 Z2807 126),Z3826⟩⟩,⟨⟨⟨Z267,(R (R Z4905 u20 20) u84 84),Z267,Z267⟩,⟨Z1103,(R (R Z5477 u27 27) u91 91),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6977,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3018⟩,⟨⟨Z456,Z5045,Z456,Z456⟩,⟨(R (R Z1337 u92 92) u94 94),Z5781,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7723,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3424⟩,⟨⟨Z615,(R (R Z5170 u20 20) u84 84),Z615,Z615⟩,⟨(R u100 Z1754 100),(R Z6224 u47 47),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2647,Z3674⟩,⟨⟨(R u65 Z854 65),(R (R Z5323 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z6652,Z1914,Z1914⟩,Z2848,Z3873⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5538,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,(R Z7171 u47 47),Z2186,Z2186⟩,(R Z3119 u92 92)⟩,⟨⟨Z485,(R (R Z5069 u20 20) u84 84),Z485,Z485⟩,⟨Z1499,Z5830,Z1499,Z1499⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7849 u47 47),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3489⟩,⟨⟨(R Z647 u69 69),Z5204,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u100 Z1796 100),(R Z6324 u80 80),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2677,Z3722⟩,⟨⟨(R Z912 u84 84),Z5371,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1954,Z6744,Z1954,Z1954⟩,Z2885,(R (R Z4752 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4807 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u5 5),Z5406,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u71 Z2018 71),(R Z6886 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2928⟩,⟨⟨(R u7 Z341 7),(R (R Z4961 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u32 32),Z5717,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2238,(R Z7418 u80 80),Z2238,Z2238⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z546,(R (R (R (R Z5098 u20 20) u27 27) u84 84) u91 91),Z546,Z546⟩,⟨(R u1 Z1663 1),Z6052,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2550 121),Z3550⟩,⟨⟨(R u7 Z713 7),Z5266,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1860 100),(R Z6440 u47 47),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2757,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5460 u27 27) u91 91),Z1077,Z1077⟩,⟨(R u100 Z2069 100),(R Z6933 u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z421 65),Z5017,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5757,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2271,Z7545,Z2271,Z2271⟩,Z3372⟩,⟨⟨Z574,(R (R Z5149 u20 20) u84 84),Z574,Z574⟩,⟨(R Z1735 u36 36),(R Z6160 u47 47),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2612,Z3633⟩,⟨⟨(R u1 Z814 1),Z5303,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z6532,Z1885,Z1885⟩,(R u126 Z2815 126),Z3830⟩⟩,⟨⟨⟨Z286,(R (R Z4911 u20 20) u84 84),Z286,Z286⟩,⟨Z1118,(R (R Z5483 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R Z7038 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z470,Z5051,Z470,Z470⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z5791,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2332,(R Z7812 u47 47),Z2332,Z2332⟩,Z3430⟩,⟨⟨(R Z623 u5 5),(R (R Z5183 u20 20) u84 84),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1758,Z6244,Z1758,Z1758⟩,Z2656,Z3689⟩,⟨⟨Z873,Z5332,Z873,Z873⟩,⟨(R Z1922 u69 69),Z6672,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2857,Z3877⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4937 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5557,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z7198 u80 80),Z2198,Z2198⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z489,(R (R Z5077 u20 20) u84 84),Z489,Z489⟩,⟨(R u62 Z1518 62),Z5855,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u48 Z2472 48),Z3501⟩,⟨⟨Z653,(R (R Z5212 u27 27) u91 91),Z653,Z653⟩,⟨Z1808,(R Z6348 u80 80),Z1808,Z1808⟩,Z2694,Z3738⟩,⟨⟨(R Z916 u84 84),Z5377,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1972 u110 110),(R Z6761 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4759 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4769 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z943 u3 3) u27 27),Z5386,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1981 7),(R Z6791 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2912⟩,⟨⟨(R u71 Z330 71),Z4946,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5575,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2221,Z7222,Z2221,Z2221⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z5083 u20 20) u84 84),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5869,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,Z2507,Z3519⟩,⟨⟨(R Z677 u46 46),(R (R Z5218 u27 27) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1848 100),Z6376,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2703,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,Z5413,Z1056,Z1056⟩,⟨Z2024,Z6892,Z2024,Z2024⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z363 71),Z4970,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1217 96),Z5730,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2243 48),(R Z7443 u80 80),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3325⟩,⟨⟨Z553,(R (R Z5106 u20 20) u84 84),Z553,Z553⟩,⟨(R u65 Z1689 65),Z6084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2581 u54 54) u58 58),Z3570⟩,⟨⟨(R u71 Z745 71),Z5275,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1865 100),Z6472,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2767,Z3805⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z4890,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1084,(R (R Z5468 u27 27) u91 91),Z1084,Z1084⟩,⟨(R u57 Z2086 57),Z6957,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z430 65),Z5030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1299 28),Z5766,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2282 100),Z7612,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3382⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z5157 u20 20) u84 84),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1744,Z6184,Z1744,Z1744⟩,Z2630,Z3649⟩,⟨⟨(R u65 Z840 65),Z5310,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u5 5),Z6600,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2826,Z3859⟩⟩,⟨⟨⟨Z292,(R (R Z4919 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1127 u94 94),(R (R Z5496 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R (R Z7079 u47 47) u80 80),Z2151,Z2151⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨Z478,(R (R Z5059 u20 20) u84 84),Z478,Z478⟩,⟨Z1484,Z5811,Z1484,Z1484⟩,⟨(R Z2344 u110 110),(R Z7830 u47 47),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3456⟩,⟨⟨Z631,Z5194,Z631,Z631⟩,⟨(R (R Z1788 u3 3) u36 36),Z6292,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2663,Z3708⟩,⟨⟨Z897,Z5338,Z897,Z897⟩,⟨Z1931,(R Z6704 u47 47),Z1931,Z1931⟩,(R Z2873 u127 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4790,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5392,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1993 7),Z6817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2920⟩,⟨⟨Z334,Z4950,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5582,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,(R Z7300 u80 80),Z2230,Z2230⟩,(R u63 Z3229 63)⟩,⟨⟨Z523,(R (R (R (R Z5088 u20 20) u27 27) u84 84) u91 91),Z523,Z523⟩,⟨(R u96 Z1641 96),Z6016,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u121 Z2535 121),Z3528⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5233,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1853 100),Z6404,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2714 u84 84),Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R (R Z5427 u27 27) u91 91),Z1067,Z1067⟩,⟨(R u48 Z2045 48),Z6896,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z370 71),Z4975,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1228 96),Z5743,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2249 48),(R Z7481 u80 80),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3337⟩,⟨⟨(R u28 Z558 28),(R (R Z5112 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1698 65),Z6104,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2596,Z3594⟩,⟨⟨(R u71 Z751 71),Z5287,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1869 100),Z6492,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u126 Z2800 126),Z3823⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4899,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1100 u54 54),(R (R Z5473 u27 27) u91 91),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2095 57),Z6969,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z450,Z5042,Z450,Z450⟩,⟨(R Z1313 u58 58),Z5777,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2291 u112 112),Z7626,(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3388⟩,⟨⟨Z605,(R (R Z5167 u20 20) u84 84),Z605,Z605⟩,⟨(R u100 Z1751 100),Z6208,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2642,Z3670⟩,⟨⟨(R u65 Z849 65),(R (R Z5319 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z6632,Z1903,Z1903⟩,(R u63 Z2836 63),Z3863⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4926,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),(R (R Z5504 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7161,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z482,(R (R Z5065 u20 20) u84 84),Z482,Z482⟩,⟨(R Z1496 u94 94),Z5826,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2440,Z7844,Z2440,Z2440⟩,Z3471⟩,⟨⟨Z641,Z5200,Z641,Z641⟩,⟨(R u100 Z1792 100),(R Z6308 u80 80),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2667,Z3715⟩,⟨⟨Z909,Z5368,Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z6718,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2877 u127 127),(R (R Z4733 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u5 5),Z5403,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u71 Z2012 71),Z6879,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2925⟩,⟨⟨(R u7 Z338 7),(R (R Z4957 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,Z5713,Z1198,Z1198⟩,⟨Z2235,Z7334,Z2235,Z2235⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R (R (R Z5094 u20 20) u27 27) u84 84) u91 91),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z6036,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,(R u121 Z2544 121),Z3546⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨(R u100 Z1857 100),Z6428,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2741 u54 54) u61 61),Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4870,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),(R (R Z5456 u27 27) u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2059,Z6900,Z2059,Z2059⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5750,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z7539,Z2258,Z2258⟩,Z3355⟩,⟨⟨Z564,(R (R Z5145 u20 20) u84 84),Z564,Z564⟩,⟨Z1712,Z6144,Z1712,Z1712⟩,Z2608,Z3611⟩,⟨⟨(R u48 Z773 48),Z5298,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1874,Z6516,Z1874,Z1874⟩,(R u126 Z2809 126),Z3827⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R Z4906 u20 20) u27 27) u84 84) u91 91),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1105,(R (R Z5478 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z7020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z459,Z5047,Z459,Z459⟩,⟨(R Z1339 u94 94),Z5783,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7728,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3425⟩,⟨⟨Z618,(R (R Z5178 u20 20) u84 84),Z618,Z618⟩,⟨Z1755,Z6232,Z1755,Z1755⟩,Z2648,Z3675⟩,⟨⟨(R u65 Z856 65),(R (R Z5324 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u69 69),Z6656,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2852,Z3874⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4932,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5545,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u110 110),Z7172,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z3120 u92 92)⟩,⟨⟨Z486,(R (R Z5070 u20 20) u84 84),Z486,Z486⟩,⟨(R u62 Z1507 62),Z5832,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7851,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3491⟩,⟨⟨(R Z649 u69 69),Z5206,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u100 Z1797 100),(R Z6328 u80 80),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2689 u20 20) u36 36),Z3733⟩,⟨⟨(R Z913 u84 84),Z5373,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R Z6749 u80 80),Z1957,Z1957⟩,Z2888,(R (R (R (R Z4753 u20 20) u27 27) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4808 u27 27) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1050,Z5408,Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z6887,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2929⟩,⟨⟨(R u7 Z342 7),(R (R Z4962 u27 27) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5720,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2239,(R Z7421 u80 80),Z2239,Z2239⟩,Z3318⟩,⟨⟨Z547,(R (R (R (R Z5099 u20 20) u27 27) u84 84) u91 91),Z547,Z547⟩,⟨(R u1 Z1666 1),Z6056,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2551 121),Z3551⟩,⟨⟨(R u7 Z716 7),Z5269,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1861 100),Z6448,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2758,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R (R Z5462 u27 27) u91 91),Z1078,Z1078⟩,⟨Z2072,(R Z6939 u80 80),Z2072,Z2072⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z422 65),Z5018,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5758,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R Z7554 u47 47),Z2272,Z2272⟩,Z3373⟩,⟨⟨Z581,(R (R Z5152 u20 20) u84 84),Z581,Z581⟩,⟨(R u100 Z1739 100),Z6168,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2613,Z3642⟩,⟨⟨(R u1 Z817 1),Z5304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z6576,Z1888,Z1888⟩,(R u126 Z2816 126),Z3833⟩⟩,⟨⟨⟨Z287,(R (R Z4912 u20 20) u84 84),Z287,Z287⟩,⟨Z1121,(R (R Z5484 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z7055,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z472,Z5052,Z472,Z472⟩,⟨Z1447,Z5792,Z1447,Z1447⟩,⟨Z2334,Z7821,Z2334,Z2334⟩,Z3443⟩,⟨⟨(R Z625 u5 5),(R (R Z5184 u20 20) u84 84),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1763,Z6248,Z1763,Z1763⟩,Z2658,Z3690⟩,⟨⟨Z882,Z5334,Z882,Z882⟩,⟨(R Z1923 u69 69),(R Z6680 u47 47),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2858,Z3878⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4938,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1149 7),Z5561,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u47 47),(R (R Z7199 u47 47) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z490,(R (R Z5078 u20 20) u84 84),Z490,Z490⟩,⟨(R u62 Z1519 62),Z5858,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z3503⟩,⟨⟨Z654,(R (R Z5213 u27 27) u91 91),Z654,Z654⟩,⟨(R Z1817 u67 67),Z6352,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u100 Z2695 100),Z3739⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z5378,(R (R (R Z938 u3 3) u20 20) u27 27),(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨(R Z1974 u110 110),Z6762,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4760 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4773,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5387,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R Z6792 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2913⟩,⟨⟨(R u71 Z331 71),Z4947,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5577,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2222,Z7233,Z2222,Z2222⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z515 u3 3),(R (R Z5084 u20 20) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u96 Z1581 96),Z5964,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2509 57),Z3521⟩,⟨⟨(R Z678 u46 46),(R (R Z5219 u27 27) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1849 100),Z6380,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u100 Z2704 100),Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4853,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,Z5415,Z1058,Z1058⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z364 71),Z4971,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1222 96),Z5738,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2245,(R (R Z7465 u47 47) u80 80),Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u28 Z554 28),(R (R Z5107 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1692 65),(R Z6092 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2582 u54 54) u58 58),Z3585⟩,⟨⟨(R u71 Z746 71),Z5277,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1866 100),Z6476,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2769,Z3806⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z4892,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1087,(R (R Z5469 u27 27) u91 91),Z1087,Z1087⟩,⟨(R u57 Z2089 57),Z6959,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),Z5032,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1300 28),Z5774,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2283 100),Z7621,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3384⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5162 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1746,Z6188,Z1746,Z1746⟩,Z2632,Z3651⟩,⟨⟨(R u65 Z843 65),(R (R Z5313 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z6604,Z1899,Z1899⟩,(R u63 Z2827 63),Z3860⟩⟩,⟨⟨⟨Z293,Z4921,Z293,Z293⟩,⟨(R Z1128 u94 94),(R (R Z5497 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7146,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3071⟩,⟨⟨Z479,(R (R Z5062 u20 20) u84 84),Z479,Z479⟩,⟨Z1485,Z5812,Z1485,Z1485⟩,⟨(R Z2345 u110 110),(R Z7831 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3458⟩,⟨⟨Z632,Z5197,Z632,Z632⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z6296 u80 80),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,Z2664,Z3710⟩,⟨⟨Z899,Z5363,Z899,Z899⟩,⟨Z1937,(R Z6708 u47 47),Z1937,Z1937⟩,Z2874,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4793,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z969 u67 67) u91 91),Z5393,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u7 Z1996 7),Z6820,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2922⟩,⟨⟨(R u7 Z335 7),(R (R Z4952 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5708,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,Z7320,Z2232,Z2232⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z526,(R (R (R (R Z5091 u20 20) u27 27) u84 84) u91 91),Z526,Z526⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R Z6020 u47 47),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,(R u121 Z2538 121),Z3531⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5258,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1854 100),Z6408,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2719,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u69 69),(R (R Z5428 u27 27) u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u48 Z2050 48),Z6897,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z386 u80 80),Z4976,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1231 u84 84),Z5744,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2252,(R Z7482 u80 80),Z2252,Z2252⟩,Z3351⟩,⟨⟨(R u28 Z560 28),(R (R Z5138 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1703 65),Z6120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2602,Z3595⟩,⟨⟨(R Z754 u80 80),Z5288,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1870 100),Z6500,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u126 Z2803 126),Z3824⟩⟩,⟨⟨⟨Z247,Z4901,Z247,Z247⟩,⟨(R Z1101 u54 54),(R (R Z5475 u27 27) u91 91),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2112 121),Z6970,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z452,Z5043,Z452,Z452⟩,⟨Z1322,Z5779,Z1322,Z1322⟩,⟨Z2295,(R Z7630 u47 47),Z2295,Z2295⟩,Z3390⟩,⟨⟨Z606,(R (R Z5168 u20 20) u84 84),Z606,Z606⟩,⟨(R u100 Z1752 100),Z6212,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2643,Z3671⟩,⟨⟨(R u65 Z851 65),(R (R Z5321 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z6636,Z1905,Z1905⟩,(R u63 Z2839 63),Z3866⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4927,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1137 7),(R (R Z5506 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u110 110),(R Z7164 u47 47),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3114⟩,⟨⟨Z483,(R (R Z5067 u20 20) u84 84),Z483,Z483⟩,⟨(R Z1497 u94 94),Z5828,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7845,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3472⟩,⟨⟨Z644,Z5202,Z644,Z644⟩,⟨(R u100 Z1793 100),(R Z6316 u80 80),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2668,Z3716⟩,⟨⟨Z910,Z5369,Z910,Z910⟩,⟨(R (R Z1950 u46 46) u54 54),Z6731,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2878,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4803 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u5 5),Z5404,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u71 Z2013 71),Z6884,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2926⟩,⟨⟨(R u7 Z339 7),(R (R Z4958 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5714,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2236,(R Z7411 u80 80),Z2236,Z2236⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R (R (R Z5096 u20 20) u27 27) u84 84) u91 91),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R Z6044 u80 80),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,(R u121 Z2547 121),Z3547⟩,⟨⟨(R u7 Z707 7),Z5263,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1858 100),Z6432,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R (R Z2743 u54 54) u61 61),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4871,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u69 69),(R (R Z5458 u27 27) u91 91),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z2062 100),Z6919,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u65 Z415 65),Z5013,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5753,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2261 48),Z7541,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3357⟩,⟨⟨(R u28 Z565 28),(R (R Z5146 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1729,Z6148,Z1729,Z1729⟩,Z2610,Z3613⟩,⟨⟨(R Z779 u32 32),Z5299,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1876,Z6520,Z1876,Z1876⟩,(R u126 Z2812 126),Z3828⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4907 u20 20) u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1108,(R (R Z5479 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z7021,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z467,Z5048,Z467,Z467⟩,⟨(R (R Z1340 u92 92) u94 94),Z5784,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7729,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3427⟩,⟨⟨(R Z620 u5 5),(R (R Z5180 u20 20) u84 84),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1756,(R Z6236 u80 80),Z1756,Z1756⟩,Z2649,Z3677⟩,⟨⟨Z859,(R (R Z5325 u27 27) u91 91),Z859,Z859⟩,⟨(R Z1920 u69 69),Z6660,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2854,Z3875⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4933,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5547,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u110 110),(R Z7189 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3121 u92 92)⟩,⟨⟨Z487,(R (R (R (R Z5073 u20 20) u27 27) u84 84) u91 91),Z487,Z487⟩,⟨(R u62 Z1509 62),Z5833,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7852 u47 47),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3498⟩,⟨⟨(R Z651 u69 69),(R (R Z5208 u27 27) u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1799 100),(R Z6332 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2691 u20 20) u36 36),Z3735⟩,⟨⟨(R Z914 u84 84),Z5374,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1963,Z6751,Z1963,Z1963⟩,Z2897,(R (R Z4757 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4809 u27 27) u91 91),Z35,Z35⟩,⟨Z1051,Z5409,Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6888,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2930⟩,⟨⟨(R u7 Z343 7),(R (R Z4963 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5727,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2240,(R Z7425 u80 80),Z2240,Z2240⟩,Z3319⟩,⟨⟨(R u28 Z549 28),(R (R (R (R Z5100 u20 20) u27 27) u84 84) u91 91),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2560,Z3564⟩,⟨⟨(R u7 Z719 7),Z5272,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1862 100),Z6452,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2761,Z3799⟩⟩,⟨⟨⟨Z141,Z4879,Z141,Z141⟩,⟨Z1079,(R (R Z5464 u27 27) u91 91),Z1079,Z1079⟩,⟨(R u100 Z2075 100),(R Z6941 u80 80),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u65 Z424 65),Z5019,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),Z5763,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u100 Z2276 100),(R Z7558 u47 47),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3375⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z5153 u20 20) u84 84),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u100 Z1740 100),Z6172,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2619,Z3644⟩,⟨⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u5 5),Z6580,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u126 Z2818 126),Z3837⟩⟩,⟨⟨⟨Z288,(R (R Z4915 u20 20) u84 84),Z288,Z288⟩,⟨(R Z1123 u94 94),(R (R Z5485 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z7061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z473,Z5054,Z473,Z473⟩,⟨Z1450,Z5793,Z1450,Z1450⟩,⟨Z2336,Z7822,Z2336,Z2336⟩,Z3445⟩,⟨⟨Z626,(R (R Z5185 u20 20) u84 84),Z626,Z626⟩,⟨Z1765,Z6252,Z1765,Z1765⟩,Z2660,Z3691⟩,⟨⟨(R Z885 u20 20),Z5335,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z6684,Z1924,Z1924⟩,Z2863,Z3879⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4941,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5562,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u47 47),(R Z7200 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z491,(R (R Z5079 u20 20) u84 84),Z491,Z491⟩,⟨(R u62 Z1520 62),Z5860,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z3505⟩,⟨⟨Z657,(R (R Z5214 u27 27) u91 91),Z657,Z657⟩,⟨(R u100 Z1845 100),Z6356,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2697,Z3756⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5379,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1975 u110 110),(R Z6788 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4762 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5388,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z6809,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2914⟩,⟨⟨(R u71 Z332 71),Z4948,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5578,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2223,Z7288,Z2223,Z2223⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R (R Z5085 u20 20) u84 84),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u96 Z1582 96),(R Z5972 u80 80),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u57 Z2512 57),Z3522⟩,⟨⟨Z683,(R (R Z5220 u27 27) u91 91),Z683,Z683⟩,⟨(R u100 Z1850 100),(R Z6392 u47 47),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u100 Z2706 100),Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1060,(R (R Z5421 u27 27) u91 91),Z1060,Z1060⟩,⟨(R u48 Z2032 48),Z6894,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z366 71),Z4973,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1223 96),Z5739,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2246,(R Z7472 u80 80),Z2246,Z2246⟩,Z3328⟩,⟨⟨Z555,(R (R Z5109 u20 20) u84 84),Z555,Z555⟩,⟨(R u65 Z1694 65),Z6096,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2585 u54 54) u58 58),Z3589⟩,⟨⟨(R u71 Z748 71),Z5279,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1867 100),Z6480,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2770,Z3808⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z4894,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨Z1093,(R (R Z5470 u27 27) u91 91),Z1093,Z1093⟩,⟨(R u57 Z2091 57),Z6962,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2964 121)⟩,⟨⟨Z436,Z5033,Z436,Z436⟩,⟨(R u28 Z1302 28),Z5775,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2284,Z7622,Z2284,Z2284⟩,Z3385⟩,⟨⟨Z599,(R (R Z5163 u20 20) u84 84),Z599,Z599⟩,⟨(R u100 Z1749 100),Z6192,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2634,Z3661⟩,⟨⟨(R u65 Z845 65),(R (R Z5316 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,(R Z6620 u47 47),Z1900,Z1900⟩,(R u63 Z2830 63),Z3861⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4922 u27 27) u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1129,(R (R Z5499 u27 27) u91 91),Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),Z7147,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u28 Z3080 28)⟩,⟨⟨Z480,(R (R Z5063 u20 20) u84 84),Z480,Z480⟩,⟨Z1487,Z5824,Z1487,Z1487⟩,⟨(R Z2346 u110 110),Z7832,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3469⟩,⟨⟨Z635,Z5198,Z635,Z635⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z6300 u80 80),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2665,Z3712⟩,⟨⟨Z907,Z5365,Z907,Z907⟩,⟨(R (R Z1945 u46 46) u54 54),Z6713,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2875 u127 127),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5394,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6824,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2923⟩,⟨⟨(R u7 Z336 7),(R (R Z4955 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5709,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z7323,Z2233,Z2233⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R (R (R Z5092 u20 20) u27 27) u84 84) u91 91),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6030,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u121 Z2541 121),Z3534⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5259,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1855 100),Z6416,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2735,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u69 69),(R (R Z5454 u27 27) u91 91),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2053 u36 36),(R Z6898 u47 47),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨Z387,Z4977,Z387,Z387⟩,⟨Z1235,Z5745,Z1235,Z1235⟩,⟨(R u48 Z2254 48),(R Z7488 u80 80),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352⟩,⟨⟨(R u28 Z562 28),(R (R Z5140 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1704 65),Z6124,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2605,Z3596⟩,⟨⟨(R u48 Z762 48),Z5289,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1871,Z6508,Z1871,Z1871⟩,(R u126 Z2806 126),Z3825⟩⟩,⟨⟨⟨Z265,(R (R Z4904 u20 20) u84 84),Z265,Z265⟩,⟨(R Z1102 u54 54),(R (R Z5476 u27 27) u91 91),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2115 121),Z6973,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z453,Z5044,Z453,Z453⟩,⟨(R (R Z1336 u92 92) u94 94),Z5780,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2313,Z7655,Z2313,Z2313⟩,Z3422⟩,⟨⟨Z609,(R (R Z5169 u20 20) u84 84),Z609,Z609⟩,⟨(R u100 Z1753 100),Z6216,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2646,Z3672⟩,⟨⟨(R u65 Z853 65),(R (R Z5322 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R Z6644 u47 47),Z1911,Z1911⟩,(R u63 Z2840 63),Z3868⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4928,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1139 7),Z5537,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u110 110),(R Z7167 u47 47),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3118⟩,⟨⟨Z484,(R (R Z5068 u20 20) u84 84),Z484,Z484⟩,⟨(R Z1498 u94 94),Z5829,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2449 u112 112),Z7848,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3475⟩,⟨⟨(R Z646 u69 69),Z5203,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1794 100),(R Z6320 u80 80),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2671,Z3719⟩,⟨⟨(R Z911 u84 84),Z5370,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1951,(R Z6733 u80 80),Z1951,Z1951⟩,Z2884,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4804 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1047 u5 5),Z5405,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u71 Z2016 71),Z6885,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2927⟩,⟨⟨(R u7 Z340 7),(R (R Z4960 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),Z5715,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2237,(R Z7414 u80 80),Z2237,Z2237⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R (R (R Z5097 u20 20) u27 27) u84 84) u91 91),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1659,Z6048,Z1659,Z1659⟩,(R u121 Z2548 121),Z3548⟩,⟨⟨(R u7 Z710 7),Z5265,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1859 100),Z6436,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2744 u54 54) u61 61),Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4872,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5459 u27 27) u91 91),Z1076,Z1076⟩,⟨(R u100 Z2068 100),Z6925,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5755,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2270 100),(R Z7543 u47 47),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3359⟩,⟨⟨(R u28 Z566 28),(R (R Z5148 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1732,(R Z6158 u47 47),Z1732,Z1732⟩,Z2611,Z3620⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨Z1879,(R Z6524 u47 47),Z1879,Z1879⟩,(R u126 Z2813 126),Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4910 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1114,(R (R Z5482 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z7036,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z469,Z5049,Z469,Z469⟩,⟨(R u28 Z1410 28),Z5786,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7809 u47 47),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3428⟩,⟨⟨(R Z621 u5 5),(R (R Z5181 u20 20) u84 84),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1757,Z6240,Z1757,Z1757⟩,Z2651,Z3679⟩,⟨⟨Z864,Z5330,Z864,Z864⟩,⟨(R Z1921 u69 69),(R Z6664 u47 47),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2855,Z3876⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4935,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5548,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z7195 u80 80),Z2189,Z2189⟩,(R Z3123 u92 92)⟩,⟨⟨Z488,(R (R Z5074 u20 20) u84 84),Z488,Z488⟩,⟨(R u62 Z1510 62),Z5835,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2453 u127 127),Z3500⟩,⟨⟨Z652,(R (R Z5211 u27 27) u91 91),Z652,Z652⟩,⟨Z1805,(R (R Z6340 u47 47) u80 80),Z1805,Z1805⟩,Z2693,Z3737⟩,⟨⟨Z915,Z5376,Z915,Z915⟩,⟨(R Z1971 u110 110),Z6760,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4758 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4810 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5410,Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z6889,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4964 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1210 96),Z5728,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2241,(R Z7439 u80 80),Z2241,Z2241⟩,Z3321⟩,⟨⟨Z551,(R (R Z5104 u20 20) u84 84),Z551,Z551⟩,⟨(R u1 Z1674 1),Z6076,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2563,Z3566⟩,⟨⟨(R u7 Z722 7),Z5273,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1863 100),Z6460,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2764,Z3801⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4880,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1081,(R (R Z5465 u27 27) u91 91),Z1081,Z1081⟩,⟨(R Z2080 u112 112),Z6955,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z427 65),Z5025,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5764,Z1288,Z1288⟩,⟨(R u100 Z2277 100),Z7573,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3376⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5154 u20 20) u84 84),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u100 Z1741 100),(R Z6176 u80 80),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2620,Z3645⟩,⟨⟨(R u1 Z828 1),Z5307,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1894 u5 5),Z6584,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2821,Z3854⟩⟩,⟨⟨⟨Z289,(R (R Z4916 u20 20) u84 84),Z289,Z289⟩,⟨(R Z1124 u94 94),(R (R Z5486 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2131,(R Z7069 u80 80),Z2131,Z2131⟩,(R u121 Z3047 121)⟩,⟨⟨Z476,(R (R Z5057 u20 20) u84 84),Z476,Z476⟩,⟨Z1461,Z5803,Z1461,Z1461⟩,⟨Z2339,Z7825,Z2339,Z2339⟩,Z3446⟩,⟨⟨Z628,(R (R Z5188 u20 20) u84 84),Z628,Z628⟩,⟨Z1779,Z6260,Z1779,Z1779⟩,Z2661,Z3696⟩,⟨⟨(R Z887 u20 20),Z5336,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z6688,Z1925,Z1925⟩,Z2864,Z3880⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4942,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5563,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2217,(R Z7201 u80 80),Z2217,Z2217⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z492,(R (R Z5080 u20 20) u84 84),Z492,Z492⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),Z3506⟩,⟨⟨Z658,(R (R Z5216 u27 27) u91 91),Z658,Z658⟩,⟨(R u100 Z1846 100),Z6360,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u100 Z2698 100),Z3758⟩,⟨⟨(R (R (R Z941 u3 3) u20 20) u27 27),Z5380,(R (R (R Z941 u3 3) u20 20) u27 27),(R (R (R Z941 u3 3) u20 20) u27 27)⟩,⟨(R Z1976 u110 110),(R Z6789 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2910,(R (R Z4763 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28740 ok28740)
