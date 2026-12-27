import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s29416 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264952087519248678956) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 1130525562998865952) (lf 97318121824421) (lf 97318121824421)) (node (lf 6510223437) (lf 7969732111551181389844) (lf 6510223437) (lf 6510223437)) (node (lf 3244301) (lf 8191246185913173721150) (lf 3244301) (lf 3244301))) (node (node (lf 139275) (lf 1035926877187522612) (lf 139275) (lf 139275)) (node (lf 35737416605737) (lf 7674476113383164837896) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033282596890) (lf 1044942875756363798) (lf 50033282596890) (lf 50033282596890)) (lf 3318163)) (node (node (lf 14563942549) (lf 8634085138372831739968) (lf 14563942549) (lf 14563942549)) (node (lf 4362592315) (lf 7231979435594699227144) (lf 4362592315) (lf 4362592315)) (node (lf 802852) (lf 7674701306558673305632) (lf 802852) (lf 802852)) (lf 1008918473160097803)) (node (node (lf 10625612834976808796176) (lf 1130507969201946632) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973352519) (lf 8781343810401557757964) (lf 5973352519) (lf 5973352519)) (node (lf 1974385) (lf 1044942876830105638) (lf 1974385) (lf 1974385)) (lf 6641602578033813061672))) (node (node (node (lf 1089541) (lf 954857684774584364) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 1130525563401519142) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933395) (lf 7674755343157132083220) (lf 5704933395) (lf 5704933395)) (node (lf 3227927) (lf 1044943978355015748) (lf 3227927) (lf 3227927))) (node (node (lf 5436088337) (lf 8043645209526441345082) (lf 5436088337) (lf 5436088337)) (node (lf 131954281685160) (lf 7969669054559328321544) (lf 131954281685160) (lf 131954281685160)) (node (lf 14832853149) (lf 7010510430214329516058) (lf 14832853149) (lf 14832853149)) (lf 981870486713761803)) (node (node (lf 85231410240267290920763402) (lf 8634085144969901506636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738289045536) (lf 7674737322161552801800) (lf 35738289045536) (lf 35738289045536)) (node (lf 127008828350631) (lf 8191291205416773091360) (lf 127008828350631) (lf 127008828350631)) (lf 1053962166686400523)) (node (node (lf 6644129827) (lf 1130507969470382092) (lf 6644129827) (lf 6644129827)) (node (lf 13758980291) (lf 8781397853597086302220) (lf 13758980291) (lf 13758980291)) (node (lf 1085498367919390896) (lf 8781623047872106397734) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 8486313014205142695976))) (node (node (node (lf 13221601413) (lf 8634085127377715462188) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1130525564072607792) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 1044923084546768918) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227941) (lf 8781587036667273412678) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 8265123232001670463546) (lf 14161240211) (lf 14161240211)) (node (lf 12148162708) (lf 7674566185375712411656) (lf 12148162708) (lf 12148162708)) (node (lf 15034212570) (lf 1044942876024799258) (lf 15034212570) (lf 15034212570)) (lf 1053936877918584843)) (node (node (lf 18143888187405) (lf 8634112170965712289876) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8781623031379431981064) (lf 15235326147) (lf 15235326147)) (node (lf 60480320979018) (lf 7969849213937586257956) (lf 60480320979018) (lf 60480320979018)) (lf 8486276978811053899804)) (node (node (lf 99517145063587) (lf 1130488178931875862) (lf 99517145063587) (lf 99517145063587)) (node (lf 360330306353922060) (lf 7453367388276404027404) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 1126035161941164210) (lf 7969903260431649685546) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 8855301938875533361192))) (node (node (node (lf 614411) (lf 8855301945472603127860) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 1130525565817438282) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 7305703369191469744150) (lf 53332287348821) (lf 53332287348821)) (lf 3260721)) (node (node (lf 12147925125) (lf 954868679890862144) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115739) (lf 7674593206973476683784) (lf 34638576115739) (lf 34638576115739)) (node (lf 1013431976714764496) (lf 7010510433512864399392) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1008908577555300359)) (node (node (lf 990879889489084556) (lf 8634112174264247173210) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 8191020978444014092300) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 7231916401692590342182) (lf 16175177901) (lf 16175177901)) (lf 8265096193911231774748)) (node (node (lf 11275657378) (lf 1130500273828397082) (lf 11275657378) (lf 11275657378)) (node (lf 8117504253868195217548) (lf 7969930265536739541004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 901214) (lf 7674755358550294872112) (lf 901214) (lf 901214)) (lf 1053934678895673384)))) (node (node (node (node (lf 548875) (lf 7527109346167288709164) (lf 548875) (lf 548875)) (node (lf 128104984289447) (lf 1130507971080994852) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223377) (lf 7453250299084138692628) (lf 6510223377) (lf 6510223377)) (node (lf 3162383) (lf 8191264200311683235902) (lf 3162383) (lf 3162383))) (node (node (lf 385035) (lf 8486484157588052852788) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 7453151213295266594824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510733439131) (lf 7674755344256643710998) (lf 121510733439131) (lf 121510733439131)) (lf 3309935)) (node (node (lf 972865490509791368) (lf 8265096220299510841420) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228341807) (lf 7969849198544423469064) (lf 4228341807) (lf 4228341807)) (node (lf 61029808365607) (lf 7453367399271520305184) (lf 61029808365607) (lf 61029808365607)) (lf 116554004594699)) (node (node (lf 10625756967207516225552) (lf 1130522262853320712) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436383241) (lf 7453205258689818394636) (lf 5436383241) (lf 5436383241)) (node (lf 62129789599792) (lf 1044943976341749798) (lf 62129789599792) (lf 62129789599792)) (lf 774711500656181288))) (node (node (node (lf 4630585349) (lf 8634031084182186917932) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1130507971483648042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 8191291198819703324692) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 1044949475913236548) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 8855301948771138011194) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 5903651732698609958920) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 7453250302382673575962) (lf 14832804045) (lf 14832804045)) (lf 774711497837576203)) (node (node (lf 102814874558611) (lf 981901273039814740) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115624206496) (lf 8781541966586139164680) (lf 106115624206496) (lf 106115624206496)) (node (lf 8781695141208057757862) (lf 6494001601647080685604) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1080987063388209163)) (node (node (lf 15235063971) (lf 1130525561656688652) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 8191120057635816423436) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 7231979454286396899370) (lf 811059) (lf 811059)) (lf 837761895439482920))) (node (node (node (lf 73735) (lf 7084387492795500675124) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1130517868430622782) (lf 26941055082509) (lf 26941055082509)) (node (lf 972894631594852500) (lf 7674584207470803320854) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227943) (lf 1044957172628963398) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 8486511182484352008250) (lf 46732801187861) (lf 46732801187861)) (node (lf 417815) (lf 7231862342004387381256) (lf 417815) (lf 417815)) (node (lf 53332689952801) (lf 7969903251635556663322) (lf 53332689952801) (lf 53332689952801)) (lf 918833285130780683)) (node (node (lf 88521223397525) (lf 1035947767908483158) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 5682263784414951669772) (lf 14161633475) (lf 14161633475)) (node (lf 130307900137643) (lf 8191237164420267802660) (lf 130307900137643) (lf 130307900137643)) (lf 8486313007608072929308)) (node (node (lf 99517413499013) (lf 1130496975025029142) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301387) (lf 8781532961585907662860) (lf 121510062301387) (lf 121510062301387)) (node (lf 2015464) (lf 7231979457584931782704) (lf 2015464) (lf 2015464)) (lf 8265060171711282511912))) (node (node (node (lf 80999653353768227677749252) (lf 8265060178308352278580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 138004280246352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272277) (lf 1044931880639922198) (lf 15101272277) (lf 15101272277)) (lf 3227961)) (node (node (lf 117110136348821) (lf 8634031095177303195712) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820293658) (lf 8781397851398063046664) (lf 34088820293658) (lf 34088820293658)) (node (lf 1013430876934635680) (lf 7674593220167616217120) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 918839882200645643)) (node (node (lf 2214846487) (lf 8855473106447699329120) (lf 2214846487) (lf 2214846487)) (node (lf 116561454579844) (lf 7231799293808627335180) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129856929895) (lf 1044931881713664038) (lf 62129856929895) (lf 62129856929895)) (lf 1008892084881113116)) (node (node (lf 15436406946) (lf 1130517866014703642) (lf 15436406946) (lf 15436406946)) (node (lf 1712331) (lf 8781650055176219508748) (lf 1712331) (lf 1712331)) (node (lf 3187075) (lf 7969930285327948841008) (lf 3187075) (lf 3187075)) (lf 8634058103580927934504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785692227010604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 1130525563267301412) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948557) (lf 7453340371076686266388) (lf 16174948557) (lf 16174948557)) (node (lf 3293455) (lf 1044949475510583358) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 8634085131775761973300) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 6051207670890045292552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9224371956933029675210) (lf 8191291199919214952470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847)) (node (node (lf 118757994430600) (lf 981896874993303628) (lf 118757994430600) (lf 118757994430600)) (node (lf 12886466746) (lf 7305793433487435923464) (lf 12886466746) (lf 12886466746)) (node (lf 56631426072614) (lf 1044942876427452448) (lf 56631426072614) (lf 56631426072614)) (lf 119852807929867)) (node (node (lf 123708011454621) (lf 1130484879725854732) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 8781370831999322030092) (lf 1663051) (lf 1663051)) (node (lf 132507192074417) (lf 1044946175365038118) (lf 132507192074417) (lf 132507192074417)) (lf 8633850937998068514856))) (node (node (node (lf 2483200005) (lf 1035922479141011500) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431523) (lf 1130522265135022122) (lf 102815948431523) (lf 102815948431523)) (node (lf 981901281160872082) (lf 7453178242589612261398) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326235) (lf 1044957172494745668) (lf 3326235) (lf 3326235))) (node (node (lf 10134659219) (lf 8633995063081749282874) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 7453178234893030866952) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 8781415875692177211418) (lf 1826911) (lf 1826911)) (lf 1053934678895296523)) (node (node (lf 119857237680274) (lf 1080980466318360660) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033730115) (lf 1044946173351772168) (lf 5033730115) (lf 5033730115)) (node (lf 132506789404841) (lf 7674593222366639472676) (lf 132506789404841) (lf 132506789404841)) (lf 7527028272577902870556)) (node (node (lf 12013887651) (lf 1130491477332590612) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 7969786150348663422988) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 1044939578563608618) (lf 2023635) (lf 2023635)) (lf 8633913988392851816488))) (node (node (node (lf 1122313) (lf 8633913994989921583156) (lf 1122313) (lf 1122313)) (node (lf 26391299260428) (lf 1130534361105285182) (lf 26391299260428) (lf 26391299260428)) (node (lf 52232775721031) (lf 7305658333195195957270) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162411) (lf 8191327260602071187536) (lf 3162411) (lf 3162411))) (node (node (lf 10537312403) (lf 8855491099955487916090) (lf 10537312403) (lf 10537312403)) (node (lf 4228276263) (lf 8191093033839028895752) (lf 4228276263) (lf 4228276263)) (node (lf 53332622835744) (lf 7969930273233320935450) (lf 53332622835744) (lf 53332622835744)) (lf 1035926877187244043)) (node (node (lf 121506572230805) (lf 1053965465221333078) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 6272559594774731063308) (lf 565315) (lf 565315)) (node (lf 9224444023324234498218) (lf 8191246171619522560036) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 7527109337371195686940)) (node (node (lf 810740302977712260) (lf 1130514567211335702) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301381) (lf 8191246158425383026700) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056427) (lf 1044939578966261808) (lf 2056427) (lf 2056427)) (lf 8043735271623384268840))) (node (node (node (lf 95118293049477) (lf 954862082821095476) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1130534363252768862) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 7969849206241004863510) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 1237138) (lf 1035933474257289280) (lf 1237138) (lf 1237138)) (node (lf 105015911211163) (lf 7674611221371986198536) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 7305703374689027883040) (lf 7181492323) (lf 7181492323)) (lf 1008911876090232843)) (node (node (lf 4228112411) (lf 1130484879457419272) (lf 4228112411) (lf 4228112411)) (node (lf 6912794691) (lf 1044917586317459468) (lf 6912794691) (lf 6912794691)) (node (lf 7449960551) (lf 7674701309857208188966) (lf 7449960551) (lf 7449960551)) (lf 8265123215508996046876)) (node (node (lf 22542605918217) (lf 1130493677161185312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663175) (lf 7453160227091591118868) (lf 1663175) (lf 1663175)) (node (lf 3318163) (lf 7674728344649111994430) (lf 3318163) (lf 3318163)) (lf 8855446054063609479208)))) (node (node (node (node (lf 1335443) (lf 7822338316140471222316) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 1130507971215212582) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 8191237155624174780436) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 1071984267414585406) (lf 3227925) (lf 3227925))) (node (node (lf 2214731785) (lf 8855491096656953032756) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607913) (lf 7231799291609604079624) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956382669815962) (lf 7453205266386399789082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 864776894657298443)) (node (node (lf 50029725442067) (lf 1080976068271849548) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592305) (lf 8191237149027105013768) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777095) (lf 7674755349754201849888) (lf 131407277777095) (lf 131407277777095)) (lf 131948912230411)) (node (node (lf 2617548835) (lf 1130493675819008012) (lf 2617548835) (lf 2617548835)) (node (lf 12175256454401242972170) (lf 7453232280287582666764) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132507057660081) (lf 1044949473899970598) (lf 132507057660081) (lf 132507057660081)) (lf 7822230227550390878248))) (node (node (node (lf 11074084997) (lf 8486484153190006341676) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575394) (lf 1130507971886301232) (lf 128654404575394) (lf 128654404575394)) (node (lf 48384216547396) (lf 7305631311597431685142) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277089) (lf 1044946177512521798) (lf 3277089) (lf 3277089))) (node (node (lf 10403111059) (lf 8855392020763685584954) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 6125039683181291503624) (lf 3557072917) (lf 3557072917)) (node (lf 6376087639) (lf 1044931880908357658) (lf 6376087639) (lf 6376087639)) (lf 94563771711499)) (node (node (lf 1286173) (lf 8855419056655101018196) (lf 1286173) (lf 1286173)) (node (lf 6644392003) (lf 1044949471886704648) (lf 6644392003) (lf 6644392003)) (node (lf 1925227) (lf 7453250307880231714852) (lf 1925227) (lf 1925227)) (lf 8486258964412544385052)) (node (node (lf 3020234789) (lf 1130514567077117972) (lf 3020234789) (lf 3020234789)) (node (lf 44535388921869) (lf 7305766414088694906892) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 7453376411968333201450) (lf 2056371) (lf 2056371)) (lf 8043645199630836695080))) (node (node (node (lf 11275411588) (lf 8043645206227906461748) (lf 11275411588) (lf 11275411588)) (node (lf 95119232770189) (lf 1130517868967493702) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 8191102048734865047574) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309867) (lf 1044957173836922968) (lf 3309867) (lf 3309867))) (node (node (lf 117110136283283) (lf 8265060184905422045248) (lf 117110136283283) (lf 117110136283283)) (node (lf 532521) (lf 7010510420318724866056) (lf 532521) (lf 532521)) (node (lf 123710025113761) (lf 8781650062872800903194) (lf 123710025113761) (lf 123710025113761)) (lf 918836583665713163)) (node (node (lf 121506840682637) (lf 1080992560946430038) (lf 121506840682637) (lf 121506840682637)) (node (lf 630853) (lf 7305577262904345001996) (lf 630853) (lf 630853)) (node (lf 16175177963) (lf 8191264186018032074788) (lf 16175177963) (lf 16175177963)) (lf 8265006121918684200988)) (node (node (lf 3154452519) (lf 1130491477735243802) (lf 3154452519) (lf 3154452519)) (node (lf 130306155323533) (lf 7969903243938975268876) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056413) (lf 7453376415266868084784) (lf 2056413) (lf 2056413)) (lf 8855392010868080934952))) (node (node (node (lf 112160656171140) (lf 8634031088580233429044) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228243495) (lf 6124949611188743929864) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 7453367393773962166294) (lf 50033349713947) (lf 50033349713947)) (lf 3195211)) (node (node (lf 10805764233) (lf 8486484164185122619456) (lf 10805764233) (lf 10805764233)) (node (lf 1126002723126591642) (lf 7305703361494888349704) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007331) (lf 1044931881311010848) (lf 15504007331) (lf 15504007331)) (lf 1080969471201902599)) (node (node (lf 6375858207) (lf 1130493675550572552) (lf 6375858207) (lf 6375858207)) (node (lf 15436669122) (lf 7453178237092054122508) (lf 15436669122) (lf 15436669122)) (node (lf 16175194347) (lf 7305793449980110340134) (lf 16175194347) (lf 16175194347)) (lf 8855446047466539712540)) (node (node (lf 3288670245) (lf 1130507970812559392) (lf 3288670245) (lf 3288670245)) (node (lf 1958087) (lf 7969714097152671875092) (lf 1958087) (lf 1958087)) (node (lf 3260681) (lf 8781532989073698357310) (lf 3260681) (lf 3260681)) (lf 7527082324569524437036))))) (node (node (node (node (node (lf 286725) (lf 8486313016404165951532) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 1130534359092019232) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965261) (lf 7010510426915794632724) (lf 7583965261) (lf 7583965261)) (node (lf 3260685) (lf 1044943977952362558) (lf 3260685) (lf 3260685))) (node (node (lf 253969) (lf 1053941275965440052) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 7969624018563054534664) (lf 62125695672361) (lf 62125695672361)) (node (lf 423388398255423514) (lf 7674737329858134196246) (lf 423388398255423514) (lf 423388398255423514)) (lf 3342687)) (node (node (lf 14563844233) (lf 8855446067257749012544) (lf 14563844233) (lf 14563844233)) (node (lf 532543) (lf 7305766411889671651336) (lf 532543) (lf 532543)) (node (lf 6577225764) (lf 7969849211738563002400) (lf 6577225764) (lf 6577225764)) (lf 1035940071326973963)) (node (node (lf 10625756950164884652048) (lf 1130512367248523272) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436399625) (lf 6125039685380314759180) (lf 5436399625) (lf 5436399625)) (node (lf 62129856716849) (lf 7453376409769309945894) (lf 62129856716849) (lf 62129856716849)) (lf 7084324435803647606824))) (node (node (node (lf 872488965) (lf 8043735273822407524396) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 138004279902246) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 7969903248337021779988) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 1044946177378304068) (lf 3277079) (lf 3277079))) (node (node (lf 5436219409) (lf 8265006138411358617658) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564863656) (lf 8191029983444245594120) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101305045) (lf 7453232287984164061210) (lf 15101305045) (lf 15101305045)) (lf 1008892084880637963)) (node (node (lf 85232590831888008332066826) (lf 8855446073854818779212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 7969885227341442498568) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 1044949473497317408) (lf 135805189808295) (lf 135805189808295)) (lf 1080983764853276683)) (node (node (lf 11208532131) (lf 1130512367516958732) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 7010528436916257636364) (lf 14698520779) (lf 14698520779)) (node (lf 1085498367650955440) (lf 1044957170481479718) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 8633886966795087544360))) (node (node (node (lf 11074183301) (lf 8855446056262632734764) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 1130534360165761072) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 7231862349700968775702) (lf 121510330671253) (lf 121510330671253)) (node (lf 3309861) (lf 8191327255104513048646) (lf 3309861) (lf 3309861))) (node (node (lf 7748434236364146507923) (lf 8486484160886587736122) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 1044923083607244808) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843297) (lf 7453376403172240179226) (lf 1843297) (lf 1843297)) (lf 1080958476085461003)) (node (node (lf 17594132414476) (lf 8855473099850629562452) (lf 17594132414476) (lf 17594132414476)) (node (lf 13624729795) (lf 1044957168468213768) (lf 13624729795) (lf 13624729795)) (node (lf 60480320978986) (lf 7305793448880598712356) (lf 60480320978986) (lf 60480320978986)) (lf 8633850931400998748188)) (node (node (lf 99517413499043) (lf 1130491477466808342) (lf 99517413499043) (lf 99517413499043)) (node (lf 43985633099788) (lf 7674728317161321299980) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023655) (lf 8191264189316566958122) (lf 2023655) (lf 2023655)) (lf 7822338313941447966760))) (node (node (node (lf 1155085) (lf 7822338320538517733428) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1130534361910591562) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973401685) (lf 7453277321781414592534) (lf 5973401685) (lf 5973401685)) (lf 3309873)) (node (node (lf 14295408773) (lf 8043735284817523802176) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 7969741112153366380552) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714764448) (lf 7231871362397781671968) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1053944574500093959)) (node (node (lf 990878240020267148) (lf 8855473103149164445786) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561924366530) (lf 1044916486805815308) (lf 116561924366530) (lf 116561924366530)) (node (lf 15906480301) (lf 7305703377987562766374) (lf 15906480301) (lf 15906480301)) (lf 8634031075386093895708)) (node (node (lf 126455112851618) (lf 1130507970409906202) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707800064226900869260) (lf 8191291194421656813580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 901182) (lf 8191264192615101841456) (lf 901182) (lf 901182)) (lf 1080956277062549544)))) (node (node (node (node (lf 286739) (lf 8043618180232095678508) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 1130512369127571492) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 7453277320681902964756) (lf 62128917192721) (lf 62128917192721)) (node (lf 3211535) (lf 1044946176975650878) (lf 3211535) (lf 3211535))) (node (node (lf 385031) (lf 8634058110177997701172) (lf 385031) (lf 385031)) (node (lf 91882494649641645491191848) (lf 7674512142180183867400) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510733373595) (lf 7969903249436533407766) (lf 121510733373595) (lf 121510733373595)) (lf 3342703)) (node (node (lf 118757994446996) (lf 8486457149184428113996) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228341791) (lf 8191210127429340741640) (lf 4228341791) (lf 4228341791)) (node (lf 61029808136231) (lf 7674728328156437577760) (lf 61029808136231) (lf 61029808136231)) (lf 981901273039798283)) (node (node (lf 10625756967207516209168) (lf 1130525561388253192) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973254153) (lf 7674566187574735667212) (lf 5973254153) (lf 5973254153)) (node (lf 62129789599792) (lf 7674755353052736733222) (lf 62129789599792) (lf 62129789599792)) (lf 8043555127638289121320))) (node (node (node (lf 1409392645) (lf 8855392013067104190508) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 1130512369530224682) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 8781587009179482718228) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 8191327254005001420868) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 7822338323837052616762) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 6125012661583527231496) (lf 483379) (lf 483379)) (node (lf 14832803997) (lf 7674611231267590848538) (lf 14832803997) (lf 14832803997)) (lf 837761893560287243)) (node (node (lf 120407060603027) (lf 1008922871206690900) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953452704) (lf 7674755336560062316552) (lf 12953452704) (lf 12953452704)) (node (lf 9076870068535266164902) (lf 7231871364596804927524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1053968763756265483)) (node (node (lf 11476983971) (lf 1130534357749841932) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 8781415867995595816972) (lf 129207314784459) (lf 129207314784459)) (node (lf 6577340466) (lf 7453340383171314171946) (lf 6577340466) (lf 6577340466)) (lf 8043618178033072422952))) (node (node (node (lf 188423) (lf 8043618184630142189620) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 1130522266477199422) (lf 26391299309604) (lf 26391299309604)) (node (lf 990909030104334484) (lf 1044925283570057238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260711) (lf 1071984267951456326) (lf 3260711) (lf 3260711))) (node (node (lf 10182836931262867980292) (lf 8855446063959214129210) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516135) (lf 7305649318299359805448) (lf 516135) (lf 516135)) (node (lf 53332287299617) (lf 8191264180520473935898) (lf 53332287299617) (lf 53332287299617)) (lf 954862082686615563)) (node (node (lf 88521223397517) (lf 1053962166686400598) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 5903624713299868942348) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 8781532974780047196196) (lf 131407411765419) (lf 131407411765419)) (lf 8633886960198017777692)) (node (node (lf 6641602578041397330052) (lf 1130500273559961622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 7453376395475658784780) (lf 114912724082829) (lf 114912724082829)) (node (lf 2015448) (lf 7305766433879904206896) (lf 2015448) (lf 2015448)) (lf 8486421100596199784488))) (node (node (node (lf 81000833945388945089052676) (lf 8486421107193269551156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1130534362313244752) (lf 3288719403) (lf 3288719403)) (node (lf 15101272277) (lf 7231979443291280621590) (lf 15101272277) (lf 15101272277)) (lf 3277113)) (node (node (lf 7822230220957683957892) (lf 8855392024062220468288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34088820228122) (lf 7231889363602151653384) (lf 34088820228122) (lf 34088820228122)) (node (lf 1859683) (lf 1044926383752790048) (lf 1859683) (lf 1859683)) (lf 954868679756480523)) (node (node (lf 4228128799) (lf 8855491120846208843872) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 7305586270103599759372) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211051) (lf 7231979452087373643814) (lf 7584211051) (lf 7584211051)) (lf 1035913683047989276)) (node (node (lf 1384489) (lf 1130525562596212762) (lf 1384489) (lf 1384489)) (node (lf 1712327) (lf 1071984264059142156) (lf 1712327) (lf 1712327)) (node (lf 3195139) (lf 8191327243009885143088) (lf 3195139) (lf 3195139)) (lf 8855419032465845207080)))) (node (node (node (node (lf 1204357) (lf 8043645201829859950636) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 1130534359360454692) (lf 128104984289417) (lf 128104984289417)) (node (lf 16175079633) (lf 7305793440084505690132) (lf 16175079633) (lf 16175079633)) (node (lf 3326223) (lf 8191327250706466537534) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 8855446060660679245876) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766697) (lf 6124994647185017716744) (lf 106114751766697) (lf 106114751766697)) (node (lf 9224371956933029675162) (lf 1044949472826228758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 756690501989793803)) (node (node (lf 1269787) (lf 1008918473160179788) (lf 1269787) (lf 1269787)) (node (lf 1573055) (lf 7453367386077380771848) (lf 1573055) (lf 1573055)) (node (lf 495452590436827174) (lf 7453376406470775062560) (lf 495452590436827174) (lf 495452590436827174)) (lf 123151745466379)) (node (node (lf 15101075617) (lf 1130485979237498892) (lf 15101075617) (lf 15101075617)) (node (lf 50032947060803) (lf 7231862344203410636812) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507191877809) (lf 8781559997477323096102) (lf 132507191877809) (lf 132507191877809)) (lf 6862999535715749363752))) (node (node (node (lf 4630683653) (lf 1053936877918928940) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 1130525563669954602) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 6493974572352735019030) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 8781650085962545086532) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 8265096210403906191418) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 7674539163777948139528) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 7453277323980437848090) (lf 53332690034775) (lf 53332690034775)) (lf 810742494416699403)) (node (node (lf 119859250954395) (lf 8265123246295321624660) (lf 119859250954395) (lf 119859250954395)) (node (lf 5033746499) (lf 8781559980984648679432) (lf 5033746499) (lf 5033746499)) (node (lf 15638257833) (lf 7969741127546529169444) (lf 15638257833) (lf 15638257833)) (lf 7822176177757792567324)) (node (node (lf 15235113123) (lf 1130496974890811412) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173263995074) (lf 1044931879968833548) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2023603) (lf 8781505956480817807402) (lf 2023603) (lf 2023603)) (lf 7527136365566029725736))) (node (node (node (lf 2751602697) (lf 7527136372163099492404) (lf 2751602697) (lf 2751602697)) (node (lf 97318390292645) (lf 1130512371275055172) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 7453232285785140805654) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195179) (lf 1044953874765119568) (lf 3195179) (lf 3195179))) (node (node (lf 12147925139) (lf 7822338327135587500096) (lf 12147925139) (lf 12147925139)) (node (lf 4228177943) (lf 1044925282630533128) (lf 4228177943) (lf 4228177943)) (node (lf 53332220182560) (lf 8191291202118238208026) (lf 53332220182560) (lf 53332220182560)) (lf 1053941275965161483)) (node (node (lf 121506572230797) (lf 1080987063388209238) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412128323) (lf 6493920523659648335884) (lf 46734412128323) (lf 46734412128323)) (node (lf 9224444023324234301610) (lf 1044943976207532068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 8043618171436002656284)) (node (node (lf 810742502000967812) (lf 1130517865746268182) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 1044943974596919308) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056411) (lf 7305793455477668479024) (lf 2056411) (lf 2056411)) (lf 8265096200508301541416))) (node (node (node (lf 112710479093893) (lf 8043735278220454035508) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 138004683096174) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 8191210135125922136086) (lf 52232909905995) (lf 52232909905995)) (lf 3227975)) (node (node (lf 10805764245) (lf 1053947873035206720) (lf 10805764245) (lf 10805764245)) (node (lf 1126004372998078634) (lf 7969759126551875895304) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913024067) (lf 7453277327278972731424) (lf 6913024067) (lf 6913024067)) (lf 1035933474257108999)) (node (node (lf 6375596059) (lf 1130485978969063432) (lf 6375596059) (lf 6375596059)) (node (lf 6912925767) (lf 8781325796003048243212) (lf 6912925767) (lf 6912925767)) (node (lf 7449960495) (lf 7969849215037097885734) (lf 7449960495) (lf 7449960495)) (lf 8634058096983858167836)) (node (node (lf 3288670247) (lf 1130494776672829472) (lf 3288670247) (lf 3288670247)) (node (lf 1827019) (lf 7453178241490100633620) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 7969876249829001691198) (lf 3178761) (lf 3178761)) (lf 8634112146776456478760)))) (node (node (node (node (lf 1597587) (lf 918828887755554860) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957384) (lf 1130512369261789222) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5839167571) (lf 8781532965983954173972) (lf 5839167571) (lf 5839167571)) (node (lf 3293461) (lf 7674737355146901635140) (lf 3293461) (lf 3293461))) (node (node (lf 3288473609) (lf 7527136375461634375738) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944616) (lf 7305586267904576503816) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101305051) (lf 7674566195271317061658) (lf 15101305051) (lf 15101305051)) (lf 918820090991050763)) (node (node (lf 50031738724379) (lf 8265123241897275113548) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592289) (lf 1044942874816839688) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777063) (lf 8191264183819008819232) (lf 131407277777063) (lf 131407277777063)) (lf 1008926169741606923)) (node (node (lf 2885984291) (lf 1130494775330652172) (lf 2885984291) (lf 2885984291)) (node (lf 12175328511995280900106) (lf 7674593209172499939340) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789224625) (lf 8781587019075087368230) (lf 132506789224625) (lf 132506789224625)) (lf 810740297675210792))) (node (node (node (lf 13221568645) (lf 8634058105779951190060) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107691) (lf 1130512369932877872) (lf 128655344107691) (lf 128655344107691)) (node (lf 48384216547348) (lf 7453205264187376533526) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293473) (lf 7969930297422576746566) (lf 3293473) (lf 3293473))) (node (node (lf 12013723795) (lf 981886979388653626) (lf 12013723795) (lf 12013723795)) (node (lf 29140413874196) (lf 7231844327605877866504) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376054815) (lf 7453340374375221149722) (lf 6376054815) (lf 6376054815)) (lf 981879282806915083)) (node (node (lf 18143888236565) (lf 8486511196778003169364) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8781587002582412951560) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801099) (lf 7453277329477995986980) (lf 61030076801099) (lf 61030076801099)) (lf 8633832917002489233436)) (node (node (lf 3557105701) (lf 1130517865612050452) (lf 3557105701) (lf 3557105701)) (node (lf 42336231399437) (lf 7453340366678639755276) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 1044943976610185258) (lf 1859795) (lf 1859795)) (lf 8265006128515753967656))) (node (node (node (lf 106507) (lf 8265006135112823734324) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1130525565549002822) (lf 97318390243469) (lf 97318390243469)) (node (lf 423386749323591750) (lf 1044926383081701398) (lf 423386749323591750) (lf 423386749323591750)) (node (lf 3178801) (lf 1071984269562069086) (lf 3178801) (lf 3178801))) (node (node (lf 10537312389) (lf 8486421113790339317824) (lf 10537312389) (lf 10537312389)) (node (lf 4362510377) (lf 7231871349203642138632) (lf 4362510377) (lf 4362510377)) (node (lf 123709890961617) (lf 7231862355198526914592) (lf 123709890961617) (lf 123709890961617)) (lf 954865381221548043)) (node (node (lf 121506572181645) (lf 8486511200076538052698) (lf 121506572181645) (lf 121506572181645)) (node (lf 696389) (lf 7453151215494289850380) (lf 696389) (lf 696389)) (node (lf 15906726093) (lf 1044949473765752868) (lf 15906726093) (lf 15906726093)) (lf 8633941003393546321948)) (node (node (lf 6912548903) (lf 1130493676758532122) (lf 6912548903) (lf 6912548903)) (node (lf 121509793800333) (lf 8191264172823892541452) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941725) (lf 7969885249331675054128) (lf 1941725) (lf 1941725)) (lf 981877083784003624))) (node (node (node (lf 112161729912964) (lf 8855392017465150701620) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449468967) (lf 7231754255613330292744) (lf 7449468967) (lf 7449468967)) (node (lf 51683154083914) (lf 7674728322658879438870) (lf 51683154083914) (lf 51683154083914)) (lf 3342667)) (node (node (lf 14563942551) (lf 8634058116775067467840) (lf 14563942551) (lf 14563942551)) (node (lf 9224227823600260169882) (lf 7453277314084833198088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772442819) (lf 7231979448788838760480) (lf 15772442819) (lf 15772442819)) (lf 1080969471201902603)) (node (node (lf 1318945) (lf 1130494775062216712) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 7674539165976971395084) (lf 5436399685) (lf 5436399685)) (node (lf 16175194343) (lf 7453367402570055188518) (lf 16175194343) (lf 16175194343)) (lf 8634112140179386712092)) (node (node (lf 26940786647049) (lf 1130512368859136032) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958111) (lf 7231862348601457147924) (lf 1958111) (lf 1958111)) (node (lf 3293449) (lf 7453376422963449479230) (lf 3293449) (lf 3293449)) (lf 7822230229749414133804))))) (node (node (node (node (node (lf 548869) (lf 8633886968994110799916) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 1130494776941264932) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192781) (lf 7453232284685629177876) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293453) (lf 8781541996272953114686) (lf 3293453) (lf 3293453))) (node (node (lf 385041) (lf 1080962874132316212) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 1044912088490803208) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610379350171) (lf 7969885235038023893014) (lf 122610379350171) (lf 122610379350171)) (lf 3162479)) (node (node (lf 14563942537) (lf 8855473088855513284672) (lf 14563942537) (lf 14563942537)) (node (lf 4362592287) (lf 7453340364479616499720) (lf 4362592287) (lf 4362592287)) (node (lf 557092) (lf 8191210140623480274976) (lf 557092) (lf 557092)) (lf 1053954470104891403)) (node (node (lf 10625756967207516225564) (lf 1130514566271811592) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5973270537) (lf 7231844329804901122060) (lf 5973270537) (lf 5973270537)) (node (lf 7584202832) (lf 7674737338654227218470) (lf 7584202832) (lf 7584202832)) (lf 7527046293573482151976))) (node (node (node (lf 1409359877) (lf 8265096202707324796972) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 1130534359494672422) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 8781559987581718446100) (lf 6107586627) (lf 6107586627)) (node (lf 3326231) (lf 7969930296323065118788) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 8486367067296275890234) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1044917586049024008) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 1044926383350136858) (lf 15101305037) (lf 15101305037)) (lf 1053928081825431563)) (node (node (lf 85232590957989897477251082) (lf 8634112166567665778764) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 8191246156226359771144) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266394310) (lf 1044953871543894048) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1035951066443415563)) (node (node (lf 11476967587) (lf 1130514566540247052) (lf 11476967587) (lf 11476967587)) (node (lf 15772262603) (lf 7231889365801174908940) (lf 15772262603) (lf 15772262603)) (node (lf 1085497268139327664) (lf 1071984265803972646) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 8855247895680004816936))) (node (node (node (lf 13221666949) (lf 8634112148975479734316) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 1130512370872401982) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217476) (lf 7305649325995941199894) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162407) (lf 1044953874094030918) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 8634058113476532584506) (lf 1220629) (lf 1220629)) (node (lf 12148048020) (lf 6125057697579801018376) (lf 12148048020) (lf 12148048020)) (node (lf 53332690018385) (lf 7674737332057157451802) (lf 53332690018385) (lf 53332690018385)) (lf 837768490630152203)) (node (node (lf 15944663597068) (lf 8855491114249139077204) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161600707) (lf 1071984263790706696) (lf 14161600707) (lf 14161600707)) (node (lf 60480320782378) (lf 7453367401470543560740) (lf 60480320782378) (lf 60480320782378)) (lf 7527082315773431414812)) (node (node (lf 99517413531813) (lf 1130493676490096662) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336164282380) (lf 7969876222341210996748) (lf 42336164282380) (lf 42336164282380)) (node (lf 16577798361) (lf 1044946175633473578) (lf 16577798361) (lf 16577798361)) (lf 918826688732299304))) (node (node (node (lf 42333143932933) (lf 918833285802065972) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 1130522267685158992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510288983) (lf 7969786155846221561878) (lf 6510288983) (lf 6510288983)) (lf 3178809)) (node (node (lf 14295670933) (lf 8265096213702441074752) (lf 14295670933) (lf 14295670933)) (node (lf 32439015923739) (lf 8191102041038283653128) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714698912) (lf 7305658338692754096160) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1053944574500093963)) (node (node (lf 990879889489035404) (lf 8855491117547673960538) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 954875284410613892) (lf 8781316788803793485836) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080994218401956012) (lf 7453277330577507614758) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 8855392004271011168284)) (node (node (lf 126455112851618) (lf 1130512368456482842) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707854109071898132620) (lf 1044949472155140108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 770110) (lf 1044946176036126768) (lf 770110) (lf 770110)) (lf 8265123222106065813544)))) (node (node (node (node (lf 548883) (lf 8633913990591875072044) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 1130514568150859812) (lf 97318121808009) (lf 97318121808009)) (node (lf 12396716473473078755344) (lf 1044931880505704468) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3244303) (lf 7969930293024530235454) (lf 3244303) (lf 3244303))) (node (node (lf 385055) (lf 8855419039062914973748) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 5682272789415183171592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245066907) (lf 1044946174291296278) (lf 122610245066907) (lf 122610245066907)) (lf 3252619)) (node (node (lf 118757323341960) (lf 8634031101774372962380) (lf 118757323341960) (lf 118757323341960)) (node (lf 12886466746) (lf 1044939576281907208) (lf 12886466746) (lf 12886466746)) (node (lf 60480052543558) (lf 7969876233336327274528) (lf 60480052543558) (lf 60480052543558)) (lf 1035944469373550603)) (node (node (lf 12953329821) (lf 138004279656456) (lf 12953329821) (lf 12953329821)) (node (lf 5973352457) (lf 7969714092754625363980) (lf 5973352457) (lf 5973352457)) (node (lf 7583957040) (lf 7969903258232626429990) (lf 7583957040) (lf 7583957040)) (lf 8264916056523206393896))) (node (node (node (lf 2483134469) (lf 981879282807259180) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 1130514568553513002) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698569923) (lf 7010456384819777716246) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 1044953873959813188) (lf 3277083) (lf 3277083))) (node (node (lf 3422773267) (lf 8043699252721969889338) (lf 3422773267) (lf 3422773267)) (node (lf 12550840499) (lf 7231817306008113594376) (lf 12550840499) (lf 12550840499)) (node (lf 14832738461) (lf 7969759136447480545306) (lf 14832738461) (lf 14832738461)) (lf 864783491727163403)) (node (node (lf 120409073885339) (lf 1035944469373567060) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 7969903241739952013320) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 7305658340891777351716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080992560946429963)) (node (node (lf 12013854883) (lf 1130485979774369812) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 7453277316283856453644) (lf 14698504387) (lf 14698504387)) (node (lf 2056439) (lf 7969849217236121141290) (lf 2056439) (lf 2056439)) (lf 8264979106917989695528))) (node (node (node (lf 319495) (lf 8264979113515059462196) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 1130525565012131902) (lf 26391299309580) (lf 26391299309580)) (node (lf 990910679573102740) (lf 6494001593950499291158) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3309863) (lf 8191291228506517274698) (lf 3309863) (lf 3309863))) (node (node (lf 10182981046450943836164) (lf 8634112156672061128762) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516119) (lf 7453223270889304653832) (lf 516119) (lf 516119)) (node (lf 53332622901328) (lf 1044946174559731738) (lf 53332622901328) (lf 53332622901328)) (lf 98961818288139)) (node (node (lf 121506840682651) (lf 1080983764853276758) (lf 121506840682651) (lf 121506840682651)) (node (lf 8338874188302428700867) (lf 6051198665889813790732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207851638955) (lf 7453376408669798318116) (lf 129207851638955) (lf 129207851638955)) (lf 8855247889082935050268)) (node (node (lf 810742502202319010) (lf 1130507970141470742) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793849541) (lf 7674737324360576057356) (lf 121509793849541) (lf 121509793849541)) (node (lf 16510681304) (lf 7453340386469849055280) (lf 16510681304) (lf 16510681304)) (lf 8633995053186144632872))) (node (node (node (lf 81000834017446539126980612) (lf 8633995059783214399540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 138004280311896) (lf 3288719399) (lf 3288719399)) (node (lf 1777877) (lf 7305766419586253045782) (lf 1777877) (lf 1777877)) (lf 3350935)) (node (node (lf 1237015) (lf 981890277923536960) (lf 1237015) (lf 1237015)) (node (lf 32438948806682) (lf 7305676339897124077576) (lf 32438948806682) (lf 32438948806682)) (node (lf 843875) (lf 8781397864592202580000) (lf 843875) (lf 843875)) (lf 105558888153099)) (node (node (lf 6375612447) (lf 8855491124144743727206) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366468) (lf 7453160222693544607756) (lf 116561924366468) (lf 116561924366468)) (node (lf 7584211047) (lf 7305766428382346068006) (lf 7584211047) (lf 7584211047)) (lf 1053928081825906716)) (node (node (lf 26940786663461) (lf 138004279803930) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827025) (lf 7010438369321756573716) (lf 1827025) (lf 1827025)) (node (lf 3227907) (lf 7305793463174249873470) (lf 3227907) (lf 3227907)) (lf 8486511172588747358248)))) (node (node (node (node (lf 1335429) (lf 8633941012189639344172) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 1130496976098770982) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353741) (lf 7453367392674450538516) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178773) (lf 8781623061066245931070) (lf 3178773) (lf 3178773))) (node (node (lf 3288473613) (lf 8634112153373526245428) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 6493929528659879837704) (lf 132503030833321) (lf 132503030833321)) (node (lf 9224371956933029609626) (lf 8781587010278994346006) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 810733698323546123)) (node (node (lf 32437673631771) (lf 1035940071327055948) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564858) (lf 7674728314962298044424) (lf 1564858) (lf 1564858)) (node (lf 131407277777123) (lf 7969885240535582031904) (lf 131407277777123) (lf 131407277777123)) (lf 126450683002891)) (node (node (lf 123158188531868) (lf 1130488178260787212) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979623499) (lf 7453223273088327909388) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057856721) (lf 7969930279830390702118) (lf 132507057856721) (lf 132507057856721)) (lf 7084360464600666636328))) (node (node (node (lf 9463472261) (lf 1080958476085805100) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 138004279935018) (lf 129205167022243) (lf 129205167022243)) (node (lf 46734814781461) (lf 7010483406417541988374) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211553) (lf 1071984267817238596) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 8486457139288823463994) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 7969687068957837836296) (lf 12550824083) (lf 12550824083)) (node (lf 6510338139) (lf 7674638252865355120666) (lf 6510338139) (lf 6510338139)) (lf 837764092583575563)) (node (node (lf 981886983818403986) (lf 8486484175180238897236) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6644359235) (lf 7969930263337716285448) (lf 6644359235) (lf 6644359235)) (node (lf 16175145129) (lf 8191102056431446442020) (lf 16175145129) (lf 16175145129)) (lf 756690505076899868)) (node (node (lf 1351717) (lf 1130507970007253012) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8781442889593360089100) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 7453367404769078444074) (lf 2056419) (lf 2056419)) (lf 7822284270745919422504))) (node (node (node (lf 9740061023700435124228) (lf 7822284277342989189172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 1130534361507938372) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 7674593214670058078230) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244331) (lf 8781623070961850581072) (lf 3244331) (lf 3244331))) (node (node (lf 14295408787) (lf 918839882871832640) (lf 14295408787) (lf 14295408787)) (node (lf 532533) (lf 6272640657369000624136) (lf 532533) (lf 532533)) (node (lf 123710025179345) (lf 1044949473094664218) (lf 123710025179345) (lf 123710025179345)) (lf 1080962874132037643)) (node (node (lf 88521223348365) (lf 1053968763756265558) (lf 88521223348365) (lf 88521223348365)) (node (lf 5704818755) (lf 7010429357724455305228) (lf 5704818755) (lf 5704818755)) (node (lf 9224435015574619766954) (lf 7674755351953225105444) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 8633913981795782049820)) (node (node (lf 810742502202318980) (lf 1130525562327777302) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724033677) (lf 8781541968785162420236) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056379) (lf 7453367408067613327408) (lf 2056379) (lf 2056379)) (lf 8486457129393218813992))) (node (node (node (lf 112711552966797) (lf 8265096207105371308084) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 5460866824533992112136) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905947) (lf 1044939577221431318) (lf 52232909905947) (lf 52232909905947)) (lf 3260743)) (node (node (lf 10134659209) (lf 1080969471202082880) (lf 10134659209) (lf 10134659209)) (node (lf 1126004372998078618) (lf 1044928581165465608) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 7969786161343779700768) (lf 15772475619) (lf 15772475619)) (lf 1053947873035026439)) (node (node (lf 4228112407) (lf 1130488177992351752) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504384708614) (lf 6272586616372495335436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503521126143666995246) (lf 8191210143922015158310) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 8486511165991677591580)) (node (node (lf 26940786663433) (lf 1130496975696117792) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958091) (lf 7969687075554907602964) (lf 1958091) (lf 1958091)) (node (lf 3211529) (lf 8191237178713918963774) (lf 3211529) (lf 3211529)) (lf 8855473075661373751336)))) (node (node (node (node (lf 1597603) (lf 8486421102795223040044) (lf 1597603) (lf 1597603)) (node (lf 1044931881915941000) (lf 1130514568285077542) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107603027) (lf 7453376399873705295892) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 7969885260326791331908) (lf 3162391) (lf 3162391))) (node (node (lf 5435957257) (lf 7822284280641524072506) (lf 5435957257) (lf 5435957257)) (node (lf 131953275011240) (lf 7453160220494521352200) (lf 131953275011240) (lf 131953275011240)) (node (lf 14832853205) (lf 7969714100451206758426) (lf 14832853205) (lf 14832853205)) (lf 954848888546885643)) (node (node (lf 32437673615379) (lf 8634058123372137234508) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356162593) (lf 8781532959386884407304) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805324288199) (lf 1044946174962384928) (lf 135805324288199) (lf 135805324288199)) (lf 1035947767908483083)) (node (node (lf 2886000675) (lf 1130496974353940492) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519691929477130) (lf 8191102043237306908684) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1085498367919587536) (lf 8191327237512327004198) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 8043591156435308150824))) (node (node (node (lf 10000375941) (lf 8855419034664868462636) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204834) (lf 1130514568956166192) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 46734747664404) (lf 7674566193072293806102) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178789) (lf 8191291226307494019142) (lf 3178789) (lf 3178789))) (node (node (lf 14161207443) (lf 1008908577555529786) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 7305631303900850290696) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913153249393756520478) (lf 7674701303260138422298) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 1035922479140667399)) (node (node (lf 18143888236557) (lf 8634085149367948017748) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8191327221019652587528) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 1044931881579446308) (lf 61030076604459) (lf 61030076604459)) (lf 7527046286976412385308)) (node (node (lf 3557138469) (lf 1130525562193559572) (lf 3557138469) (lf 3557138469)) (node (lf 44535388872717) (lf 7969849200743446724620) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 8781541985277836836906) (lf 1859763) (lf 1859763)) (lf 8486367057400671240232))) (node (node (node (lf 221195) (lf 8486367063997741006900) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 1130534361642156102) (lf 130304007577765) (lf 130304007577765)) (node (lf 423386749323591702) (lf 7453250300183650320406) (lf 423386749323591702) (lf 423386749323591702)) (lf 3211569)) (node (node (lf 12147990677) (lf 8633995066380284166208) (lf 12147990677) (lf 12147990677)) (node (lf 171528109326376) (lf 7305658325498614562824) (lf 171528109326376) (lf 171528109326376)) (node (lf 123709890896033) (lf 7453223284083444187168) (lf 123709890896033) (lf 123709890896033)) (lf 102260353220619)) (node (node (lf 720662262378037388) (lf 8634085152666482901082) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 7674512144379207122956) (lf 5704884293) (lf 5704884293)) (node (lf 15906726061) (lf 7453250308979743342630) (lf 15906726061) (lf 15906726061)) (lf 8486421093999130017820)) (node (node (lf 6912598055) (lf 1130494776270176282) (lf 6912598055) (lf 6912598055)) (node (lf 130305886822541) (lf 1044946173620207628) (lf 130305886822541) (lf 130305886822541)) (node (lf 16779149532) (lf 8191246178216592326704) (lf 16779149532) (lf 16779149532)) (lf 1008898681950879784))) (node (node (node (lf 112161730035853) (lf 981883680853770292) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449600047) (lf 7305541231908302716936) (lf 7449600047) (lf 7449600047)) (node (lf 51683154083866) (lf 7969876227838769135638) (lf 51683154083866) (lf 51683154083866)) (lf 3178833)) (node (node (lf 14563860617) (lf 8855419045659984740416) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 7969786148149640167432) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 7305766425083811184672) (lf 15772442787) (lf 15772442787)) (lf 954875276826345483)) (node (node (lf 53328528793629) (lf 1130496974085505032) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973270597) (lf 7969687071156861091852) (lf 5973270597) (lf 5973270597)) (node (lf 16040943847) (lf 7674728331454972461094) (lf 16040943847) (lf 16040943847)) (lf 8855473069064303984668)) (node (node (lf 2751766537) (lf 1130514567882424352) (lf 2751766537) (lf 2751766537)) (node (lf 1071978771065159878) (lf 7453223277486374420500) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 3178765) (lf 7674737351848366751806) (lf 3178765) (lf 3178765)) (lf 810742496698466348))))) (node (node (node (node (node (lf 155659) (lf 7084387488397454164012) (lf 155659) (lf 155659)) (node (lf 97318121824393) (lf 1130496975964553252) (lf 97318121824393) (lf 97318121824393)) (node (lf 7584096337) (lf 1044926382947483668) (lf 7584096337) (lf 7584096337)) (node (lf 3326221) (lf 7674755366246876266558) (lf 3326221) (lf 3326221))) (node (node (lf 253963) (lf 8265123228703135580212) (lf 253963) (lf 253963)) (node (lf 62126769446953) (lf 8781280757807751200776) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439179) (lf 1044943975268007958) (lf 121510733439179) (lf 121510733439179)) (lf 3285391)) (node (node (lf 87970997764232) (lf 8855491103254022799424) (lf 87970997764232) (lf 87970997764232)) (node (lf 516155) (lf 7674701293364533772296) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 7305793446681575456800) (lf 1892455) (lf 1892455)) (lf 1080976068271767563)) (node (node (lf 87046201075363972919820304) (lf 1130517864806744072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973352517) (lf 7305631306099873546252) (lf 5973352517) (lf 5973352517)) (node (lf 7584202800) (lf 7969885243834116915238) (lf 7584202800) (lf 7584202800)) (lf 7822194198753371848744))) (node (node (node (lf 2483101701) (lf 8486457131592242069548) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1130500274902138922) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 7969930269934786052116) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 8191291225207982391364) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 8633941019886220738618) (lf 1543675923) (lf 1543675923)) (node (lf 434227) (lf 8781325793804024987656) (lf 434227) (lf 434227)) (node (lf 15101304989) (lf 7010528444612839030810) (lf 15101304989) (lf 15101304989)) (lf 1080949679992307723)) (node (node (lf 85232590957989897410068490) (lf 8855473095452583051340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567392) (lf 1044943974328483848) (lf 12953567392) (lf 12953567392)) (node (lf 9076870068535266394278) (lf 8781650066171335786528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1053965465221333003)) (node (node (lf 12013838499) (lf 1130517865075179532) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 7453250294686092181516) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 7453277332776530870314) (lf 811091) (lf 811091)) (lf 7084387486198430908456))) (node (node (node (lf 13221798021) (lf 8855473077860397006892) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1130514569895690302) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217428) (lf 7453223278585886048278) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211559) (lf 8781623065464292442182) (lf 3211559) (lf 3211559))) (node (node (lf 29139004465157) (lf 8855419042361449857082) (lf 29139004465157) (lf 29139004465157)) (node (lf 417831) (lf 6493992579054663139336) (lf 417831) (lf 417831)) (node (lf 53332690018337) (lf 7674755346455666966554) (lf 53332690018337) (lf 53332690018337)) (lf 864790088797028363)) (node (node (lf 17594132365324) (lf 1008926169741606998) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235342531) (lf 5534689831825006821388) (lf 15235342531) (lf 15235342531)) (node (lf 58830449360938) (lf 7674728330355460833316) (lf 58830449360938) (lf 58830449360938)) (lf 7822230220953321111580)) (node (node (lf 99517145063557) (lf 1130494776001740822) (lf 99517145063557) (lf 99517145063557)) (node (lf 43985633050636) (lf 1044942875085275148) (lf 43985633050636) (lf 43985633050636)) (node (lf 16510681304) (lf 8781559999676346351658) (lf 16510681304) (lf 16510681304)) (lf 8043699242826365239336))) (node (node (node (lf 42334217805837) (lf 8043699249423435006004) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 1130525566220091472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288981) (lf 8191147084731138834454) (lf 6510288981) (lf 6510288981)) (lf 3211577)) (node (node (lf 99516339626117) (lf 8486457142587358347328) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293674) (lf 1044926382142177288) (lf 34088820293674) (lf 34088820293674)) (node (lf 1013431976446263456) (lf 7453232291282698944544) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1080966172666970123)) (node (node (lf 2214846491) (lf 8634112177562782056544) (lf 2214846491) (lf 2214846491)) (node (lf 112163408068740) (lf 7010438364923710062604) (lf 112163408068740) (lf 112163408068740)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999)) (lf 981870486714236956)) (node (node (lf 15436415143) (lf 1130514567479771162) (lf 15436415143) (lf 15436415143)) (node (lf 8707854107422429315212) (lf 8781587004781436207116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3162371) (lf 8781560002974881234992) (lf 3162371) (lf 3162371)) (lf 8486484150990983086120)))) (node (node (node (node (lf 548899) (lf 7822284272944942678060) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 1130517866685792292) (lf 128104984289445) (lf 128104984289445)) (node (lf 15101206733) (lf 7231979442191768993812) (lf 15101206733) (lf 15101206733)) (node (lf 3260687) (lf 8191291221909447508030) (lf 3260687) (lf 3260687))) (node (node (lf 9961448981879765155846) (lf 8486511179185817124916) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 91882494649641645491191824) (lf 5903633718300100444168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 120410684874907) (lf 7969930271034297679894) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)) (node (node (lf 118757994446984) (lf 8855392030659290234956) (lf 118757994446984) (lf 118757994446984)) (node (lf 12886466746) (lf 8781505937789120135176) (lf 12886466746) (lf 12886466746)) (node (lf 60480052543526) (lf 8191237162221244547104) (lf 60480052543526) (lf 60480052543526)) (lf 1053958868151468039)) (node (node (lf 15100813469) (lf 1130534357481406472) (lf 15100813469) (lf 15100813469)) (node (lf 48383880888328) (lf 8191075021639542636556) (lf 48383880888328) (lf 48383880888328)) (node (lf 132507192074449) (lf 8191264187117543702566) (lf 132507192074449) (lf 132507192074449)) (lf 8486276985408123666472))) (node (node (node (lf 4630618117) (lf 1008900880974135340) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1130517867088445482) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 7305604289999667413014) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 8781623064364780814404) (lf 3293467) (lf 3293467))) (node (node (lf 5570256915) (lf 8486421110491804434490) (lf 5570256915) (lf 5570256915)) (node (lf 12148170915) (lf 7305604282303086018568) (lf 12148170915) (lf 12148170915)) (node (lf 8265136760400524181660) (lf 8191120065332397817882) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1008898681950502923)) (node (node (lf 102265051635858) (lf 1053958868151484500) (lf 102265051635858) (lf 102265051635858)) (node (lf 4765294659) (lf 8191264170624869285896) (lf 4765294659) (lf 4765294659)) (node (lf 16175145191) (lf 7453232293481722200100) (lf 16175145191) (lf 16175145191)) (lf 6641584557038233780252)) (node (node (lf 15235080355) (lf 1130488178797658132) (lf 15235080355) (lf 15235080355)) (node (lf 15772246211) (lf 7674638245168773726220) (lf 15772246211) (lf 15772246211)) (node (lf 2023651) (lf 8191210146121038413866) (lf 2023651) (lf 2023651)) (lf 8486340035802906968104))) (node (node (node (lf 581639) (lf 8486340042399976734772) (lf 581639) (lf 581639)) (node (lf 24741830492172) (lf 138004280098878) (lf 24741830492172) (lf 24741830492172)) (node (lf 48934106587159) (lf 7231871356900223533078) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326247) (lf 1044949476315889738) (lf 3326247) (lf 3326247))) (node (node (lf 10182981059645083369476) (lf 8855473085556978401338) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 319511) (lf 7674584199774221926408) (lf 319511) (lf 319511)) (node (lf 53332622901280) (lf 8781559990880253329434) (lf 53332622901280) (lf 53332622901280)) (lf 981883680853491723)) (node (node (lf 86322065875085) (lf 1035951066443415638) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234498250) (lf 7969885242734605287460) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 7084387479601361141788)) (node (node (lf 774711505958748292) (lf 1130512368188047382) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121509793849485) (lf 7969885229540465754124) (lf 121509793849485) (lf 121509793849485)) (node (lf 1900760) (lf 7969849220534656024624) (lf 1900760) (lf 1900760)) (lf 954855485751328808))) (node (node (node (lf 81000834017453136196747268) (lf 8855355988668131672116) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228259887) (lf 138004280361054) (lf 4228259887) (lf 4228259887)) (node (lf 1843417) (lf 7453340372176197894166) (lf 1843417) (lf 1843417)) (lf 3162439)) (node (node (lf 10256777031044682629126) (lf 1008911876090413120) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 7453250292487068925960) (lf 105015911276715) (lf 105015911276715)) (node (lf 876643) (lf 7453250305681208459296) (lf 876643) (lf 876643)) (lf 981890277923356683)) (node (node (lf 2080595991) (lf 1130480481410842632) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 7674521151578461880332) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 7453340380972290916390) (lf 7584210991) (lf 7584210991)) (lf 1080949679992782876)) (node (node (lf 2751782949) (lf 1130534358689366042) (lf 2751782949) (lf 2751782949)) (node (lf 1958097) (lf 7231799298206673846292) (lf 1958097) (lf 1958097)) (node (lf 3293443) (lf 7453367415764194721854) (lf 3293443) (lf 3293443)) (lf 8634085125178692206632)))) (node (node (node (node (lf 1597573) (lf 8855301941074556616748) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 1130500274633703462) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429430988) (lf 7969876226739257507860) (lf 131956429430988) (lf 131956429430988)) (node (lf 3195157) (lf 8781650082664010203198) (lf 3195157) (lf 3195157))) (node (node (lf 5435957261) (lf 8855473082258443518004) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 7010438362724686807048) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224362949183415074970) (lf 1044953870872805398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 837755296490422283)) (node (node (lf 32437539397651) (lf 1053954470104973388) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 7969876220142187741192) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 1044943975939096608) (lf 128108608643271) (lf 128108608643271)) (lf 128649974693899)) (node (node (lf 1335331) (lf 1130491476795719692) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 7010510422517748121612) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507057856689) (lf 8191291208715307974694) (lf 132507057856689) (lf 132507057856689)) (lf 7527082322370501181480))) (node (node (node (lf 10000343173) (lf 8265123224305089069100) (lf 10000343173) (lf 10000343173)) (node (lf 102266125508770) (lf 1130534359763107882) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933972254741) (lf 7231844335302459260950) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244321) (lf 7674755370644922777670) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 8634031091878768312378) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1044919785072312328) (lf 1482805) (lf 1482805)) (node (lf 6510338135) (lf 8191147086930162090010) (lf 6510338135) (lf 6510338135)) (lf 918828887084204043)) (node (node (lf 119859250946194) (lf 8634058127770183745620) (lf 119859250946194) (lf 119859250946194)) (node (lf 5570650179) (lf 8191291192222633558024) (lf 5570650179) (lf 5570650179)) (node (lf 131957033582760) (lf 1044926384021225508) (lf 131957033582760) (lf 131957033582760)) (lf 8264898035527627112476)) (node (node (lf 3557072931) (lf 1130512368053829652) (lf 3557072931) (lf 3557072931)) (node (lf 44535388921925) (lf 7231979437793722482700) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 1044942877098541098) (lf 2056403) (lf 2056403)) (lf 864783493203755048))) (node (node (node (lf 11342520453) (lf 864790090273521716) (lf 11342520453) (lf 11342520453)) (node (lf 130304007577771) (lf 1130514570432561222) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641470535) (lf 7969741119849947774998) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260715) (lf 1044957173300052048) (lf 3260715) (lf 3260715))) (node (node (lf 99516339626131) (lf 8043699256020504772672) (lf 99516339626131) (lf 99516339626131)) (node (lf 434217) (lf 6494001586253917896712) (lf 434217) (lf 434217)) (node (lf 123710025179297) (lf 8781623041275036631066) (lf 123710025179297) (lf 123710025179297)) (lf 864793387331960843)) (node (node (lf 121506840682645) (lf 1080990361923141718) (lf 121506840682645) (lf 121506840682645)) (node (lf 5704884293) (lf 7231790286609372577804) (lf 5704884293) (lf 5704884293)) (node (lf 9224444022773874507946) (lf 7969903257133114802212) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 8043645193033766928412)) (node (node (lf 1368103) (lf 1130534358420930582) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 7674755338759085572108) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 7969876242132420296752) (lf 2056429) (lf 2056429)) (lf 8634031081983163662376))) (node (node (node (lf 94568470126724) (lf 8486457135990288580660) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449468971) (lf 5534653800828964536328) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 7305793441184017317910) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 14563860629) (lf 8265123235300205346880) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998013082) (lf 7231916385199915925512) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504007363) (lf 8191147090228696973344) (lf 15504007363) (lf 15504007363)) (lf 1053947873035026443)) (node (node (lf 6375596055) (lf 1130491476527284232) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 7010456379322219577356) (lf 15503777987) (lf 15503777987)) (node (lf 132507192090855) (lf 1044939578295173158) (lf 132507192090855) (lf 132507192090855)) (lf 8634085118581622439964)) (node (node (lf 2751782921) (lf 1130500274231050272) (lf 2751782921) (lf 2751782921)) (node (lf 1827015) (lf 7453205263087864905748) (lf 1827015) (lf 1827015)) (node (lf 3227913) (lf 1044942878440718398) (lf 3227913) (lf 3227913)) (lf 8855491090059883266088)))) (node (node (node (node (lf 106663500726404) (lf 8633995055385167888428) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400875) (lf 1130517866820010022) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 7674737328758622568468) (lf 5704933443) (lf 5704933443)) (node (lf 3211543) (lf 8191246189211708604484) (lf 3211543) (lf 3211543))) (node (node (lf 3288604689) (lf 864793388808405050) (lf 3288604689) (lf 3288604689)) (node (lf 131954281685164) (lf 7674521149379438624776) (lf 131954281685164) (lf 131954281685164)) (node (lf 14832853197) (lf 7453223280784909303834) (lf 14832853197) (lf 14832853197)) (lf 85767678558219)) (node (node (lf 50031738740763) (lf 8486511192379956658252) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362477601) (lf 7453376393276635529224) (lf 4362477601) (lf 4362477601)) (node (lf 128108608413863) (lf 8781559994178788212768) (lf 128108608413863) (lf 128108608413863)) (lf 1053962166686400519)) (node (node (lf 3422904355) (lf 1130500272888872972) (lf 3422904355) (lf 3422904355)) (node (lf 12175328519691862294538) (lf 1044926382410612748) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1085498367919587504) (lf 1044953871946547238) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8264952085320225423400))) (node (node (node (lf 11074117765) (lf 8486511174787770613804) (lf 11074117765) (lf 11074117765)) (node (lf 128655344099490) (lf 1130517867491098672) (lf 128655344099490) (lf 128655344099490)) (node (lf 48384216432660) (lf 8191075027137100775446) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195173) (lf 1044949476047454278) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 1035930175722405946) (lf 12013756563) (lf 12013756563)) (node (lf 12148162724) (lf 7453205256490795139080) (lf 12148162724) (lf 12148162724)) (node (lf 15101321435) (lf 7453367395972985421850) (lf 15101321435) (lf 15101321435)) (lf 1035922479140667403)) (node (node (lf 15944730714125) (lf 8855446078252865290324) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1044953869933281288) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 7453340379872779288612) (lf 58830516477995) (lf 58830516477995)) (lf 7822194192156302082076)) (node (node (lf 88253503491431971867082756) (lf 1130534358286712852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 43985633099844) (lf 8191210129628363997196) (lf 43985633099844) (lf 43985633099844)) (node (lf 1728691) (lf 7674755355251759988778) (lf 1728691) (lf 1728691)) (lf 8633941009990616088616))) (node (node (node (lf 352267) (lf 8633941016587685855284) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1130517869235929162) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 7010555464011580047382) (lf 1777753) (lf 1777753)) (lf 3244337)) (node (node (lf 14295474325) (lf 8855355995265201438784) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 7453232278088559411208) (lf 1531963) (lf 1531963)) (node (lf 123709622460577) (lf 7674584212968361459744) (lf 123709622460577) (lf 123709622460577)) (lf 981886979388424203)) (node (node (lf 990879889489084564) (lf 8855446081551400173658) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 7969660049559096819724) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 1044928583178731558) (lf 16175177933) (lf 16175177933)) (lf 8633995046589074866204)) (node (node (lf 88859811084653856798556166) (lf 1130496975293464602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 8781559983183671934988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449862207) (lf 1044943977012838448) (lf 7449862207) (lf 7449862207)) (lf 1035920280117755944))) (node (node (node (lf 918828892453707908) (lf 1008905279020646452) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 7453115184498247565320) (lf 1450033) (lf 1450033)) (node (lf 51683154018330) (lf 8191237156723686408214) (lf 51683154018330) (lf 51683154018330)) (lf 3277151)) (node (node (lf 10805747849) (lf 8486511185782886891584) (lf 10805747849) (lf 10805747849)) (node (lf 4362592315) (lf 1044931879700398088) (lf 4362592315) (lf 4362592315)) (node (lf 802884) (lf 7453340377673756033056) (lf 802884) (lf 802884)) (lf 981896874993221643)) (node (node (lf 53330676293661) (lf 1130500272620437512) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294601) (lf 8191048000041778364428) (lf 4765294601) (lf 4765294601)) (node (lf 131957436268774) (lf 7969876236634862157862) (lf 131957436268774) (lf 131957436268774)) (lf 8855491083462813499420)) (node (node (lf 3288670217) (lf 1130517866417356832) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 7674584206371291693076) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 7969885257028256448574) (lf 3195149) (lf 3195149)) (lf 8043591158634331406380))))))
set_option maxRecDepth 524288 in
private def p29416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c11e4faf9eda06027d6cf6b0c013eae21184b308f93ea602f82269f4f15ec2da85ad0bae14941f5859c9e2717442ea8f129e4b3c9431b4fa58d0e195a7d1c22900d23e8632c86810c093e7e12d829a9f3b096c7ad4f9b8b720b027c4c17b064d17be32c80110d0217ba32ec65d060e3e227c8c9e9070627924d8c013006a059409a465d9f120c0c7c582fd1f2226c44e0865d01e60c9a4d8c9b10cbb17542e885b90cba0b04428465d85ae19727c8c2cd1f13174c2dc85d51d9e278c7c4813701660b027c4c65d0b5a174416b85cb08de220c75acf93112119762e985b90ba2175432e8eb50f7e3e2409b80b305aa0b043d14f898ba219742ea87b11d6a1efc180830f13c53ad62ea8f9b1f223ad42e985d51f113e6e2e885d50cba0c1c3d846118c22023a7cac9e303aa273277fcef91dfd3ad62e885d50cba1ec475a82fd06023e5275ac65d0ba617443f48eb50bc93e5619387be9d6b12e43f0465d9d6a20347678f9b03aa3e544e6865d13f205a40258a390ba6175409b80191f3a28a4135805f1e453e762e885d5047d19767ca865d0ba617442ea81371e120064059823f0b72175c2e88265102a0b0416a88048cbb28e42e985d10baa0c5c194813702663c2400c80b3027226844da805b012a00ac03485ff0d221974144826b047e28a27cac3031f293e6e76789e306063b3c4f1880d1f2b0c947c54e8d8ca23a341444f8b8ba217547c54f8f8b0623427c5c307114d203675a8ecf1f16278c183880c9f1707544068307139a0b3c50c8ed58412293a406c5b90ba217544068293114e3b547c581d50606273416782d51432214410082be9f170c0c4f14eb59d9e3ad47c589e30ba217542dc8303114e3e3c4ed82bf037a21427c5c5b90b5a17442ea81d51f16229c18189cd05aa0b3c4288a191f2a0afa7c5c5d50ba63e2a7c9c4b70bc93ad61838f931d6a3b3c7ccc1d51f2f0b3c4e64eb59d9e16b450c8eb514123e5610285c89d6b3ad476782410b5a17442ea8019047a28a41218a39041217227c9c3070baa3e4618a89e29f1f0bf419282011f1b0b2c4ee4f8b864e3e260c6813285d30aac1744f878486276a7c2c5d30baa008c01289a1136a02cc0a781349f0706340b24f8185560c1c1744f7f8c2e1a442fa4f7d93be14f44f34f7b9ce225d27bcc1f314413dde15c81be936302cc75a49af936226bc4c8813b132926be0a0813d135d26c64d889d9027e265a331c5d10afe16043314f7584523bf60478efd0ca53dbe34786509ec73dbc7b1899c9ee728b41f88a2a9ee31a343244f6f849209145034f6d8c6e3dae34685f69ed326141f889829e0f01340fa8f069ecf028c0474f658ad60a422f4c19d0baa08a432885e90cb63c3c1444f63848626627b0c6910bfd0a36762828c9ebf0fa452c4f5d94b20fdc5334f5b807e01da7accee71e893d5e02f804d033a3ce411486471eab1a443294f5381f226127a8c04d1d9a3ce27a7c04d1e713d361f58a5e9e97182434785fc9e930f547a3c04100f53d1601a80769e8717542e8856b11993b9e2ec80f91dcd3d062ec8035006e058a518ca2f070203f45184f3f8c1a023a79ec68d0ce53cee026804f14353ce60ce81de9e6f0ccc22c83749e6b3ad4799c019047d3cc678489f69e5f008c0488f1a9e5b0fc452d4f2b807239e2331c663011d3ca601c80589e4f01a414485ff0d221972792c68d0c413c8e04f831f1d8d3c8618f8a009e3f1884346860c8cc7184414785f18be2198a78ec05d00be277a75fc1551d7d1876347861c9e370154764c08f1d9217ca78cc6870c593c5e0c680769e2b06341954f13835608fa788c29300b13c3e18b830e9e1b07ac0f04ee19dc21912785c0f5137d3c260a58ee29e0f009402a4f0584060162781c68f0c893c0634886289dff175c2ea85d104ca09a40d2823e8cdf1a3c3374efd8d22182a77dc3f714b93be62ea8ef786460c4277ac4b512a13bce02f826b063e027c7764ef186223bbe18b8eed83023bae0478ee99d9218ca773c0f502bd3b9601a80589dc717542e981329dc31a3c2f94edf8302032c76ec6351db71a4430b4ed9841229ca76bc5d50ba208ea76ac5d5061d19362f8864c9da713bc2a04ed181420602767c5d506293b36326808f0be218420eac5d50ba63b2a0e6c1cd002a0752765c0b9026d3b2634786089d8f0a24762c65b1d8717a4304808e9d8304e409d813d137e26ac75fc03d00ed3af652e83f114c53aee2e9878b09721e2275cc1a303c13ade01d80589d6b1754759c5d3026d3ac60c9832a835f06b40d785c09d5f11b42e54ead8a6a0a6a755c37308b53aa60d3801e9d4f00fc0e74ea581ba3a8e15682c09d430ffc2ce4e9f855a3a7607282c09c8315b41b98e409d3714bc74cc5c30b91171e29785c69d2f175417a82f7056608e274ac4631d27106c21c4e9185f23a3e0d282389d1b1a3c32d42f98baa0be2745c381164d188e34386229d130ab415f41a7834e06a42e04e8787f61672218c0b708613a162e185cc9d0712d42684e818ac6177273fc5371cfb170c2e54e7b841a016273cc21100b139de0698e758386007a739c4dd0bb939c64c28477131539be25685dc9cdb0e5423d4e6b835608da734c5631ccf12942ee4e65818204c2731c4290856007a730c2ff05cd385e70b8e010a1635d272fc1ab03d13976259842308f5) (ReplayFast.packedGroup 6 0x1824305868f0d2217f431486530cf2294c1cc80052006268e5158fbb0476268c120806c94a709e402e83b5076e0ee452989a31f7601045158fe900f5266e50a8fbb133541764d08fbb14514046078817100ba17442ea8019014a02c411f812702460b8c8084f1f811e3c7c077504987da29227a1c5d502ce0c544fc47f787da3be452442d18fea15c43fb41198baa046416883f71e860c545224f438baa046416883ed07064122468cf430ada23427a1c5d51e86233a822c5d90bae018c1dc83e50ba217544588571115d04661688119013a411482dc3ed07ee2962822c2d107e6411277dca5f14d614f477d505987da415e4d38fbb145d413e51b8fbb1355411608c809d0122026c16883ed07f618f452f8a3f134e3eec51782e30a7a3bec04d809d147e17442ea80530f6240ae1048a68833f194c0cf4efb86de16d42d685d10baa40ac50f411982320fcc1684a0b863a229a08cc11904ea05c4168805d0092023c30586910ca63bec822819f1415411677d903105a140f62c88a68a0630fdc1fd8a5c9df7046413a805d02e20124047860b0d22194c77d819f05a20fb4818419f85c609d402e819e9df70b441c1863d87da0fec535411985a20fcc16881191e2641441c9cf13209d046677d827d02e20b448298119072618f4505c3f714ad18f6168817100ba281423c863c940b0fdc50d463d84fa012404785d10baa08ec11f8241032e06941fb860d0d1a1924304868f0c7a09f40248a3b141607d401381bf03be0a9c822439384fa05c402e8049011e0e4c50b89998c121a3c2f980490ba2175411f81a5140a009c0fd8054872701242e885d50a160e0c1f6823f147e065c81e411980ba012404782d10ba217547d88fbb047608fc120819702320fdc52b860b0d2217ac304868f0bfa01740248a0b1346009c1c9411980ba0124047860b0d2217ac304868f0bfa26640139055143a266c1998118a0ab012428581f11d99266630586910bd6182434785fd00ba012450689990666008c08cc11900d1414e827905187ee28aa827c38307da28ba77dc2d107f63bec1c183ed14d54136304868f0be628dc7898a251fc23f7a81cc26f04f2285a7fec0490ba2175450d8a2b147608fc0fa819703bd0b467fe82d120670fc452d838307d2299a168d0331ffa29c402e8a6105a2026404d8091013a280452089a914ce3be45268fbb146614f4171903914de17442ea82090b361ec414e81fd04b6284281cc5d10baa026c520809113523eec519809d14ce02145388a21033a08bc32a868d0c9240e42b688d12097166c5375039810a01240298f38a06b288453885b50b5a17442ea8a5b205714b480fc50b11990b467fe8a610baa40e48198ffd14e20174024817104fa023c30586910ca60b44789901f14651426117800b02410b468198ffd14e201740b8804904fa023c30586910ca628841688a330a7a0b8c0ce822e85a33ff4510903314e201740b8804904fa023c23c902b148207d416885830a12299a29dc53b0b55142652081f5009217442ea823f032e0fac766850b14b50b4613e85d10baa0a34120823d032e3b3428482d0a057182c34885eb0c121a3c2fe8ffd00ba01242e885d51f7608ec11f89a90482065c0118393a08e01a41c98119823200427fed033206a40ac767901707063ff2824c315149140ae2ef83f114ba0e0c8154a519d9e29427facff514b9411e011806ca06b40cc23b85d5201240d2822c5090b55410e1658a1ca0670fbc8198a6707f20e0c52d5041813602444cf503f8706292281ec1f51d9926964d28265207709147fd5039862a293281bc3ef14cd40d618a8a46a06711dc81983f507f2295a819c3ef08ee0fd4818c38314bd40be2cd8a4ea0473c4c811502d94e211644eb502b87d229aa814d02114c53ff65268a4908ee3ff2813c049004e066c2f7822e9fb7177c7ed50259406294476082e30482049c0058226a047401c51446138c26023a810c5df14c1407e171819f8a7a11e40cf822ea03b275423b89d0a03729742ef8a5aa0331a342f650159fb240527e9cfd31391405e5228a4d07e211dc5235015945209dc528501388b203ba803d007146d40464fa813b1365067e0d0819f0b55403e32e8f7d13dd40364d289ab08ee402e29e839ea013177c53150078bbe28ca7ecc2751fb140161c18a68a00709d4171800d001e049c1cb822ea003177c5204fff85ca16aa7fec3e9148d3fee18e82e3100d3fe67ee826f14513fde7fb827b04fa28627fbca2504f229427fac37f14a93cb67968a6088af115c2d54ff38bbe28a27f8c38314893fb61728fec85a30b442d54fef8a7a2312766cecd03bd3fb619b83390b553fae0fb81de9fd306741718241044d3f9e2cd82a09fcb174c2ea830711413f8e25c889e9fc301240f8802700a93f7e51b8fb114253dce2ec805f00c227d45168f7307d211642728a2f09921c4a7eec27504d628e27edc53d14c13f6613e8a369faf0c741484fd5859a291a7e9c2cd14513f4618b82a09f9f177c51b4fcd84b63f2e2cd829c9dd3023c77481889f930c5c7e3c24105353f1618188a69f871a0432c4fc18b2215fa7dfcfbf13dd3ec60d28fb09f7f0b8c51b4fbd83a2069413246778cda19da7ddc5d10baa095411d4fb99e96023a7dbc6911f6b182c0474f7f9efe032a7d9ca2705c628e27d8c5d10baa)) (q (ReplayFast.packedGroup 6 0xb8c50c8a5103ea142c79c49998b5a16d4296811900ba174c2e885d5118a049c09288c3001602a409c8571044e26fc7fa8241048a011403b89aa851b16b47df85b506de14b47fb88c71ffa268c08c805d0092174c2e885d5133228645148a5103ea142c4b08ecd032e15ac11e8241051926664638fbf1ffa01740248ff7011e268c80089991429400608c8005118e3efc8008ffd00ba01247fb808f0c161a4433c89a30ba217541f690031e873d0c11d5003946e3fcc80550018b5a16d41b7852d0ba6175c2e88a1f0b4229ac285906312c53ff60b8904906113efe7df83ef000a231c08c85d30baa29241718325060622827dfc3ef1346231c2e885d5143e28bc5248279047605c47a1c24120c9268e76780051346231c52aca3f07da3d0a4d1c005118e0fbc51f48c79d9e3ff41ff80050bae268c2d0838302324004789901514aa05c44634a558ba617445288a451452160c1f88a54918f0174024808f0c161a4433c86530c523c4c1ff80050bae268c2d083830232044c2e985d5118e0fdc7df48c78ba6175452e8a2b0b060b8c46350019ffa0ffc00285d7134616841c1811920020fdc18485d10ba604641c189a307fe00142eb85a11ffa40041f88ff700ba01242ea900314a22864523858303ea2594146853d0482417e11d8a28a00704641c189a307fe00142eb85a120020fdc2e885d5200608ec120906520bd419e2ef8a20a0cb017402481f520b70c0c763500380ba0124047860b0d2219e4329862907fe00142eb89a30b420e0c08c81130ba617547dfcfef0bbe3af451b8fbf2006231c2018398a00316d42d68a5d0a5a416a7fec00513460e0c51c8a3b148600141fb90009347175418a8383000a046402e80490ba617442ea90651ffa3c4c7fc83fb07ea0fe41848a57148a28ac04782e30c162314348853f13453ff61c19065000a017402485d107f60fe41848a1b148a09e40fa808f0c121834347868d0cb619247fe85070afe160418182909ffb286c0248f391ff9419600283f91475418e2b58960a0b7160c0564f43947240045214a55948e14f44b247f78ad6231a056c5d30ba225942b88962800b295400281711e863be43fb8308800b175418a80ad14aa001478981192067416c819904d20a241862ef8feea0a329241f58a44a09b40cc53583eb14b940de51783eb145540ce1f783f914b102b62ea831501590e4e04783370c1502b652a80051e26017402480ad14a64054047860b0d2219e452a8a53000a3c4c08c805d0726402c1f683f30c7a3fb452f4a5387f640da056ca55000a3c4c08c805d0092294c80a808f0c161a4433c80ad145240be5248a5107d23fb452340ad80ba0124047860b0d2218a452a81190ba617442ea902f05c6231409385df015e02b453583e9201214fc2d54a5380ba174c2e885d507ea0fbc52f8a4914a628ba7f7c5d30ba2175452d8a3314e20fc41718fef14c1402e08c805d14e228cc8198fed14c129562ea831514a93fb6199900a9fd7257425b894a9fd3174c2ea88c1096e22ea52ac38314aa05c418483f7148929561c180051e263fac80a811900ba01242e985d10baa023c30586910cf229545148a4514a20fc4523853d1fd23fb44624a55800a3c4c7f5901500ba0124047838307fe04642e985d70ba2175452a85df207a0b8c462853d0ad615c446388c30b3a147c52d83f314ad40f68288a3287273c4c1c98a32a05f177c8264feb800a3c4c08c805d0092174c2e885d507f60fd41fc8309070629145158a5714a70b8c13a88c5011e14fc3058691134718a45298126861305c40b98a4c844b0ffc2ec817b099213942e985d10baa23044ae8225061228a2002cecf000a268c5248a190232174c2da85ad0ba20fac1f78a450a5a294428589610ad640bc4b149a39346001408c85d30b6a16b42e885d507da0fdc1fd83f30c7a416c50f8a5f0a5a142c4b088c30a7a0c042b5905311f2258c14b823a934700144d18ff71fd6406c1f5902194ce177c5354feb8b6a16b41b7852d20be04642e985d51fd6142c18388c29fd705c402e8049011e182c34886290232174c2e885d514e229ac82683e920120b8c4628a65824e14fc529c0af015a16aa4d1c171000a046402e804907ea0fbc1fc8a5f14ce287c52c8279011e182c30686910d1a18a4339800f1e6e274c1c2906114c9003e2e88507207a15fa002c005001e0fdc7f843398ce20cde3488678800b003c1fb83fb1fee00141c18a1a800b01740b88049011e182c34886790ca6182434785fd07e60fdc08c85d10baa0e0c8188a5714a60e741cc853d000a268a007c38302320174024800f149a29140b983f107f2291c7fb8a51011e1824305868f0d2217f431486791fd2001400683370672049c7f58fff14513fae2e885d51f7608ec4d08241077201b27f4d00b073228a41dc8fbb1341003e1c1811900ba01240b88fe91fee023c30586910cf2406c1f88a55001e3fac80590209fd7177c5308a3307323eec1dc89a8801f0e0c02481191fd201740b88ff7011e406c82f860d0d1a1924196800f06f2141c7f5506181f6404252ac60b0d22194c314817100ba3af4826900314a9417e51085df1449295630586910cf218a40b8811900ba3af4826839905c60ed41db83b9024a29544d58139008201e27f4c17100ba17442ea83f507f2295c50d8279011e) (ReplayFast.packedGroup 6 0x46400780050cba26ec789899503aa26dc0ba8fd90c7a2812507c31d030128164ca85d30baa04dc05281d5000a19740248a0500c2023c306868d0c4222ec507853d205a03ba507c049202628ca45dc8bb13ad28160248a2d13a2298402f84591e3d27ae51e8a270a7a290a31ec3830c7926ee08c89bb0ba6175409b801903aa17442ea89ea937700147c649b78132026c79890409187146c4f64119801e001402485d30ba217541f783fb07f2046402988c3026e0064059823f13aa26ec51d8a57136e0184012808f0c121a3c2f98f0700aa3c3450d49bb8baa174c461813700320fbc4dd81e90a3640124eacfdd1ff2289a4ddc5d50ba2174c00788c3026e006411f80b303aa00141fd805307de04640249039140a017c04786090d1e17cc1c18119143e26ec7838a3e918700141f783f91f21003e002865d001e230c52889d50a7a291c1f88a4507d240fa4eac8c302f12656002900e9187001432e88c3132a3c4c4ea904d206e14f47968f4d14ad27560078f13141e174c2ea8137003207a42da85ad06de2752507c0050cba27a44f783e91ef9265600288c30c7a003c2e985d10baa265476a81d5026e006411f8a0f1e5b0fc47af4ed593d20fac4f2463d800a19742e985d10baa0fb431e83f313d2297c09b853d003208fc5174995801e230c4ca83e9204126560028053001e3fdc2e985d10baa26540ea8137003227ae11f8a0e932b001432e85d10baa27bc4ee89e71efa01847d88fbb047e276c4ca819701224152461c00f000a174c2da85ad0baa0e0c46180531daa3c4c7ec89eb026e00640f48f2d07e22752796cf13000a0ffc32e83fd0a3e401c539853d1db3177c7964ed5800a0e0c4618053001e3fdc76a48c3800a197481883f707e6230c29e8a569dab174c2e885d513d6075409b8019047e283c1f88a1b14ab0b4c4e74a0f800a19745028a0f0a7a285650e82d313a1283e4eb82d31449281650a82d3139127ae04e80050cba01242e885d513ca27bc1f88f7d13ce3ec47dd823b00c2276c4ca8241011e009c1dc8f4b00d9275629289bf841207820bac17513ae274445dc53d13910e5e00289ef0bbe27aa007c3ef072e003c1f780050ba617544df838313d2294c0ea89d308b20c1c45d49bf800a0fec02983f907de046402488c313ca017c13a81d5011e273c304868f0be626fc1698a1a934f09e450a400f87de003c1cbca4907f23fc2007c3ef001e04660028099012202744ff89a71e1227a2007c00507f6014c1fc811904ea017c1f780490ba6175404786090c1a1a3c34685f30c42003c4df838313d2294c0ea8137072e274a4dfc0050092174c2ea89e5026e006405989b7134700944cccf0d00a90e5e0529012801f046402f8275000a0fec0298049011e182c34885eb07f20fd41f783970706003c52f439780be001432e80490ba617544f28a1b14ae04dc0ce8397014a02cc0088025136d04661f781191e2628bc1fc8383118505e600285d30ba217544f180ad145104664cc800507ea0fec1fc8179118604640298279001d2666048809d20ad003e03080050092023c306868d0ce60e0c4f48a53001e075479b89d2918700142e985d10baa27940568a2a82f300142e985d10baa27740568a14823300142e985d10baa279c51680ad9e6604da029c17502f227540ea89ea800b3b3c002809d0136266452a80ad0232001404d8091013a26644d185d30ba2230c1f489bf14a2291c29e80531daa1fa24dfc119000a026c048809d1332268c1f480ad0ba617442ea82e3118a0fb47ed81191332230c2ea85d300a63b643d548c3815a0464002809b012202744cc89a3118629441f48a470a7a0fac4d5ca1914a2174c2da85ad0ba214b4522850b12c1230e0028119015a0b8c04e8999013602444d185d50ba6174446285b50b5a0fac29688c30ae2266e1658a24815b001404d809d133229540028091013a266482c905d20460014048899b013a41644cc904f0232001404d8091013a26644d185d30b6a16b42e883eb0a5a406c28589610ad6177c82580ac9347174c2e885d5147e2924535905705c6177c4628a670a7a0fcc52f499987de001404e8091013604642e985d5147e292482b82e31332014c81587aa80a7014c002499994920b2c50f48c7863a22823fbc3250c930c0c7f2428d87e214b2002cecf118e04641468f132066266432488c71ffa017402489a3000a0a347898ff9011e182c3488679023240bc4cc8649118e3ff402e8049134600141468f131ff2023c30586910cf2194c314811905c6049c092800d001602a409c82270482091412187f700ba0fb41f4900b201a177c03b89bf0086284a3fbc5d50ba6174446285d70b421fdc53549998c92231c7fe805d0092268c002828d1e263fe404786090d1e196c08c8a3714523fe42e985d1064a0c640ff8f6511f519264638ffd00ba01244d18005051a3c4c7fc808f0c161a4432986290c9226641f78a489333231c08c805d05c6049c092800b015204e41138241048a090c1f789bb134e283c02180768c933c4c1f78a2e851b0a343248119118e087c8194649851a231c828828d1f7e19245128a0520cd19264638ffd1f7e3fdc324828d1f7e046451b905320c119264d185d10baa3d0a146c8c71ffa01740248fbf1fee023c306868d0c92182c34886530c52268c1b7828d1332))) (q (q (ReplayFast.packedGroup 6 0x261c4be897f009a028c171819d011e182c34886290ca6089c1208245048625bc4bc803f138e3afc4b88077015204e409049c785c60fec08c49a39492291c2ec85d70ba226841f28161077204f43af48cd802a0162306c53d1f8905d62ea89a91402299c09e83b90ea104662ec84e5000a174c2ea8f7b1316261c4bb806d89922302029c2cf1431003e00789dd13c62334502400f8baa003c2e8823f000a014c4c0860d149d014e02e80530baa003c2e8823f047609047dd8fb102e201b41b783f707d604640ba860d13463b6453149a3938e0b4c511460d802a14ea08cc005023226120bac06d07ee03e41938174823300144bd804d0c1901b6029800f119a04641f68a151f7617442ea823b048208fc2d685b50a5a3cec0cb821f00da268c16989d313260c1c822406d80ba275c535904f1fbe2974055806c8233014c81485d5001e174411f8fb11f7608ec120805300ba05c44f488cd002a04644f949e99e7600144c2860d07da27a2466c5d5001e1744466823e93d300144c789ab8bbe262a029c5d5001e174411f805313c627744668a0480a7003c1fc83fb0bae17647dd83ef07ca17542e8823f043e174c0298a47149241745268a45119a0ee423b89cd08b22442029c05d00a60fbc2e8800f0baa08ec120823f1f763ec479d89ab119a28541fd8f3b00ba3eec1f785d50ba208fc0cb8015047609047d889c7015627a423b89f39e2219224f4ca6714b628444d4806d866600b41dc809700da004480c8600938f175c2ec83e50ba6175480e89d3132626ee1dc8307115926ae002860d1309233600c80f08c1b00144bd898712f225bc13c802d0772025c08fcfb900d9003e2da85ad0ba217540078053201e05c41848a47143228a452883f70a7a14b452289ab0a16047c46640538c1a278c1fd80528c1b0fec184400f801e26cc30649b9800a26041b785d30ba2405c02c8037006a3d044d78772936f07ac02c49b38596268a4d3c3030e9d268e16689c68a77084c02c42e185c211e429d460d9f2e286208cc477203a0b4c510400f801e04648074397949a27e42ec85d30ba2139452484c912b90466007860d072e03e408c9043148d04662d6800f0b6a3c74306839713460fdc29683ed096204642e885d5134e28645228a510a1614f44d588cd02363b9c3bd49a79e76174c2e885d505c626cc4d388c50a7a280c050808f0c161a443148653204a04924d9cefb1eb9269e17185ad0b6a14b479d85d10baa269c29e819f119a1a44305808f014227cc28589fa934f2894501819d0142023c30586910c52194c11382411d8204840548f0a9347268c1b783eb134e17642728119136629345108a711402299c7f7804d01423edc0cf49b38ba6174423b9033136627e452884c90a7a25724d9c5d30baa0b8c2ef88c10992280a4d1c5b50b5a14b41fe89951346269e8148a469347268c5268a7105c614f481a49a388ee268c4d5853d14a1268e2ef8a72932b084c204c59b0a6d0e5e00285d30b6a16b42e885d512f626044c2898f05c614f44628f7b07ee14b480f8982801f003c002839701f225d21cbc3fb001e0014204839701f2262a204c0051ea50e5e1fc8f3b001e183408c8f1d072e1a44305808f01f211dc1fd83ef000a17642e985d51302261c1718409118203ec270439781f2194c3148477000a25ec4c0819d05c62994117400f87de046400789e9072e2762007c3ef0c1a04641fd800f0c7a26644ca8a010142294a4ccca5f014227f24cac2e30bb2139423b8fe88c7b292405089f88c4300144bb80a1130d18363068a37000a25f47f98a33207a0fb4518460d800a25f407c83ef145e04644fa83978142003a08cc11904ea09cc50c4119934e28a2007c3f91e760fec78e808f001e0c9c08c81799f1a278a08cc3fb000a04640ba89810426293a0bac649208611dc1658a2082330fe479d808f0c161a44329862907f60a8414d8591048204641718a4e8233089c005819d024e287423b8a20801f182c3488629145228b44ef8a3308ee4042002cecf000a01242e985d10baa003c08c89e31f2a075409b89b7003202940ba8a4707e229141fa83e907e605e411f9015149a017c0bb860d011d05d600281191f2a278c2e985d5026e006400789b71f0a1974030817514323c4c51489d50a7a29441cb81770bff0fec5264397809226620bac061000a04647ca89e30ba6175409b80b3136a3b8c09c800f136e3e1451c8f070bea1a442ff817502ee05a452689f920923c244d083b900d505d60078119147200144f185d30baa04dc05989b5136e3c1c2f9868f0c1209b40308049011d0466007800502320e5c78989d507ea18f41c881751d7a0fcc76c41758ba601242ea899502ea04dc4db80a507d20fcc306808f00be016c4e48a33133a3c247b9460d8092183434686210706274c8098a66932b07540ba463d87e6014a1cbc11907e200141cb89e51436075452a439782320fd41c183e907e640820bac3f3072d0466002865d023226ec789899503aa05d408c89bb1e2626542e985d5026e02cc00c800f136e3f64024863d137228b4012805f1333023c02486090d1e17cc4cc463d823226ec78989950ba6175409b80b30036006400789b71fb218f40248061011e001432e8f130092182434785f3143e14f44d189b2943f2974539851f06f1281616989c08c7b) (ReplayFast.packedGroup 6 0x144bf89850bae263c3ab83ed0b421d6a194c00f06523c4c1cb8457040e067c2eb836b86d63b94133436b840e0a74305836a88af0b8c00285b50b5a175c2e885d5130a263c3ab853d07da0fdc22b82090b3a14944684457800a263c29e85d10baa1ec42dc82d71d720afc428439780da003c789800512fa03e47e9436b840e079c2988fa68653003c1128178861300741b5419f840e3ae20bcc005011e263208cc0dd1f35023e2e8851b1f8101b60078f131e3a00142eb85d1023201b44c08a47147228a40478a510a7a05d402c8037007200d47a082631ec626bc3a14175800a26041058a4e811f0fbc4fc81671472027c78989d507f22914027808f0c1e1a1c33f8a290bb2174c2ea8a4907f61394526847709920e5c46084bd0a7e0b9422b406d82320ca40078f13000a175c2e885d500da261451e89fd145a25bc18e82e3006a229c4bc83fb14c615ac2b888a9114a14c42cf406d82320ca40078f130bae17540cf806d02f20b8c0ba80590406098c3fb860d1406284c1218ffa85c3068c0e7417986523c4c5138a3713ea0c740bc803500b2082c51a417993ea17642e985d10baa0584170899c80db0fbc03641758bb2174c2eb85d10baa00dc01a8f41007626bc1f387530eaa0e543a8406d801e0464194819f1e26275478e83fb101623644bd80350bb2139478983f902ea05c402c81eb040619240bc806d08ee028c1218f211d8d067e789800512fe20241fd88ac8233003c00285b50b5a0c2408c8981040e17fc08c8a47001e3c4c514830914a214f40028981040e27e477289a282330c2400780050b6a16b408c8985040e067c2ffc3eb0bfe166c370419f823200144c2800f0612188208cc00f1e263c7408c8309033e18f41f582070dc6166c2ff46e38b6a16b4370c5250cf323340f1463d801e3c4c78e81190612067c310c5d70bfe167410381e70a62182e00a81e08bff081c19382a0833f05c47899015000a174c2e885d5131e25f429e82e3118a1b8c0cf86910c16023c1f6862086130fec08c4225840e23340f04119801e3c4c78e80050ba6174418481191302291c51489f9149a081c23b822514a2405429e871f137229147f686790d22182c04780931dca2682112ca4d000a26044fc8f1307de0fe4524863d148a0894264804f011e183c343867f097a116422889cd01fa292a08cc00f1e2604645308a2d05c6402453089fd0bb2174c2ea83ef09ca297c26488c1097222f208cc00f1e26046419385ff140228cc171831b0e9d17fe7e782e30bbe1d3c18d8a02844f3bf41154119801e3c4c2d683ef0232081c19382a10b2217220bcc5d30baa27fc5338a2f08ee0b8c18d88a082eb176427285d5009e28ac52d8a5913f60b8c26486e080db174c2ea8a07142227c4171847700d90466002897d05c60462007c17902ea003c50c8005130203e47cb400f82ea28640078a3904da0134523805d13f2059c04f85ff14a2023c304868f0cb6089c18f81f30522160c824422793f2059c02e8a39013e2864026826d011e1824347865b14a20ca452380051302174c2e88a4d08ee293c79582271412066418f8ecd052215a447d45ff947227e404f816706522864136804d063e07cc2ff805d0ba617442ea84771d8e228447d82410446417a113c005130207ac0f68059007228220bac175001e175c11383ed0b420c944cd89770632265c2ea83071151265e2b58f8a92ef0b2c50b460d8ba21754171860c88f311e42d5475b800a17442ea897d130e0b8c29e8f8e844f05d411390288eaf00144d5474f8ba617442ea88a1114e11dc29e8a7085c304f43ab874f05c21d6a456c0050ba217544c7897d12ee14f41718a0a8fef17442ea89eb1f663f120bac00f207205c402e85d10baa05d411d823f048206943fb83ef07f2287451e8a0d14be3cec0f689968fef003c2e881750baa08ec120903902e201741fd83f91e7622b43fb847714a63de44cbc0a320b525ee2ec85d30baa27dc520847707de139451f84c911ee0c044604227801e0b2c11345318a6201620bac175208525e62e985d511423f8c530496f945a28f42eb85d5134905d61f78174918f183c04748ad915a2902405c5d90bae17541328161118e0b8c4b7880b08ee280481d89a89017174c2ea88a110160c74122899692df174c2ea89f7133e290409e84770ea5231e2e98a27133a27d4519813d063a11dc3ab4809800a174c2ea897d12fe25dc7bd82e3118d05d6007817507f6089e4568a2082eb003c4b7817507f6013481c8171101225e4171819d115a299c02e8a410146023c30586910c52194c11382411e8a3afc09c89bd015204824bcc8ad146520262ec85d30bae175413283e512f20b8c4bd8809147e299c1228477101525ee4d488ad88ee1fda404c5d30baa0ee440488ad048a11dc52049798ba617544ce8a33145e11dc4dd4175801e25bc81c832902ea0fec026817100ba2364171819d12f2182c34886290ca6089c1208f451eb204e40928121015640724bcc979147e27fc04f808e92f3023c05180a113ed23662ec84e50ba6289c4fa8a33145e0c7423b84c911ed05d600783290bb2175c1f2816107f6175c13285d90ba6175427288d905c605d423b8753115a2304450880b00ce05fc4cb48d98bb21394513899d13ea28cc51783b9063a132446c496fa07205c402e800512f6)) (q (ReplayFast.packedGroup 6 0x152090c05d024101be02d806e845b017c116422980be08a2091c05d0245049e02e812680d3016c034439b80c20e6a1bac04f06e9049602e812483bf01340ef40ef809603ba1ccc06107310e76030839c80d7016c035422f80be08ba1cfc061073d08ae02f822a80231a3400846698d1a19a2320c68d0c81186634686188bcf1a3c2f346838d1e1a12336c66d0d151a0633686828cd71a0434446438d02190a31fc6870cd518e634386388bd71a442f545ed8d2218fa008c5ed002117ae2f580108bcf179c008467b8132012433d48a98092059c04d81f5004a04ec33d465382ce194a453c0471cf115462e8855085eb175417a44938ba6124a2aac5d10aa912562e98494892f174c24b44918ba612422a9c5d10aa5155e2e885568a9f17442a742fb8baa0bea17bc5d505ed0bce2ea82f28933174c24c4179872205e2450c0051ed1171e2e185c6901b00144c7480b800a262a404c0051311201e00289868fef00144c247b1800a260a3adc00512e51d5e00289708eab00144c0474f806a26dc18e8ca3006a35946ae840d04861d422fbc3d90bb9103601a8d6504d6017c2fb83170e9e04e4206822b0ea70b7c186440d8caa1a3420680310ea334bc73c8d908e9f00d430bcf4500f239a40ca45f782de012c6b2826b00be3b1a206c0ab0c320e5e16a80ca863b0e5c18e8d6f1b9a32ec6d5826d00ba067430b8cff013e10345dd824503e60c7c322440d9b9a185c67f809f1976059c6d5819d00ba09b4026874f160a07d43138c11007a0c7c3228241081a01dc2fb81390d1a18dc0c046459d1a08a2313c1f5013e059c0ce805d04da0134054813b004a3c1c2f9868f0bce189c32280110ca6048c79c84f3084a3ffa3a7cdcd0c2e33fc04f8cbb02ce36ac0ce805d04da00d407a8c11063e04ec0c086390d0e195c114871f84821b8e7a2865180f612b40af46179b56067465d805d1b9a09b40798c110c2e2eec04a8245005604fc7d14617997603cc60880a91b56067402e8dcd04da013407c8b05013607d40128f070be617d434786910bce1914328861700223ce411484f3058e09041218d3f007e1b8603b81390cff033433ec41f0b5519ee7d780548ce73b2478346638caa1a342fb863c8c532a2409f8a7e863b0c74314465380ba02a409d8120863b0c74329465989f6007a329c2cb1ab919262ad85dc863b0c741658adf194607fc137809b02e20b8c024805f0c9208bc0018f1a8c93026c024805f04de3bf231ec09b1e0d18b61ec8e72863b0c74314c2cb1ac90c761cb82cb0639183e2b182628c1b183409e813b16b518365c4813f17ed14c602f817105c614c4090431d84de3574651805f02e20b8c07c8ce7013e0c745cc8245027a08ac32c86810c0a18bc306431d863a027c171817104de183c1208f450272142628481808c4313246c7450980be18e431a86870d22195c31485088c1f09bc171809f063a05c402f822b0ca61a4431a80f5030204ec602460d80d20004090460b80be18dc32a81810452182609c82411e890e5e0cf8396881b026c02a80291bde090403d83b507aa381c20683831c120fdc6fd45ff803a074a206cf670992182434786330cfa0624142840c8a7f017c117822b033609047ad8d2e8a6308bc22bcfa50c590c2e0f9830a872f35bc1b5c2cf18dd0c2e0fb8afa833f0b2c1668c5282f33b3c0074175896e20b2047c66d0cf5014e3478626801f003c0ea85ff001e044c32e81790ba6175403081751e123b8c09b8139029200640478f95147226844da804b012a00ac0298f13145214f41228a5100d20fe430081e9148a1a341fd85070ce63cdc5264053801e014c047c00f03aa05e419281751e123b8c0a481130cba19241ca808f1e26275416685d71e26099403085d5139626b44c989c9063200ac04a8245033e201c185811e82eb0184007811302f20e5c0ba81eb06d63e544fc8a39009605a47cc8a191e26080c4ea8a291412090c791436b82ea07ac0078179072e0c940478f1304062754166806103aa270c4e5836b063a067a0bac00f072e003c0ba8058872f07540028981059a25ca1b5c1d51386272c4e2816b013e0c74763824104863b5c4e4419f9e26174402786f5139e0fe445d4179801e044c0cf836b101a081c0bc436b833e003c089865d03c223340bcc19f1e2600144c2897d02f214f44c743298036004c1b4419f801e023c029c11300a63e520bac0370bb2174c2ea89b0811f003c0ea89b280db00e473d400f801e3c4c036900f011e05d4002897513c603e416689c082eb27841fc89e5009e278c78989df04ea00144ba8f1d13b205ac04f831d02ea07ac1018f871d8d05d678989e313b205ac4ef827513c2027c18e8eb913c20fe44f2804f1e26277c78e89db0486230c331408f80da003c789900f011e27b2036c00f00da05d4036800f033e28e47898a29148e175c2e8832914a214f41b58a0904c6090c0fc879086d700147948980865328e47898a290bae07840d18a0904c60fec12181f91d7629320cfc0051302067c10385d71e260daa036c00f0b5a01b422b820b0b9101b61cb806d001e115c19480f90a6214fc30685ff9faa274229fc2cd13ad14c632481e70a360fec80e8fd508ee29ba194c3290649115e1cb82e30652003c78980050ba617544bf8457064a14c418c88a08a6300141fd8f7a88af) (ReplayFast.packedGroup 6 0x6840ce826b0486026c13082c70cc62e224c9c19d1ede25ee3a9822e8dc3026c31e805500462d6a163c2610486026c0d0819d04d60b1c07989a30cc70914011897a858f0984121809b03420674026826b00be0b3c331824516b602a4012863d0be617d47b58f031ede179c76d8f4f045e13cc1638f3f0cff045433f4663833a09ac11486551ed626aa130c2610342198c1678c3b0cfb02c407844578242115c117466384c2090c4be8cdd007e06840ce804d04d6017c5fb80a90c7a00942f985f51e063dbc2f38edb1e9e08a411784f304820b94370462d8ca201da130c2430342026c0028261007e198c75f815501e604041208993062e0b3c645862d071a2692331c261007e0674135867d0c8e19347aa85fb045218f44d4824100f60b3c1ea8bf1184203ec331467d84c200fc0ce804d04d6017c7a782cf058e26ac2f985f51ede3b6c114824100ee01ec09c8159135a02a401285e70cfa03324d6c00517e203ec611838d0bee30824d5c63d135603ec5f849ab8c7a308c1c6838518420fac60e426192fa0674026826b00be0b3c62380fb01e6355c1308bfd048202a431e80250be617d42f38f031db63d3c16384f30dc201041c58d449353026c31e80550052305233ec4f30cf9198e1c68c2284c3026c0ce826b131608a43318bfc84870684121809504c22e2453f89a181f2268a4b8c0f316b5098612181a104c22afc4b8897599ba3cac68e4971859e25d461d80f517ed098605181a113421fdc59589a9007e0984120807700f605642fb4261863a06844d089a9033a09ac11486571e320b3c54e80f3151202a40518b2b0106098409c818d12ed098601f87f700ee01e41308970935326a44538a88935325d456649a181fe00d405181a1134203e44d289a902b2262413083d987b201ea4c4c2cf131126a607c89a5006a01e43a7c3d7059e1d3a4d2c2cf1911268607c82cf188e25d45f8424383420674135824313422e2455f824504523f0c302899f171218344608bf693430674026826b00be268453f824504523f0c30289a501e62a740b78610934b29fc31488c11511268607f80f9134609144d049a3859e2db24d0c19d04d608a47e18605059e2fc45b6802b027e01a2460c02b00d1090e0d0824311822afc4cfc0f5089d230607f88a781e60b3c54e42438342090c55f80350dc62fdc4ba8cdd033a02a401a804d04d6017c12082610452191432a8fc30c32230403c813905aa032c68e8033114e3422460c0a913fa18440b98d1b0bba0f6c1fb8d091a2600cc1978010889f0b3c61d42438342090c3fb8a8901520b3c4ba8a9d159a00fc227824100ee01ec0ac88c101f617745968a891302156c2af8b13089a10dc4a248c1951225d4566803f01520b3c54e844f048201ec03b8159050a230407d8b2d133e2cac1ec83d51626113421b88e907de154a4cfc58316660fe44cbc381163d230601f8f16889f25d456687f7033a09ac02f82290c8a195418b861905aa113c09c8159019600cc4c28b12889f00fc3fb819500ee01e4252897e84870684227824301f20b3c4608c46931327442ee48c19e5632323a7c9d10bee322230bc2cf17e1113e18e81a1033a09ac02f82290c8a195430c844f059e0b542f480a912ea032c019861701f2311c4538c788c2f03e464645e981f22fc2227c19d04d6017c32283170bd200d409c8616834306843a7898883430684673809f089e2b7c460809f02ce0c7c2068d2f007e264c1208997133704e403b499780923bca4c9c26b00be0a24322865f000625e24c7c1670276009433d498d86760da24c5c19b004e25ea227c1a119ce027c22788c1973204f418f824504d6017c46080030c891d46016819b00d23e84114444f99ce027c01a831f0ea2103602f8243033619120d0c40d1732091404a81a1131203fc602813f015200ac03486010593186416b80ca83432e6404a824504d60684602813f005623045cc8c050056025409f80690c021864054839683432e6404a824504d603fc56f802301e6040402a8c531b1a17cc0b780ab0c3a3dbc16480ef0452113c0d085aa931307fc56f462d80f218b40ca4985930217721a0c341067e17024c0c03f04c20f7403d497f84c21772206c40d15be07fc2068adf01360c744be8d2f007e25fc602815500f2260408080551b1a00a41c68d7b07aa362a4bfcd2f007e026c50e80a9004a01542f985f51ede3b6c4c0813902b20634066897f18a603ec6c684371af62614120807b130f0f742ee498584d6260e3a9822a930317ec2f8803f143a09ac03b80790482098414483171cce06524bfc025013601542f9804904d6017c0b78ec292fb026c13580270486066c4bdc2290caa25e67b58054881b10343a7c1f91b223cac697440d863a287407f8c050152103409c80f918a605bc3a780a31b1604146c6818d12f203bc22983ed1b1d25e630f8f0112ef1d4c090497584d6090c4b9c03112dd103650e80ff180a00d47a28079048203e42b18c53081a028c6c5897187ae17724b7c19b057208a40df86410ca9236609f88c291a30d5c21c48cd8482072a461c0a90a61191613586448bff005c2ff48c180b63c9a08fc05b023d22ee0268ecc915b017c813469181c239da298c2750a611a3e2588f728d1b09bc7eb468b80b6411a344c2731ead1a1e1c68e8a8d0b001473840558092)))) (q (q (q (ReplayFast.packedGroup 6 0x602185c1a1194635741a08ce7061635bc0b38a1d006a1944697819b063a02140508d8b07da363c30d80f5020626cc6298d8d0156114c077861f1eaa08a412085f700f5186e50e86511a5e00d460284bd80621c7c4b7431d943a19446978167097a0c7413b8d930c36301407a810318a6363405589ab0c49186e0cd80a900620ae413086150c36014c3218653044206fa328c035041a3e74322c25b053a01ec305c55f1cdd0c7625e819b0c16301407a831d18a5182e0cd8167015200c4130896f0c32090430583170536084c6c844bd82ce017409c813b1e8a3e7460282411a5e03d4081819b18a6363432282771b2612f4312c3fb1b1d12f6055816708a6131c077861f0c4a3d54340822d023612f2322c04b1ee90c760b3805d009602ac76184570c660b7c328430b84ea0b8c18d830b173204f40498508861725f4322803505c602a4329831d0a6218ac697819700061864106830a92fb04ec322cc050bf703d40cf450982ce14221a0c1a11aba328c2fd832306822e6407c80ff18a63014322808512f20a2601582888c8b04fc055897d04ee364c3228d2f041a266e15085911b21191601582470c8925f63a8897980da34ba1a0c323143a03fc6028341010a25e4697820d1f3d25e601a8323006222a64b782411e8a1a0e03d829f02b218262af85dc868304146c6834104ee364c1f783f91b160e046c14341994603e462980ab02de012c02e88c70c223c641868fc305be0d0429f45fb9ade03e40cf43418272048218ec19b04ea02a401885310c1225ba185c0cb04b60adc0e541a1834232cc02e8da71aca09cc026831d06822bec18582cf18c617ec679816701321a0c5d686e180463c6a341c09902ce0174139804d0d0637844de8f1a8d0726c433e8c0a8bf7369c1678c6304e617ec04e8de107de379c1f58dd90a163d3c327866d0b1a15d22fdc19d00ba09cc02685fb175a008c02a85f30bea3dbc7b08edb0452091c0798d3b181602a409f85e7019a01ac1968433076a0d4c6ea8673808e0d922fdc19d04e601342fd86731bc60fec1fb8de70a163762339c05d02e63ed47618f550be608a402a8241004a3afc60545fb84e61a247a782410c9a3afc2fd8c0b004a01521a0c1a11aca0d040f581ef1e5234ea1a0c1a1068233cc6b28da7033a32cc02e8273009a0c741678c630ce6024c0508bad1bc200d407a8c0b015204ec1f58dd90d0600c44b782610482185403d85e707aa0cbc6ea46839a763cac6f246739aca32cc1678c6319e6059c0ce805d04e603d460580a90276115c16f8273009a3bc2328cf0f030110367b08634868306846b282cf01f2318a144c24712dd098601882b90195090e1a083688343068412181f3195210346778167063e19445778261174e008c09e867a84c309b40f9809f02ce0c7c1678c5d115230241448dbf00420982144c38d01ee3702130c09f0ce604e40c0867b0c7600a42f88db505120f54130467380ee01e412083d5051236d432f802912f119466778ca904da0c7c1678c5d02ce027c02e804d01ea302409d8eec881b0684121840d01360914577463d809a3b0a206c243034232a42068aef059e317432881731b860fec6e380f3181218f42f9868304da19cc2ba858307da36fa339c50b07ee36e2010c05d009a008401e803f008201546048d391b6a17d4054819905723b6c2f58355019d194613682cf18ba017402680f30ce63022322c2b90c5b01a406586190c01189e1678c5c881b06841218245859e03e462e424383420674136840d048a08a432a8f6b012a018c02f824303e6191418f82cf193230c407986e101f22ac2121c1a1033a09b420682450452195c31c80950486059c09e831f030110360d0862703e62de40ce805f12fa05ec04f831f081a191464f8241007e266c0b48c310ca22ac431689e700ee01ec0ad89c70bee331a4e3c0f713ad18b60f9819d013e017c18f86450482103464f803f02f618b2328c0f500be19141208f45081a327c01f86509337027c0f9831f033a017c3228241138e2ac44e6899b17e5273604f826d009a19ca4e3c1f3033a027c02f831f0c8a090402689cd1e8925f60d086271932271c3138b79193206840f98663156225f464f803f033a09b45f9863d0be63dbc11482cf048230c403b807b13aa331c07d89d7871a33224eac15913ce17da4e3c0f3059e30c2331c2cf01f230c2313c1a10486198c4d189c714fe189c5ad80f717b20e345eb89cf870a0fac5e549c79346059c0bd89c7139703d430646638486068433189cb03ea059c04f819d00be273c18f86450482266a4e9c5f31ede274611782df0629266e01e899a939f07d44be8167013e067402f804d063e22a43228bfd048200fc03b89cd82723bca4e5c09f03e60c7c2068acd007e067402f86450482059c4cdc99b138d198e12181a10cc6059c4e3c04d1de5198e12181a102723d1412081f30cc51d461238750938b0aa417349c3877a01aa4e0c4a9088d068665181a11ab926f6139819d009a00840148dd507aa01ec4ddc2411ee926e62658182936300944c78317136126d62ca85dc9363027413989b100a926ce0ad83d700f126c64c985f2935f0cec1b249ad803a0d9a4d5c4c708a6060c79280ee935310dc0664663813e067402f831f0c89090e0d081f304850b1e5ca8f2b17b90986120807a8487) (ReplayFast.packedGroup 6 0x13431289bb015d0c2e33685810ae9033e1918273027203cc07d8a890c522cb40548f9d159a07bc01882b9132625bc30a8241019e01dc21b804116250b6e139830b00c617f432186810ea21a0c07a82db02ce01b466e42db84e61d4403681eb04e6017c0268cdd17fa02a401582db00d20904777829a8d071c7c66e81670d051c7e106803901ea057439d8341053a15642bc85528d07189466e468180c6272a321c5fd04e6190c3a8806d0c8b0b3c6234643827a113a2fec0f9064609cc4c985fd0c3e1d442f48c47041a03fc14d8bf10482230230fc13f01fe185a185c30b0c3e0c2c3218b8902ce272c312464384e6067402f804d0c8a07ac32181670442184446381391f8618e40c08fc904511916139864502ce05cc68d83fb07ee347c689850b0d123d3c120864f0cda15d42c0829d04263472322c03504e6067402f804d0442184409c8fc30c4a08a4120807b095a267c0af461f8c3e268a321c9fd0ca219060f78cdc8c4307bc623461f8c3e18841678c3b0c4b09cc02f804d1dde186a310c61f04e6067402681390441187e0b3816f18750c2e07c830a8c3709cc0ce805f009a18447e1897a86170c8c77c8273061604e42f48b6d02aa18bc5f88c47015209844c986148bd30c8c139819d02de02ac3a98456861709cc07f830b16da2fc47ce8f45188e09040f78972861709cc0ce804d02de268c110c05f13763d1208bc00b022e067e1658cba822f002c139819d00be01340d08117033e032c185822104e61d442f4806d1a7d17a60ce88d905a6186a185c063027a183455f8cff05a603d461d419f833a067c58288d905a617a20cfc30b033a23640cf435580c604fc1648b050c520b4c0798a9c8593067c07f8c10833f0b4c07c80ff17e1045e0058273033a017c026819f022e032c110835517760b245c443558016068430f803506aa016230fc19d0a620b4c054861b8c3603d41648bf68c370b2461d45e9953a03cc544422b84560c2a1aac2131c150c2e07c836a8457067429882d3015217a20cfc00b04e6067402f804d022e032c0cf8221960a04861718120833f0b2c67f813b1822049607a836a822f002c139819d00be013408b8b0505c605c4090cefd045d045e00580f9033e0daa065c17102ce33fa057c1391e8a01dc55f803d02762a22046c2cb1609002e0d08ca31aba08ac56f81171732002c065808d19ce0c2c30d82771b26059c048802306aa17cc2fa85f900a63d8431c806903060904110829f024204942c980af1b16132423d461b9aba0684651822b15be045c5cc800b01220234673816700920174764830b02ce032c04880230092017402a81eb053609047dc80688617059c06580910046012402e83170cf606040f586350c723d846c880690482231c13b8d9304eb164414e408d8342328c6ae822b15be045c5cc800b019602440118323061609d404682771b260d542f985f500a63d840348221024202ac30d4275834235741158117173209d4005461b81e6314a185c32319462b7c0658091004630140548275011a09dc6c9830b06ab01540f5899a84eb328c56f83230196024401187511a5e09d41aa450980a625da1aac0cb01220c8c011805503d60a6c12080690bfa3dbc4c1430b8be617d40298f610242088403442758bea3d84034824106a9032e09e853f19cd002e1158adf022e2e6404880231aba328c0d08d6f04ea0b8c30d800b000617f40f580690482032c6738509062e0a6a065c22b15be35746b78275022e2e64048861b0ea234bc0118ca30016000c0f585fd00d601a412080cb06163012065c00b0c2a02a446c80cb019a065c15b83570396011c6bd461b822e328c5cc813d19ce04fc602830b1add0d56312829a861703cc0cf411784562b7c50e81a1022e07ac0fe8d2f1f3a00fc3224117834208ac56f8ca3143a35741858ce7022e0d540138029004a34bc6bd8c051f3a18064c0815b0bb90d5604c81670092017402a85f91ed618e40c18f3f04ee364c1f783fb0c42362a116c4a90bb9000e00585f300aa0004001853080170b8c13a80531ede187c005822e822f0264024805d027204ec7ce8c051a5e00f40cd802700ee01e402a82410be6262c7b78275045a35bc16f811b022e179c187825f143a0a4c2ee84a9093e0f6c3e883551af50c2e0d0822b1aba328c30d830b0c0118be1918f9d007e096c341430b95be0c2c0aa8c0501520094298861f032e066c3158d2f0c3200fc12d80cb056e072c312c20f1b21187e17181710241186e0d0822b1aba328c09c830b0c0335bc29fc32306250c2e56f8f9d1a5e009c50e827505c614fc32a8f6b00aa02746c5830b180a3afc01e89b304be1772185c027015225bc456824106a201dc0208d7a845706846ae830b0c362e64651822b19ce059c09e861f12f10b6e30086030c3218e406582db0301187e04981eb005a091c3a880691b2209dc3018d930c7216447e88180859309d4171831b0a1108ae5cc81eb1aba03fc60280a9005604fc1158d6f064603e4629816f059218ac4bb42c981520b22115c13f005602a413a82e302e223640908197033618ac3178d2f0c323f0c01c80cb04560adc466461b861607ac772434184ba15542de81a9063b0b040e8430b994635741a08ce706162e640d08979012604f40b3819b005a091c03486010c06190431c81bf05aa)) (q (ReplayFast.packedGroup 6 0xc64f38035006203fc64c80a1022a331a018c2cb197600d40428bf300de26dc4f38651193e2fcc018808512de09040cf406f93ce194464f8031006a0c8c0f788a88043000c00581a1004201bc04680cd14fe024c4538abe819b03fc07a80cc811b01bc04687f7007a0b3c54e80f3157e028459581159366033e06585dc811b03d4046803d089e02844d289b31312032e12f83d8811b0554046406f833a020c04280cb00de2a243148a7f0152024c22b8abf05be3bda037c19d0102020c042804d00de18340b880a908ae0b9406780cd0e3e04540498b95006202bc30a80531e06179c0918f4f084a13cc2d5411597120a2466e40cf819e024c0f782c6819f07bc4ba40cd9346024c227406f81f20c8c0ce8081010a013406781eb0536090411486551f86186430286170152268c09f802b0bd20334008806f06a63adc63c40cf810a268c30f85e917e20a240368c4681970674041808501962a2405480cf023a2afc22b80a105ca2cac08a83ef07da0fac5998b2f163e142c7a786470c9e3c0433b8123097211d41ba83350b5504560f581ef159a3f3459840cf8fee0c8c3178acd13260b3c30a8a9d019e02ba065c035136e0214065819d022a02840c183ef07d6067c12082290d12195c78c81bf061a0b7c3298124837f00d4788419f806a1b8a0c1c035010a26646108651097a3552092cc250a16307208ac03513fa2fdc32884bd19b9032e04681390bd20c8c4c9861501f23be40cf80af17e10236191803501f206547a28079094a097c4c440218016008404685fb02490086005819d0006020404281a10042032c08a81830596304467f80a90142381c0368d3f03de00d40ce804d006225bc13082410c2a01ec2f383d51bde0fac1978dfa830705c405485311776024c67f417197ee024c5ad4115801606740d08003010a008411580cb960a230c544402182720084065860d1f3a045409d8640822b07bc5fe40cb804204e41aa80cb022a03e453f41159f3a03e40f78acc8197032c7ce836b05a61882065cbbb05a62db2010c139011a032c1aa80211f3a2682065c2cb02290086046813906aa008407c86450196268c0188f45024309044b7411d951204ec55f4115982204ec67f40cb960a0b4c54e402185922a22001c0030342002c0658115023a302465481f700422e9c0118055059e317409080f302e233ba010c121023a30240fb8ca9145a00840aa815b19de05c47f080551a7200a44c28db482e3059c02e804d0bf23dac31c81831e7e09ec6e383ef07f636fc2648dc2824304746048ca9027200845d3813d19de03cc3134021823a30240fb8ca9145a00847ce807700f234e4120825f0332009c7f085f50bda0b3c0df8c5d056e02c411680ea823b07dc654827f004a01542fa8f611db604740578121174e092c0344121995207dc01280550bea3b6c08e80af1a7228b43178cef131e0c5c189411d83ee009402a85f50bda04e409f8ba700423e7403b8d39048206647bb4117859636aa065c00300160684577811501962bbc08e811702420a6c150856104ce05c407a862682e300e46548ba702e20d0439d824502b905c609f813d181203fc677412199522e9c18b832319de059c09e81810c6e18641678c5d01ea1c7c60480af1a71047608e8ee515dd0476577811784263712065c1ef019504560018dab0596002a065c06d1a7102be05482608007002c0d080af0006032c08a8b7903ee008c17e8273033a01542f98f6f05d208ba08ac1f70196001408a81170be63f8402a8c9f005200947ce8cbf0c022fca08bc2731e06264c7a78323193205b466583fb07ee333c2858cc2822b001408a85f30c663f8464f862f1f3a326409c8181062e3e7c1078ccc822b09cc02f863c819707dc08a816704e6067408b80cb1712008c4e980548197032c08bc11502e6001408b811d05b60fb40b8812085b718bc6ac419f8c5e19120b8c005070618bc6ac83f71a9904863178d54823b05cc0b38d1b07da0fdc68c83831a25045e139819d13a63f8208ac19d04e60b6c4e840cb84e60c8c4c985f300aa008c01289711345000e001819f0015000e057800b03ee02bc0058273033a017c02681a1000604840b880cb022e2eec01180550be617d47b78f611db608bc1148115023a091c079806b0bce34fc60883b5065a033421983530ce637ba08bc171019609cc0ce805f009a045c75f8c110152009402a85f30bea3c0c7b785e71db63d3c11784f305ca19fa110c1590bb9048600580af04e6067402f804d02420b6c11782e304410b6e139805f009a3bf2090c1a1001602bc139805f009a048408b82db19fe0e5c608803d00ee056c21b8ec9000a015401489851bdd10de00580af024209cc02f804d1a7e3b247f043978152263c012813b00aa17d476d83968617156c2aa42db84e6017c0268ebf1822009478d412184e6067402f804d024108863708bba800709cc0ce82cf18de0b8c001822f027219547b58fe100aa311c0118f9d16d9045e120825b131634fa057c00b0342045c0578ab105b60b3c6188221062609cc1918c9902da332c21b83fb07ee333c661850b0d123d3c120864f06160a7221bc2131999088630d8273033a01341918c9901ea2fcc3128139028208845bc42db83de01b464f40af85b614fc55f8167015e29fc09e8624815f059c139819d00be) (ReplayFast.packedGroup 6 0x16bc29449d58756153a055c16f0155274e0de850493a30bf47c949cf96320e0c70f49cd893e17724e5c3831685271e1c18e42937b368c4ddce490a16396a4dbc4a1025a057a4d9c253053526c625085dc935712840b249a98332077e13d81de934b12ac22249a382d60c6c77641af835e0782093c477024d26860a58076933f06ac11c499b817a03c24ccc5d50bb9264e1ad898f89de13fa4c5c4a709c926261ac84fe8a8325ec2d38540886b169c21a8502930b176c4c1c16102be00f403d498189da13fa4bec067078d25ee25a847a92f316fc15f497781fe0caa454c2ab115125d60dc850492e70d742824971880616124b7c4ed0b55236663982cf1ae9233620385849187101426648c188de172a456c193064d22a6183866c914f169c16280c508791d4e1ae84fe8ea306d4282474f895a0f92395c35b08711c9606281628e3f109c24b471d8046015238ac1b90bd11c362b385e28e0713bc28046e389621792370c0911efe0152368c06d06551afe25a847c8d0706341934681827e2e3233fc1a30402078a339c3590f8519b611182e68cc706c40d985c08caf068c10281e286730ccc1ba8339073d1956199850b06e902ae05586248ca70384162465184aa01ea322c2f1025d190e12981a5046d19063208aff03ee35a2320c1f303fe2b9a31ec35b0a0918be27785028c53011c12140699f5a01a2019c0331351189e2ad8550817f02fc09b462580963c7a0cdc19b048e3ea2310c5830521187e05c80f08c370bc4188461985e208da30bc56b0bc11856256807502c9183623785ce8c0b0bf47c446018ada17822fec1930bf7128c1a045f787da13a22f6c2cd18ad17ae20d8461087517a627685008bcf11bc25384e28a63037416044df8b660b0225ec4a3088911d6059812e88b715ac2f140d981b2117c237872508da1c3438a84b708363a54266845f06f6116a1e0c42708890a262ac85dc81b3017403082890e4a036426f870d093a0d4c38e434189d20fb427142e986b20f02144c2e901b30364144870d06b612f2144c3410889098623a844481b314c42f3870d0512110c06c86bf0ac617742e8826081b30a2429880d90e1a179e1a785e708c61c522f3c289018a10fa06cc04506be151436880d9003e0abc02d805f049e06d415f454580b6017c29fc1bd049d0f0620183c08a631c0c1a7806100b60f121b6c04506cd0d8e1b1801706d914261e58416891b101c2c64289891a1c3426f805d00c2060c38e85d30bba1234386806100b60a2438184f386ae0f1226fc4df05d21c9226fc05d00c2016c0c1871d093e1c0c2008357078112f674a8714891b0174030844f0e3a120c25183530e49120e22384758b62172a22bc4b5099d113e24e8427088d10de25c8482884b109c22542eb86020baa206c5d10bb90f6615682c287ab04b40b1439784660be21b8c56b0a890dae24f83ab09210d56250812d09250d4e25a847e868301740308419084e0d021a8c29906550d06240871c849b0a14126433581920512174c05d00c2126c25182e885db0a5c19542e98e3a060c38642e584661542171c23305e50b6e15682f285930a5c2d042c785520bb2144c55b04c308bc395424580c2016c0e5422f80c2017c0cf422b81d20b120f8c2930649072e20283c2837f017402d81a182fe050a0cfc4ef0a8d060e20e848082e30bc418a415580c23b0a092c0130395048e24f8496824306042068068823b0274048809b175d045e27a854e822b129c0b240cf819e376c1c58dd2819f0dfc1c28dd6819b00d403c40cb8ac60f9a057c48d1cc902361078fca810b02fc156812e810300ec29d406f839a073c15782c080a704bc09980c1092100c61fc834c804313f432c400b89561772002c347068a1702001c1a10016000c0418005145a00845778099013a02446778dbf174e02146548a2d00a600c469c4053981228b408b83231b8a166c14f825f00de39cc09c819480430014001800b034200846778053014236fc0498ba7006a032c516808080a733bc6548c0900da04ec69c80af0c2a014c32982ab05960b9a037c0a9015e142430a402180160914002c0030342008404c809d0122001464c8cc700de2de2042c03d022902064d985dc80df0fac661837f070a333465f8cc90b360f5426f841680633e7401f8159019d001600180210122027404c800b000a2e245eb89a301f6273c5ec40058006008404e8099000a002c0d08031007a01bc08a8d1880df00f40aa80f300f21d3c4d240318006008400581a1006207dc04e8099033a0204042804d0a7e2fdc68c80a9004a0fbc1f58d1f1a26142c7a786890c8e09042f5832f1e923422018c0030042027404c800b033a02040418085009a06840188cff17ee346417180a9004a08bc22b865502723dc40088f9d19ba07c47a7837107d6344a018c021001607dc0018021013a0014040808500160684018806f01520094165808d019a00fc69f896f048204741108599031a0a8a066c085019608847ce8077024234fa046c025033a0134046803f008234fc6f7896f0482047409c80cd04c10476002807d07ae17da046c025033a0134046820f1a7e25bc120807700f604e41ea82611bde033630a83510bcd0236065800500a208641108f9c80df0b2c60840318596381a010c003001606840108ab100622de404986631931))) (q (q (ReplayFast.packedGroup 6 0x245c230892096ff087c0cf8b8d01922dfc47985eb12012e363b688d10ebd2dfe0cf80c916fe2e325c7c2950b492e3648b8aff12412e0620d843c96ff0d7421f4b7d883610ea599c21f14ae17541c889e30bba126c0cf88910e96217c441817f08c22af23a2c74506ba263a468c41b11a12bfe0bf8abd896e133a532ce0d1bfe0dec6f94a578942266208fc49f023e28f450ec11f0746295c4cc83cf04ca099c14a831305e60bdc1598a1d03a1298e25a85e494b32ddc5c085df16fd293e2e1852c948f0fa42704a438972179250ec0130261203619e846d0889047e08f83cd07ea01d425685dd101a044c32e480d82c6058407f8eff101620342ef875493cb005c0e849c5883616aa4ddc29304d123162ea8e6e916f10fc21c82b90869214620d88ec8f7f0d3c4c7477f896a1a2a387c4b910fd047e08f83cd843e0b1e1c8819e823f047c1e683910e1e0b1c3b1841d08f612e43b642c7843e0b1c50e88b68e1f0e8c08f83cd043e23143b9893701920aa415d89c503760bf418087e903e223ea163c11b058d15be1f4859c879b047c1d183cc8817290c2a343cd843e0e444f1819f10a2222c3a5811b03050c1610f819e823f0fd41f483a30f7e17541c883b50bba12941e783cd1376087c0cf819504821dfc4a2893d126e1d8c474870f096a05fc6908d271a1e2e3c205856f0b0600bc08f830506411dfe10f89e5032a1dfc3bb895d143b0d6c0648965883a10f23bfc77f175e29c447d817f08ce241e20384d28eff1dfc4838a6512c927964f28b7d13c526ee1fa83e907461efc4dd49e9854a0bd24ddc21f0722067c2ea85dd079a129411883f1072227a474c8b8d03d22eb450e8945126e250425a84071376365a50eca1d0b9e040c0808b33064e27445ca4a1d94b2298c52749e9872217542ee84a5079e2e341e689e90b8614cc50e87ef03762be250eca47036a094c5118a1d14b22af431e8bdd126d2af619585cb02f6117c5318abd099d298e0648bae948f09a413f8a4715fe172c080832705fa3e4c53187e097bb101c25a8c28975f1dcc25a840706b6389a4f4c3910baa17742528b8d13d22eb64b3893d12ba13b45ccc41d141127a61f8853705260c9419582fd02f62e644f489449733119c7c9845712952bee57d8944972b1f844aa81bb0bd12e36448887916fb29c44454b338436094c10c4b058b86149257fc48d14b12be631e893c94b325144b28af914b12bee2b6894095f31dfc06489448f830b5416b87c0959b15ac2b88968957f15ac2b88942957b12d425b892894cf15ac2b88896949f17ac52747bf8746295c20883f5133212941e685a10b3a0a54129819507ea087c1c8852f14ce067c3df4a61897229823dfc2d50f7d2a261818f928f7f24044748a630f7d299e4f18a89033e299a544c85910be216c42e84b506b615c47194a73912229c620e897a94df0c4c17a4a6b8972253a533c88b0e962244532c4b502fe0d6c6874a6386b606ec6a48cdb0992351a530c3031c2d297e72e888294bb067c4744a5b8a6a17741e485a494b312d41ad8c1894af0a5c2088a5587ea1682529ca1f021d14361b9850c94a30d6c74a4a4f8eda25644a88955019215b42038c2a949b032421d4a4b8ada178a524c0c9087d291e2468944948b06ec2824a41833e28d6232892e94370a5c19249e9928227a449749ef816603aa4f4c4071c81279e1ad850293cb067c44849e3833e21e2310c0a30c4127861ff89e093bf278c4f445418ad61502093c173024d179e0c785e69387025c4e14437884610da346c09f0d1927760278f368d87128452046c1808e286a345c3030bc91516048868a8a7f017403089e707e2279402f89df1e2627741fa89ef0b6a16b451a42e98d8215642a282e900b6017c2ae853f0d85290e2d38480948304b424a4a3f8bb628f60968a3b892616fc17c4a3980ba017c16346c18a8a0ba402d805f045e14fc3604a3780f6005411c4a358a1614b406c46c18e5a15843604a3185fa17922a2c2e90a8a018402d83c308061512517c46b09c1262e0c8898a8da7018402f83708a8b1514369855d0ab61ada369c5450da6158c11786c0945716340bd827f065509862ed82608da708bc38242e985d21b242ad86d2945311a42e542e994521b54030805b05d128a62ac86d3845e1b4a513c359078926262768988944b14cc74c4a238032004c0e841a383460792510c2011d71287e33e8110943b010c07549fd86ba18ba340c9fd0d0232724fcc4a3088d27861c189f88d0f0be41298e908c47188c59c8687167d188e4f0862280d3008c034473d8e7a0d7439f4a1b841e094c50cc1a5039d13e627c801e942f0be418a4069812201a402a40c18182123c09b4a1581320152509c55b09f60ea42a74a11894e1fda506c1a303d1282e020807694130a9c2d541df8a16077a503c4ad02c928161bd8b369407107421c4a0189b617724ffc1410243024c09049fd828204ec5be40ef82ee116407749fb86b6118c70e49f99c420e2471f49f795762b041bd8abc93eb2c9c58d837b167127ce1bd8a9e93e315b428649ed8ada27ae18185e293d338841c58e4493c70dfc1c28e2c93c30e141c18e5293b709cc7a749d9964e0df458d49d786fa2be23fbc5610bb905e60bc87f68ceb2cac1dd8a808c4738fc1c68e448a5719d479e86231e7e001c07745298a56) (ReplayFast.packedGroup 6 0xdfc59b441f87861cec1d9834b002e00741fa83f1036e0e440e9841f0ae72ccc2f78e5d122e26244aa441f92ba210459981bd12a2259c25c83731aa10c1606f844c83a315844cc41b780ca0b2403283c307e215cc1d983e907ea007400b834b067a2ccc3a085db0956167403c853503a20fa41c8841f07220c141f483f513c60e445ee8a41036d0c1618282668e830f0c032857307660d24406441f8ec6107c25a8a4110d60d643a043c380ca1d1423683c28ec72904447474580ca12743a2475f837a06ec3c6474b895626623a2c55f13311d0e089873f85fa0bda164c4a305911cee03285738abe12a44cc45038b7a0bca033c2bb00ce140a286c0c502890f0e24e8427088a113c1b6c33d06d90b261f48a2e80cf0d3c062844a80cb01942af80670a1a21e42ea857307860b5c3eb406580ce143448682c9105221e403283b3067a0d2c00b801d07ea0fc40e981bd166625040f482d511d2085c3eb83590e890b26033850d07ea0fa443c8561059215ce16a88e88a1b15cc28680671d361d0a286c73b0abe14344cc45738e76157c03385d5072217741e485730e7e3b4a39dc06700ca0fc41c883b307ea0d2c599873b0e9615ca10bc5350532085a3a5c3f507d206841f883b306962ccc3a1c3910e851d160ed8d2a8e8729044f188268e7701941d9834b07e2019c1fa8b33072215cc16a88d31312239a2b9ca4110ed06862b082c8823f054c133406780ca06842b0855f0766007411c83e90bb6047c27281930036063c033411f83421584032855f07660d2c1fa83f107222ccc08f873b0ae60d744e98989108915ce4908a711239047e03281a10abe0ecc1a583f507e22ccc2b08391023d107e433898911110686032874507d2264c20f83f10ae62f740d0898b07661d2c3a1875f07ea1db400e801706960cf40de835d053207840e98b331a86352c695850b0ef515ce3a28993083e266428684a70e961db414a85728e8b01944c9841f07221d8c3b988c507d21d123b9c77714e21dca3a2c3f107660fd45ee876d002e0d2c19e82990e891d8e032899307e2266428683b307d20fd43b6801706960cf414a8745966601642f7835b0e8a12e477a4745939e389a3a0c4011c4d1cee43686bd931222522f7c91d131225822b9c75f0e760d7452242c78bc20b1c266456f88ce1caa08fc11f09de278c3a98a548a1b12b450e44218ae2178220fc41f1326019428680c9106606845fe8391084114361c8888b171a06845394421907629c4420441f80ca04e450e83b300360fa41fa82c900ce264c00b80eb02620cf41c8841f019229bc177842106ba306c60c85df181d108616a88dc883f222c436841d06ba10f40c1813f07890f0e14c8a5a836f16842ce82990e0606ec297878e834312944cc419b894a15ba033c13100cd047e520888914e2223a033c31305ed0196032811f0abe15842ed83910a1a066c0db890d0ec620a403381bd049e09441e1821f04fe0ffc51d8113028605ec272893d03420cac47441b78336047c03289e30ac20e4474d8c0a8337047c2b0855f0a1a01943fd88630e8e019c2af874510c5019608f855f0ac20e4428680651702157c2b08b8d01922ff4064881e80cb1fe44f1811f0ac2157c28687f91d360ba42b0839118220194520874080cb0d742b082df072203241e2806506ba3b4c0cf85730ae21af44fe843d036e066c20f84210bdd30462af856114ab290440e47f9823e1fe41c88e9b175a157c52a47f9823e13bc2b0855f0ea61fe251fc4b70bc114362ed83cd147d13c627885710a19302e520882698130a641924aff859a1172247c48f0b811cfe2b3852f0b391cf61ad843e823f0e8c08f456f882a1382163c3ff0ace167208fc2c7147a047c39e856f0e8e1cfc4f1876292e706f4280456f823e1cf42b78829121a019c3a2c391144d15be39e811f07221d1452089e30722209c769852f0ace15ba3a2c7fb10c6019c76985670ae221dc1e1852f1d411cf61638a3d023e2bfc3a28973023e0b1c51e8aff0e8a278c39e898e8e8b1d143a54c058b6617225d6c35d033e0f1412389fc947b128451e4aff823e264c5d6883381920e4440f8aff1809207e40f835d087a106c4194bad87222e3251bc5350b91278e0de8702879b28dc09681611d2e063418942c78baa0b1c4f183cd13621d8a4f1c2c7023e087c4f183cd1759278e1c8821f058e278a5d6c829175a2432163c11f043e0e441638a57033e2e063a589738e861d7c0de8972858f047c10f82c7079a03242ea85dd093630141ae8b81087d301640f8bfd837a2fde15382ba858f0e441638b8c97e706f44fe4bf1893617725eec3e907ea1db45d7cead0b392eb60de8b9580ce093a5c6c80510da2bfe1ae8a5d80ce0f12245c03f00f1047e2ea811f0bba122c17b8313052e1db252ac86b148315c4769476d87d2295208fc21f023e0e443b68e9b033e1f36486898912811db63b68a5d052e087c08f8391033e2bfc29a8a4105ae1f3252ec76d043e047c1c88a5c96ff15c42f182fd06492bfe1f485a494bb0a5c4f1819f10da29061ae83c500c61d44134476d843e295c2ea83910eda29740cf8763125e2bfc2ee849b148224f257fc5dd09362bfc49e4b338a5e2c123b6cb33043e047c52b85d50722177424d8b7f033e2e341ae8b810eee11843b64b8181922e042338950971b)) (q (ReplayFast.packedGroup 6 0xec42484aff89de2bfc28049cd8ba627324e2c0471389131e26380b9003d06ce11d82370366153a5d6ccf719e211646194b9989ea0b9220cc41908752e361668d6c970312742ee4b33859a0b2c62c4aff8a8606d410f82629533158414b859e94e709fc1924a4585ca08cc28142e58aba0b92310c2710c41032e03a80ca934712ac52243c1893a0f02295c5d513450f8e025852a87c30f8c2ed83e094e3071415f4365808a0d92530c0f105620b024fcc46b13f1297e0e28e8894b705fc2674a5593be2cfa51dc5b10b66030a417c82f1b9e0c7c68144cb8996057250ec01f0252131a4fec4b70999278e4f18df293d30fb424a49e39c56177c71749c3805e270a4e5c1a50479049600c8124938b0cf400f49b1852e09a2114c53d0451268e00c8eb2930b16fc160497382a61772055c459015525761658d9c82571284217812b143a1284249812b003d252e2e989b0926f16941f7859e925f2344298492b86762342489c0f1020d23ee72489cb1cad235e11b855481af035c00f48d1855e0ac400f47a786060c1c3d3488b86021792428c46708ca21c20b1c13702c52106081815c906f01d43a7483381ba0b12417c319063633d2416c0f10219206e2e8855d136102de183889c816b02d405b85c0819712b4065481589421242206c55d08191d0e2ae85d10e851206033818f0901042630f81088eff31ec54c838318ed1cae25380df031e1cac3b9c61f02bd1d0e25385dc8e57037c0854725831e13a238fc5b30b951bd619d83788c5f093c15f45ab883a21422a3c5650bb913e616a88708903129c237840f09d111e61b9847389da27c21e6c41b0e550f0e2558446877f069475342f789ee13e2153c01d039d094625884ce849f07040e3801e82eb0e4423d406782ea019c4208ea5112206f42f4896705ae28943f74067849e13bc0ba82511d4a0bdc1df882f10fe244c0de82a7072a16ac5d68419125612ac03343bf89de108c25c8e6d141221a217bc4ef110e20dc4a381bd054e0bdc25583bf0b5509460ba824f095a17543048ea5078613bc128887f12a60a9c2b586170b5611cc7694251884612e42d582a704a10f0e2778887106e251c0de82f7854e16ac17b83bf883624ca128c6171125093e250812d02ea0f344cc824f147615942dd85bf05f2087c4cf83a30d860fec1fb8a4f159a150a0bac17509020f0c12842f7854e282420c806684a3120c12882f7096a11e217bc94b126e09f625b8f9308c2106c57f42518baa13bc17b860b04a21dcc2a3827d12e6206a128c251105a24a45f9891084a312dc1df888b04a2240217bc4ef0c5e0bdc2a3827d173224c2317c4ef0c5e20b44ae81bd144a17a44a4462f896e185c3178938849f04b425089990baa182c127462f854e2712240c1751d4a0f0c3c68479906617921e1cea5025a28ec2df82f505fa12041e1847889030bf425089990aca0e8c23cc6e30d850efe14c8a310649094623088d0849f06344c2417584a23a940ba877f049d09f67c98fab077e11e2127c481049e204440a83951cb9093e25a81390ee6217c37b88f30dea06f47c985e11cba1c7c13e821f0496093c04a83b913463a0a240c4b511ba235427784230bca12042d583bf85fa044c4f441759d4a09441e683bf02ea1c9434584b70f1a252c0de89fd0c5e24a41a783048e4b0b5443343bf90b2235c47d8813037a27f41df471f9f561d0c7c946bf880a134a17bc4b50c2d094617b81130baa12b430483cd0e4a094440b871f1f561afc23e89310832291238fcea505aa2232128c25102eb05d43454251895a094425a8fab0d7e11f420c8a450bc215ac49742519d4a12b43458285096e1e344a581bd0ad609443178ed30b12018c1a783910e3d1c9639288f51f5623f2392c73f0e4a3eac23e86bf083229144704817896a12dc4a647258c2e23ea17bc3cd14aa12b42ea860913c60bf417a82f7054a087c181873f0e4a205c30b881493c70f344f14175896a05d24f1ca5505aa278a52acea50f1a1754256860914aa0c0c42f861710c12956752878d0bc91c960de8724948b037c236844693c7179439fc4b50e7d0f364f1812d147616fc1e682f893c704b44f185bf14dd0f3625083cc947712840968355143b0fcc24b49e3825a0e8c09149cf880e133238fc3ff07c1150e27785428a1f076c28743bf88020d641df862f072206f44078813095604b438f498b86b6280a4bdc403077d1eee16a87ba8b130a142c44283850a0a0c3dc496186361792163c4b7058d257616b87da92030b5c3e8488b85ae1f1a143c2870f1520ee142858690670bf4341482986ae3a5240fc18d06a1203600a83088d7f107435f47f987da0e8c1ef43c387e60f0a241c4ab01be11b4241478d896e12d443e4773872a151a265c61f020d131e15982f4898b131470784cb1a09131626384c51a011d8e6818e0d0992384a159c2b3056a007a240cfab090223541ca88f2860b12ac182474581be3e0a39fc4b711d9151e25a835312f6044c2d385470bca087c39f47418972178239dc30308b50c1623683048e4b0aec12780630e4915ce2998e84883f350c22c8c428593040419341b78ada28fa032c0650592107c0db83c311220e4452f888a883f0f0c39d83b3069600741fa83e907e206dc1c8841f034215cc4ae8901166625444b3831303d229822f7ce271c7a) (ReplayFast.packedGroup 6 0x49c5a8808b169e02e45a4801107d60fbc1f68b5916ca2d8428581731a4d02f60458b4f017202f46c9852116ba0fac1f683e916b212640f6820d14ea02641478b4a841b2d246c98b5d07d22d6c1f68b6108ee0fac5b28d1d1696027c5a9820d1a0614a2106cd1d1696027c5a98b4f1b262d741f58b590a161f9c1068009169907b60f68b5303ee341453a412781722d24093817302ce2d845a583f707da34ec5ac4127824e0fc41f48b59073b2d741c183811a9629d2093c0b916920174008808b169e01344638f190c26023c29180a500322d6c1ce823f05be049c5b083f71a262d621cecb5b16ca0174008804d0c26023c308866b0a720cc423b8b6107ee0fb45ac8b5d0a160ccc2ba840307350cc600d8013073e0e7419883b506ce2d5a291c0a500320fe41fd83f516b22d845ad8477024e0ccc31545219b260fbc5ae408b817a02ec00c899103d2022c5ac85210a461702045c01903c202e45a480111a7229d4318808b02e6343c5b046318136360a315c39f05be3572045cd3914ea013c0f5805d1e36009c5b18205169900460458b65003200446b481e8811709c45a98011011300646c781e080232d3c13c8b55062a09ec5b283f516b60fe45ac833307f62d8468f8b5d04e62d441368b5304f22d540458089014a006c00982df05660bc45a48477024e18ac318808f073e14e43438b4d033200440138c3114e9347e13d83ef16c9193600e837880132d3c0cc8b5903be193c7b8864d0cee00246978b4f07da2d7468f838116b1002613d850b009a34745a58d0106ea2d5c004803b1b822d841f68b5d1b260e043088d4d16bd370668e8b4b02da3cfc04f805916a6084c5b14d0387de2d940408b571e562d341128b4f0332340c1f58b589a070fb45b08d0306fa077c5af864f01fa19dc5a384591a0136fe18b8d9306462d2c0b68eeb1951065e5a88197045309dc1144db99aca2d1a6dac0f10215364e04e80a11b2536ae0d2825304710236129808c9b4f198c11f4d97813e026c6c9cb4b1a3a29d26c7c20916c5078e28f81e29b1b094c14e4d8b83fa2d32654c09d1951360e5b1820916a535ee0f781f9169e08945a946618c7e198269bc2cd168d34765b18d371a3a2d3c10586789a6f34dc5ac4d1d859e3472690cd21169d35be1c18b5c9adb0e0c53a4d3f88b234fa6b4c51b16c535961678b4e9abb14e411f4d0383d63ca468146798a3e19e26acc16b04de3b0a6abc38916ad0a3e07d838516bd080e027806101420dec1c08b5716be00ec0408b530356353476186330cb63554203831f05220a3c0f981f904822d3c1018b4c9a9b05a407e8b469a5f35345b04c3180c22d8c1bd8b5701022d4c0d58d2f16960284027816d1d86355a0d5c26b04da09c45a88b4f16ca06ac1058c309aaf34bc5a584c902da0dec5ab8b6301022d4c05086331aab0c7c0c44d4d88b211445a38d4b81fa2d7a6a2c451168e350e07d8b5e8673116419c4d3f81e22d1a69ec51f16c534ee6978b5c9a73082c5b14d3781f22d1c1678b4f041604145af8eb706fa2d5a697c383070229d40828b5e9a570dec5ab4d2780be3d420f6c1ed03ea2d8c5a68f2b14e934861c18a750702347e5af80fd1a35347607c8b469a370b3c5a34d1993221772101c20305c1344e6878a7501fa2d7c1c08d089a1f0e0c684c3ed16b934160368d0383de2d32680c50b065e0dd258bcd01162e0e0c7124d0186f60dfc59a48a58606229267fc4ad07bd33de02280ea99eb0cf41b44cf39a6e07f45734b339666236223dc41d08f533be18385e499bb0e0c1bd8b1a99b738441668c92999f11bc2604bf5802a00741b446818d022fd2666c5631cdd332e2d985bd0a49330e2e7810309bf137c2e44cbf82060b0256acad50a7a2ba2659c1c51065048e00d842d025e048a64ece891d46010c64e4c299852062a654c4c902da0622400c407110906e63cf81b91001328e2b382e4993f06442714c2383d20852051c0a3184532761198235039d32662548758991b0fc452741af835e14b2645c1e1035a0afa4d6c015135931e615782be98df07f428246c387561b0a631c0490096013c54d4c5d82de059c54741878992061a5c0c5d31701316624d84a70261315e2ed8264806b00d403d42e7808a1112155c30705560b9a247c5d5091e0be2629c4ab0895229618388a4988f311c0f781f91ad1311e69e81f31a6d310e29a85ce97f311a42e64bf596be2fd409e8bf883f7009c0fd4c3b98ca2a541c28c609867198c11b405385e2014a618c51b03c530ae238813098533db402a41fb83f60152612c4a308d613a2610c0131841308e1388ec50c41308600d8366971b00b403549b9859e2e32403c0411e9201ec403898690b70b6416b885a8ec702844dc44c5898a1d8a60ec1ab03c1306e2b08262982b0eac0914a47897e291c2484309808e0c240e94c11808e074a605cc05057d1dde468801f01a60b023acc5d10c91075e60587750e6e1d640eb87770ef22dfe2b68b7e981f03941624c0b944a1cda5bfc5870a26178a3bbc2990ab22dfc3bb4bf385fa178a0ebc1d70e6e28943ba81b50bd1075e3ac81d70e6d29ce18a832493e31db42bc854e8a270bf453941d7944a1dd4276851303ae1de2289ca250eea085e2b684ed09fe27c41bd858483af28943ba82990a6a085c2cf81d70ace144c1b9876897bb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7760ee8e1c8cef128c51743e38b5e16f42da83e28ce7158400545e18cde019a0f6c1ed1122178442f8a89110519c61b984ed03b61442337c563118919ae25b8cee8bc307b444885e1096e220a2f0c8830bc20bf40f68eb48bc30c9c2f0817b03da133c4484657831a0bb22f0c1ed08ca22420f6c8c10bc212c40f688990b86180444a4655894611a4327c99b0cfa111a2fbc4a70bed17ce2538c9e8bc317840f688990b0a15b444a846f1cf917860f688990bc20ffc23784e08bc31294201886c86eb13b428741ed88de07b41ba886c83db07b4237819a88d711ac2714599896217820f6ce9b110607b423488790836117c2588eab112907b60f6837510da129420a84e91d0e14d43d1819305b2217a1bac5c70d7907b62ed855f0ac221b440281ed11060d641ba84e90b8e16642ca889507ee0dcc7108ddf1e8e26b45e98c110492354a1bac35908be11a4749887883db12c40c9868b10bd07760f68e3a82ef016c0248f2e801b024401180550be61874337805b009205dc07784591e3600340ee83748c9b15b42c2463b8952111215dc2a9057518c638f82be8c57156c4624625836a20ca309c46708ca2082308c46706b622da275c4eb0e1a15422f8c3011f2516961ad8359121d15de0b4867a852b0a542cf457588ca12cc266451b8a36079a2b4cb1507722c4a017c023005a00bc5644523808a090a290c35b0ce500ce3b18edd0065147e7298e2d07122cfa23fc55d0bb91026059813080f300f403c43e3800a0de21e5c80110fd0e7667981f703de2b4a1cac55b13a90dbe2d68e808667007411b43318032004c0e7432f89521822147c55f1ccd0a2627787e884af174414442298aee2e62106c561052e1692101c949096e256a0fdc81712bd07b658b83891645078e1ca847e835b15a42c241ab85260caa0cec773020d05be2d98530824f15741198554822f0eac18540c38ab6158c03340bd8ac620da046c57f01170fd42aa407d879601f2039c073143900461d2855b022d002600880f1001236e2025c485026100260458b5d07d22d6c025800916b1012e04581aa8013022c5ae800907da2d82004c08b16ba012c0048a75070a2d8c1f78b5f16ca049c138833300c2365c0048a750092004479f8f3d011a34fc1ba408d84e2365c0048a75009205542f985070cae07ec5a6408b96c6022c28f80898c9a07a2025cb5316c6012c0448b4f0a3e02f2044c00914ea07dc5a980c3011a2d340d68b5113b6191c7aa819d04e6017c0b7808916ba2d4c025800914ea01241fb83f107f20b2c5b08b5b16ca2d541148dbf1f8d06b60448b5d16a62d8c0048a750d82355a046c08916ba2d4c02580c3011905be0448b5d16a6012c0618b6303d6083c1048b4d169e023604685f31e0626a41fc8b64811b002453a8d931fc102265a983eb00972d640618b63001229d40b7808900963f9c6b7404b811a0a5c0258b5d001229d41bf8b5707a2105c0cbc4a306c50236061816f16c6002453a829d0b3635ba044c0c316b205bc5b189910112023414e85970bb902360048a751a3209746c5408996b2002453a8d6f018605bc5b1800914ea26441f7859b07da0fa45b2829d16c22d6c0448027169a09742ee4089848202245a781ad169a02345a8853d0d11022604485f31ede065a044c33301120dd43388f55032f078460e81968113002453a8459168e022450a8b4a835b09044c889a90332191c7aa82290bba095c5a8416f96c6002453a81eb041e08245a68b4f004e05bc5b289a90c9e3c0c33b85f3142a2d2c1c18b5d07da0fa45b08b5b13ba351432a416f801206b453a40c3801229d40618b4f02de2d642858b65035b0fbc6b7416f82de06ae1f58b5c82df002453a850707121bd45ab412782da05dc5a580fb168d030e2838b630412030c2048b5c8187141c05e808b96b2012e6b6800996c6022c5a381e300122d9402583f916b1012e0048b6502de2d7468e8b4b04060fd45ad400980122d640b78b5d024e030a004c16f16ba00245a981ab1b2634745a5808b168e05a4025831f07ee2d8426481ad0c7618cc2f88ec30c42017c0f98b51183a2d3a004c08b168e07b45b2806d169a00245ac86791ac900260b78b5d06de049c6bd800883db05bc5ae8d1d16960fe41fa8b5904062d6a0b7c16f1a062d4a0b7c3eb02dd078e1058d6482df06ac6cb83ef16ca022c5a38d1d16960fb45b0816916b205bc22c801500760f8c5ab8d01065e2d3c1ba820b0a0e07920d6cd971aa905be1f78b651e562d3402c81eb04160022093cd391d6e34aa061cd2116b102f65b182090c9a078a052c1ad03d1022e00880f0811311446a1401181162d1c6b2801114ea006469c81e08023049c5ac8383002234245b04011803207b45a781e10022365c6c1401181122d2405e817116a2017c0458b4702ee049c5ac845900220294312408981162d1c6b28089003207a2044c01903c202245a98113041a022c5a3816f00ba049c02580111ad2030c69c820514ea3b0c5a685f303f50836093808b0032365c2908b53137e030a05ec0bd16a9030e51d8ccb0a4a16ec06141ed8116346a093c08b168e359469e808b168e00640f48d64817b34dc045c08b169e07b40458b4f017a049c5a8804d01722d2402e8011041a2d641fb83f107f22d845ad8b6502e611dc29e8613011e0cc2106c39d017a) (ReplayFast.packedGroup 6 0x34fe74482c51a7b0c541644d3b86560c940808d399d460c5269bca77059e29e259dcb3b165614f45784817902e0e0c5f24af596622bd429e8b448c432cd457e862116812e1e5c58383170d277e54782cf157127664ef89d89a6b159403b83e0902f392c71c853d1b7507ee40b81fa9a5f16f41a649799d6211bc318806d15310f4e1e983d10bb907ee4a984b903f506be29681af144225e22a1c993104a150c4594d2b94962502693c7d703b6250251ac45f151a172c31885b305821b4454c8951946a119c2318950946b28d449e46d181fe1b42690ca2508de0404195827f1a3a25b44a28d1f89da0d6c27f4d1d891a2544528893c92d725ac7c9895895f3101c57c4d1b87de0fac0d743c9882e0fac1e4834c9a330fdc1a64d1386b613fc2d3843888eb0c1c525443d89fe169c21e4085810a11d230ac30f001d057e0c786148213063c25380dd022a057c01a810894133b94040826891a3108c50445ab8b562342687c40110dd08ae11580e916922d5a684c94513da25020d6c4070359341605d82c096cb0de41a28444943b0ab45b241858baa0612324c5d30c91061e05081868e4b129c39243d589420f524d5c02713550a562b082948257006c095480580ba2872177c2ef100930a604c8c289a07027c6ac418782da061a680c3591219302611f8c0899bb0d341f481dc986716f42d985bf069a0fd4296442f885e0eb41f68490882b10542af8c3291570d6c1ac88aa9087210c4b588a911952616072898513f127561ee811491a32754470462f91a218ba094c18d025106760ce84ad19b933be2b58a3e833b06340ce4cdd831a01ec265462f8eee006431748b9928a20ac45488b89863096c03d4b6596ca3a8a54cc19314a5194e0e3865294d73a4c3b7468181f21a02088c193022128362b08a990ec5168e1568c311d45080e10184b514d50f6674482ad07b1087614c821d141a086a23ac4750581035e07381c70382035a073c2bf058a039c46845298b46288429440d791a2035c1604cc19982203a650c3131941330644e88a911d132861568e891d1e0bca64fc01b0eed31d654c8262845b158c1164c5f86260b6a508c53101ba16e45084c5d807e010c0b244e589ca04042704c5383260d02628cf930fc52a6624582648c573ca4086420d95320fbc10645538b3a176c24841b38366154a226c17f0e690d86173801e86bf12a41b08447088a0d7c3154361895210a4731862b06c2113209bc01300e204da173c2e7088d30ce743819a8b3f176c2cf40b3816604d2618c691057d306609682ad14dd304e1838a6294230ac45084b59882a19e2508c18f022a28441478035122517de03a84ad02c117ce1498eb0832306442fb85f28ceb129c0c7815f1d96042a331c363069915a6331823c830b19cc255818487b30f64748444b8bb609a21dec44b16b210ac21481c91ce90ede2b48675076e0ef453f43d98262102419883d897df304c60c845917dd185606e8614983707fc56d472588de1c9260ac4ad0eb130262b1807504cd2f760e28293058a25dc10e4a0388be280a5ccce311c4611dc66045038466140c09346c38d860bc460a46c38ab60eac1fd855280a70dac36185bb093e0eac08b805309292de62178bdd003d2d96069862e947b06545294649893e1922094c12911290d5651e8355046210ba5b1c35f0c7504ce178813281af039c06b45698ad229ea5b0c37f1af92d7e013857696b32d641614b5d862a0c9a0c5c1fd03ee34d20c2c25700cd020e0c580830309150e111854296b712bc2ee4425893a10925acc5bf0895276e4ed8c7296af03a44c28c5296ab31ac1678d6a937326e46364ac783e62b1a5a9c2cd0596316a5a8c4a309c1226644c8d76969f26e463682cb18a12d364ed8c7088ff175423f4b4b8bb62c5a5a4c04700dd2d1e65082cf18592cfe0368ef7020d2c866af81f715e92c5e619855495530c546044a8d9d3a16cc7574a7594ea27864f08cdd164d29d659c8e2906fe38fa523c1051d6e1132443ce191c1614f46d841b98ebe06e2387c78d0e1e221a51dc5df1c1928be01c8f0484e338b4722837b1ca509ae13582711b79287602d806116f1282e71d85831bb527c602f805b00c22e9a4eec45508a63772055c05d0155276e4ed845908a637fa4edce0108aa384a4eac42311c526fe18d831f18bd26c62e985c1085f10bc216801e815300ac05449ab83fa28524d4c12707ea0b924bdc35912f5269e62e8aa902d22a324c8ce5f0aa125260e282c491af0d6c48548b79c6a36dc29e8e2291330b3c63a489581a20572316cea3061d02a6054813f0c592246448815c826f05740b284a1026d22464d58eca8c27184c41243e588a2114c63643df87ca282c1ef488388ca108c2598eaa81d7006c00b80ea90f3011c4c6486d860e269a38ec0910e39217e1ab840108ce10fc2698141078d20162d98804906f02ec07848058b7216fc6d34801825e125a315c0d501c6007a2f0c62b0bc10a5629a829482470e9c09147f98936291a3d1c55913e104ae00c812a86df12941b747738ac627321dfc259077d1d8e14b8c1a8e3f15844d8414982921022386c55911ad04ae009812a8d83127c3fc46bd87f2153a344c0431d5119e625284e8809702cc0a8804a83bb077458b838507020df458a41dd83ba19e41c58387164119e670d838d1621)) (q (ReplayFast.packedGroup 6 0x163c1f4826b019e09b40f982dd0cd2197c14882cf0136025453b40cf88be033c4eb8aea84d7117c56a8279070a09ac06741a188be172c2d982c1065603cc2c08317056e09042b086910eda0bdc0d083f9077e0a2c22f82cf18750efe1df8ae107022b721dfc385071a36120fac45f0b9616cc16080430a5e0a5c2cd81cf011e00741bc81dc8353000c0d485cb1d7216cc16080430392294c0e7808f143200740fa42ef85de07cc0fb8afc85df2b8c0ff8d6683eb172c2d982c101e614bc1bc83bf064a3afc4048581062e0adc0ee858f136a0f5c18a8e9107d2012c56f83cf03ea026c13682ee87af2c8457143bf8b360772153c2a7059e0b2c63842a78bda35ca0e4c5cb0b660b0475c8581062e0adc120829705da158450d869101e61db40e483bf05ee06841fc83fb067e0f3c145c26d03e60a9c14543cf95fa31946ed8deb176207dc006433f95c6361c1c18d9485ef16bc2d8841107d6198a0e4cc75161e285a0d4c1a91d460724539427995aa09e404d81ff05df0a44153c66105b909e66b0837f1ac50726001852f038606a4037801706f200fc5a48ea313963ae41988317056e165c2c8859b167e0c9c07d812f039109ce16782cb18d62a5c0fb852083930a341328097199e0fcc36081c915d60edc574857111ad0996139827b04f236ca0d4c0030b8a070c0218101057a0b240e7832b0352165c18a85d513323a441ec84890b8107265798023005227d20e1c003052e0bb40e181c90ac2286c0808777058216fc2dc85bd05de1fdc5068b2d04ca0f5c1e780310341000e00181af9362355c661400392f20a9c00181af0b9e172474c85b3057e0b040e082c905ee350a146caab05190a9e00182a7058a18c40d78d20854f0a9c00181eb062e0adc0d782dd0c7e17e4334865f041e3ac44a881c5038e06d41e98e7d064a15fc03b82fd0c421c744b58af917c10a9e0018243841e34ea0d3ca610219000e00181359cfe173a001c003058a0404195827f064e0bf40d7846f08be25ac2468d131279023e153836880070f840d387bf036a06bc4c6853706c60da42e184f708de0ed400e801b065a0cfc19e81cf048214743b98135048616e415e8e811d72346c1ed8a4f047e2cb40018b3f07f60c9c07d839b011e181c59981fb1fd611dc57c8b7b0a8a2f22121c369067a11bc2e182430cba333c3428feb1015069e0d383e1835e11bc2e485b305820404164832b05ef0bf413f8d1d12d5069e1f085370b8611bc19885a30baa3a8c1568e910086040416483d90c8a073c17b832b091e069c5a08d35091226622d1c315053a0c921f0c53707c214762e181c90baa3a8c15680d30202168c17b85c1065610b4732868687c30f842dc85179a7a0b021f0c5371d72170c0e481c3174a145c28c851d058216fc68d83e114e52f2659b8ab308ee3faa1f0c2c1056216fc237812f07c12cfe0788b3e8a3b0af4069851c974b34f416082b11866007a0fac0cf03ea2c866bf837f1b0d08660f4821893eb2e945e0853d1791147628e8817800a007a1cccb2115e906be18b8399136206bc2e485b3057e0b040218e99034615fc2e7897902020b241958f9d1682205c4fa8cf51b562bd24faca7507e2363457a4817808615fc15b89f51d1e205a5eec1f71b120e0c6cc49f5856e094c40bc9f50dea0da419e88171642008c50a49f594ea0fc459089f516752c860fb8b211b4a14f46c84bc783ee36925a0c417062a0a743438b0f8ee610224d8cf291aa916d60ff81fd03ee34a2146c28d15c106be0d78515858a18c40808e8916b906be58785c30b960e644bc8b41035e0c9c16480fb1d460b0404285bf0b7216f45108d1b07c209fc2b385bf07ea0fec24c858703f62cca1f0cf9d0b8614b41f8887907ee0f8424c84af0bba09742b2428d95b60dec56e41af961e170c5a0832316c20af41cc8d8d053a070c0e481af0a2a3b3c2e089b11cca285a0d7cb4107320c8c5b080d3161e0af414e81c90386170c75c81af0b6a0a340bc41af8b86007c17b8005035d2d861608837020d2d0658785c31a76172a596c3631d020f6c62b4b0f873214da574cb0f154e0b4c5744097812e0094579cbc703ee2aae5558389070635e2555cb611b09009601280230011025e04b8aab17ba0b2c167837b18d92aae54f82cd160d29f653d8a8106f629f204bca7915c2025c5554adf95e62d0429e8b2c95572a4c5558add01562b9256acad515bd350e0f4821a87a70fac4bc86531a86105c2e583e90b6216b42d7862f07a60d32575caeb163a14f45894bdd8efe0b345804bc785ba18fc2fc80550e3a02745e6837f17852e1e1c4837f1905285616e863f0bf2285438e8b868313269c4ef8d37012606224fac5f90c7e0b723dfc045008e0b121ccc7bf144a07ac18b82b70ca60b7433386690c7e0cdc32f85f90732173c2e48bdd0afe16c42d985af00ee18bc15f82c102063a3c6a58b3b15ea0fc44fa4b3b8e3a2f941c48bc68733194c51281eb1aae350c6a685cb0c6216c42d985af041e07142bf862f05820c9403b832d1d1e352c0ee83f1142e1024238839907160e3438e8bc287330edc59d8399070e2c4a6abc2111aab18c408182c49a9b194c51281eb062e350c2e586310b6216bc10781c50afe18bc03b8d451a970fac1f4834c9a8b188408e871d00aa00a45e24d199a3212626a1cd3b041e) (ReplayFast.packedGroup 6 0xafc06980e1055e007a0e4c4fb003a1c340e4825685ef00045468a2504e9048e091877685df071c0e0804d05de13ec3bb42ef846e0c2a170c2e1076218ba170cb4b10010b76026855b162d0b262f2850109da080a15ec5a709da10ec0f0429199b60a2e1bd8df684f3174c5f84275914a13b427f898906b622ac17f88d284e7383458483831bfd09ae12381a684cb17a44524131826229ba127c237012d090e2b28b5a843724fc23d895e840b0ea418541f589f6155a0f0c93b14c624d20d3c35906b620620c4c1891302259a0d0c35906b624220c4cacd0a850606499876102362d1a04dc36314e9023e0fa809a808f011c047417388ee2cc20a4cd230706345a09ec9d914a9028e09e80a306fe0e246fe413d9be22c041c18dec8267147c099838b070e2ce2099cb1b071a38a2055c4030f91000609980ab00020b140368f1482670374000411d8742105a067c4ab095a0d8a055c001031a03745b040a396060dec5834001951a000204bc3f1012d01de167877f170e27cc54d4001835e0002026c3a90c5d00861f78a130c5d00362ae89ba8003000431880011a7d000e1678a9e8003008400180010ab20a6429a8936800300840e0865300060034000821b0c5e13ec0f4857d06ee0ebc2928a130b62198a000c00312f20084329800d0c5e01342e785c90b660b0407b82c902020cb42d78a2504023e740e281c103d614e418b82b700ee0d8c67a86f5076a156c50989cd06160fec099800105ba199c33483370c6e0e6c4ef8189165e132459540778a7229d41f883f905ba155c33386690c7e186419b86370bf22cec4ef83b71a6e269c049839b030204f4558404d882e0fbc509400d8042083c7588205038a070432981eb000614e418b82b707a60cac19280770c5e006c19680f10342069c026887906c633d41da855b139a13040a480a3077e0b743338337073600341c68996801b39345958bd71912003471b40a3867e028c0678ab516462a0c57e8aa1167a025413680aa819f0e0c06740a39bd22cd46478e3b19a23944136811d0155013627d832d00ee14e418b81e103ba0fc41fb83f90aae186440281f5009a090c1c68387155a2c7458c8af702e6028a121c2dd0cce18fc19b85f904860edc1cd8b2a84871c741c58bc283eb07d4570838b1af907d61c6838715b507860ee83f905ba19a431f865f0bf235120d0c243004326c401040cf859e3212010c1a1181600840d084df01a603840018559041a15e406741cf8ab216741f4854e8343000c0d0802083930ec425741a18ab2068415f82c51d1218c42de82af02020cac1768591046e15420d0c5590342073c08085cb0b5e15e42a8854f193a07220e7c55905823a8c2de85790a9e15440e4c3e90c8616820d0c55906562d8417685910086034c067ca190351008601082bf0b66172429b8021057e16cc2e482af0b7a3a2400180cf07e214642a7855701df157411b40cf80420afc15781e10b6616f4001857d0a5902be0f78ae4812f0fe42ab402181de000c751804301a6008404b8e99193a02d42ae81cf003a0de404b80ef000625e405740b5811a1542057cea3055a327417c84090c920d8c20b8a74812f03bc15680030ba214e418b82b70a6e141c27a85c31d4632742e585c1008602d429182db05f2266c05781311d72014c4bc8101019e11c4247807f082e155c1fc89f1051a068453e89f703b2072404b852083b32c645028b24812f318c0b681d9059e025c2648a9e83931dfc5888339162506861468af3004600a41678b6881df03bc0d041c38352196404641a9804215420d0c5cf0b9216cc28b40ef96ba29cc001864301de040473f40ef858228842de80ef04ea155c646853681df15742a8857d0a6d033e27a855d0d220d242aa406f808a0da2001c00300de068403686d11a720c92037c06f1816000c03784df019e0a640e08d4305320d440e082bd14e2010c0698aa9049e3a441bb857b029214a42cf842e819f01bc06781010b9d033e52980f700060cac0378e990cfe17242d88f9d05da3a3c0218317056e070c20480cf03520fc41fc83f70aa500065ee8a1505ba000401186650c3a23ec5b880ef17a5033e20484710b260fb41f5841107d2318c0678365065a072457382cf154907260e481f705ba18fc2fc871d059e2dc20e4c9f1173e368c6758d911abe3694048816d0a7a0e7c13b8392819f072457a8ae71a4e2c6c5938b4506ae033a0e4c1c903ee148445b8e211c6a142c3f941c99b020dfc6c441c380060c9c1768e8f057a285a0d4c08f14e901be001806f1e560686162803701fe0d4402c406f800614d4037417987a20d8a04dcae31afe0e246ca409781263ba2037c515012e25e404d8a3500de0cac19282fd1a72010c08082e105de1f847c987ee812f026c51a800303860722037c0030a5e0c5c15b82970b2e16442cd8f9d0cfe0cc474781791d460b040378b3f0b662d2400b83270b960de407d812f051a099404b8ccf0d8209ca0bcc003052e026c51a852f0086073c047801d06f20a5c02181cf003a0cc4297867f0b36165c0ee828d0b8a0b2469381791d9e17743448487086105e614b8043039e0074062833102f21064344409b800614bc0d4845f0b963ae42d982c1008607d419580f30342073c0478a191d7e00741bc809a819f142c46b409b88be160418b82b703ba))) (q (q (ReplayFast.packedGroup 6 0x3840268005004228945098b5706b620cc0da8703038d03be55f8afa814700840c080e1023a000418780a281c3289400080e1069e099a070c001004228945ab80e0810b07146044005810a03bc19d800500422d5c000807f003a0134091815719660c3c11e8df71c32221c1ad8afa82af000413a412381de0d1c010807f003a0134091408586ee03ba002c0211966008402680ef00fe0cec1bb8163000a00845ab81c0800b008402680ef00fe0cec5ab83770002058c2b28417061e003c22f85c507ee00142ee82a504ea055c0da808482af0c3c5ab82c502ae069c6f88df50312132467d41a786b622ac1ac81a70cda24320b1c347003a048e2a7855d049d03be01080ef00020c3c091800f02c6048c0108181826214c20b1c0cf06c603a44a48546826316fc6974123809a0d2c0918021067a2d5c0008131082e058a098c417009a0d2c0918021067a2d5c000830f04ea028e6ab80a281df007402684fb0262153c07781f482df05bc2e641318262013427d812300420cf45ab84170002058e18782751c060a2c70841319aae0cf420b804d09f6048c0108b5700020c3c07080a2824714cc582404d87f2013203fc34301ad01de21f843508710136000830f07ea003c0108077095a39bc02683dd0a6203742df82b100fe058a026c021009a14c204dc16f146d01fe1fd881480ef0fd401086530a6216fc2de89a306c60d34497404d8b7a16fc1a680d680630c1c181889e804301340188021143a297c000801b055a04c424f842d09220fec5098ca0809b00c40108a5f0ca600040268ca0806300c403b8021055a28741a2801b000211bc3fc813080ef00c403b8021143a006c1568001026210b43fc407780fe00c403b80211d46287400e8e9f14be0004081809b09b6095c11c8c5e80ef008474f836300623a8c329807f143a006c00e8a5f055a00040918077016709c40598e2907023882091c5d5020629d426d8a0109aa15945bc813080ff008474f836300623a2450e821108de172c2d885af19b901de537813118b210b41f683e9092100c60108a1d1d3e297c0008077146e14d42d885af06c6328412b84af039e0ec401840778042297c3298a1d003600747518e9f055a000403f81e900ee048c1a383f107ee328409886bd0bb62de2091c4170136040c07a841706c609c40598d81059e3202059c38706fa38fa03bc0011d12287415685d5042201dc00285c5147901de20b8e9f06c6077474f8ea301ee105c1b18077051901fe0108e9f1d46287415685d50a66170c2b98363082e00140818a74804301fc0e2863100fe29c42d98a370042081432981ad0c5e252415781c50486048c0598c0f018a16e4000810301ee333c740845f03c215fc15785bd0b7e0c3c132892b047e07a4307827f04d62d541ad848d030109ae0fd88d884cb099419e83d107f909961e480a2840b194c03f862f129229c40e28c0f00020314299857308be040c1bb8ccb07de07841878b0d1c220e0c70141e18e7a02da010c65300fe06b4317894914e20abc0e28243024602cc60780010b6628dc2de830f040a00845098567144a078472f834f131a06541fd867d04ca099c26282a70302118c4c0894e83030604459426793022292132c0c508be040c10a827f04ca0c3c133858703f5099e5858e010706383a132c43f016d06b603f81c50c62000403f81c5181e252453885b3146e090c0d68a2501c2105c1b182b1055e16fc1878103014603141f8807904ca08fc2ed826684cb117c40080e10615090e2378630835b194c03f81c5181e18bc1b181ac83c316f42df854b006106b62ae8a710b7a16e42df85dd095e0ec4018854e81c302dc68f88a480ff01fc07081a188de310a070c07f01c207244c281a108de18c40da81ac838f34ac4a241ad8e061414280835b09da2502070c07f130a03840d081ad038318c40da87030a0a0d6c3e641ad83420384329807f130a0d8c31885cb036a07042d885af049e18bc1a683910a0a14042d284ed12f6235a05bc303016d06862b980e188de01fe0008a8d00fe03846218a370abe117c2d685b30b86177416082bf093e03140da8265034103863298a8d000201fc0e381ad0ae603840da81c10bd2048c452863d03c1038616280c501c20d6c21e41ad838e00045468a2508be344c070c8b919821cec684407f838e2a3403f81b501c215cc28085e909de1dec4b387cd10be24920d0c5e9057a279c0f040e188be071c03f81b5151a021628084ef0a0a344c680407f951a0d8c0e38001061e0b1415f80e10b7e16e415285b300fe15a451b80850ae609d420b8243034209ac30987cd117219b40d688b484d7090c23381a1908606841488bb7130237c44c783b91249090e6a08bbd1b5a09ac6f94085857e16cc51b8417000216e41628a8d06c6071c1878103144a021413a8243014616f42df83f11a320de20e3c1c703930bbc2e882c5057e03842df85b30b7a0b720e3c1c703920bdc5468363003a13ec12782e1065a06d42b982c885c30724318429192f606844c0891e839307240e3c2ff0382071c3bb41c985ee2a341b18001003a13ec0e482e1049e0a42196c3b1085a0d32148c417061e028c07e8211145e0a444dc42e185ee005c54681c909f6006c22f85d1058a0afc06285bf0b660b84512830b857a13fc2d28a4b03c21d4c46b42ff858a) (ReplayFast.packedGroup 6 0x8ec1398160847708ec47241618fa609ec4728a2502c220941c7821884f71f4c00282d510e9058613d887505ae0b840b0421d944a087213dc23b00022392139c00105ae21d211dc2d505b221d400287d28437128423f4219927624fc10d82191049086e38a87d3000a0b8443a42199276086419f87d2843315b45f981f084130a7419542078ada15ac3f9420185e208fa0efc68d1a06196a0e2c54b0475059e04f8a0e82c31f4c512893a82ab0b543cc40e9895603a41de40b58aba0b8c11985bd0169052625b846514b502ce13983ab0691020e1a58b4c802306341fb8083042608240088293073e02cc67282cf187102ce0418213031a0a4c1cf83ed002208240598383187a0b3c67440b38106084c0c68293073e0044050c20913bd020e0c683ed00220fdc68b8d2302920e045618d25040e03f467582cf188100461f6801104260fdc14980830166028401a81c506c50286008821307da0fdc0418191040e02841658155095a29a470885dd01860c520aac21307ee06440b0838102a9058670185e1062905560c683ed0426081c1fb80a1095a02cc53685dd07ba0b3c50380f5192d02866c48d990702367a041c18d00220c9c0c68103062a26dc667402d96a62262008c3f705260e7c1fd818d07da0fcc09c829303d60c5c083808302d200442bb8027004600a4167802d014205541d08a211b11055610782091a5902865e68e1b02b6201a016c383005a28841078d98805b0e0c0f583a7041234c2008c317031a0fcc1f683fb020e020c06f8011005a0b3c570820914ea2fd45128218805b083c59c4011862e06341f983ed07f6041c0418011059e00b4100820915a500b6562820f15cd004618b8139031a0fcc1f683fb020e020c0b48ed10c66028406f8c63052600b45948b1f02aa09ec13b8add15da082472f899f14ea00441b1402d862e04e40c683f307da1a0c1fd8107010605a476886351ec218cc05080df01b6318c7678293043600b40b38160805b00b40ef421b86f60a4c03d815b0436018476185dd07ba278458e820904f60a3210dc98716250586258818d02720a640b084a70942077c035840308020ee410d41df950a0666167820914f1059e09c8ed10c6602840a7816714fe2a14543820902aa09ec53c41679da218d47b080a100d604841da83b9076e091c406861915dd020e09c81eb02ce2a9c54e8a9f153601840508aa5041e08245488a93033209ec0ef850b1176191c32589a71ec218e40a7808314ee10045c64167827207ac04c83af07060ea401389ab0cf630a42fa816708023d84617806b029e2daa1d7c1eb192a320c649820f0412312462a89ab03323b840ef43ab871a0e146fe43a9870631141078c86874f19ec0138d5a87433b4431b8f6b1356354a1cfc0f10cfa004c0ce439b88e213021c9c46f1182173c2e1853686a311bc0c8421d988614d41a8810504390e3e29a820c86ef114422c8c96850320f414087ea86d70b543cd436980ce08ea1abcd6b03ee2c0209ec13307d604f20e9c1a503a6001450c423d8b5208f4275434d93ba319c2288c6086970f944ed434996060e045834347800a3074070400f8baa0c3c00783910eaa06b44504345842209a20d3c3eb07f2069a0ecc5ef03b20e0c1c48e1e8577274450d42a9896e10820c5c46505dd02be15d818b015d088e20d84630875049e11182a90cda144c09342dd88c20b7217bc35d05ed0cee233833a86873e4c289848c867f15b41ba433b86b6101c637838e867328ac2694337896e2af4199c6050bc90cc643f8a5110e90cb61ad87b4810b021420b407786b601da15dc18b15a1051e0a385b5158e2b120fcc41f1a91051e0fc81ef03fa2b5a031c55d057606d41348063028d0c2e2ad83a5081e0f7a17fc35b10c50bde28282b908790bbe20389fc85c306f42f442dd896e258455e42c988da15ca15ec98f0a0a26040f681bd108909c62ad836b075609c2157c4070c990a462528c528353299c0f6408b811606a2145ceb7021909e61ad835911a509d601d836884e30fec2a741b38ab60e940d9826b8ab60e941f78cfe84cf0a4c78a4265803a2792127c2b505e9092e701850b1aed049e0de824a80a70eac09385030b76014a121c23301c1087e1c8821f0aa908f610f8e60845713b446842158f361ff438a8880840b07b42b5897083eb0d6446b41e188522d8a029c6c300a5072607f8a46838f26044ba8802838b12ac3a24111822207061098eb0835b00c41b988a4834f0a6c2d041899d6e043a0c0c005193900fe01f8c3082c700141154157800a07940d18c78826313bc287412386ba2602025c04b14dd047627a86271cd6149a070c31305e5025e1f1809681af11b462140a399fa0c7c6e5409b860e0c0c44d408587d20f9a026ca65009a37c41c08dec809b0df41c38dfc8043015c10a400580420014508804d055a14c4010407f986a0b3c670404d8042035c026800500420214216827900fe026c4a482c10aca16cc1d385cb102a04c426b89d481370374010407f80fe0fdc40a4085800a008406e846f0ce90136002802101ae005c65980dd031e072403d8114800b0084752802101ae008404d8021000a30142984005804200141a786250a090016051802100fe01340028a13003a02145128b5701c20ccc000830f023a37e46d48def01de14f44a88d12823b)) (q (ReplayFast.packedGroup 6 0x4442f5832e8223064c52985cf0656084c14640ed832639f42e784e70656265452940c781da172c2d980c5058239f4088817d10ee2944063417d82fa044406380ed1cfa0b4c10f8161121612dc0f28943080a0ccc26841e58222087c73e80ed0b9e14d40f2421f82fa031c0768e7d0b9e032410f853507ba20a43ae421f81920444169817d018e03b40628e7d08521df410f875d080a07f625b8461099905f608880ed018a39f40be81fd0522087a0fec4c303f9087e1dc877483fb0444062817d018e03b42e585af0b6239f42e784b703fa087c06484610efa28fc2b3856b0ef609c431384c11cbe25747c9421f8b9e39f407680c7022203140be81fd0316250a0fec53503ca032416b873883cb0b5c3ea417d8b9616b43058428822303141d780ed1cfa03142e585b3058205f4088889682fb172c2d880c5078603b473e817d02221df20bec0c50b9616c4224834f01da39f44fc844f0406111c2ed89c1018e16bc088892712d2258c6098423119e39b44b689a9043e211a088c0ed1cfa03142e585b113f2113c10184491382173c2f282fd060e0c9413f80810b1a20b408680190026006c26388af080a0eda063c0ed0b9616cc06282c10b6239f418b8881022224b41e189f91382113c224876b129e2454101834f018e0ebc4ab840502fa1342088c5cb0b6603141608e7d01da22042e780c903fa1daa076c5cb0b66031416085cf01da04440f28535078e1f3c16b8870878f079406283ae83cb044407685cb0b66031416085cf0b6239f40f289f91382113c224853718420f1c109832505fa292c4a98a6312990f1e062882c83cb21c4498853714960bf40f882e11041044607680c503ca310c08885cb0b660b042d88e7d06e60f1c4fc844f08920cbc260870f0dea119472143c788f221ea088c1e5188603b406285cb0b5e16c408883c713820584216c1b705522514138888312710f1e08881e5188603b421683c702c110b606281e51cfa172c2d885cf08921bd46108db5105a03e4105821106e60ae469682cf18890f1e0db83759312243a088c1e5018a04420f2c0ed0b9616bc2d883c703ca0f840b082a90fae262444187c304e21f420f2c5cb0b66031416080ed078e0dd473e81db05ae04d40b0842d10a21c543fd81e51dca10bc315871e885f187c340442d836e21ea1e3c0c5085e10b20bec97d078e05f44ff442f9cfa172c2d880c503ce27e422784c10b660b040ed82d7065e1c3c2328d9c885b172c2d8844f13f20ebc072856d036e1d043f2437587ba03b42e585b3018a0b042d8837513f2270421787370e6210b41d780e4885f031422785cb0b6227e42d982c105ae1c3c1d786010e990dd63a382d70e6507f6214853507b9079641680191446079469981fd15c503b607682d3818a0f84088c1110b9d04d60c981eb07bd03b621985cb0b66031416085cf0b5e16c473e80ed05a60cbc217879b03b604d4428835b06ea10840f685590862146c4c844319afe36741b1827109810dd642881db0f1a0dd42b3857103da19242ac855106c6397c6bf413581da0b4c2e585b3018a0b041978135085f310c157888485a703b406280c905a6310c2148769055e1dba169c0c901da0f7416b873481db031421880ed01920b4c18b827d085e0f760c683dc886b0b5c07242d3988610a413e877881db172c2d980c505820cbc25b84610836031473e85cf08ba03b408685e505a617b410581e68863172c2d980c5058210c40db832e8863160406280c908520c5c0db842f85ae075a10fc2b9043d10b6202864c875f173c2e585b1138211246108535075e20b407c8db48853172c2d985cf0d060634529832b021636d4109861f0026225414e85f70ca2285a20fc8eb14a223d20ffc1ff03e607dc54a41ff952607fc62644198c8606046d5441188222bdc0fb8d60882307cc60d440981e200640098c9e87cf158429a8b8e87cb11944fe411f8bb6047a1afc01906be0ca2072c0e507ca1fc43f1833707ca1fc423287e280ef01dc3d283e50fe21f0434182fd18a1039603b87c10f4901de03b80c501ca1f641f287f108ce1cf203bc3e50fe20b1416081b50b663abc3ec846700ed059e0b581668617129418543e587ca1e9423786310b9606d42e185e90fe90f963e083e183260f7e23783dd851a294a08cc1190c150f3e58681f71aed0cc61568242865f0ec444983cf111e0cc44c48eaf10d216b419741a38346397c3b143d988b607b214ac29507af159c4f543d38ada20ea1d8c3cf111e21fc1d8846d130218041a783c10e1d06e61e7888f09da13fc280835b0372035c0b043cf8b863abc19843c99a26058210fcb95043e29721dfc85b0f761e7a1decf291d110ee60648160876f0edc1df83b90b86173c73f88c90a6a232c23c88bc876f0edc42683c9077a1eb21dbc3b7079314d41dc85ce877f0ee42e543bd80020b6445143b9917a11b41d843b785ae1eb21d8ca5102c10ebe757846d051616c422443ab9a2e34441bf8ac287530fdc0ee43a78b8614cc5fc434b83c20de4721834b0981098e60e8eb904c50e86251846a873f0a6c3d1436183c20d821a5c55f13990d2628284ff036a229a04ac093012a33e2171c67d062608ec15342d181ea03cc50f4207840e0b4214cc9b318bd0a3602c8013006e36d213dc7a105aa1ef2139c013105908ee73e81e682c3) (ReplayFast.packedGroup 6 0x252c0ea870106a61bfa0eac05d00c2075438d818302c10756030805b033e13cc385407180ba017c0ea807104d20a343784071829e075410d807100ea0ad4378871b0666078c25c871286670e5c156830d85aa0cba15ac30b072e157411985bd056a022a185c061048a1bfc2a0870484370174030872906a61c8a0eac14f00ea1284185821b03aa1bec38384010606128410d807100ba01846638cbd061a0fcc1aa41d580ea01740ea83250666101c1888cbc866701d41998405066f0c0436c433380ba017c6558255063232d210dc50913d1075610d81d4864b091437441d580c2017c12281d48617018402f872905a6086c1b8872685a71bc4148c05d00be0a3617583b684d3017402f819f0dde0bac36f41e380ba1c0439381e30e35099e02e806100be0914396840b0e4508b6096822c84c3018402f872706e21ca2116c21f00ba017c12286fb05d61b9a10fc06100be1c1c0eac3710e09053e0a78153081a07542ee897f058a0ba210cc46f094e063c1a041e5973a2fa42858bd083ab016c02f85d50a7e075479a899c83ab14fc29585d51e1208fc29f81d500c2017c4e48a2d0d1e0fcc51941c18dae0b643554111822206ee237800c83273b8c29f419183d60a72088c111032606420cfc05d00c20d4a0c9c193001a11b4385827d0e21064e006846d00ba01840c18e5d0e110646088817d8e3604c6389805d00c210da088c05d00b600340008111065e11b40b082e912960cd4351411182fa000408881311332252c24f81910d3620a434f41918942127434e4111801a117c17489991702127c0c88111066e1c220c8c6cb0d9220a4366417d800200340be819108da1b6a0c8c6c500ba016c19a82e912961a5a0beca39065e19ac3664133833e1b92098c00105d1044602e805b066903b6156834681c706fc34a40cf8baa185203cc8090eb611543d8406f99c62e0c1dd8ce680c7188c37a8132801b00342e7806f0002018c03c85350f36172c2d78e7d042a038c0f680c78ae204c203cc5cf00de000429a8063001a031c73e807906e6064c19784b708ca26243cb834b16fa1e6203cc5cf00de000429a8063001a39f40c9832f096e079c0ed837308ca361c1fb8d9c80df0004031806f001a15b403c8a4b05fa22b419283cb04fe162a03cc06f001a018c0db83b101da12c4300406f8002018c03c81ed00de00344c982a9065e17f443d4079800201bc03180c700f20cbc08880cf10dd044664c85eb10f5033e4c4800c80f3003427680630bfa064443d875310dd01be03180011109018e03180cf018e003403c843500de24c41ad84ed12ca2ff44a68753106a1dcc48c406f80f2018c73e811108c6119410c806f15310446067806300f200342e585af0b6205f408883f701da058421683748223018c06780790b9e05f400683730222172c2d785b11cfa38742d2842d0432070454c417d9a3e003203cc0630222033c2e785cb0b6212f41e084c103f618ec03c841702fa2cf472883891c5505f60be838b070e2cda0bece27071a2c62031c5cb0b62064c2e7853507ba003406385af02fa0b5c29a80e300c61d7c2f440e3943626a418a40638a6a14e45fe81bb0f121cd4071829705da05ec03141bb8a6a0aec4c488830f0a09c43c5417d85ae173c063800d0a6a064c0be81bb0fba13c43f741bb8a6a2ff40dd829705761f842b88afe83771e24154879082fb04442e78535018e39f42af82610ac216542cb85590656079c15b81cd02fa148415e417d8376051c07f8bfb18020e1c5ff4111801a13b41a784fe81c71e243d489a90fc1033e5bf800c815f0d7c6104079889201e4071853a80f325dc224406f8382173a006ce7d018e04440be806f015e310c5fe80cf001a255c42384b7146207c2006ce7d0b9604440be806f0b6202bc0638bfd019e16b45fb81b5080e16142b583e5106225540068611125a099c11680790891033e4a7883f03e20bf4521895b14a20f040b040af8222031c5fe817d1cfa07943f687df0cd607942e58e7d02fa1fb43c787df0576039425b85af0f5e26a430b87f280df04442e78e7d00de02bc29a80cf069e274c08841e585ae0442067c2d70f1d02be037834f02fa04442e585af0b6239f405789d3131e211c418884508ca12dc20388c30aea20741388838815f274c41f406f82fa044406385cb0b5e39f40578c4303560a4c0f8817b05fa01bc4b4845b12ce1034067877500c6178c65183b680df172c2d6817d015e310c2e7821f1cfa07c417e806f0dea031c2d88269080e309c60f846508ce0e140f2892d1516157464c83c3019a08444dd42699f26255a10fc41707a23a02037c0af03560a4c1a78111056e172c2d68e7d01fe01bc11689ad0ea2308a0f2c95508b6255a037c28d00dd02be0be8111056e172c2d68e7d03ce3adc0f2821f051a0d947408773199a158c1ed867d0982080c67b810f144609a405783230fda1f543ef8461054d0a36075818d14a5087e0f28eb7065220b20f2c5cf1d6e39f429b85cb0b5a08b43fb8c21088620b20bec5fd02f9064e2e7853507c106460c885cb06de0c2a0bec111018e39f40be8bf717fa06ec41385f30fa905f608880c71cfa0bdc5fb8bfd03760a443e585f3103904460888001065e05f4232800102fa0cdc197417d82fa39f44408a8d125905f673e817d000222020bec001018e)))) (q (q (q (ReplayFast.packedGroup 6 0x179406cc2fd006203060c082da815b0b5c16c80ad1d3621743388856815b0b5c74d80ad038e0b5c74d8065015a0d6c43b87150ff502fe1ac82fe815b07ac74d806500ba0a5c3b981a3015a3ca41b181b5082217a40fa40ad83d60a5c2b0871f04c63b940a340879d12106416d407588de3ca4318407186b60d22032c46d00190176006846f08da117c02e82d700ca01c44c5887080e33a6c16b832f08460b5c2b7867110ed019623782d7065e11b422f805d00c212cc03289cf10f5019623682d708de0cbc030805d084615ba030c885067621c202ec2d700ba0004006846d08de21f4439827d065d017602e82d911823abc471805f91ee09f4476405d8b86017416c867111d9017616c88f880b70a0447e40538f8e0d743e8403385060a1c409400989ea045a003c0070222002401986ac80130024003811105ae1b1a019c009000e00cc08880d705921bec06c856d00a61bbc3a086ec80a7001c004803308da014c02e805b0a1a113a004c111000e014c02e805b00be05140628ea305561b5a003c00700120b54359800505b21aa2003c06500c2001400382d501c60cba032c2d500c200142378573188603641e986d480c3014c16c806102f605fc1ef86ae80c3014c02e805b0285014e08880070d3201c4003811105aa1a62019c0070222017402d86990d8e0cd437540098066014c004817c80a7019403080090aba001c0c9840d1cce128c37f80530e150186032807500c2016c513407580ba01840c1855d000e064c2068e6709461bf2032c009045e01740308721086e1c5a019c009000e00cc0cf86a080670024088805d00c206fc1a986ee8013044401980090aba2e0432486eb0dd2014e030805b09e500ce03281bf00ca0024003806100b600cc029869b00ea072c3534075800e0024029869b0452262406c40718d2a001416c869280cb00242ae8007032604440328bf10de10196004855d000e064c032805317e21c04351805d00c2016c1e28145069e0d74062842502c10196004855d000e064c0328bf1076d00ce003811100ba017c34b82eb0d3100260038193001200cc03880750da61c9c24d85dd05d2001416c86b080eb09140df869a80e300cc0038193045e1a9439687f7093606fc39340338012044437b86e90da61bec2b08b810dd620a43764009893e001c0c98e80800f044410c800700660024038819f026101c616a86ce800f3a9400340338066001a004c00700121bbc019cc1905d2295a004c0071d4a017403082e90e96060c37540078012001c02e806100b60c3c01980710d6a0c0c65d8bbb02a601d43738285053e373203ac06100be095c09940718066019602e805f05d500ce02e80328013017400480339f021b5a004c009096200cc002888b038100ce00484b105aa222c362400980be002401980650dae0c3c1818dae80cb00cc004805f061e0c1c6d7403385a6017402f84b70dba0bac3764009800e0da4004800700ea001c0e2854900660fa403882d30622016c5df8be3080e0752019c3e90a9a152400381c50066167429a839e806700cc2a6800700123b5c1698237036203042e085c300ca15b406c40338012016c00382d3006615240e28087017e0ffc0568b91025601945f5859b0a6a2ed418f81f30d5904ae25b86b90b121bb2056c0070a923b5c05640bf838a3b5c02d8be709922e44056c14d0bb9021e00380758a923b5c4b94033838a39ac5d0814b07d233b42648d9a8013001c00481c5000e00241b48009000e01742a4803319b20fa46698071053e32dc2c186fb11161b9a019c3e90012152429f800700ba016c0198b7b00e20a7c65a80750442326a03ac05d063e0c3c36b8307197900ce004854d0a92001c169803300ca01c65d785a080cb12dc38c4033880a019401986e9096a0e5437740658d6e0e5425a86ba8067016c02f824c8013017402f8caf07ea017c02e8cb10bbe0c3c65340078256001c03880330012016c03088051d962db45ed8311177601941fc807517950196030805b025900ce0048007025601c402d83f507e20c440a780871d9602b405f80c10ba215342e085c30066036472f806503c901d622c8074829f001c1878071001208b2043c00900e2017402d8a5880cb01d402d85df17aa11645b9403380b62efc5dc8b6708b21c4c25a8710801304ac26040078bc201c402d806100ca017c5d38231046620141008bbb0256053c258800703c60fb410f8bd7080a0c0c37d400780b6018440285d502721fdc0c28151029a00245c48007010e018402d8ccf07da2f645eb836300662f020a7c06500c2016c0388bdb00be2e9c1188233100a08045dd85d5029e1fdc10d414f80ca018402d807117b6017c5d38231046620141008bbb025605340a78b88843704ac0fd830b06061bc2032cea502560c4c10d83f300ca0984133821e845b016c02f8bab1752177c5d1421b87ea29120a7c05d00c2016c02f85df17be0fbc5eb84c90e36102c393412d97be177c5ed412b80e2017402d805f029e04b41ea880516ea08c409580db075a007a0a7c5d3199a053a0eac21b0df5053e2e984a10fee01c402e805b029e0a440ea831116ee086c122833683ab174c25087f7029e0754148421b86021b9a0eac5d309421fdc40d822c829f1bec19286f080eb1bb418086dc80e3053c29f807500ba018403885610ce6) (ReplayFast.packedGroup 6 0x13fa079c05b0012036416a8ea50f39036614a80b0819f02c418b80cf01b20fa41f340d9862e033c1c885d90ba2002405887e901b229043f340d98a5e3e9c3fb40b185aa016c058800909061f6c06c82dd0fa1036602d879d0fca0464237810881630b5400281a101ae06e4088887280bf11b4395405b80be02c4460846f0b860364621805b11fa085c47c405b80b6017c06c846f1886183416a888d0a6627b4444405f81e6016c07d805f10e6035c05d405f80b603ec197805f02230b7443e40fb85aa017e05880f300b6216402f80d705ae1ee202fc0b100ba02c402f40f38162016c079830d11ed03ce07980d981b20b5405880c081e702c402d80f310b20c0c7c9887c81e70b5405888fd016223b40db88f90592184402e40d980b602ea058c00d08de016c03280b110e6294443e40b181b20194058892901e6062c49c40f39d3624d41708823071e2402058c0d906b602c413e8766816302c400640d980ca016c197877102c2251c0648222818300243dc405b800a016c060846300121f6a060ca8d01b1016e54680051a260302019c03300b5036600280c180121f4205dc0090f3902e61b185211b9102c622f8a48815b002407240a9894e266204cc099065d028e1f886bd09ea0f8a008c0111e29024e041806104963862048c0a306320c6c67840879dca1c7a030c061010e23c400282d51101021e0488881012620c4054876b17fa032404340a981222204054891509060bdc49640a9812222040498831037630542f08955024e22fa049c1bb00121f7c1c781ab12ae05ec4a7800d08be1afc26789150ee6080a048c00500c1021e032892c80c300243ef405d80c200243da88eb00ba239c2b9845f08de2384177816080bb018447580090f6a001442a856d0bd2292c4b881bd016e234c02e880f0baa39a2030c06102c23a6c47380090f6a310c51b845f0b6216bc47084b71d560aa44c485ab11d209c44694061801206843da402b82d609bc0b38639005501764668160800f001c0ef402b800e231a004c009005607ac024ceb919150026004802b03d611b411d400983d600ac0f3804905ae017404381eb00563074030887b110a20a44c9886f001207b2030c04903d60f84043804905ae0cbc1a180608093024416b808705b20122048c5c31182024a015c09100ca024409a802a812b266418a402b810e0b5c04a832f00560bf47c980608133101c687409580020246189802a8093218419f885c8057021c0f5802b009211b473f4049810e024416c841f0122021c0f5839301260b64024816111c219ac677889d018223a2024c091010e07ac1c9804905b20cec04a82a708c623ba04ac45f0791024e04382d905ae218442a833b065d024619382d700020034237832f010e019402e804903d60414048887b110a3e4c41482cd10de07fc3b9829c81230b5c0008087001a11bc19780650092101c0308f93096e0b2c1668b3307da3152024c0f105b20b5c05d80b101220b0c04a80490132212442b88c10125026619380fb0019012616b802b010e0b6402440958172093a049c66b065d024605880bb002600640f5831c809317142e1800d10c2217423a88488057021c015804901220b3c0f981eb0126190463480f5012a34140924095812600ac0f982cf01e231a2049c08700920642048c1eb053a311a024c02b059e07bc04381eb0092311c1ce8c4b054203f4006405185e22242024c24100560b3c16581f305ae012412982590c8237446348bb301f203d404a8c0d015232e4195861a809300ac16582d905ae0124028860d10ae023e7c9832e80a3012401582cf03e607ac02880e30c5a190407a8c6880a3012401582cb03e6021c0f582a11ba1012601582cf03ee07cc0248c6900da2a92024c0490b920c542d9861f05f1012601582cb005a0f3c07c832680570b5c015805119e61904024802d012633ac0798c07011e090412d8b9f012202a430f8ca4811f00ac02881eb19e60734000808e812701240bd8327011d0126003802b010e0144320808f03d633cc2e482d7012602b46cc83ef178e36346af8277053a09041918ceb013201245ae83ed07d20b7c6d1839902da089a056c4c30b660c8c67584c9062a0a746d18d8d04ba0be426084851331024e3068001065d023e015805103d6190404382a080570b6416b8ae70056023c3068857065e12dc6d184c1062600b407a80fd1b3e113c2308854811f00ac57381eb011e187c0158ae7194a024c07c80f519d63a8c603830f027635dc43680fd02dd024e0158ae703d6023e01683bd061d00ae57382d905ae07ac7728b9f001a03f4082810318b633ac6038169014e024c0a0802b1dbd021e0568001015a03642d9808f0b9e32fc74d808f015a021c0ab8640810f02b40f581e7073a021c071c299061d021e0f581e7015a021c1e780310ce22292047c0d9015a2a3474d82d903d61714071807502220fdc37a83eb01120c4c0cd808f04f20b2c1ab411183d602b4071807501b217142d68a8d1d3602b416c8157051e09e41b181dd0b361042071c0d9015a07ac2d982bf1e5202b406c85b30b8a14c451e40d9815a2a344608e9b05b2036447f88f104fa239a06cc0ad151a230416c867111de038c39f80c711e6036416c80ad11c20d6c0ed8e9b0e2a20443b9833102ae0d8c1878d6a81c70b64056842111e6)) (q (ReplayFast.packedGroup 6 0x2c0898f80804b00940bd804700eb117c0d7810e808f05ec00b800500122a340008033035e041c06280dd008e1f74024cb7d02c1011e0028f93089a016a012c025006601fc00b80010329009600280dd1066009422f862a804b005c019800901ba011c05385310b7e04e415b82a7059e01fc0828ad9004a052c0ac812d073600dc6ba4025804a1b845cb4047859e300a022c0050091005e01981af000223042378017061e00242d68a8d000a0e4c14783630a4237cc5808385071a37b41f58df080872a6c1678adc806f001425c84b50fb900ce00b8001000a00ca016cc870706324a00bcea3002e000407683130cfa00b200ec0a9118a105a00bc01d002e0b44751401d802e3a8c15685d500020014069801d006e010c5378c591cfe26d41d484e48087001403a4037855a0afc7958001002e3a940ca810e803b3a945468017055a0afc2ea8001000a011c1b18e6902bd005e00080ed0baa0ab415f8ea30b8a005c07b846d003a00dc62782cd062635aa01bc001059e0b2c1898c6a803b3a8c08080f70206034c2e282ad057e002400080ed000a010c16782cd003a0dfc55c8ad901c600dc56b401d8b8a3a8c069810301ee040400080ed003a010c16682cf06262d3c1f58d7080870ab415f8ea30086000407685d5008a0dfc0318b4f05b6069440b406380020c4a022c009000200145478a9305962a5c0718a95006f0c7c196401d8712007454982cb06262a5a00ec2cf059a0c4c56c4017888218a200ac5cf0952176c546801d006e14d42e585b1002a005c1b3844318420994504882c806f39fc00e85cb0b62005c22184ab0952176c610882d019a02041a2401d803a003401b85c700122a3408e8109084612e4521847d05fa1e9c08982f5054a25bc13d40379cfe007654684ab001a047425184a90bb614d429985cb082e0e6c2d985af00c601141f8837907f2153c00e8195006e08e41ac80e101ce026c22d84c51245018e0068312808b172c2d785b1094614d425484170a662a3408e8045130200dc03085670e8101162998a8d001a0d3c1ac844903ba03fc109803b00b6214c11588da807702441be882e806f04742ed82bd09fe26042a785a702ce05d200bc4bd088a269431d80370b9e005c06682110426112a01bc9a5097a005402c8017801a28f200ac2e7094600540098111002e003401d8449006e010c01e804508960fac1bc80630b8e14cc150403b85ce00ec2218272827738f47288385166d018e2e685c300c501160228043007a077422584170b3604f2079c0f30275059e25c806082c7335472b84771c9d057e0ca818882af055c662838d155d055e1c08385156504ce09983f30246002a045c019003a13f400f82350115053e09284e0829b048c2ee412d825a0fcc005413f96ce04fc61641478656177412f8208828b2d0c0b98ab68287348c68b8383158504ee08e80ce826b03cc08e8446826711c41d9400b8926002a098c495001504b624b800a8257126400541278746002a092c4bf0015048e250800a823b127400541198936002a08bc00505c5038e00280e280730e3c01c411189520d82084c0610f120b843cd40fb86ee321c2298e4481eb00c40d689fb016d021e77280f502c900e600085610072021a079c4270015027e25287588057027c01540399dca01b401c8fbc81d329ac3b240e791ba245c49085f1116103664a5800a819f124400540c1831a17545ae40bb88de128c33b8c2503920ea2058cdc9063e33ea03bc679032e13a202dc05b11ea01dc10b806080ef002451287b680b700243db80d700ba3a6c0308c4308be28dc1ad84390b5616bc2d881231326235413888f280a7127c005403380121e9a005c0330016014c47e800b00660304019800b01ae01dc47640538066002c476805311f2016c019800b059201de528805c80b7002c01980c080a700cc005847911d900ce0198053043a033a029c0b100a60ed403b841706b2016c1b180bb001a333c78a8e2704fe12340fd40cf80121f4452887da817702c4029800900ee05843f2895f144a20a405cc64d00c102c603b80530802100c4af407786a2016a029c05b06a2014c02d8071831a2d72029c05b0bc2246c48889d10d0500ce241805a80170b5402d83030016179425885e70e1d002e004831700ee0c3c0058053000a00cc15180710606016c0b180b880ef3a9402d407180a60b5402d8071090201dc3ff81ed1152212a03bc05300e2016c240800500121e2c3d588a90fd101c602d84ad0016014c181831700e2001401989eb0ace284c19080e7125e05ec62e40718ab6016c256805300160b5444687ff07a622244cc884b00e2159c41d40718b860b5416f811d001214cc3ce405380a6001416a800b111a0c0c1ec8053000a0b54038884b00b61d0c197866b10f901c618b8071048616f41eb82e480e3014c00282d500e2219c0058205111901c6337805a80a7014c005805b001201da029c05300b602c4038874302be02ea038c009019e02c403887d0819f0b543458a8d0e1d02ee39d891c81630b5405d405380120ed416a879d0162016c1a780e900a502c63ed82d50f3a0c5c02d80b10f5619ac27f87e50e860a22058c33101f5002e181805b0162158400480cf0016333406c805301e61eac084823d09fd042606c800900b602c40678ccd0ac2002c02980fb8512) (ReplayFast.packedGroup 6 0xb601680230e821664234802f808a2d42016c56b03da009e011809f001d008e1978023005a035c0a48003004d00b606b888507960b2405c402788ca0bbc43040238006008c004879480470cbc0a48074801f008c013800f005a21944c48060805b0cbc016840100121e5a016c3e5065d003e0138393004e128c234800f017612f42d885b7136a1732007c023004e003c0928003004e128c234802d09d2072461089ad0046003c1fb8c2b06260fec1f9802f04ae07b411f80330236055c6568cc90a7a335a019c84f018e1e4a017c00303a20a6c2d085591d2d00b60138023001e00a626c83de801f000c251846909c607240078b510c1a26d429b40278052128c2348023034223042d8844513f20d3c1b6802707fe19dc258802d13121804437402d90d6100c44b40278006008c013898110ba0c0c2f28a43096203ca014c02308da310c04c832f07ca009e05c888480470b2474d85c311820cbc04c83e500e900160088005001200043cc4005800a06842378573002f000c02e82d510f627b443b401180060b5402e400d8006017400084f8800701940dd800d08be00d40bd800302c2241c032802d037600cc0018161002e011c49889431f260b8417e81f11055000e01a817b006606ec00b8003008e003422f8011005201844a98023005e115c1ad898f131225640138918806b00d41ad80368023004420380170172101c0fe40378022018c032802d006606ac00b8039008d00d601681ab0066019400b8047006a00dc01cc94305c220aa01bc063002100d60088047001a117c524803300ca000c006845f00c603a2008c02d037607ac03281610022003422f873c80670874016402f97fa20d2016c0170376002401687dd00c200bc15780e4805f0024016804700ca1f3c00187350192005c030800d08be0004084835b13120bb42b0803908721f1408087570bba1074029402d8012019400b8047001a117c01680290faa0bbc07282bb05c21e1a016c00900ca06ec006845f00220122014c00d08be0f3200bca251d3602b403180090022289403281bb002d009e029840c80470194023876f019224c2008c1bb0006011c032831702c203240eb4003831a01c403f81bb082e009c195807f007e06ec03680710012004407280330996003400080f7039a288400481390482000c0348b9b059e2dba008c32b004e01b403f803f037601ec0008009064e01c409c8065001a0c5c5128293041e00440ce85c901a203dc2d885af0046260c18a817100ce025c18483ab13c22ce40178028804704e400085db0246054401181d3006e02342a885ff0265008e0328317101a27144d78143028a00bc0168bd3004615da014c029179900be1c18be50053008c0354027805e01c4013832b052603040148255028e054c0ad8107106e0be45ae4029801a0c9c013802f006a03dc038807f06a20cac1498139001201941b18417062e00a201ac16502ba041c028811e805f0cac0138293064e00340818ee500b2026c0b2813705e2047a013c07f064e0cac038800d004e00d4081829d022a05940ae8a250bb6015c18a81710252019c04581c2804f01c41958027053900a6072852100660252013c07b00e201fc0dd8417065600f40328363002228940f58139008e003418b819d01ee009c02a802f005201ac5c58cdf037a01a2035c67b0aee05b4648402f966e2a045678a9f158205b40178121048e2bc472f82cf15c1015618b838900aa270c542819914ed0156301863900aa02845614055830e3b440b48aa2804f011c18b8095004e29ec5648b19157600bc0b681bd0241009e02a802700462e4a02ac09d070601542fa85f91ec218e40518c371a0e2e1416783f1011201bc03540a38aee32a463f4095962a342c63d8b5f1a8d01ee00980db122500f603d8013007a244a03fc1bb0bc22d72038c071095a182c03f868280e301c40dd8683031a207c17e82ed012a03640048a630fb902562ac8067062901c632b8001012a14d40e6806506c606ec0c6832b0b2e166c03885d500ce0534051839b0012148405384b903b1029e023800d020603f45f782b903f1026e7728840812b08342e485af03761a0c18a80670af2073a023c00103760cbc04d821d008e018c44240478002011c032800d08be02540538e9310c5029e0dd8001065e100400081bb065e003422f89fc8137002404a8065001a117c000879b1d261e6204ac0470002019405f407f8bae025203ac0090f35011e023821d0002011c74d807506b601fc04d840d131e07b204dc35b001a117c0008e93042901fe03a835b00a6280c0064075808e157c000807503760cba03ac065000221c4006845f1d3621dc15d87fb0e2a1e6429a82c6808f00040dd832f008e018e203800d08be0ce2023c00100ca003422f8885079a21ea022c3e901e500de0a28b990712058a001c00315c100ce20380aa804b2a6c1668b028003018c20480450001005e3ee822302c100060008047000205ec03a4001806e001401980010012005c012809b1d460b042df8c35014e1ea460985e5096201fc0918194814f00cc7c98036813700940198c350002005c06e8194806f00940198c35000a00245468001002e1f740b080370202118c08b4037802e00cc75182c117da0b142df82b10dc60edc0028c73006e01fc09180530e6e04bc245813e80ff))) (q (q (ReplayFast.packedGroup 6 0x310c00085db002a172c2d981790162023c17a801d0c3e27bc085401f800e0014009857307d6006c048882f0076007c030845508a226fc61f401f8026138c2b9864f0126018200dc0190426173a00cc01314a5003600985731886000400685cf01420064032805f105e084c52940198032004c2fd40198002310c0068007000a004c2b9805f082e006400a80230c9e078405083ed14a6042c041805701aa0c6c18c801f175a0fbc01a8213044a00b4018401985aa0cbc43d8467008d003662180010ae6001c002800d003200fc02f804907d602841f68373096e380200cc001188615cc00980a10032138c1d084a500ba01942d28e928033001c1f68004801b00046218573009213b416580a106e61442003c3ff002615cc6218001000e006427384e90b9e19e42e583f7002a129c2d981dd019a0034109806500be013403d882f0096025402740198032006c19782170149006e00c83ff080e02841b9805f00360b2c2768510803701341fb84c4800f0ffc00985731886000403b8007015a006605582d50092101c038400783d6310c2b9834f07fe004c03b86f50002006468a800714a6020472240079bb60c7c0038e4707f6390c264898100e1001e6ed83ff141601b400380b6803302a403040178072016a009c5731886004c0318017069e00642bf83ef04d6006c0024019802e0d3c009806300be00942b98c4300320fa41f584170196009c0198067004201e41be8e04804f105c25683e90196156c2a78a130366021427e8072804300cc03380791c29006600b801300c6017c0128573188600141c3801b00320fc41d2809e8037009400980171886000404c82d5012900661a78cff0186156c03c80331c29005e0098063004a310c02f85730002005c00c83ff014e1004203802700360fc41fc83f7017a278c01a8bf5182226340f480208037004c0318001188600642b98025014e10042038027095a0ffc00b805f02f6006c2bf83f507f609ac2ad80bd0e9e01044d084570261006e128801a804f026416a806880370ff44f18363067a09d409384b5012d006600b8013188605ec2b9800109a6029a00bc025188600042b9806500c1004e02f80250ae6310c000800d00ca004c0578bf501e207a415340138002310c2b98025002e0d6c0c78001188615cc012800d00ca017c6f9802701f203c405180190026006c263808e804f0b3463e40258ae60054011802500be02fc03a8a290b62111c22280ff069e009c030808d01660fb40414075817e017c01285cf0ae6018c03a8305026a04341a7839b041601841538451166501d606f8062804f02fc0868a290b6602bc06f8075013a30ac01340258b9e02e4060838d0ae6008c02f80bf169e082c01240c18172173c2b980231886000400283ed00be02fc5a7820b03d200941c58061010602a4166840f135a31da05cc573004602e405fc0150c9d02e664282cd016f017c6ff40ad86f60dcc03040ab865e101c44b400d80c20d6c00640a988ca029e19780a505aa085c03840a585aa00fa030c98100c10196231801680630194018409b8012026a051c00106f2006c075882c8143016c16a8884813f15fc1bd83870066391a04ecc591856053a049c46308ca058203dc08f0099013e60b8e1d1bae34345e2804f028200aa018c09300f600c407d89bc81370394203808a812f04ec04b8b2507022cf204bc38d138d016602c805a80f30d6c03c409586b60172001c00304f5023e00180f4811b000c0d6408b80060efa044c0030541021e00181a680ff000c3d34031800600c2025c003009501ee00188a480f3000c05b4075800629ba038c00311fd016e001805a80df000c379405d80060172036c0030df101ae00187b280d3000c46f406580060c3a031c0030329017e001831280ab000c42e404980062412022c0030f0500fe0018902806b000c14f400f80060c0c3ca4005800200d402282d5001e0c0c01f8005065d00fe7c98870801f00d416a805500020b24181800f00c2012402f808e801f00d4181805501ae0b54000803f065e1c940078a4b0e9900fe00180350606000416a805501ae11b401f84650c9a221202ac03500020024022803d00aa0b54029405980120daa02ac46d002a037c18289a3085620b40e480870515014e007872e8093003c3a44045800600d4004800105aa014c181879b08c63e4c1df846f1182170c3d080450091014e51280519a26118c68f806080930dcc71d4047879a221201ec00902a900d6001803d006a016a01ece7d000600f402d80451c760dcc00183131c1a229416682cb191e365430f80a51cbe0bea022c00307f20fdc72a8e51062628ea01fc3131c1900f60018001007a170c2b988c1077e119402d403d807a000c02d846300ba0054232838506e6115447f88c1184a16c4327844701fe2a7a01ec00300b6118c02e80150046193c6418003059a0c4c6fe403980061194481847311fd00de001800107260efa01ac00308be11b41e6805c80670d6c077402d856608c4179402787da0112011c0150dea2d92007c00f004611a401384150a6a01d423484a90caa105429a8b59039207842e3837900f21822013c033004e00b4056402f88d212c425c802e806701d4013c00300460e9c013805b110a27b403040278006008c1d3802710c211e442e402780460e9c4f580270351) (ReplayFast.packedGroup 4 0x3adc0e681bd1595006e392800306e6003429b81cd09da0a3c00c87530026008c02981bd1a9d0066004801e8007002400140178002001c02c80091cfa005c02f8019003602d42bf82070042119401b40219c2a0b2c6d0401b8032017c000800700b2005c0e885cb002a16cc00982f508c6187c153401980be00040038059001239f403f80190112173c2cd801b00461bd4009846306b637ca00dc0b31d6e013200cc009000e01fc000805f00b200641f783f907f60fd400280830c3e266c09584b91c260e0470040198012001c03f801b0ac21684209801880370024003807f00be0e4c00d401f80d6002416a87968037000400380590116026c23284b7000a0fb470940198002001c02c8f930115005e003823a802700f402e400d808a0b543c040078036001c00280130ae6016c00c805f07da00340388465096e396470982cb1b3a082c529400d800e001462180190036016c2b983eb001a0dcc2b683ef002e391a00cc5cf0036016c2b980130002006450f865501e2084c02e832908c6106c00f805500de00742f2835b149a375c0158d0c8033173c00c820b000e001400d805b0026007402f83ed1665007e00d805b001a004c300801d896212e408c84e28037017c003800500360fb400f401b8032015c00380050ae60fac009801b0076)) (q (ReplayFast.packedGroup 3 0x1e001846d0006117c0008013079a0162002c46f0007001473e83eb002e001c000805900060dcc00785cf118216c400c8fcb0bce002400680590016118c0098015088e193c1d08ebf069a00bc5e88249039a3542005c0090476361c6ed826d1c86007425c84bb09ba033c005807d0c3e2f3c0bb824900863cac6a74019800a001c014400f80b2000c1b983eb0116119411d805f1bfe0b2c6c340059cfa001400b80070002002402c800d00060dcc00d809b0116119420081cd00be00642af80871a9e37fc0de800e80370004003805900060dcc0048017001a00142e788c10e4a16b400d838d08c6004c01180bb00a6) (ReplayFast.packedGroup 1 0x700a20014001816100ba00040088a8910e1000e2368002800f170c00385330b91))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29416 : (runProg 6 (evenMask 217) (s29416,get4 s29416 0) p29416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h76 h91 h94 h100 h103 h107 h114 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s29416 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5201,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,Z6340,Z997,Z997⟩,⟨(R u36 Z2041 36),Z7091,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3375,Z7779,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z302 7),(R Z5385 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1193,Z6726,Z1193,Z1193⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7270 u52 52),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3756⟩,⟨⟨(R u76 Z585 76),Z5634,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 Z1557 63),Z6848,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),Z7456,(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩,Z4527⟩,⟨⟨(R Z779 u12 12),Z5996,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1823 36),Z6931,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2878,(R Z7610 u52 52),Z2878,Z2878⟩,Z5057⟩⟩,⟨⟨⟨Z35,(R Z5268 u107 107),Z35,Z35⟩,⟨Z1025,Z6440,Z1025,Z1025⟩,⟨(R u57 Z2093 57),Z7158,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3425,(R Z7801 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z343 7),Z5513,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u72 72) u87 87),Z6760,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R u126 Z2384 126),Z7323,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4091⟩,⟨⟨Z620,Z5734,Z620,Z620⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6864,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2655,Z7480,Z2655,Z2655⟩,Z4635⟩,⟨⟨(R u1 Z830 1),Z6068,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u103 Z1898 103),Z6970,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R Z2928 u128 128),Z7629,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z5083⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5294,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z6524,Z1076,Z1076⟩,⟨Z2177,(R Z7200 u52 52),Z2177,Z2177⟩,⟨Z3491,Z7826,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),Z5559,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6788,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7375 u52 52),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z4239⟩,⟨⟨Z663,Z5779,Z663,Z663⟩,⟨(R u65 Z1695 65),Z6880,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7535,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4932⟩,⟨⟨Z892,Z6172,Z892,Z892⟩,⟨(R (R Z1946 u46 46) u166 166),Z7010,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7674,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z5124⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5349,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,Z6664,Z1121,Z1121⟩,⟨Z2243,Z7241,Z2243,Z2243⟩,Z3548⟩,⟨⟨(R u76 Z480 76),(R Z5608 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1459,Z6813,Z1459,Z1459⟩,⟨(R Z2501 u128 128),Z7414,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4393⟩,⟨⟨(R Z702 u94 94),Z5828,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,Z6898,Z1756,Z1756⟩,⟨(R u126 Z2813 126),Z7580,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z5014⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z6252,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1972,Z7027,Z1972,Z1972⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7718,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,(R Z5161 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5224,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1003,Z6368,Z1003,Z1003⟩,⟨(R u36 Z2048 36),Z7112,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3382,Z7784,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z309 7),Z5392,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,Z6742,Z1203,Z1203⟩,⟨Z2328,Z7278,Z2328,Z2328⟩,Z3824⟩,⟨⟨(R u76 Z594 76),Z5710,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1568 63),Z6852,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2626,Z7462,Z2626,Z2626⟩,(R Z4555 u107 107)⟩,⟨⟨(R Z783 u12 12),Z6016,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1831 36),Z6940,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7616 u52 52),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z5064 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5273,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z6460,Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z7164,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,(R Z7810 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),Z5518,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z6764,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z7337,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4123⟩,⟨⟨Z631,(R Z5753 u107 107),Z631,Z631⟩,⟨(R (R Z1656 u94 94) u128 128),Z6868,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2662,Z7490,Z2662,Z2662⟩,Z4663⟩,⟨⟨(R u65 Z847 65),Z6092,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z6979,Z1903,Z1903⟩,⟨(R u57 Z2946 57),Z7652,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z5106 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z6584,Z1088,Z1088⟩,⟨(R Z2186 u122 122),Z7210,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3501,(R Z7830 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z459,Z5567,Z459,Z459⟩,⟨(R u28 (R u27 Z1344 27) 28),Z6798,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2463,Z7384,Z2463,Z2463⟩,Z4271⟩,⟨⟨Z679,(R Z5791 u107 107),Z679,Z679⟩,⟨(R u65 Z1703 65),Z6885,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2755,Z7543,Z2755,Z2755⟩,Z4947⟩,⟨⟨Z907,Z6188,Z907,Z907⟩,⟨Z1952,Z7015,Z1952,Z1952⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7697,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,Z5141⟩⟩,⟨⟨⟨Z268,Z5366,Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z6684 u52 52),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u124 Z2280 124),(R Z7246 u52 52),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3583⟩,⟨⟨Z485,Z5613,Z485,Z485⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6817,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2506 u128 128),Z7418,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z4427⟩,⟨⟨(R u7 Z710 7),Z5844,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6909,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2826,(R Z7586 u52 52),Z2826,Z2826⟩,(R Z5022 u107 107)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z6276,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z7035,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z3318,Z7723,Z3318,Z3318⟩,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5238 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1012,Z6392,Z1012,Z1012⟩,⟨(R u103 Z2059 103),Z7139,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z3388,(R Z7789 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),Z5399,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1207,Z6750,Z1207,Z1207⟩,⟨Z2342,Z7284,Z2342,Z2342⟩,Z3868⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5717 u107 107),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6856,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2637 u52 52) u59 59) u179 179),(R Z7466 u52 52),(R (R (R Z2637 u52 52) u59 59) u179 179),(R (R (R Z2637 u52 52) u59 59) u179 179)⟩,(R Z4591 u107 107)⟩,⟨⟨Z800,Z6032,Z800,Z800⟩,⟨Z1871,Z6945,Z1871,Z1871⟩,⟨Z2911,(R Z7621 u52 52),Z2911,Z2911⟩,Z5069⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5280 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1054,Z6480,Z1054,Z1054⟩,⟨(R Z2131 u107 107),Z7182,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3449,(R Z7815 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z415 65),Z5538,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z6773,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z7342,Z2401,Z2401⟩,Z4175⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5758 u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),(R Z6872 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2699,Z7496,Z2699,Z2699⟩,Z4910⟩,⟨⟨(R u65 Z854 65),Z6112,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z6988,Z1914,Z1914⟩,⟨(R u121 Z2956 121),(R Z7658 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z5111⟩⟩,⟨⟨⟨Z141,Z5336,Z141,Z141⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6600,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2194,Z7220,Z2194,Z2194⟩,⟨Z3517,Z7843,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z467 76),Z5581,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u27 Z1352 27),Z6803,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7388,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4295⟩,⟨⟨Z685,(R Z5798 u107 107),Z685,Z685⟩,⟨(R u50 (R u36 Z1715 36) 50),Z6889,(R u50 (R u36 Z1715 36) 50),(R u50 (R u36 Z1715 36) 50)⟩,⟨Z2767,Z7549,Z2767,Z2767⟩,Z4968⟩,⟨⟨(R Z914 u114 114),Z6212,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1961,Z7019,Z1961,Z1961⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7703 u52 52),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z5149⟩⟩,⟨⟨⟨Z290,(R Z5373 u107 107),Z290,Z290⟩,⟨(R u7 Z1139 7),Z6708,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z7261,Z2295,Z2295⟩,Z3644⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R Z5620 u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1487,Z6824,Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z7437,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4443⟩,⟨⟨(R u7 Z719 7),Z5960,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1768 36),(R Z6915 u52 52),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u63 Z2836 63),Z7600,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z5029⟩,⟨⟨Z973,Z6296,Z973,Z973⟩,⟨(R u103 (R u71 Z2016 71) 103),Z7047,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z3326,Z7771,Z3326,Z3326⟩,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5258,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1020 u92 92),Z6416,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,Z7149,Z2083,Z2083⟩,⟨Z3415,(R Z7796 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z339 7),Z5412,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1226,Z6756,Z1226,Z1226⟩,⟨Z2347,Z7301,Z2347,Z2347⟩,Z4071⟩,⟨⟨Z606,(R Z5722 u107 107),Z606,Z606⟩,⟨(R u28 Z1611 28),Z6860,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2645,Z7474,Z2645,Z2645⟩,(R Z4611 u107 107)⟩,⟨⟨(R u1 Z814 1),Z6048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u39 39),Z6965,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2920,(R Z7625 u52 52),Z2920,Z2920⟩,Z5078⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5287,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6500,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7195,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3472,(R Z7821 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z424 65),Z5548,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),Z6780,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2413 63),(R Z7351 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z4219 u107 107)⟩,⟨⟨Z652,Z5765,Z652,Z652⟩,⟨(R u1 Z1678 1),(R Z6876 u52 52),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2719,Z7506,Z2719,Z2719⟩,Z4916⟩,⟨⟨(R u50 Z877 50),Z6148,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1928,Z7002,Z1928,Z1928⟩,⟨(R u121 Z2960 121),Z7667,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5119⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5344,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1108,Z6636,Z1108,Z1108⟩,⟨Z2207,Z7224,Z2207,Z2207⟩,⟨Z3524,(R Z7849 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z476,Z5601,Z476,Z476⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6809,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2489,Z7396,Z2489,Z2489⟩,Z4379⟩,⟨⟨Z693,(R Z5811 u107 107),Z693,Z693⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6894,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨(R u126 Z2800 126),Z7554,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4984⟩,⟨⟨(R u27 Z922 27),Z6236,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1966,Z7023,Z1966,Z1966⟩,⟨(R u126 Z3198 126),Z7712,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z5154⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5378,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),Z6718,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,Z7266,Z2313,Z2313⟩,Z3663⟩,⟨⟨(R u76 Z577 76),Z5627,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1498 u94 94),Z6832,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2548 121),(R Z7442 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4457⟩,⟨⟨(R u7 Z725 7),Z5976,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z6926,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u103 Z2854 103),Z7605,(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z5039⟩,⟨⟨(R u28 Z981 28),Z6316,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z7078,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z3355,Z7775,Z3355,Z3355⟩,Z5197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5203,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,Z6348,Z999,Z999⟩,⟨(R u36 Z2042 36),Z7098,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3376,(R Z7780 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z304 7),(R Z5386 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1195,Z6727,Z1195,Z1195⟩,⟨(R (R Z2321 u61 61) u173 173),Z7273,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3757⟩,⟨⟨(R u76 Z587 76),Z5635,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6849,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z7457,(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩,Z4535⟩,⟨⟨(R Z780 u12 12),Z6004,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1825 36),Z6933,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2888,Z7612,Z2888,Z2888⟩,Z5060⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5269,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z6444 u52 52),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z7159,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,(R Z7806 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z344 7),Z5514,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1234 u72 72),Z6761,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u126 Z2386 126),Z7326,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z4095⟩,⟨⟨Z621,Z5735,Z621,Z621⟩,⟨Z1640,Z6865,Z1640,Z1640⟩,⟨Z2659,(R Z7481 u52 52),Z2659,Z2659⟩,Z4639⟩,⟨⟨(R u65 Z840 65),Z6076,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1899 103),Z6973,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R Z2929 u128 128),(R Z7630 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z5084⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5295,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z6532,Z1077,Z1077⟩,⟨Z2180,Z7207,Z2180,Z2180⟩,⟨Z3495,Z7827,Z3495,Z3495⟩⟩,⟨⟨Z436,Z5561,Z436,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6791 u52 52),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2454,Z7377,Z2454,Z2454⟩,Z4243⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5780,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R Z6881 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7539,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4933⟩,⟨⟨Z895,Z6176,Z895,Z895⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7011,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7675,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,Z5138⟩⟩,⟨⟨⟨Z247,Z5363,Z247,Z247⟩,⟨(R Z1124 u94 94),Z6672,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2244 36),Z7242,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3550⟩,⟨⟨(R u76 Z481 76),Z5609,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1461,Z6814,Z1461,Z1461⟩,⟨(R Z2503 u128 128),Z7415,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z4405⟩,⟨⟨(R Z703 u94 94),Z5829,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6899 u52 52),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),Z7581,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z5017⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6260,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1973,Z7028,Z1973,Z1973⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7720,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,(R Z5162 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,Z6376,Z1006,Z1006⟩,⟨Z2050,Z7122,Z2050,Z2050⟩,⟨Z3384,(R Z7785 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z312 7),Z5393,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1204,Z6743,Z1204,Z1204⟩,⟨Z2330,Z7279,Z2330,Z2330⟩,Z3825⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5712,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u63 Z1569 63),Z6853,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2632,Z7463,Z2632,Z2632⟩,Z4559⟩,⟨⟨(R Z784 u12 12),Z6020,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1833 36),Z6941,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2903 u52 52) u64 64) u184 184),Z7618,(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R (R Z2903 u52 52) u64 64) u184 184)⟩,Z5065⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,Z6468,Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z7166,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z7812,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),Z5532,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6766,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 Z2393 126),Z7338,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4135⟩,⟨⟨Z632,(R Z5754 u107 107),Z632,Z632⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6869,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2664,Z7493,Z2664,Z2664⟩,Z4695⟩,⟨⟨(R u65 Z849 65),Z6100,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,Z6981,Z1905,Z1905⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7654,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,Z5107⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5332,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6588,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2187 u122 122),(R Z7213 u52 52),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3503,(R Z7832 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z461 u12 12),Z5569,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6799,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2472,Z7385,Z2472,Z2472⟩,Z4275⟩,⟨⟨Z680,(R Z5792 u107 107),Z680,Z680⟩,⟨(R u65 Z1704 65),Z6886,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z7545,Z2761,Z2761⟩,Z4948⟩,⟨⟨Z911,Z6192,Z911,Z911⟩,⟨Z1954,Z7016,Z1954,Z1954⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7698,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,Z5143⟩⟩,⟨⟨⟨Z269,Z5368,Z269,Z269⟩,⟨(R u7 Z1132 7),Z6688,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2281 76),Z7257,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3585⟩,⟨⟨Z491,Z5614,Z491,Z491⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6821,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R Z7421 u52 52),Z2507,Z2507⟩,Z4431⟩,⟨⟨(R u7 Z713 7),Z5847,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u114 114),Z6910,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2827 63),Z7597,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z5024 u107 107)⟩,⟨⟨Z970,Z6284,Z970,Z970⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z7036 u52 52),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z3319,Z7727,Z3319,Z3319⟩,Z5169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5239,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,Z6400,Z1015,Z1015⟩,⟨(R u103 Z2064 103),Z7145,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z3390,Z7791,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),Z5400,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1219,Z6751,Z1219,Z1219⟩,⟨Z2344,(R Z7285 u52 52),Z2344,Z2344⟩,Z4051⟩,⟨⟨Z599,(R Z5718 u107 107),Z599,Z599⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),Z6857,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R (R Z2639 u59 59) u179 179),Z7468,(R (R Z2639 u59 59) u179 179),(R (R Z2639 u59 59) u179 179)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u76 Z803 76),Z6036,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1876,Z6951,Z1876,Z1876⟩,⟨Z2914,Z7622,Z2914,Z2914⟩,Z5074⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5281 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z6484,Z1058,Z1058⟩,⟨Z2136,Z7191,Z2136,Z2136⟩,⟨Z3469,Z7816,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),Z5544,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z6774,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z7347,Z2402,Z2402⟩,Z4191⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5761,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),Z6873,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u124 Z2701 124),Z7497,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4911⟩,⟨⟨(R u65 Z856 65),Z6124,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u69 69),(R Z6990 u52 52),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2957 121),Z7659,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z5116⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5341,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1103,Z6604,Z1103,Z1103⟩,⟨Z2196,Z7221,Z2196,Z2196⟩,⟨Z3519,(R Z7844 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z469 76),Z5598,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u27 Z1358 27),(R Z6804 u52 52),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7389,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4299⟩,⟨⟨Z687,(R Z5799 u107 107),Z687,Z687⟩,⟨Z1717,Z6890,Z1717,Z1717⟩,⟨Z2769,(R Z7550 u52 52),Z2769,Z2769⟩,Z4971⟩,⟨⟨(R Z915 u114 114),Z6216,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1962,(R Z7020 u52 52),Z1962,Z1962⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7705,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z5150⟩⟩,⟨⟨⟨Z291,Z5374,Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z6712 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,Z7262,Z2306,Z2306⟩,Z3645⟩,⟨⟨(R u76 Z573 76),(R Z5621 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1495 u94 94),Z6825,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2521 57),Z7438,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4449⟩,⟨⟨(R u7 Z720 7),Z5964,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1773 36),Z6916,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2840 63),Z7601,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z5032⟩,⟨⟨(R u28 Z975 28),Z6300,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z7062,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z3351,Z7772,Z3351,Z3351⟩,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5259 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1021 u92 92),Z6424,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2086 57),Z7151,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3418,Z7798,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z340 7),Z5510,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u72 72) u87 87),Z6757,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R u126 Z2377 126),Z7302,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z4079⟩,⟨⟨Z609,Z5725,Z609,Z609⟩,⟨(R u28 Z1612 28),(R Z6861 u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2646,Z7476,Z2646,Z2646⟩,Z4623⟩,⟨⟨(R u1 Z817 1),Z6052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u39 39),Z6966,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2923,Z7626,Z2923,Z2923⟩,(R Z5079 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6508,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7196,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3473,Z7823,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z427 65),(R Z5551 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6785,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2420 63),Z7364,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z4223⟩,⟨⟨Z653,Z5769,Z653,Z653⟩,⟨(R u65 Z1689 65),Z6877,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2731,Z7516,Z2731,Z2731⟩,Z4917⟩,⟨⟨(R u50 Z879 50),Z6152,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1931,Z7003,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z7671 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5120⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5345,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z6644,Z1114,Z1114⟩,⟨(R (R Z2210 u59 59) u171 171),(R Z7225 u52 52),(R (R Z2210 u59 59) u171 171),(R (R Z2210 u59 59) u171 171)⟩,⟨Z3545,(R Z7852 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z477 76),Z5603,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1405 28),Z6810,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2491,Z7403,Z2491,Z2491⟩,Z4383⟩,⟨⟨Z696,Z5818,Z696,Z696⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6895,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R u126 Z2806 126),(R Z7559 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4987⟩,⟨⟨(R u27 Z926 27),Z6240,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1968,Z7024,Z1968,Z1968⟩,⟨(R u126 Z3207 126),Z7714,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z5157 u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5379,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),Z6723,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7267,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3670⟩,⟨⟨(R u76 Z579 76),Z5628,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1499,Z6833,Z1499,Z1499⟩,⟨(R u121 Z2550 121),Z7453,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4459⟩,⟨⟨Z758,Z5980,Z758,Z758⟩,⟨(R u36 Z1819 36),Z6927,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u103 Z2857 103),Z7606,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z5047⟩,⟨⟨Z982,Z6324,Z982,Z982⟩,⟨(R u103 (R u71 Z2023 71) 103),Z7087,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z3357,Z7776,Z3357,Z3357⟩,Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5204,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1000,Z6352,Z1000,Z1000⟩,⟨Z2044,Z7101,Z2044,Z2044⟩,⟨Z3378,Z7781,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z305 7),(R Z5387 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z6729 u52 52),Z1197,Z1197⟩,⟨Z2325,Z7274,Z2325,Z2325⟩,Z3818⟩,⟨⟨(R u76 Z590 76),Z5644,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 Z1563 63),Z6850,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),Z7458,(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩,Z4539⟩,⟨⟨(R Z781 u12 12),Z6008,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1827 36),Z6938,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7613,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,Z5062⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5270,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z6448,Z1038,Z1038⟩,⟨(R u57 Z2100 57),Z7162,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3430,Z7808,Z3430,Z3430⟩⟩,⟨⟨Z387,Z5516,Z387,Z387⟩,⟨Z1235,(R Z6762 u52 52),Z1235,Z1235⟩,⟨(R u126 Z2388 126),(R Z7330 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z4107⟩,⟨⟨Z623,Z5743,Z623,Z623⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6866,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2660,(R Z7484 u52 52),Z2660,Z2660⟩,Z4655⟩,⟨⟨(R u65 Z843 65),Z6080,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1900 103),Z6974,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R Z2930 u128 128),(R Z7632 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z5085⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5303,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z6576,Z1079,Z1079⟩,⟨(R Z2183 u122 122),Z7208,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3498,(R Z7828 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z440,Z5562,Z440,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6793,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2459,Z7378,Z2459,Z2459⟩,Z4259⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5783,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),(R Z6883 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7540,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4941⟩,⟨⟨Z901,Z6180,Z901,Z901⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7012,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u124 Z3105 124),(R Z7676 u52 52),(R u124 Z3105 124),(R u124 Z3105 124)⟩,(R Z5139 u107 107)⟩⟩,⟨⟨⟨Z265,(R Z5364 u107 107),Z265,Z265⟩,⟨(R Z1126 u94 94),Z6676,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2247 36),Z7244,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3581⟩,⟨⟨(R u76 Z482 76),Z5610,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1464,Z6815,Z1464,Z1464⟩,⟨(R Z2504 u128 128),Z7416,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z4407⟩,⟨⟨(R Z704 u94 94),Z5832,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1760 u100 100),Z6900,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2821 u114 114),Z7582,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z5018⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6268,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1974,(R Z7029 u52 52),Z1974,Z1974⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7721 u52 52),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,Z5165⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1008,Z6380,Z1008,Z1008⟩,⟨(R Z2054 u39 39),(R Z7126 u52 52),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z314 7),Z5394,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,Z6748,Z1205,Z1205⟩,⟨Z2334,(R Z7281 u52 52),Z2334,Z2334⟩,Z3854⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5713,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z6854 u52 52),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z7464,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,Z4571⟩,⟨⟨(R u76 Z796 76),(R Z6024 u52 52),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1836 36),Z6942,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7619,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,Z5066⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5277 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1048,Z6472,Z1048,Z1048⟩,⟨(R u121 Z2126 121),Z7179,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R Z7813 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z404 1),Z5534,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),Z6771,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2394 126),Z7339,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4139⟩,⟨⟨Z635,(R Z5756 u107 107),Z635,Z635⟩,⟨Z1659,Z6870,Z1659,Z1659⟩,⟨Z2665,Z7494,Z2665,Z2665⟩,Z4711⟩,⟨⟨(R u65 Z851 65),Z6104,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1908 103),Z6986,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u121 Z2954 121),Z7656,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z5108⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5333,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6592,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2188 u122 122),Z7216,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3505,Z7834,Z3505,Z3505⟩⟩,⟨⟨(R Z462 u12 12),Z5577,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6800,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7386 u52 52),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4279 u107 107)⟩,⟨⟨Z682,(R Z5793 u107 107),Z682,Z682⟩,⟨Z1706,Z6887,Z1706,Z1706⟩,⟨Z2764,Z7546,Z2764,Z2764⟩,Z4949⟩,⟨⟨(R Z912 u114 114),Z6200,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1955,Z7017,Z1955,Z1955⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7699,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,Z5144⟩⟩,⟨⟨⟨Z270,Z5369,Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z6696 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z7258,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3613⟩,⟨⟨Z493,(R Z5617 u107 107),Z493,Z493⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6822,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7422,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,(R Z4435 u107 107)⟩,⟨⟨(R u7 Z714 7),Z5863,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6911,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2830 63),Z7598,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z5025 u107 107)⟩,⟨⟨Z971,(R Z6288 u52 52),Z971,Z971⟩,⟨(R u103 (R u71 Z2012 71) 103),Z7044,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z3321,Z7769,Z3321,Z3321⟩,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5243,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1017 u92 92),Z6404,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2070,Z7146,Z2070,Z2070⟩,⟨Z3412,Z7793,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z337 7),Z5408,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1221,Z6753,Z1221,Z1221⟩,⟨Z2345,Z7286,Z2345,Z2345⟩,Z4059⟩,⟨⟨Z602,(R Z5720 u107 107),Z602,Z602⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6858,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2640,Z7470,Z2640,Z2640⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6040,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1879,Z6953,Z1879,Z1879⟩,⟨Z2916,Z7623,Z2916,Z2916⟩,Z5075⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5282 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z6488 u52 52),Z1067,Z1067⟩,⟨Z2145,Z7193,Z2145,Z2145⟩,⟨Z3470,(R Z7817 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),Z5546,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z6775,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2404 63),Z7348,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4199⟩,⟨⟨(R Z650 u69 69),Z5763,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1675 1),Z6874,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u124 Z2710 124),Z7498,(R u124 Z2710 124),(R u124 Z2710 124)⟩,(R Z4912 u107 107)⟩,⟨⟨Z864,Z6136,Z864,Z864⟩,⟨Z1924,Z6991,Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z7661,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z5117⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5342,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,Z6628,Z1105,Z1105⟩,⟨Z2198,Z7222,Z2198,Z2198⟩,⟨Z3521,Z7845,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z470 76),(R Z5599 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6806,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2485,(R Z7390 u52 52),Z2485,Z2485⟩,Z4303⟩,⟨⟨Z689,(R Z5807 u107 107),Z689,Z689⟩,⟨(R u50 Z1720 50),Z6892,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2770,Z7552,Z2770,Z2770⟩,Z4975⟩,⟨⟨(R Z916 u114 114),Z6224,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1963,Z7021,Z1963,Z1963⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7706,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z5152⟩⟩,⟨⟨⟨Z293,Z5375,Z293,Z293⟩,⟨(R u7 Z1143 7),Z6713,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2308,(R Z7263 u52 52),Z2308,Z2308⟩,Z3647⟩,⟨⟨(R u76 Z574 76),(R Z5622 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1496 u94 94),(R Z6827 u52 52),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2544 121),Z7440,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4453⟩,⟨⟨(R u7 Z722 7),Z5968,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u39 39),Z6920,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2848 u39 39),Z7602,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z5037⟩,⟨⟨Z976,Z6304,Z976,Z976⟩,⟨(R u103 (R u71 Z2019 71) 103),Z7064,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z3352,Z7773,Z3352,Z3352⟩,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5263,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1022 u92 92),Z6428,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2089 57),Z7152,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,Z7799,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z341 7),Z5511,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z6758,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u126 Z2380 126),Z7303,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4083⟩,⟨⟨Z611,Z5728,Z611,Z611⟩,⟨Z1614,Z6862,Z1614,Z1614⟩,⟨Z2647,(R Z7477 u52 52),Z2647,Z2647⟩,Z4631⟩,⟨⟨(R u1 Z823 1),Z6056,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1895 u39 39),Z6968,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R Z2925 u128 128),Z7627,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z5080⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5289,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u69 69),Z6512,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7197,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3488,Z7824,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z428 65),(R Z5552 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z6786,Z1322,Z1322⟩,⟨(R Z2423 u39 39),Z7365,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z4233⟩,⟨⟨Z654,Z5770,Z654,Z654⟩,⟨(R u65 Z1692 65),Z6878,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z7520 u52 52),Z2735,Z2735⟩,Z4926⟩,⟨⟨(R u50 Z882 50),Z6160,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1937,Z7005,Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z7672,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5122⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5347,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,Z6652,Z1115,Z1115⟩,⟨(R (R Z2212 u59 59) u171 171),Z7232,(R (R Z2212 u59 59) u171 171),(R (R Z2212 u59 59) u171 171)⟩,Z3546⟩,⟨⟨(R u76 Z478 76),Z5604,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),Z6811,(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,⟨Z2495,Z7405,Z2495,Z2495⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z699 u94 94),Z5819,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u50 Z1729 50),Z6896,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u126 Z2807 126),Z7572,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z5007⟩,⟨⟨(R u27 Z935 27),Z6244,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1969,(R Z7025 u52 52),Z1969,Z1969⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7715,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,(R Z5158 u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5382 u107 107),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1149 7),Z6724,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7268,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3689⟩,⟨⟨(R u76 Z581 76),Z5629,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,Z6835,Z1553,Z1553⟩,⟨(R u121 Z2551 121),Z7454,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4515⟩,⟨⟨Z762,Z5984,Z762,Z762⟩,⟨(R u36 Z1820 36),Z6928,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u103 Z2863 103),Z7607,(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z5048⟩,⟨⟨(R u28 Z984 28),Z6328,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u103 Z2024 103),Z7089,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3372,Z7777,Z3372,Z3372⟩,(R Z5199 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5222,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1002,Z6356,Z1002,Z1002⟩,⟨(R u36 Z2047 36),(R Z7105 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3380,Z7782,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z308 7),Z5390,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1200,Z6730,Z1200,Z1200⟩,⟨Z2326,(R Z7276 u52 52),Z2326,Z2326⟩,Z3823⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5647,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6851,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2613,Z7461,Z2613,Z2613⟩,Z4543⟩,⟨⟨Z782,Z6012,Z782,Z782⟩,⟨(R u36 Z1829 36),Z6939,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7614,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z5063⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5272,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z6452,Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z7163,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z7809,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),Z5517,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6763,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 Z2390 126),Z7334,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4111⟩,⟨⟨Z625,Z5744,Z625,Z625⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z6867 u52 52),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2661,Z7487,Z2661,Z2661⟩,Z4659⟩,⟨⟨(R u65 Z845 65),Z6084,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z6976,Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z7637,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z5102⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5304,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z6580,Z1082,Z1082⟩,⟨(R Z2185 u122 122),Z7209,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3500,Z7829,Z3500,Z3500⟩⟩,⟨⟨Z457,Z5563,Z457,Z457⟩,⟨(R u28 (R u27 Z1343 27) 28),Z6795,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2461,Z7383,Z2461,Z2461⟩,Z4263⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5789 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z6884,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7541,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4942⟩,⟨⟨Z904,Z6184,Z904,Z904⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7014 u52 52),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z7677,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,Z5140⟩⟩,⟨⟨⟨Z267,Z5365,Z267,Z267⟩,⟨(R Z1127 u94 94),Z6680,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2253 36),Z7245,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3582⟩,⟨⟨Z483,Z5612,Z483,Z483⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6816 u52 52),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2505 u128 128),Z7417,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4411⟩,⟨⟨(R u7 Z707 7),Z5843,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6908,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2825,Z7584,Z2825,Z2825⟩,(R Z5021 u107 107)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z6272,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z1975,Z7030,Z1975,Z1975⟩,⟨Z3317,Z7722,Z3317,Z3317⟩,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5237,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1009,Z6384,Z1009,Z1009⟩,⟨(R u103 Z2058 103),Z7137,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3386,Z7788,Z3386,Z3386⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5398,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1206,Z6749,Z1206,Z1206⟩,⟨Z2339,Z7283,Z2339,Z2339⟩,Z3866⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5714,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6855,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z7465,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,Z4573⟩,⟨⟨(R u76 Z797 76),Z6028,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u36 Z1844 36) u52 52) u164 164),Z6943,(R (R (R u36 Z1844 36) u52 52) u164 164),(R (R (R u36 Z1844 36) u52 52) u164 164)⟩,⟨Z2910,Z7620,Z2910,Z2910⟩,Z5068⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5278 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z6476,Z1049,Z1049⟩,⟨(R u121 Z2128 121),Z7181,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,Z7814,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z405 1),Z5537,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1270 121),Z6772,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2396,Z7340,Z2396,Z2396⟩,Z4163⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5757 u107 107),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),Z6871,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2697 124),Z7495,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z4905⟩,⟨⟨(R u65 Z853 65),Z6108,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 Z1909 103),Z6987,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u121 Z2955 121),Z7657,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z5110⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5335,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6596 u52 52),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2193,Z7219,Z2193,Z2193⟩,⟨Z3506,(R Z7835 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z464 u12 12),Z5578,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6801,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7387,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4283⟩,⟨⟨Z683,(R Z5797 u107 107),Z683,Z683⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,⟨Z2766,Z7548,Z2766,Z2766⟩,Z4966⟩,⟨⟨(R Z913 u114 114),Z6208,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1959,Z7018,Z1959,Z1959⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7701,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,(R Z5148 u107 107)⟩⟩,⟨⟨⟨Z272,Z5370,Z272,Z272⟩,⟨(R u7 Z1137 7),(R Z6704 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z7259,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3642⟩,⟨⟨(R Z515 u12 12),(R Z5618 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,Z6823,Z1484,Z1484⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7428,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z4439⟩,⟨⟨(R u7 Z716 7),Z5956,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6912,Z1765,Z1765⟩,⟨(R u63 Z2834 63),Z7599,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z5026 u107 107)⟩,⟨⟨(R u28 Z972 28),Z6292,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z7045,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z3325,Z7770,Z3325,Z3325⟩,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5244,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1018 u92 92),Z6408,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2082 u72 72) u100 100),Z7148,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3413,Z7795,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z338 7),Z5409,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z6755,Z1223,Z1223⟩,⟨Z2346,(R Z7288 u52 52),Z2346,Z2346⟩,Z4067⟩,⟨⟨Z605,(R Z5721 u107 107),Z605,Z605⟩,⟨Z1606,Z6859,Z1606,Z1606⟩,⟨Z2642,(R Z7472 u52 52),Z2642,Z2642⟩,(R Z4607 u107 107)⟩,⟨⟨Z811,Z6044,Z811,Z811⟩,⟨Z1888,Z6962,Z1888,Z1888⟩,⟨Z2917,Z7624,Z2917,Z2917⟩,Z5077⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5285,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6492,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2151,Z7194,Z2151,Z2151⟩,⟨Z3471,Z7818,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),Z5547,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z6777 u52 52),Z1288,Z1288⟩,⟨(R u63 Z2407 63),Z7350,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z4211⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5764,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1677 1),Z6875,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7499 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4914⟩,⟨⟨(R u50 Z873 50),Z6144,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1925,Z7001,Z1925,Z1925⟩,⟨(R u121 Z2959 121),(R Z7665 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z5118 u107 107)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5343 u107 107),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1106,Z6632,Z1106,Z1106⟩,⟨Z2200,Z7223,Z2200,Z2200⟩,⟨Z3522,(R Z7846 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z472,Z5600,Z472,Z472⟩,⟨(R u28 (R u27 Z1396 27) 28),Z6807,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2487,Z7394,Z2487,Z2487⟩,Z4371⟩,⟨⟨Z691,(R Z5808 u107 107),Z691,Z691⟩,⟨(R u36 Z1723 36),Z6893,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2771,Z7553,Z2771,Z2771⟩,Z4983⟩,⟨⟨Z917,Z6232,Z917,Z917⟩,⟨Z1965,Z7022,Z1965,Z1965⟩,⟨(R u126 Z3197 126),Z7708,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z5153⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5377,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),Z6714,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z7265,Z2310,Z2310⟩,Z3651⟩,⟨⟨(R u76 Z576 76),Z5625,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1497 u94 94),Z6831,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2547 121),Z7441,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4455⟩,⟨⟨(R u7 Z723 7),Z5972,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u103 Z1803 103),Z6923,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2852,(R Z7603 u52 52),Z2852,Z2852⟩,Z5038⟩,⟨⟨(R u28 Z978 28),Z6308,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z7076,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z3353,(R Z7774 u52 52),Z3353,Z3353⟩,Z5187⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5264,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,Z6432,Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z7153,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3424,Z7800,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z342 7),(R Z5512 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6759,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u126 Z2382 126),Z7314,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4087 u107 107)⟩,⟨⟨Z615,Z5733,Z615,Z615⟩,⟨(R u28 Z1623 28),Z6863,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2649,Z7478,Z2649,Z2649⟩,Z4633⟩,⟨⟨(R u1 Z828 1),Z6060,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1897 u39 39),(R Z6969 u52 52),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R Z2926 u128 128),(R Z7628 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z5081⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5293,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6516,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7199,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3489,(R Z7825 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),(R Z5554 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6787,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u103 Z2429 103),Z7371,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z4235⟩,⟨⟨Z657,Z5771,Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z6879 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,Z7533,Z2738,Z2738⟩,Z4927⟩,⟨⟨Z885,Z6168,Z885,Z885⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7006,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),Z7673,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5123⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5348,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z6656,Z1118,Z1118⟩,⟨Z2242,Z7239,Z2242,Z2242⟩,Z3547⟩,⟨⟨(R u76 Z479 76),Z5605,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,Z6812,Z1447,Z1447⟩,⟨Z2498,Z7406,Z2498,Z2498⟩,Z4391⟩,⟨⟨(R Z701 u94 94),Z5820,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,Z6897,Z1743,Z1743⟩,⟨(R u126 Z2812 126),(R Z7576 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z5008⟩,⟨⟨Z940,Z6248,Z940,Z940⟩,⟨Z1971,Z7026,Z1971,Z1971⟩,⟨(R u63 Z3231 63),(R Z7716 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z5160 u107 107)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5383 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,Z6725,Z1182,Z1182⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7269,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3754⟩,⟨⟨(R u76 Z583 76),Z5633,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u27 Z1554 27),(R Z6837 u52 52),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z7455,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩,Z4523⟩,⟨⟨Z774,Z5988,Z774,Z774⟩,⟨(R u36 Z1822 36),Z6929,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7608,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z5051⟩,⟨⟨(R u28 Z987 28),Z6332,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2030,Z7090,Z2030,Z2030⟩,⟨Z3373,Z7778,Z3373,Z3373⟩,Z5200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29416 ok29416)
