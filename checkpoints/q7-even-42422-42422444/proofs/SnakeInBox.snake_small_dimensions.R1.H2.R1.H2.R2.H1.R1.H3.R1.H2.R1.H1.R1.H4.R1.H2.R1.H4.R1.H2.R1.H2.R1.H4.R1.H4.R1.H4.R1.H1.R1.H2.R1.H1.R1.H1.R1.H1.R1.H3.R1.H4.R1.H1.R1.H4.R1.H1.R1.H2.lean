import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s29990 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954863187030343708) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 1008922876978135124) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 1103492970520854566) (lf 14966972619) (lf 14966972619)) (node (lf 3195157) (lf 8781560002974881234992) (lf 3195157) (lf 3195157))) (node (node (lf 1663115) (lf 1080963977402253352) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 126450951569466) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029675210) (lf 1130534362850115672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424599)) (node (node (lf 12282224791) (lf 1035927981396901932) (lf 12282224791) (lf 12282224791)) (node (lf 171531867521076) (lf 1117019159478976598) (lf 171531867521076) (lf 171531867521076)) (node (lf 8781695141208057757862) (lf 7453277316283856453644) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 774711504212951080)) (node (node (lf 123158188507292) (lf 7822338320538517733428) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 1130525561656688652) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 1044953871141240858) (lf 1859795) (lf 1859795)) (lf 105562176667712))) (node (node (node (lf 1204363) (lf 7822284264148849655836) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 119858982109274) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 1130534359763107882) (lf 6107603027) (lf 6107603027)) (node (lf 3309861) (lf 8191327255104513048646) (lf 3309861) (lf 3309861))) (node (node (lf 647185) (lf 864783494143279144) (lf 647185) (lf 647185)) (node (lf 97318524526761) (lf 105559827857472) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510338139) (lf 6272586614173472079880) (lf 6510338139) (lf 6510338139)) (lf 3359079)) (node (node (lf 50031738724379) (lf 8855301941074556616748) (lf 50031738724379) (lf 50031738724379)) (node (lf 434221) (lf 1117015860944126048) (lf 434221) (lf 434221)) (node (lf 1630363545429098538) (lf 8191102047635353419796) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 92368305733672)) (node (node (lf 29140078370853) (lf 98962758090804) (lf 29140078370853) (lf 29140078370853)) (node (lf 180325813108804) (lf 1130488178931875862) (lf 180325813108804) (lf 180325813108804)) (node (lf 16577781943) (lf 7453376408669798318116) (lf 16577781943) (lf 16577781943)) (lf 119853881704455))) (node (node (node (lf 4630683653) (lf 1116978477548781596) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1117024661198012528) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 1130514569895690302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309873)) (node (node (lf 3288473609) (lf 92366090977320) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 9150620994035402981440) (lf 12282405043) (lf 12282405043)) (node (lf 193520556818520) (lf 7231889363602151653384) (lf 193520556818520) (lf 193520556818520)) (lf 3391859)) (node (node (lf 10537361549) (lf 1116987273641803820) (lf 10537361549) (lf 10537361549)) (node (lf 12953575601) (lf 1130494775062216712) (lf 12953575601) (lf 12953575601)) (node (lf 131957436235950) (lf 1044926383081701398) (lf 131957436235950) (lf 131957436235950)) (lf 98965106901044)) (node (node (lf 810740302977712260) (lf 1035926877456089140) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 927853687049044106) (lf 138004279771158) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 137455329968348) (lf 7453367402570055188518) (lf 137455329968348) (lf 137455329968348)) (lf 7084306414808068325404))) (node (node (node (lf 1122439) (lf 7822230227550390878248) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1117009263874179130) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 1103500669249847366) (lf 66526426882133) (lf 66526426882133)) (lf 3457353)) (node (node (lf 12147925139) (lf 810742494819418156) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841255) (lf 9150593983432754987092) (lf 105015642841255) (lf 105015642841255)) (node (lf 1603336999258325028) (lf 7969903241739952013320) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441023)) (node (node (lf 1826975) (lf 98961818337332) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 134705744773128) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 7231871359099246788634) (lf 974947) (lf 974947)) (lf 126456052146278)) (node (node (lf 6715398561535624495238) (lf 954868686333313088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906480269) (lf 1130494776941264932) (lf 15906480269) (lf 15906480269)) (node (lf 3178761) (lf 7453367404769078444074) (lf 3178761) (lf 3178761)) (lf 774704904928591900)))) (node (node (node (node (lf 548883) (lf 100066027929628) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 1080980471016194132) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040845519) (lf 134705745018918) (lf 16040845519) (lf 16040845519)) (node (lf 3211543) (lf 1071984266475061296) (lf 3211543) (lf 3211543))) (node (node (lf 81000833945388945089052676) (lf 92364748570664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 918839882871832640) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956382669815962) (lf 134706148212846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473755)) (node (node (lf 14563860629) (lf 864785690750566444) (lf 14563860629) (lf 14563860629)) (node (lf 4228341811) (lf 1008926170412744794) (lf 4228341811) (lf 4228341811)) (node (lf 136905372803303) (lf 7453367388276404027404) (lf 136905372803303) (lf 136905372803303)) (lf 954855489039663144)) (node (node (lf 2886000675) (lf 8486421107193269551156) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 1130485979774369812) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040053) (lf 1044926384021225508) (lf 2040053) (lf 2040053)) (lf 116557292945492))) (node (node (node (lf 1597587) (lf 864776897476165660) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 1035951071812173920) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916691) (lf 1130512369932877872) (lf 14295916691) (lf 14295916691)) (lf 3260711)) (node (node (lf 1302667) (lf 7822338313941447966760) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 1116998268757917760) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087631) (lf 6493992579054663139336) (lf 6376087631) (lf 6376087631)) (lf 3391851)) (node (node (lf 85231410240267290920763402) (lf 9150539918246993887276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 9150666050922397696102) (lf 4362592315) (lf 4362592315)) (node (lf 15906480301) (lf 8781442893991406600212) (lf 15906480301) (lf 15906480301)) (lf 94567328596012)) (node (node (lf 88253503491431971867082756) (lf 1116991671688151092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1130500273559961622) (lf 1663051) (lf 1663051)) (node (lf 206716307161176) (lf 1044957170347261988) (lf 206716307161176) (lf 206716307161176)) (lf 1035951068658057312))) (node (node (node (lf 10000375941) (lf 7084324435803647606824) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1008911876090232890) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 138004280098878) (lf 52232775721031) (lf 52232775721031)) (lf 3277113)) (node (node (lf 1812127763) (lf 981877084857778216) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1117004865827799116) (lf 12282388627) (lf 12282388627)) (node (lf 1843423) (lf 7305703361494888349704) (lf 1843423) (lf 1843423)) (lf 3375481)) (node (node (lf 121506572181645) (lf 954863188640956468) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 1974385) (lf 7453277321781414592534) (lf 1974385) (lf 1974385)) (lf 1035926879402246196)) (node (node (lf 10846892702916925472774) (lf 1116991671688314932) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679437) (lf 1130496975293464602) (lf 1679437) (lf 1679437)) (node (lf 210014640652350) (lf 8191246172719034187814) (lf 210014640652350) (lf 210014640652350)) (lf 8264898035527627112476))) (node (node (node (lf 1122313) (lf 8486313014205142695976) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 126450683002938) (lf 7449485359) (lf 7449485359)) (node (lf 6510288981) (lf 134705745281094) (lf 6510288981) (lf 6510288981)) (lf 3260747)) (node (node (lf 12147925125) (lf 8264952087519248678956) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322647) (lf 119853479051350) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029808136231) (lf 1044953869933281288) (lf 61029808136231) (lf 61029808136231)) (lf 756690508365234204)) (node (node (lf 12819095703) (lf 98963160514612) (lf 12819095703) (lf 12819095703)) (node (lf 5704884293) (lf 1130485979237498892) (lf 5704884293) (lf 5704884293)) (node (lf 2023669) (lf 7453250302382673575962) (lf 2023669) (lf 2023669)) (lf 136351656763512)) (node (node (lf 8486322024707295297670) (lf 105565330899008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1103490771363348516) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 8191264189316566958122) (lf 3293449) (lf 3293449)) (lf 7084360458003596869660)))) (node (node (node (node (lf 1138821) (lf 864776894657544220) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 12214632534) (lf 128104447385737) (lf 128104447385737)) (node (lf 16175079629) (lf 1130507971483648042) (lf 16175079629) (lf 16175079629)) (node (lf 3162395) (lf 7453376422963449479230) (lf 3162395) (lf 3162395))) (node (node (lf 112711552966797) (lf 1035920280117526568) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672337) (lf 8265096213702441074752) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853149) (lf 7453115184498247565320) (lf 14832853149) (lf 14832853149)) (lf 3440993)) (node (node (lf 1220745) (lf 94564711350316) (lf 1220745) (lf 1220745)) (node (lf 32439015923739) (lf 1035947768177016922) (lf 32439015923739) (lf 32439015923739)) (node (lf 136355549880550) (lf 1044946173620207628) (lf 136355549880550) (lf 136355549880550)) (lf 981877086803935272)) (node (node (lf 15235063971) (lf 8265096207105371308084) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1130500273425743892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991351) (lf 7969786163542802956324) (lf 991351) (lf 991351)) (lf 119855827861590))) (node (node (node (lf 872488965) (lf 8265096193911231774748) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 126456051843172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 1130522265537675312) (lf 46734814781461) (lf 46734814781461)) (lf 3195179)) (node (node (lf 1433735) (lf 954855486690852904) (lf 1433735) (lf 1433735)) (node (lf 132504104607913) (lf 8486511185782886891584) (lf 132504104607913) (lf 132504104607913)) (node (lf 123160269373646) (lf 6272640657369000624136) (lf 123160269373646) (lf 123160269373646)) (lf 3342703)) (node (node (lf 711654513434574986) (lf 94565114232876) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550622) (lf 1103463281693196296) (lf 105565935550622) (lf 105565935550622)) (node (lf 7584211047) (lf 7969903248337021779988) (lf 7584211047) (lf 7584211047)) (lf 981879286095626284)) (node (node (lf 99517413499043) (lf 1008905279289163828) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 1103490770423824406) (lf 58829979607107) (lf 58829979607107)) (node (lf 1121531563521933528) (lf 7231916401692590342182) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 136348770959460))) (node (node (node (lf 13221666949) (lf 8264916056523206393896) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 1116998268757737530) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470487) (lf 1103500669115629636) (lf 52232641470487) (lf 52232641470487)) (lf 3244351)) (node (node (lf 12013723795) (lf 8855446054063609479208) (lf 12013723795) (lf 12013723795)) (node (lf 434197) (lf 116554944135252) (lf 434197) (lf 434197)) (node (lf 6913040483) (lf 1044931879700398088) (lf 6913040483) (lf 6913040483)) (lf 3473785)) (node (node (lf 4228112411) (lf 100067638542388) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1103490769484300296) (lf 13356277955) (lf 13356277955)) (node (lf 16175194345) (lf 7453367393773962166294) (lf 16175194345) (lf 16175194345)) (lf 105565331185728)) (node (node (lf 10847144907794593103878) (lf 12214517818) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980293) (lf 1130512368456482842) (lf 13758980293) (lf 13758980293)) (node (lf 3195139) (lf 8781559997477323096102) (lf 3195139) (lf 3195139)) (lf 6641602571436743295004))) (node (node (node (lf 92368171745412) (lf 100066832891944) (lf 92368171745412) (lf 92368171745412)) (node (lf 4228243495) (lf 1008926169741606970) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 1130525565817438282) (lf 15101272277) (lf 15101272277)) (lf 3490125)) (node (node (lf 7822230220957683957892) (lf 8855247897879028072492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 1117012562409111638) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 128108608643271) (lf 7453151215494289850380) (lf 128108608643271) (lf 128108608643271)) (lf 85771235573788)) (node (node (lf 12953313437) (lf 7822284277342989189172) (lf 12953313437) (lf 12953313437)) (node (lf 117111747289283) (lf 1130496974353940492) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007219) (lf 7453340374375221149722) (lf 2007219) (lf 2007219)) (lf 119856096297018)) (node (node (lf 22542605918217) (lf 1116998272918945856) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 134705745002532) (lf 6375989319) (lf 6375989319)) (node (lf 3293453) (lf 1044953872214982698) (lf 3293453) (lf 3293453)) (lf 8264952078723155656732)))) (node (node (node (node (lf 1138823) (lf 85768618328092) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 136351656640598) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16107962574) (lf 1130514568553513002) (lf 16107962574) (lf 16107962574)) (node (lf 3293467) (lf 1044943978355015748) (lf 3293467) (lf 3293467))) (node (node (lf 918828892453707914) (lf 7527136365566029725736) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 91882494649641645491191848) (lf 8855392024062220468288) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (lf 3391845)) (node (node (lf 118757323341960) (lf 864785692227010604) (lf 118757323341960) (lf 118757323341960)) (node (lf 483357) (lf 1035951066443448416) (lf 483357) (lf 483357)) (node (lf 1117024664621465768) (lf 7453160227091591118868) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 92368305684520)) (node (node (lf 12013887651) (lf 8855392017465150701620) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 1130514567077117972) (lf 5973270597) (lf 5973270597)) (node (lf 974935) (lf 7453340379872779288612) (lf 974935) (lf 974935)) (lf 131950455947350))) (node (node (node (lf 1409392645) (lf 1080949679992782876) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 1080990366620844134) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544182333624451366932) (lf 1130534360165761072) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178801)) (node (node (lf 1695919) (lf 981877083784003624) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880040) (lf 1035933474257403968) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123160269275294) (lf 7969741112153366380552) (lf 123160269275294) (lf 123160269275294)) (lf 3457393)) (node (node (lf 981871590588432522) (lf 1008900881242652716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532543) (lf 1130488177992351752) (lf 532543) (lf 532543)) (node (lf 110620845065368920025317422) (lf 7231862349700968775702) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 100067638829108)) (node (node (lf 99517413499013) (lf 9150593965840568942644) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 1103500666028621846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056413) (lf 8191147093527231856678) (lf 2056413) (lf 2056413)) (lf 6346436651858344083484))) (node (node (node (lf 73735) (lf 819754099502645288) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 116554004594746) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215052822) (lf 134705745264708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227975)) (node (node (lf 46732801187861) (lf 8855473075661373751336) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751396) (lf 1117009263874195540) (lf 134152566751396) (lf 134152566751396)) (node (lf 15504007331) (lf 7453367386077380771848) (lf 15504007331) (lf 15504007331)) (lf 3416479)) (node (node (lf 6375858207) (lf 1116992775226589236) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1103500665089097736) (lf 13624729795) (lf 13624729795)) (node (lf 132507057856689) (lf 7969903249436533407766) (lf 132507057856689) (lf 132507057856689)) (lf 119858982346842)) (node (node (lf 127005338443943) (lf 126456051843130) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832738501) (lf 1130525562596212762) (lf 14832738501) (lf 14832738501)) (node (lf 3293443) (lf 7453277332776530870314) (lf 3293443) (lf 3293443)) (lf 7527046286976412385308))) (node (node (node (lf 614411) (lf 1008906383364194344) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1117012562409111610) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 1130525566756962392) (lf 1794139) (lf 1794139)) (lf 3473749)) (node (node (lf 1252047976952643590) (lf 954863188104085548) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8120705077) (lf 1080987063388209238) (lf 8120705077) (lf 8120705077)) (node (lf 128108608413863) (lf 7453232280287582666764) (lf 128108608413863) (lf 128108608413863)) (lf 1080949681536499740)) (node (node (lf 1581213) (lf 8486367063997741006900) (lf 1581213) (lf 1581213)) (node (lf 112163408068740) (lf 1130512367516958732) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023603) (lf 7969903251635556663322) (lf 2023603) (lf 2023603)) (lf 7114014731)) (node (node (lf 3288670245) (lf 1080976072969683020) (lf 3288670245) (lf 3288670245)) (node (lf 1695943) (lf 1130500274633703462) (lf 1695943) (lf 1695943)) (node (lf 3260687) (lf 7969876242132420296752) (lf 3260687) (lf 3260687)) (lf 8855247889082935050268))))) (node (node (node (node (node (lf 286725) (lf 100066027814940) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 116560447176788) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 1130514568285077542) (lf 16040714443) (lf 16040714443)) (node (lf 3227925) (lf 8191327243009885143088) (lf 3227925) (lf 3227925))) (node (node (lf 1155085) (lf 1116992774421282856) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 131948912394298) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 134705745477726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473751)) (node (node (lf 819742003734659206) (lf 100067101720620) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 171531867422760) (lf 136347495776342) (lf 171531867422760) (lf 171531867422760)) (node (lf 9076843046387410583718) (lf 7969786150348663422988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 810740301231980584)) (node (node (lf 1335331) (lf 918833285802065972) (lf 1335331) (lf 1335331)) (node (lf 6912860231) (lf 134705744805900) (lf 6912860231) (lf 6912860231)) (node (lf 1859763) (lf 6494001601647080685604) (lf 1859763) (lf 1859763)) (lf 1008911878707740736))) (node (node (node (lf 1335435) (lf 864776896133988380) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1080983769551077466) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1130507971886301232) (lf 6107619411) (lf 6107619411)) (node (lf 3162407) (lf 1044953874094030918) (lf 3162407) (lf 3162407))) (node (node (lf 385055) (lf 8486367057400671240232) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 1035933474257289280) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510338135) (lf 6493947543058389352456) (lf 6510338135) (lf 6510338135)) (lf 3424615)) (node (node (lf 32437673615379) (lf 9150449846254446313516) (lf 32437673615379) (lf 32437673615379)) (node (lf 434205) (lf 1117019159478976612) (lf 434205) (lf 434205)) (node (lf 1630361895557480490) (lf 6494019607249497178132) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116985075625295912)) (node (node (lf 55528357437477) (lf 1035926877187522612) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229060987322376) (lf 1130493676490096662) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 136356019617974) (lf 8191264186018032074788) (lf 136356019617974) (lf 136356019617974)) (lf 119856096428122))) (node (node (node (lf 9463472261) (lf 6641602578033813061672) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 954868679756480570) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 1130522266477199422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178809)) (node (node (lf 1204243) (lf 1080956277062549544) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 1080969471202246720) (lf 12148170915) (lf 12148170915)) (node (lf 23623114840) (lf 7453250292487068925960) (lf 23623114840) (lf 23623114840)) (lf 3473779)) (node (node (lf 86322065875085) (lf 100067638198324) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 1103475376321282056) (lf 12953567408) (lf 12953567408)) (node (lf 131957436039342) (lf 6494019608349008805910) (lf 131957436039342) (lf 131957436039342)) (lf 981883683873701940)) (node (node (lf 810742502000967812) (lf 8855473082258443518004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 981897982156300426) (lf 1130534358420930582) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986864223) (lf 7969876236634862157862) (lf 7986864223) (lf 7986864223)) (lf 7527028272577902870556))) (node (node (node (lf 1237127) (lf 810740297675210792) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 119852807929914) (lf 3288719403) (lf 3288719403)) (node (lf 6510288983) (lf 1130522267014070342) (lf 6510288983) (lf 6510288983)) (lf 3490121)) (node (node (lf 14295408787) (lf 7084360466799689891884) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 1117009263874310228) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848296484) (lf 8191264170624869285896) (lf 195719848296484) (lf 195719848296484)) (lf 3473791)) (node (node (lf 10671579287) (lf 1008905279020417076) (lf 10671579287) (lf 10671579287)) (node (lf 6778560579) (lf 138004279656456) (lf 6778560579) (lf 6778560579)) (node (lf 974931) (lf 7305658335394219212826) (lf 974931) (lf 974931)) (lf 12214919274)) (node (node (lf 8486285992611741450374) (lf 105565330784320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 1130496975964553252) (lf 121509793800333) (lf 121509793800333)) (node (lf 3211529) (lf 7453376411968333201450) (lf 3211529) (lf 3211529)) (lf 9150359765465805717532)))) (node (node (node (node (lf 548899) (lf 1035927980323160092) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 1117009268035223636) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101190349) (lf 138004279902246) (lf 15101190349) (lf 15101190349)) (node (lf 3227927) (lf 7305793463174249873470) (lf 3227927) (lf 3227927))) (node (node (lf 81000834017446539126980612) (lf 981877083783774248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 918839883811356736) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 138004683096174) (lf 15101305051) (lf 15101305051)) (lf 3318163)) (node (node (lf 1237129) (lf 954857684640153644) (lf 1237129) (lf 1237129)) (node (lf 4228341787) (lf 8855446081551400173658) (lf 4228341787) (lf 4228341787)) (node (lf 132506789404841) (lf 7969876222341210996748) (lf 132506789404841) (lf 132506789404841)) (lf 954855489308098600)) (node (node (lf 11208532131) (lf 8855355988668131672116) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1130488178797658132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007253) (lf 7453250307880231714852) (lf 2007253) (lf 2007253)) (lf 1008922873824018516))) (node (node (node (lf 1597603) (lf 9150449837458353291292) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 123157516992608) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 1103492971191943216) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 1433739) (lf 918826689671823400) (lf 1433739) (lf 1433739)) (node (lf 106114751766697) (lf 981890278594658368) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087583) (lf 7453223270889304653832) (lf 6376087583) (lf 6376087583)) (lf 3457387)) (node (node (lf 85232590831888008332066826) (lf 981879282807259180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 1117024657037197418) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1957999) (lf 7453340371076686266388) (lf 1957999) (lf 1957999)) (lf 94567060389932)) (node (node (lf 88255274414891845003001860) (lf 8265123228703135580212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50032947060803) (lf 1130507970141470742) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905775456473) (lf 1071984265669754916) (lf 136905775456473) (lf 136905775456473)) (lf 1117015861950873696))) (node (node (node (lf 11074117765) (lf 7822194198753371848744) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 105559827677242) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 1130534361105285182) (lf 52232775720983) (lf 52232775720983)) (lf 3309881)) (node (node (lf 10134659219) (lf 1008898682219397160) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8855473095452583051340) (lf 1482805) (lf 1482805)) (node (lf 1843421) (lf 7453277314084833198088) (lf 1843421) (lf 1843421)) (lf 3408249)) (node (node (lf 990878240020267148) (lf 100067638427700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 1103486371437723656) (lf 5033746499) (lf 5033746499)) (node (lf 24696987758) (lf 7969786155846221561878) (lf 24696987758) (lf 24696987758)) (lf 1116991672695062580)) (node (node (lf 88859811084653856798556166) (lf 105565330604090) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1130500273828397082) (lf 42336231399437) (lf 42336231399437)) (node (lf 210014640521278) (lf 7969903258232626429990) (lf 210014640521278) (lf 210014640521278)) (lf 756690506016423964))) (node (node (node (lf 2751602697) (lf 810740299017388072) (lf 2751602697) (lf 2751602697)) (node (lf 3154468903) (lf 7114244154) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 138004280164422) (lf 66526963769429) (lf 66526963769429)) (lf 3342667)) (node (node (lf 14295408773) (lf 810742497637990444) (lf 14295408773) (lf 14295408773)) (node (lf 855784546461073558) (lf 1035947767908483158) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 13208400242012121219142) (lf 8781623031379431981064) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 774704907143184412)) (node (node (lf 14966579351) (lf 1080962874132086836) (lf 14966579351) (lf 14966579351)) (node (lf 6778626117) (lf 1130488178260787212) (lf 6778626117) (lf 6778626117)) (node (lf 2056437) (lf 7305703371390492999706) (lf 2056437) (lf 2056437)) (lf 116557292929082)) (node (node (lf 1384489) (lf 1035933479626129472) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 1130514568150859812) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 1044946175633473578) (lf 3178765) (lf 3178765)) (lf 7527082315773431414812)))) (node (node (node (node (lf 1204357) (lf 954848888547131420) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 126456051843158) (lf 128104984289417) (lf 128104984289417)) (node (lf 15034073292) (lf 1130511270018580522) (lf 15034073292) (lf 15034073292)) (node (lf 3195163) (lf 1044946176975650878) (lf 3195163) (lf 3195163))) (node (node (lf 774704907278172292) (lf 92366090747944) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446953) (lf 954868680830386240) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305045) (lf 7453151213295266594824) (lf 15101305045) (lf 15101305045)) (lf 3490145)) (node (node (lf 1777813) (lf 94565114003500) (lf 1777813) (lf 1777813)) (node (lf 532539) (lf 8855473103149164445786) (lf 532539) (lf 532539)) (node (lf 1117024664621465768) (lf 8191327223218675843084) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 981877087072370728)) (node (node (lf 11476983971) (lf 954862083760619572) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 1130507970007253012) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147495) (lf 8191147092427720228900) (lf 8121147495) (lf 8121147495)) (lf 123154362794070))) (node (node (node (lf 1409359877) (lf 8486457122796149047324) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 131953610063972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 1130525564072607792) (lf 48933972254741) (lf 48933972254741)) (lf 3244331)) (node (node (lf 1695879) (lf 954855487093506088) (lf 1695879) (lf 1695879)) (node (lf 864788446912544936) (lf 1008911876761583680) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1008928926708908190) (lf 6494001586253917896712) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375473)) (node (node (lf 8043492070650799079562) (lf 1116987273641639980) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935485086) (lf 1130484879457419272) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129856897103) (lf 1071984264596013076) (lf 62129856897103) (lf 62129856897103)) (lf 1035922481624170540)) (node (node (lf 99517413531813) (lf 8486511179185817124916) (lf 99517413531813) (lf 99517413531813)) (node (lf 99739700883462732043010058) (lf 1130512368188047382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905574121688) (lf 7305703377987562766374) (lf 136905574121688) (lf 136905574121688)) (lf 126450951569415))) (node (node (node (lf 13221798021) (lf 8486276985408123666472) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 981896874993221690) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 1130522266879852612) (lf 52232641372183) (lf 52232641372183)) (lf 3277119)) (node (node (lf 12013756563) (lf 9150593959243499175976) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 1035944469373567060) (lf 3557072917) (lf 3557072917)) (node (lf 7181475939) (lf 8781442887394336833544) (lf 7181475939) (lf 7181475939)) (lf 3506553)) (node (node (lf 6375596059) (lf 1035927981933772852) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1130512367248523272) (lf 13624713411) (lf 13624713411)) (node (lf 132507192074417) (lf 7969876227838769135638) (lf 132507192074417) (lf 132507192074417)) (lf 112162400985164)) (node (node (lf 100616656707747) (lf 119858981978170) (lf 100616656707747) (lf 100616656707747)) (node (lf 14832738507) (lf 1103492969715548186) (lf 14832738507) (lf 14832738507)) (node (lf 3219847) (lf 8191327237512327004198) (lf 3219847) (lf 3219847)) (lf 819749700650762268))) (node (node (node (lf 106507) (lf 864791195288076328) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 119853479051322) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 138004280197194) (lf 16711885013) (lf 16711885013)) (lf 3375445)) (node (node (lf 1237015) (lf 9150395803058917769260) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 123152013983830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 131407277777095) (lf 7453160222693544607756) (lf 131407277777095) (lf 131407277777095)) (lf 954848891969896476)) (node (node (lf 1581215) (lf 864790090273521716) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 1130500272888872972) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056439) (lf 7453367395972985421850) (lf 2056439) (lf 2056439)) (lf 123154362794042)) (node (node (lf 3288670247) (lf 954875283403079756) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 138004279885860) (lf 7449731143) (lf 7449731143)) (node (lf 3162383) (lf 7453340386469849055280) (lf 3162383) (lf 3162383)) (lf 810733701544968220)))) (node (node (node (node (lf 1204359) (lf 85769020981276) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957384) (lf 1008926175513018458) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16107962572) (lf 1130522265135022122) (lf 16107962572) (lf 16107962572)) (node (lf 3178789) (lf 8191327254005001420868) (lf 3178789) (lf 3178789))) (node (node (lf 139275) (lf 7822284270745919422504) (lf 139275) (lf 139275)) (node (lf 91882494582086001678942224) (lf 9150539929242110165056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832738461) (lf 7453160220494521352200) (lf 14832738461) (lf 14832738461)) (lf 3424613)) (node (node (lf 1269787) (lf 864785693166534700) (lf 1269787) (lf 1269787)) (node (lf 532533) (lf 1117015860944076896) (lf 532533) (lf 532533)) (node (lf 136355549880488) (lf 7453178241490100633620) (lf 136355549880488) (lf 136355549880488)) (lf 1035920282332479528)) (node (node (lf 15235113123) (lf 9150539922645040398388) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 1103500665894404116) (lf 4765294601) (lf 4765294601)) (node (lf 7986798679) (lf 7305793448880598712356) (lf 7986798679) (lf 7986798679)) (lf 136348502523990))) (node (node (node (lf 2483134469) (lf 1116978477548617756) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1117019163639873638) (lf 1417261) (lf 1417261)) (node (lf 1531272257522401300) (lf 1130511271360757822) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211569)) (node (node (lf 927837191354269830) (lf 1008898681950879784) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1080969475564863656) (lf 1116998268758032448) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122610177917086) (lf 8191102041038283653128) (lf 122610177917086) (lf 122610177917086)) (lf 3482023)) (node (node (lf 1286173) (lf 9150593961442522431532) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 1103472077786349576) (lf 4362592305) (lf 4362592305)) (node (lf 132507192058063) (lf 7453223278585886048278) (lf 132507192058063) (lf 132507192058063)) (lf 98965106671668)) (node (node (lf 6641602578041397330052) (lf 1035926877187637300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113813212455107) (lf 1130522263792844822) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007277) (lf 1044931881713664038) (lf 2007277) (lf 2007277)) (lf 6641584557038233780252))) (node (node (node (lf 188423) (lf 810740295796162600) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 1008922871206674490) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 138004280148036) (lf 1777753) (lf 1777753)) (lf 3260743)) (node (node (lf 10182836931262867980292) (lf 1080956277062713384) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566751380) (lf 8265123246295321624660) (lf 134152566751380) (lf 134152566751380)) (node (lf 55531981545509) (lf 8781532959386884407304) (lf 55531981545509) (lf 55531981545509)) (lf 3359103)) (node (node (lf 1302683) (lf 864790088797077556) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 1130522262853320712) (lf 14161600707) (lf 14161600707)) (node (lf 16175177905) (lf 8191327228716233981974) (lf 16175177905) (lf 16175177905)) (lf 123157517230176)) (node (node (lf 127005875314855) (lf 12214681658) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906480325) (lf 134705744920602) (lf 15906480325) (lf 15906480325)) (node (lf 3318163) (lf 7969786166841337839658) (lf 3318163) (lf 3318163)) (lf 7822194192156302082076))) (node (node (node (lf 1155211) (lf 100066833236008) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 123152013983802) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 134705745428568) (lf 52232909840411) (lf 52232909840411)) (lf 3490133)) (node (node (lf 1252047977422446598) (lf 100067101556780) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 8120606761) (lf 1117015860944044118) (lf 8120606761) (lf 8120606761)) (node (lf 131407143297191) (lf 8191102043237306908684) (lf 131407143297191) (lf 131407143297191)) (lf 1116978478555529244)) (node (node (lf 1843357) (lf 864790091615698996) (lf 1843357) (lf 1843357)) (node (lf 116561454579844) (lf 1130514566540247052) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056419) (lf 8191264180520473935898) (lf 2056419) (lf 2056419)) (lf 9329000506)) (node (node (lf 26940786647049) (lf 1117004869988712524) (lf 26940786647049) (lf 26940786647049)) (node (lf 1827023) (lf 1130507971215212582) (lf 1827023) (lf 1827023)) (node (lf 3293455) (lf 7453376415266868084784) (lf 3293455) (lf 3293455)) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 286727) (lf 981884784794615836) (lf 286727) (lf 286727)) (node (lf 128104447402149) (lf 1035944474742407252) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972615) (lf 1103500667102363686) (lf 14966972615) (lf 14966972615)) (node (lf 3293461) (lf 1044953872617635888) (lf 3293461) (lf 3293461))) (node (node (lf 42334217805837) (lf 918826688061063208) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 136347495776314) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029609626) (lf 138004280361054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490135)) (node (node (lf 1237141) (lf 1080963977670688812) (lf 1237141) (lf 1237141)) (node (lf 171531867521064) (lf 1008926170010091610) (lf 171531867521064) (lf 171531867521064)) (node (lf 9076870068535266164902) (lf 7231979437793722482700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 100066833522728)) (node (node (lf 2617548835) (lf 8265060178308352278580) (lf 2617548835) (lf 2617548835)) (node (lf 6912925767) (lf 138004279689228) (lf 6912925767) (lf 6912925767)) (node (lf 1728691) (lf 7453232293481722200100) (lf 1728691) (lf 1728691)) (lf 105562445217856))) (node (node (node (lf 1597579) (lf 8265006121918684200988) (lf 1597579) (lf 1597579)) (node (lf 32438747488291) (lf 1117012566570106970) (lf 32438747488291) (lf 32438747488291)) (node (lf 14698586323) (lf 1130511270421233712) (lf 14698586323) (lf 14698586323)) (node (lf 3211559) (lf 1044957173836922968) (lf 3211559) (lf 3211559))) (node (node (lf 647215) (lf 864783494545932328) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 105560230510656) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510338079) (lf 7453178234893030866952) (lf 6510338079) (lf 6510338079)) (lf 3457383)) (node (node (lf 50031738740763) (lf 918828889097732140) (lf 50031738740763) (lf 50031738740763)) (node (lf 368669) (lf 136347495776356) (lf 368669) (lf 368669)) (node (lf 16175177933) (lf 7453250299084138692628) (lf 16175177933) (lf 16175177933)) (lf 810742500255236140)) (node (node (lf 55528894308389) (lf 98963160743988) (lf 55528894308389) (lf 55528894308389)) (node (lf 180325813108744) (lf 1130494776001740822) (lf 180325813108744) (lf 180325813108744)) (node (lf 2039929) (lf 1044946175230820388) (lf 2039929) (lf 2039929)) (lf 1117012563415990362))) (node (node (node (lf 11074084997) (lf 819749701456068648) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 105558888153146) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 1130525565012131902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211577)) (node (node (lf 1543675923) (lf 1116985074618384424) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1116998268758081600) (lf 12148170899) (lf 12148170899)) (node (lf 15101321433) (lf 7969759126551875895304) (lf 15101321433) (lf 15101321433)) (lf 3506547)) (node (node (lf 10537312397) (lf 864791196093382708) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 1130496974085505032) (lf 1597507) (lf 1597507)) (node (lf 1080995317645164718) (lf 7453250300183650320406) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008905281637974068)) (node (node (lf 810742502202318980) (lf 9150620987438333214772) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 981896882577490058) (lf 1130493676758532122) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449862207) (lf 7453376409769309945894) (lf 7449862207) (lf 7449862207)) (lf 7822176177757792567324))) (node (node (node (lf 1368199) (lf 8264952085320225423400) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 123151745466426) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 1103503967784779846) (lf 66526963769431) (lf 66526963769431)) (lf 3195211)) (node (node (lf 12147990677) (lf 7822230229749414133804) (lf 12147990677) (lf 12147990677)) (node (lf 105015642742935) (lf 1080980466318524500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 8781559980984648679432) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 12819095707) (lf 98962757861428) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128323) (lf 1103512759717183496) (lf 46734412128323) (lf 46734412128323)) (node (lf 811091) (lf 7453232287984164061210) (lf 811091) (lf 811091)) (lf 12214952042)) (node (node (lf 8486322021408760414342) (lf 981890284097585216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 1130500274499485732) (lf 130305886822541) (lf 130305886822541)) (node (lf 3227913) (lf 8781541985277836836906) (lf 3227913) (lf 3227913)) (lf 819754098697338908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066027978780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 119858981978198) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174932173) (lf 1130534359494672422) (lf 16174932173) (lf 16174932173)) (node (lf 3277079) (lf 7453367415764194721854) (lf 3277079) (lf 3277079))) (node (node (lf 95118293049477) (lf 1008898681950650408) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 9150503900445091135552) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853205) (lf 5534653800828964536328) (lf 14832853205) (lf 14832853205)) (lf 3375457)) (node (node (lf 1777815) (lf 94563771826220) (lf 1777815) (lf 1777815)) (node (lf 3959775259) (lf 9150593986731289870426) (lf 3959775259) (lf 3959775259)) (node (lf 136904835915945) (lf 7453376395475658784780) (lf 136904835915945) (lf 136904835915945)) (lf 92368037134376)) (node (node (lf 11476967587) (lf 9150503893848021368884) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 1130494775867523092) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007221) (lf 7969759141945038684196) (lf 2007221) (lf 2007221)) (lf 1035944471588290644))) (node (node (node (lf 7158066364012550996100) (lf 8486421093999130017820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1080987068085960800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1130514568956166192) (lf 14698569875) (lf 14698569875)) (lf 3326247)) (node (node (lf 1695883) (lf 9150503887250951602216) (lf 1695883) (lf 1695883)) (node (lf 132503030833321) (lf 981890278997311552) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376054863) (lf 8191093033839028895752) (lf 6376054863) (lf 6376054863)) (lf 3244399)) (node (node (lf 85232590957989897477251082) (lf 1008900880974135340) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 1103458883646619656) (lf 106115691372719) (lf 106115691372719)) (node (lf 62129856929895) (lf 7453367392674450538516) (lf 62129856929895) (lf 62129856929895)) (lf 981879282806915079)) (node (node (lf 95119098552483) (lf 981883681524891700) (lf 95119098552483) (lf 95119098552483)) (node (lf 58829979623499) (lf 1103489670912180246) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905708437736) (lf 7453250308979743342630) (lf 136905708437736) (lf 136905708437736)) (lf 126452897726564))) (node (node (node (lf 13221601413) (lf 774711500656181288) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 105560230330426) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 1103490773510832196) (lf 48934106488855) (lf 48934106488855)) (lf 3162431)) (node (node (lf 10403094675) (lf 8486511172588747358248) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 981901273039814740) (lf 3557187621) (lf 3557187621)) (node (lf 1843417) (lf 7969786148149640167432) (lf 1843417) (lf 1843417)) (lf 3424633)) (node (node (lf 1302559) (lf 981884786405228596) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 1130507969201946632) (lf 5570617411) (lf 5570617411)) (node (lf 202317723713584) (lf 8781442895090918227990) (lf 202317723713584) (lf 202317723713584)) (lf 12214919226)) (node (node (lf 10847144904496058220550) (lf 112162400469050) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 182524098199620) (lf 1130507970409906202) (lf 182524098199620) (lf 182524098199620)) (node (lf 3162371) (lf 8191264187117543702566) (lf 3162371) (lf 3162371)) (lf 756690506419077148))) (node (node (node (lf 9740061023700435124228) (lf 8855247895680004816936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 131948912230458) (lf 4228243499) (lf 4228243499)) (node (lf 8120901717) (lf 1130534361642156102) (lf 8120901717) (lf 8120901717)) (lf 3391821)) (node (node (lf 14295670933) (lf 8486313016404165951532) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220161190) (lf 119853881704534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 13208400242012121219110) (lf 1044957168468213768) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 810733703893778460)) (node (node (lf 14966841503) (lf 1116991671687921716) (lf 14966841503) (lf 14966841503)) (node (lf 6778691653) (lf 1130493675819008012) (lf 6778691653) (lf 6778691653)) (node (lf 2007267) (lf 7453277323980437848090) (lf 2007267) (lf 2007267)) (lf 9060401210)) (node (node (lf 26940786663461) (lf 105565330948160) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 1103500666968145956) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 8781559999676346351658) (lf 3195149) (lf 3195149)) (lf 7822230220953321111580)))) (node (node (node (node (lf 1335429) (lf 85767678803996) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 12214681686) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16107815116) (lf 1130512369530224682) (lf 16107815116) (lf 16107815116)) (node (lf 3244315) (lf 8191327250706466537534) (lf 3244315) (lf 3244315))) (node (node (lf 918820095354028164) (lf 1080956277062320168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446929) (lf 8486457142587358347328) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101305037) (lf 6272568599774962565128) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 14563844233) (lf 1116987273641410604) (lf 14563844233) (lf 14563844233)) (node (lf 483381) (lf 1080983764853407834) (lf 483381) (lf 483381)) (node (lf 131957033582760) (lf 1044953870201716748) (lf 131957033582760) (lf 131957033582760)) (lf 1008898684568207400)) (node (node (lf 12013854883) (lf 8486457135990288580660) (lf 12013854883) (lf 12013854883)) (node (lf 126457663250566) (lf 1103489670777962516) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121147479) (lf 1044931881579446308) (lf 8121147479) (lf 8121147479)) (lf 126452897726550))) (node (node (node (lf 2483101701) (lf 8855392004271011168284) (lf 2483101701) (lf 2483101701)) (node (lf 95669055742090) (lf 136351656640612) (lf 95669055742090) (lf 95669055742090)) (node (lf 1531272257522516036) (lf 134705745100848) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260715)) (node (node (lf 1433759) (lf 8855392010868080934952) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328744) (lf 8855446067257749012544) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123160269373598) (lf 7231871349203642138632) (lf 123160269373598) (lf 123160269373598)) (lf 3408241)) (node (node (lf 981871590655615114) (lf 8486484153190006341676) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015575691422) (lf 1103464381204840456) (lf 105015575691422) (lf 105015575691422)) (node (lf 7449960551) (lf 6493947550754970746902) (lf 7449960551) (lf 7449960551)) (lf 94567328989228)) (node (node (lf 95119098552453) (lf 1008905279691817012) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291179273090748661770) (lf 1103492969447112726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056411) (lf 7453277330577507614758) (lf 2056411) (lf 2056411)) (lf 1117019160485757030))) (node (node (node (lf 7231862348606289805445) (lf 774711501998358568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 1035940071326974010) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 1103503967650562116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 1035920280117870632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 116555346788436) (lf 3557072917) (lf 3557072917)) (node (lf 7181492323) (lf 7231979435594699227144) (lf 7181492323) (lf 7181492323)) (lf 3187075)) (node (node (lf 4228112407) (lf 100067638591540) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1103492968507588616) (lf 14161584323) (lf 14161584323)) (node (lf 16175194289) (lf 7453376400973216923670) (lf 16175194289) (lf 16175194289)) (lf 116560447463508)) (node (node (lf 127004935774371) (lf 123157516910650) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980237) (lf 1130514567479771162) (lf 13758980237) (lf 13758980237)) (node (lf 3227907) (lf 1044953871946547238) (lf 3227907) (lf 3227907)) (lf 774704901707366428))) (node (node (node (lf 221195) (lf 954863187835650088) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1035947767908483130) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 1130534361910591562) (lf 16711950553) (lf 16711950553)) (lf 3391829)) (node (node (lf 1252017190627065862) (lf 100067101327404) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653868811560468630) (lf 1035951066443415638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407277777063) (lf 7453178237092054122508) (lf 131407277777063) (lf 131407277777063)) (lf 85770967367708)) (node (node (lf 1843359) (lf 8265006135112823734324) (lf 1843359) (lf 1843359)) (node (lf 116561924366530) (lf 1130507969470382092) (lf 116561924366530) (lf 116561924366530)) (node (lf 2023651) (lf 7969876230037792391194) (lf 2023651) (lf 2023651)) (lf 9328951354)) (node (node (lf 26940786663433) (lf 112162400550988) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1130534359360454692) (lf 7449862223) (lf 7449862223)) (node (lf 3211535) (lf 7305793455477668479024) (lf 3211535) (lf 3211535)) (lf 8486313007608072929308)))) (node (node (node (node (lf 1335431) (lf 1080949679992553500) (lf 1335431) (lf 1335431)) (node (lf 1044931881915941000) (lf 119858982060122) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1728595) (lf 1130525563669954602) (lf 1728595) (lf 1728595)) (node (lf 3195173) (lf 1044953873959813188) (lf 3195173) (lf 3195173))) (node (node (lf 253969) (lf 864783493203755048) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 981890277923536960) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (lf 3457381)) (node (node (lf 32437673631771) (lf 8486367059599694495788) (lf 32437673631771) (lf 32437673631771)) (node (lf 532525) (lf 1035951066711900256) (lf 532525) (lf 532525)) (node (lf 61030076604459) (lf 7453223277486374420500) (lf 61030076604459) (lf 61030076604459)) (lf 1035920280117379083)) (node (node (lf 8338730055520019054755) (lf 981883680853770292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973270537) (lf 1130525562193559572) (lf 5973270537) (lf 5973270537)) (node (lf 16712130791) (lf 7453367401470543560740) (lf 16712130791) (lf 16712130791)) (lf 1035947770123173978))) (node (node (node (lf 4630618117) (lf 1080949679992897564) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 131953610063978) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 1130512370872401982) (lf 121510330671253) (lf 121510330671253)) (lf 3244337)) (node (node (lf 1140957193) (lf 92365688324136) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1035933474525855808) (lf 1466419) (lf 1466419)) (node (lf 193520556818520) (lf 1044926382142177288) (lf 193520556818520) (lf 193520556818520)) (lf 3506545)) (node (node (lf 15944730714125) (lf 1116987273641754668) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 1130493675550572552) (lf 4362592305) (lf 4362592305)) (node (lf 132507192058031) (lf 7305658333195195957270) (lf 132507192058031) (lf 132507192058031)) (lf 98965375107124)) (node (node (lf 810742502202319010) (lf 98963160858676) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 120410282221763) (lf 1130525562327777302) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007261) (lf 7231979452087373643814) (lf 2007261) (lf 2007261)) (lf 819747501627473948))) (node (node (node (lf 319495) (lf 7084360464600666636328) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 116554944118842) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 1130534361507938372) (lf 53332287348821) (lf 53332287348821)) (lf 3408201)) (node (node (lf 10182981046450943836164) (lf 1116985074618548264) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098977826827436180) (lf 8486511196778003169364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 195719848542276) (lf 7453376393276635529224) (lf 195719848542276) (lf 195719848542276)) (lf 3383707)) (node (node (lf 1302679) (lf 918833285130829876) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 1103503963624030216) (lf 15235342531) (lf 15235342531)) (node (lf 16175145137) (lf 1044953870872805398) (lf 16175145137) (lf 16175145137)) (lf 12214952036)) (node (node (lf 127005875298467) (lf 136351656640570) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758931085) (lf 138004279803930) (lf 13758931085) (lf 13758931085)) (node (lf 3482023) (lf 7231979454286396899370) (lf 3482023) (lf 3482023)) (lf 8264916049926136627228))) (node (node (node (lf 1269899) (lf 1035927981128466472) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 7114358842) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275530) (lf 138004280311896) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359063)) (node (node (lf 10256777031044682629126) (lf 981884785868357676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705065) (lf 136347495727190) (lf 8120705065) (lf 8120705065)) (node (lf 9076870068535266394310) (lf 7453250294686092181516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 774711497837576199)) (node (node (lf 15101075613) (lf 8855301945472603127860) (lf 15101075613) (lf 15101075613)) (node (lf 954875284410613892) (lf 1103500665357533196) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056403) (lf 1044946174559731738) (lf 2056403) (lf 2056403)) (lf 136348502523962)) (node (node (lf 2751766537) (lf 116560447062100) (lf 2751766537) (lf 2751766537)) (node (lf 1958095) (lf 1130511269750145062) (lf 1958095) (lf 1958095)) (node (lf 3326223) (lf 7969885249331675054128) (lf 3326223) (lf 3326223)) (lf 100066027585564))))) (node (node (node (node (node (lf 286739) (lf 1008906382558887964) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 116560447225940) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 1130525563401519142) (lf 16040714439) (lf 16040714439)) (node (lf 3162391) (lf 1044957171152568368) (lf 3162391) (lf 3162391))) (node (node (lf 80999653353768227677749252) (lf 954855485616898088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 7822338327135587500096) (lf 16040452263) (lf 16040452263)) (node (lf 9224362949183415074970) (lf 1130534363252768862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391835)) (node (node (lf 10134659209) (lf 1116992774689718316) (lf 10134659209) (lf 10134659209)) (node (lf 1405189058732654632) (lf 8486511200076538052698) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 9076870067985174806694) (lf 7453340366678639755276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 864783496760524840)) (node (node (lf 2885984291) (lf 918833286741590068) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 1130534357749841932) (lf 56630151012419) (lf 56630151012419)) (node (lf 9224480056518695862450) (lf 8191102056431446442020) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105562445267008))) (node (node (node (lf 1335443) (lf 864776897073512476) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 123157516943456) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 1103490772168654896) (lf 14295916739) (lf 14295916739)) (node (lf 3227943) (lf 1071984269562069086) (lf 3227943) (lf 3227943))) (node (node (lf 81605370723245044590002182) (lf 8855301938875533361192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783081) (lf 1080969471202082880) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087639) (lf 6125057697579801018376) (lf 6376087639) (lf 6376087639)) (lf 3359083)) (node (node (lf 50031738707987) (lf 954857684774584364) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 1117019159479009382) (lf 1564735) (lf 1564735)) (node (lf 16175177901) (lf 7453277320681902964756) (lf 16175177901) (lf 16175177901)) (lf 94561892663303)) (node (node (lf 55528894341157) (lf 1080962874132316212) (lf 55528894341157) (lf 55528894341157)) (node (lf 180325813092360) (lf 1130496975025029142) (lf 180325813092360) (lf 180325813092360)) (node (lf 8121147481) (lf 1044953871812329508) (lf 8121147481) (lf 8121147481)) (lf 123154362826848))) (node (node (node (lf 13221568645) (lf 774711498777133096) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 981890277923356730) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 134705745215550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227961)) (node (node (lf 1812111379) (lf 8486484150990983086120) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 9150539935839179931724) (lf 12282388643) (lf 12282388643)) (node (lf 15101321433) (lf 7231916385199915925512) (lf 15101321433) (lf 15101321433)) (lf 3252619)) (node (node (lf 14832345229) (lf 918834391621926964) (lf 14832345229) (lf 14832345229)) (node (lf 4765294659) (lf 1103478674856214536) (lf 4765294659) (lf 4765294659)) (node (lf 131407076245678) (lf 7305703369191469744150) (lf 131407076245678) (lf 131407076245678)) (lf 98965375451188)) (node (node (lf 1368103) (lf 1080962874132480052) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1130494776270176282) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 210014640652382) (lf 7969885243834116915238) (lf 210014640652382) (lf 210014640652382)) (lf 756690505076899868))) (node (node (node (lf 1630343) (lf 810740298614734888) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 6711590970) (lf 4228259887) (lf 4228259887)) (node (lf 8120901719) (lf 1130525565549002822) (lf 8120901719) (lf 8120901719)) (lf 3244363)) (node (node (lf 14295474325) (lf 810742496698466348) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322663) (lf 1117009263874359380) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029808365639) (lf 8191327221019652587528) (lf 61029808365639) (lf 61029808365639)) (lf 123154362793995)) (node (node (lf 14966579355) (lf 1035926877187293236) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1130534357481406472) (lf 55531042021443) (lf 55531042021443)) (node (lf 1666396739890462770) (lf 8191102050933888303130) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131953610285168)) (node (node (lf 8486322024707362447494) (lf 1008911881861857344) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854107422429315212) (lf 1130507971080994852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3260681) (lf 7969903260431649685546) (lf 3260681) (lf 3260681)) (lf 810733698726395932)))) (node (node (node (node (lf 1106053) (lf 1116992773615976476) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 123157516910678) (lf 128104984289445) (lf 128104984289445)) (node (lf 16175079631) (lf 1130500274902138922) (lf 16175079631) (lf 16175079631)) (node (lf 3293463) (lf 7969876249829001691198) (lf 3293463) (lf 3293463))) (node (node (lf 112711552835717) (lf 92365688094760) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446957) (lf 954868679890862144) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853197) (lf 5682227753418909384712) (lf 14832853197) (lf 14832853197)) (lf 3408225)) (node (node (lf 14563860617) (lf 981879282807029804) (lf 14563860617) (lf 14563860617)) (node (lf 34638576050203) (lf 119853881786458) (lf 34638576050203) (lf 34638576050203)) (node (lf 136905372803241) (lf 7969903243938975268876) (lf 136905372803241) (lf 136905372803241)) (lf 92368305569832)) (node (node (lf 12013838499) (lf 954862082821095476) (lf 12013838499) (lf 12013838499)) (node (lf 113263053914246) (lf 1130496974890811412) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023543) (lf 7453277329477995986980) (lf 2023543) (lf 2023543)) (lf 1117009264881107028))) (node (node (node (lf 1089541) (lf 954848888681562140) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1117015865104990304) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 1103500667773452336) (lf 1744981) (lf 1744981)) (lf 3162411)) (node (node (lf 1302663) (lf 8265096200508301541416) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 1008911876358930496) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376054815) (lf 1044925282630533128) (lf 6376054815) (lf 6376054815)) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 1035922479141011500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 1130480481410842632) (lf 105565935550638) (lf 105565935550638)) (node (lf 7584211051) (lf 7453376399873705295892) (lf 7584211051) (lf 7584211051)) (lf 981879285827190828)) (node (node (lf 99517145063587) (lf 981883681927544884) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979639883) (lf 1130511268676403222) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905708437720) (lf 8191120071929467584550) (lf 136905708437720) (lf 136905708437720)) (lf 136348502524004))) (node (node (node (lf 11074183301) (lf 8043555127638289121320) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1080969471201902650) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 1130512371275055172) (lf 52232641470535) (lf 52232641470535)) (lf 3211583)) (node (node (lf 10403111059) (lf 1008898682622050344) (lf 10403111059) (lf 10403111059)) (node (lf 434213) (lf 1008922871206690900) (lf 434213) (lf 434213)) (node (lf 1859683) (lf 8191147077034557440008) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 2080595991) (lf 1008906384169500724) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 1103489669972656136) (lf 6644359235) (lf 6644359235)) (node (lf 24696987696) (lf 7453340372176197894166) (lf 24696987696) (lf 24696987696)) (lf 12214951994)) (node (node (lf 10847144907794660253702) (lf 116560447045690) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 182524098150412) (lf 1130511268944838682) (lf 182524098150412) (lf 182524098150412)) (node (lf 3187075) (lf 1044946175365038118) (lf 3187075) (lf 3187075)) (lf 8855193845887406506012))) (node (node (node (lf 11342520453) (lf 9150395800859894513704) (lf 11342520453) (lf 11342520453)) (node (lf 7449468971) (lf 136347495612474) (lf 7449468971) (lf 7449468971)) (node (lf 8120967257) (lf 1103503968053215306) (lf 8120967257) (lf 8120967257)) (lf 3457357)) (node (node (lf 117108525670533) (lf 810742498040643628) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161174) (lf 1080983764853276758) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13208400238163494748198) (lf 1071984263790706696) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 100066028216348)) (node (node (lf 1302685) (lf 7527136372163099492404) (lf 1302685) (lf 1302685)) (node (lf 55531042086981) (lf 1130494775330652172) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007251) (lf 8191147086930162090010) (lf 2007251) (lf 2007251)) (lf 119855827861562)) (node (node (lf 2751782949) (lf 1080969475899916352) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 1130525563267301412) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 8191327239711350259754) (lf 3244301) (lf 3244301)) (lf 810733700605444124)))) (node (node (node (node (lf 1597573) (lf 1008892084880883740) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 131953610063958) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429406412) (lf 1103492970789290026) (lf 131956429406412) (lf 131956429406412)) (node (lf 3277083) (lf 1044953873557159998) (lf 3277083) (lf 3277083))) (node (node (lf 918828891447050372) (lf 1116985074618155048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91880723694654925561987088) (lf 954868681233039424) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832804045) (lf 6493929528659879837704) (lf 14832804045) (lf 14832804045)) (lf 3375461)) (node (node (lf 1777801) (lf 7822284272944942678060) (lf 1777801) (lf 1777801)) (node (lf 483373) (lf 1117012562409242714) (lf 483373) (lf 483373)) (node (lf 136355080093864) (lf 7305586274501646270484) (lf 136355080093864) (lf 136355080093864)) (lf 92368037249064)) (node (node (lf 15235080355) (lf 954862084163272756) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 1103492969312894996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974951) (lf 7231979450987862016036) (lf 974951) (lf 974951)) (lf 126450683002891))) (node (node (node (lf 4630585349) (lf 1008892084881113116) (lf 4630585349) (lf 4630585349)) (node (lf 94569476931722) (lf 126456051875942) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522515988) (lf 138004279984176) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3309867)) (node (node (lf 1695903) (lf 9150539916047970631720) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880044) (lf 9150593972437638709312) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008928926708908190) (lf 7453232278088559411208) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3441009)) (node (node (lf 981870491076804746) (lf 981879283881033772) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 1130485978969063432) (lf 1581121) (lf 1581121)) (node (lf 7449960527) (lf 7453178242589612261398) (lf 7449960527) (lf 7449960527)) (lf 1116987274648551468)) (node (node (lf 99517145063557) (lf 8855446060660679245876) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291233317385855918090) (lf 1130514567211335702) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056429) (lf 7969786164642314584102) (lf 2056429) (lf 2056429)) (lf 131948912394247))) (node (node (node (lf 1105927) (lf 9150359772062875484200) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1117004865827602490) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 1130525565414785092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211591)) (node (node (lf 1220629) (lf 1116985074618499112) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 1080980466318360660) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504007363) (lf 7453340364479616499720) (lf 15504007363) (lf 15504007363)) (lf 3219847)) (node (node (lf 6375596055) (lf 1080963978207559732) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1130514566271811592) (lf 15235326147) (lf 15235326147)) (node (lf 16175177961) (lf 8191246163922941165590) (lf 16175177961) (lf 16175177961)) (lf 12214919254)) (node (node (lf 100617059377319) (lf 12214632506) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886871749) (lf 1130522264061280282) (lf 130305886871749) (lf 130305886871749)) (node (lf 3252619) (lf 1044957170481479718) (lf 3252619) (lf 3252619)) (lf 7084324429206577840156))) (node (node (node (lf 352267) (lf 100066833121320) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 119853881704506) (lf 11879702699) (lf 11879702699)) (node (lf 136354476007636) (lf 1103503968992739416) (lf 136354476007636) (lf 136354476007636)) (lf 3424597)) (node (node (lf 10256777031044682629126) (lf 864791195556511788) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362510377) (lf 123152416637014) (lf 4362510377) (lf 4362510377)) (node (lf 135805324288199) (lf 7969732107153134878732) (lf 135805324288199) (lf 135805324288199)) (lf 1008892087498440732)) (node (node (lf 15101075615) (lf 864790091213045812) (lf 15101075615) (lf 15101075615)) (node (lf 954875284410613892) (lf 1103490769752735756) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023635) (lf 7453376403172240179226) (lf 2023635) (lf 2023635)) (lf 7114014727)) (node (node (lf 2751782921) (lf 112162400665676) (lf 2751782921) (lf 2751782921)) (node (lf 1695947) (lf 1130496976098770982) (lf 1695947) (lf 1695947)) (node (lf 3244303) (lf 7453367408067613327408) (lf 3244303) (lf 3244303)) (lf 810733701947621404)))) (node (node (node (node (lf 1597575) (lf 1116978477548388380) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1035947773277290586) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 138004279935018) (lf 5839167571) (lf 5839167571)) (node (lf 3227941) (lf 1071984267817238596) (lf 3227941) (lf 3227941))) (node (node (lf 385041) (lf 8265006128515753967656) (lf 385041) (lf 385041)) (node (lf 91882494649641645491159056) (lf 1008911876090413120) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332690034775) (lf 6125012661583527231496) (lf 53332690034775) (lf 53332690034775)) (lf 3506533)) (node (node (lf 50029725442067) (lf 864785693569187884) (lf 50029725442067) (lf 50029725442067)) (node (lf 532509) (lf 9150621011627589025888) (lf 532509) (lf 532509)) (node (lf 58830516477995) (lf 7453232284685629177876) (lf 58830516477995) (lf 58830516477995)) (lf 92368037298216)) (node (node (lf 1351717) (lf 1008905279020646452) (lf 1351717) (lf 1351717)) (node (lf 5973254153) (lf 1130534358286712852) (lf 5973254153) (lf 5973254153)) (node (lf 16712130743) (lf 8191237164420267802660) (lf 16712130743) (lf 16712130743)) (lf 1035947770391609434))) (node (node (node (lf 2483200005) (lf 1116978477548732444) (lf 2483200005) (lf 2483200005)) (node (lf 3288703019) (lf 136351656640618) (lf 3288703019) (lf 3288703019)) (node (lf 9003002018649834406084) (lf 1103492972131467326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260721)) (node (node (lf 3288473613) (lf 1035920280117755944) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 8855473088855513284672) (lf 3959857203) (lf 3959857203)) (node (lf 193520556818520) (lf 8781397851398063046664) (lf 193520556818520) (lf 193520556818520)) (lf 3359091)) (node (node (lf 10537361557) (lf 9150620983040286703660) (lf 10537361557) (lf 10537361557)) (node (lf 532529) (lf 1103473177297993736) (lf 532529) (lf 532529)) (node (lf 131957436235982) (lf 7453232285785140805654) (lf 131957436235982) (lf 131957436235982)) (lf 864790093830291508)) (node (node (lf 774711505958748292) (lf 1116991671688265780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8043708269824413548682) (lf 134705744887830) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941725) (lf 7453340380972290916390) (lf 1941725) (lf 1941725)) (lf 756690503197851676))) (node (node (node (lf 581639) (lf 7527082322370501181480) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 1080980466318344250) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401685) (lf 1130514570432561222) (lf 5973401685) (lf 5973401685)) (lf 3424585)) (node (node (lf 10182981059645083369476) (lf 819754099771080748) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134152566636692) (lf 1008922871877861460) (lf 134152566636692) (lf 134152566636692)) (node (lf 195719848542244) (lf 8191246156226359771144) (lf 195719848542244) (lf 195719848542244)) (lf 3408255)) (node (node (lf 1564831) (lf 954862082686664756) (lf 1564831) (lf 1564831)) (node (lf 8338874188302428700867) (lf 1130525561388253192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1085498367919587504) (lf 7453223280784909303834) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 126456052113510)) (node (node (lf 127005875364007) (lf 918839889314283584) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832738445) (lf 1130534358689366042) (lf 14832738445) (lf 14832738445)) (node (lf 3383707) (lf 7453340383171314171946) (lf 3383707) (lf 3383707)) (lf 774704904525938716))) (node (node (node (lf 1400971) (lf 100066833285160) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 136347495727162) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 1103512765085892696) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408215)) (node (node (lf 12282159251) (lf 100067101671468) (lf 12282159251) (lf 12282159251)) (node (lf 171528109326376) (lf 126450951569494) (lf 171528109326376) (lf 171528109326376)) (node (lf 9076870068535266394278) (lf 7969759128750899150860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 774711497837576203)) (node (node (lf 1843393) (lf 9150449850652492824628) (lf 1843393) (lf 1843393)) (node (lf 116561924366468) (lf 1130522263121756172) (lf 116561924366468) (lf 116561924366468)) (node (lf 2056371) (lf 8191327230915257237530) (lf 2056371) (lf 2056371)) (lf 136348770959418)) (node (node (lf 3288670217) (lf 981901279213862996) (lf 3288670217) (lf 3288670217)) (node (lf 13893198023) (lf 1130512369261789222) (lf 13893198023) (lf 13893198023)) (node (lf 3178773) (lf 8191264192615101841456) (lf 3178773) (lf 3178773)) (lf 864791194482769948))))))
set_option maxRecDepth 524288 in
private def p29990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c78e8f1716ce0164113824f1872093461082631e3e173c30386231daa30341728bc31d5e3c860a780f49e3f3c747868227049e30e478b8b67018209346108263047615fc2b985e10c723c6414b83371db105060a08efc9e3b3c34113824f18723c5c5b380c100b20934610826304760cbc19a8337050a30340ff81891e213c6e019806c9e330164082806d00662e7a78bc5b51e2e0cbc19a80b9021605e408b817f1786320425b8c870896200a78bcf150afe15cc08582f09e2b3c3402580611e27080c0384f11852e39b40e44f0f8daa188a786c2271e173c047834f098dae184a783c5b704b6097c782c07f050219a60c68238844f3b446108f011872089c1208b8700f608f45fa804b012605045ef813b0cd13b6e76081c48cd3089c7688c211e0230e41208b8700f608f45fa804b0126025c33483d518ea11ec643815f0b6a12ec76d84b08cd330e41208b870cd20f5463a4f038dae17d2334cc3904822e1c0a28b9f018e01dc1e485b51c8e0f746438c5d1d82054c3344f0182be09ec1a083328cd30d2409583b30c2e1abc3344edf9dbe17ea77fc04300e13bf62da8efb80fa04d275ec57f0ae6018c03282f11d793be62e785e100d93bde0b28eac9deb03d40e48eef8c1a1abc3144ecb818224b607a806d0e5f181c396c6d50bc108a636b8600844f1cb411381eb045206f45fa81f9068230e2114c15f044e07ac2bf85730ad60b6416d804f037e062c1148c0d066a0bc40fb810716cd1cb60af83330453089c142827b181a07cc61c42279d963b4461080770b6a24b43968937121e08a4113815f0e5e0ccc05c828504f6303461c81c90c4e175c2fb8eef0b6a1cb425d8c871d823bd40534eef82be3bdc397c3371da230842da892d121e24dc113872d1d9601dc3978eef04f630e47238c871d823bd47644eef8e5e3b447778c2092570f241d948fd8412322a397cbc311fa16d4496872f0e62391c64380bb07f231b4229892a91fb16d4496832d11f924b6768892d18413bde199828506620cba778c6dd0d7d3b4603f8ed0925b16d449681c49ddf0cdc19a82e5181a01740c4826b0392188c2e78639068230e477b8296925b01dc7788337125a057c7658ec11dde0cd41728c0d00ba062413581c90c4e175c2fb80a706823bde61c8ef58182042c5b34eef9d8216d405580b904c20a1413d80cf181a30e45ef805d1d9211ec7774ef387aa0f0a778c92d02be3b2c2da832f06660b9405580b904c209ec1408c0d019e30e4610805d031207245ef80770c4e175c2fb8eed190e3b0423d80a71ddf31d405f83c307aa2e1a776c5b509753bae2cb8e7a9d5f030c0648eae925b24b4774cc871dcf16d47234ee580b603d2496cbc300b6057c76585b50afe15ac253892d08f62f7c03e81391da2004c01380c3019a30845cf80fd05b6181c0e185cf17ea186c0c38ee385a600fc0d44ee18c1e062476fc1c91dbb176c315492d8942129c0af85b518ea02047688c21125a24341868bdf026a04e401483c71db702e40be83329db30ccc14282f08d531b643544ed78c56029c2ed85fa819f16d40674ed1850208d2766c17b096d07167238c86837b06f400a81c49d97053476883331d9a02b476583fb190d3b560c481c89d9b05342da8ecd17be054c7674ecd829a16d403e8ecd1da73b2c25b8c869da305342da80ab01723b2c767c4bb190d3b362da817d02693b2e2da815702a62f0c5ef80cf819e04e2764c2971d8f029c31c8ec58daa17ca761c04901253b062da83f107da3afe63683ff18e93af605780b106693aee2da884f094e213275cc0651d6f0a1475ac18b03c11ae603282850316078a2eec5dd0d713ace2c885c91c7338e42d44eb1808e3922757cbdf1d5b16d4755c07d02713aa620284ba866315fc2b982f0865f0cc405a832e9d4f0a242a380b706653a962db832d0562157c751c3fd0a8d065e2378e78832b06540cb85869d4311cc7424e9f8b16170274ec5930b513a6e2c885ca9d330394749c58d1d253a5e2cc85df8b96130636d85df0d1a130274ac59b070a1152749c2c105b53a460b68e8b06653a3e2cf8e849d1b16442d4418f831e00b2745c0b909713a2625e86750db21a3a743c48f0b813a162c485ae8cef1b3c33b4e8387f602ea740c5890a1216742d64e7f88aa19ce339867d8dba19f273ec2a9017539ee2e3854b0db61b743594e798b5212f436686cf0d2139de22f8e75883e10d2739c07f031a0a0411943ff81020ffc1ac83c69ce3163416c4e6f853639b63118e6b8daa18e2326c6d50c9939a6033838e8cb7196c733c6af0c19064605680b30059063e0c781910b0d399603383ff071d398e20480ba896705842594e618b3a16c272fc4791c8e393a72ec0af0301396e29485c08b6716242d94e598992395e1fd84189cab018410680709ca7018410880709ca303840d8802c8a8b09f42a244cb89961702727cb5708f62d7a1dfc08106a60efa726c3f9096b019c1a88390896312d405b84b09c970fe420c4e4980c201c2723c1611c8b13241fd84b69c8701841fc8390877f0f441fb83be9c830fe41c74e3f8936170271ec6cb0d331b6434c4e3b892a170271cc6c91c6f1b7436d4e35884e10a40164e33832609fc0f44e31893e108c23e4e2988c638a2717c46708de2a7a716c46708de283a715caa908c62ada714c3850741) (q (ReplayFast.packedGroup 6 0x3bf409f83f70276021c0018039045a14745cc4f31829a3cc45b44931844e3d4413780770e6207ac1dd8f071da20a1403285b502be0ccc19a833705ca076c79b8f6516d224c411e8b6d04062cbc7af83f51c8e2e02498cb690b6a1ccc7238b8101760fdc1fc8b7b16f2147422989309ecb0cdc120800507d202ec399c7350a6a1cca79bc5b516e6391c5d4826f00ee07ac61983f51e5e2d241018f3717ca3ab477e813f01863ccc5c84f2f80b600c405e8f2e9e6f07ac10181111e6d001603b8241017e00127b1c3ff18cd3d4639883bb1e0e3b441138c0f16e23d4405f807304d207ac142815f1ec60ccc19a833705ca2e9c0028f5f048a2d141018be29ea30eec7838ed1050a0534199833505ca3d92398c3bb1e0e3b4414282270e62303c5b8826900e602fc0af8333066a0b945d38f551ec63d447b2cf571e753d4602d8f509ec716d41fa8e4718393d5606180c91dee2f225c2cbd107fe2f52398cf55044e09bc03b83bb1e0e3b44142806502be0ccc19a82e50e622da45c2823d16da16d47238b8107ea055c7af8b2f1ec301147244f5f80b603040ff80a70be617dc2e785d70bc2182c7aec06d000203d25c2cf5d03fe2e145974f5d8e02215405d851d07ee2dea5c2c1f9170a2db47adc0451ca50a7614e80a69e63053c7ab8b6a8e630cdc137807700ca16d412080bf0e623d6c380884f1e6212ac7418bbc9eb701947a181f917463d2602280709e63215437e85371d911cc6120807700ca3cc405f824104de01dc2da8f4901761cc4394812102f21baa7a4c0c9029e016c1f48f509e6302fc0328f571eb607fc7988b39178a01147a44f5b866e1c0442a8537000a3a0c79c4f55844e0eec142806516e6057c199833505ca3b9c7aa4f5981923d427aacba904de01dc61983f51eaa2f2c7abc1791df93d560ab805b01923d5c3058f550bae04f42fb8b91014e02f40888b489eaf055c7724f558c12174c309812b08f630b40408f5387ee02ea1ddc15f07753d467a380a695871b1c3054abf958614d455f4f4f80ca01c27a5c60b0d8e17da7a3c5f91e4f399c07a4ecb83fe2d8a1ddc2850776062c025807b1e3201941138333066a02ec19b82e507d20504765823b1e463c9c0f581e31e8e3d247a58c0f175209bc02d80c900e22d2407a860b0bae17dc03580a69e9715ec2b98f4b1e9b0fe427e4f4b83d6019427c80711e8607fc2da8b53168a0fdc1fd8e5f16ae2d7c28e845315d90a762fd829d0bb7176c3204f4983d62f2c0ff807116713d1e0f58f3d00e23d0c0a78f4583fe2ce27a1c1ff166d3c9e2da8f271e83391c79c4f3f840a2f7279ccf3917b2055c5d04f39829e054c5de4f279e4e2f2c5d480c91e72081461b4f3980b6062c07a86070b9e190c17f82cb03813c9e79183e9031601942bd8573000a03047938b450406394c1fc84fd03c53c9e0608f27040608145b14f27818201942da807116720fdc72f8b570a3a2322002c2690b6a0a5c7648639000a016c02f85cf174e2ecc31783ff045a14745db4f2380ea01dc5e44ecb8316012c2bf856b1d860b6c0e143bb850a01ec78c8065044e16dc2bf856b04b23c8c0af8333066a0cdc17282d9017605047938ec31d960eec79f82d30afe15f406a8b9117122e2c134814f1e713cfe42188ef03b614d44764f3980ea0fa402d80c91d920304799807b0afa15ec599804307ee0fe404b819107ba0d7a1ddcbc51e720eea765cecb1e723cec11e8f3d9796053c5d44f3b9792053c5d34f399746053c5e24ecb8b6e096476183371e6e3b2c5e283bb80ea0eea79bcbcb17ca2ea45c880c91e653b0e03d81451d853cce02d82d305fe03d479586429d9701ec11e8bc9174e016c0648179012600bc0218ecb16890eee1f485b704b201ec2bf857d17ca2e8c5e28be300b60324799809701260f240a280d503220d141dd80f517d6182428e85d31e6b19941da4f3380b600bc0218ecb16793cae36a86069e4f3cac0218f269e6307e45e54f2f80da3b160538ec50bc13cb622980fc9e5716dc142807b1e3209641998f2982f2024a793cf2717ca07fc59e4f2783f207f45a44f23802a16dc142807b1e3209640498f23016e3c960bc83329e4701ec14280651e3f057c05d4f1d844614d44484f0d90aa14d44294ed382be0cd2113c5b7044e3c3403d8ed31d5e0a1478082591e33064c11c4eaf9da62fd460681ef1da62fd4606818500ba089c11d85b71d5e0274051814d1e0230e412c828106663c5e19b8f109d5f3abc7808c389d5f3b4c5fa8c0d030a3c3403d82270b6e0a2c1328259050208e40138ef717be01d478b8f1501822d9c0af8eae9e2f0a04786807b047200741f48ec1017605b46434f1584ca3bd602e8edf9dbe029a769c15f1e1a089c1278c39049a3084131807704763c5c09d8efd17be3c747698285066a0ccc172833717863c5402d814f16ce030476d4ed39e1a089c1278c391dea2d9c060824d184230340c4805d1e3a098c03b807b047616d478c832f066a0cdc0bf80b91da63b6a78ccc0d00ba15fc2b982f103923c64396c72d0c453b6e2da8edb1d913bd67868227049a308460681891e3a3c5c09d8efd17be093c61c82631d5f01740858bc31d5e053c77a4f1d9e1a089c1278c391e3a07cc6064f1d9e1a089c1278c3903fe3c545b34f179e1a089c1278c391e2e2d9c0ff8f0d0282) (ReplayFast.packedGroup 6 0x61c0928be1014e08440608b40962f089c7b78169019e3c8c198823f1f052c3e2db85b50a622c542af850f162e2c3c26f8e9b1f0b38dc34b4f838312017428e826903d63e061168f7f8c62174c3128ed49de3137c2b38ef10d2d3dd61868a769edf05a40678f230522089c198826903d60eec2da8bf7179201742748c1507fe39bc7b78c19183a0fbc0a9847b014e17d42fb85d30bae199431381c90b6a13a460a83ff18320fbc0058535077124be0258092852305a40678227066209a40f583bb0b6a24bc1ff8e6f05220a545fb8c1d179230641fa8eec98f331e40534eed82d239bc60e815300f2017477680a71edf030479ac10b16893bb602e8c798bee175c31381ce852b042c7b7429182d224bc73780cf044e0cc413481eb07760a44252851d0f662f1c14a8c068f6701dc02e8189079608b431286ad8dae18c214ac227077607ac198892f02d20a44252851d07de087c03b82690b6e16d42bd857302a611ec3d08b11126e13fc286850b04b206cc58b8b15135e0a5417c8ec8852b16d43d1816900c60a5455683f901760cb451044a580ee05a473785b507fe033c5ea8c0318e2054c0c483f51e2a03040858b56852301dc73785b507fe033c13481eb047608f412086ad0a920a3c14884a517aa300c638815300ba0f2c1fa8ed6894b07ac2da83ef0a3a1ecc252805d1dda1e82252c1eb07de14743d980770b6a3dd403d84a50bae189c1e58bc717c20fe423d804b083231e455644a580f616d42fb80a702a612942558bc516122ab40258c7982fa024a3d9c07717022fbc603807b0096017404b83cb07920f743128c570ba60d2479a46ad9cde033c13481eb18f20fbc28e85390d5a175c31387b3180e1ede02e83ca8f6707ac2db85b50f6e157c28587b31efe2c423dbc5b50f6e2c547bfc3cb1ddb11ec5e34c79848208f411d80771cde16d41ff826916f6300c5f58c7100ba0f2c02583f50c4a189c2e985d70c261ab429c822318f139be2028eec98f301ec2da83ff019e2f541fc80931dda04ec63881530252031c7618b98925f0cc47bf823f125e3dfc03b83bb1ed205a40678227066209a40f58c79178e06241e586250ba618c4116851d1de62f5263ccf7f125e01dc1dd8f690ae615ec2838227066209a40f58ef318f2300c0c483cb0c4a174c318822d0a5e042c49f4c798a3a0c34540493f98062d5c1e580c11cdd24be19882270b6a24fc49783f507e6391c633493f818202fc49f492f9e0e3dfc1dd85730af6141c19881eb125e089a49fc10b165d24be7b48169019e09a42da85730ad6391c7ba8241126a04342d7893f125e129c2338c789eeb01dc5b78b6b17023dd41e54f7f8776042c7b78c15168a0e740868c1a9efb17cc36a85ea9edf01fc14082351ede3c1a7bdc0bf048a0a6a7bcc07b0086024a779c3f71de53dde1f783f318bd3dd631381531ee7175c7b8c5f7014d3dbe03d8281046a093410a4f6d8c460f2a7b4c05d00be2ffa79ec401097524c60c18238879706240e543318776089c19883cb1ed2042c5fc81691ede303c0c480cf1796026c03d827303d616d472382151866012c49885d30c4a3cf2498c07b1ea218c433289311de630b428e847b045a0edc11d83c9012d3bce03d85b51de53d9e7b381c89e4f3c9c3144f6987762fe4113833102be3dbc607818917520f2c04e827300ba07ac0a081c917963d9e31480c91e4d3cc61a5845307150f2e198807b044e3d441dd8bf904e601740f583cb029a05945e580751ecd0f2e198807b07762fe41138f6d1ede303c7b880b101723cc41e58f689e6306247a8827300ba07ac2da80cf17963dcc0e584e509d230a41ff8f31185a029c28e85f50ba619947768c3308f60ee41a283909ee7033c5e58f5104e6017431385d70bee029c0a98eed18653dc61dd8bf9044e0cc47b78c0f031201ec7b68f5104e601740f585b50afe15ec2b983351d7a0bc40e480bb019e189c5e585d70bee029c0a98c33080a10042838c29185a13a428e8a81024a2c427b7c07b0afe15cc1408235049a0cd4178810b04293db603a80771796303c75682811ed7009c11c4f699ea209cc02e81eb1ecf029c2fb85d70c4e3cf602e81c91daa060c6078925850208e21e5c1411e790cc61138f5107762fe4139805d0b6a3c1c5b98ed100e6303c198832f079624940af80a7066a02e47988ba91e7a055c77e8c331ecb05f425b4f318b6a033c5e58153097630ca492c18900e609cc02e81eb0b6a17cc2fa85f70b9e174c2eb85e10c62189c0e584e9186e30a41ff8c2d0a3a08b41218be504222d24018806c87970cc41978f071da2303c5b983bb17f2089c05e8b491e620f2c1088c3687972dcc5f28243079630a4274890087972dcc2dc85b70b6a0ffc7268c2d184a0f9c28e83cb12493cc62bd857309fe141c285817f1c950cc61dd822702be2fe47838ed1181e062413981eb00ba072431385d70bee15fc2b983311e620bc27a8c5b507de0fcc79bcc2d07fe30a2798cb7300e616d47238c3307ea029c05e810b169124c61fa83f707f230b461487338a3a0d2c23d83b8866316d419880cf1796054c7238c32819f01f406743bb844e0a141dd8f070e623d44498814d06660cd417281db0e663d5c79e4733866e053404e826f00ee07ac03285b51e62090439982970c7218ec2e785d30c5e17b47238f390176))) (q (q (ReplayFast.packedGroup 6 0x50c09b4847851209ec00248458a62089a37fc165019e15fc2b9828b000a0a2419a833305e2076c2a081411d4a08145b646fd862e05f236dc28907fa15442a146018dba1b6c74d451f8c021b5c2f1417d9da20a2c2da857f0af615cc769817d044e0eec134851f108e213c42a86ff0dfa3c34297853709fe141c1ff8f891f423e640b280cf05e221127d0c1251d8e030472f4f99979214745ea4f89908e15ac2bf8f5b05b20c54421451f851605f41dd8ed31d7a07cc0fc81ff17c23d245a0417d8afe15cc144815f066a05f4178851f03e607fc7c44ea383e6300a718c1f3178d1c067278b388a3f057c1448ed31d7a1c047ce44ab824a12ac5ec417d8512057c1998ed31d7a3b441938ea30a5615ac2b984f50b5a3b9c0be8ecb07fa02ec0088e4882fb215c2c885c90dbe1b6434386c110aa16d44278847109a129c60e817d1eae2f620bec42302420c443dc856702fa147c71888509da70a2c00282891da63e641458005051215fc2b982f11f42101c2a384f30216086a7d0c3fd1f3f15ec2b985470a86142c2814f9d87fa02ea7cdc2d303513e66145800505123a9c0af833503b615042a88ea49d4f0cbc0ed8ea68b9f0fc41f685ce9f2f07ec5f04f95819a3bda781c0a71e0618c25f1c6d50c5d2db65f18b6d16e13e4e2da8c1907fe3052587c05d04d22c3a78ac07f050208e40c18f149f23017476a81cf09d230527c3c6c70c4d3e0e07a8ba69edf030405f8b2e967b07b40fa8b3c97c709141208be29ecb1b1c2f24b1780ba07d478d4a3d8a3a300a49bc5b507de0fcc2e7cc0307fe2ffa273c05b0663029c7a580fc852316d42e740058776089c0f58331052224dc27380051805173e22984bb180d00162da83ff17fe0fcc5d2857f0ae60bc4197815f052a0cdc05c82811eca2fdc0028b1689cf139c148822706620eec2da857f0af615cc178832f052a02ac05c8281147a0ffc1e3850700523bdc2da83ff066e07ac2e78c15179213a450f89d9024205e440545cf80ba09a476a86230b9e18e47b780bf16f213a44ec852f04460a6251ec3bb05220a5414085730afe0bc4197833700ba139c49b8227066209a40f585b7147a06240e486230b9e18e46398f6f018202fc5ab8b7b042209647c84f6f84d22bfe297829e8ba713a463544e785220eec2bf857309ce0bc419744e785220eec2e98aff09ce2e9a57fc5d3126e0a441dd82270b6a15ec2b98a3d07fe141c57f84e717ed3cbe05b833495ff16d41ff857f0ae60bc457f82811f06305257fc5b507fe020419a80b702da0f1c0158239182a3074274845315fd28f62738c188ba724dc1488227066209a40f583bb00ee0a540558a3d176e300c02d81891daa18942e98631045a08ec11e824117d63e4c5bd4a3d87760a4414a80b90156057c2b9821f00ee0cdc113833104d207ac2da857b07fe0f1c28380291dee28f47c38ba51ede2ffc7b2821107e63cbc5a04f878ae615ec2da83ff0a0e15fc178821f03d6391c79c8f8316f2319c1fa80049f0713a451b4a3d8ae615fc17885b70abe28f25bcc5b501020ffc1e183d516f12afe55e8531157d3d560c4805d1f0124de7c3822707de0a4419881eb077615fc2b982f1065e0a5419b80ab05023d545d38937000a2da47c1823b047a2e8c7c9c04b1e513e0e03c8f82926f089c14883bb052a0a047aa8ba70a3a02e40af85730afe0bc419783310b6a3e4c77e814102fa3c1c5b484b704822ef425589369f270a447a0c5b51e813d561dd829102be15cc2bf82f1065e16d47aa8f571e813e3e2258aec9eab0eec1488295050215cc2bf82f1065e0cdc0af822707de0ea403c833104d207ac2da8f5f1f1e3d545a2851d000a288459781411cbe2ce27aac295050215cc2bf82f1065e0cdc1f781eb0b6e084412c8f9102223d5428e800512062db611e8b6c9eab3d545f18f33171d3e460bc8f789f1f16dc2bd85730abe13fc51e851d183d28f651e8531146d3e1e11383ef00f20a44198826903d60eec2bf8573174a139c5fb851d05e20cbc0af8295066e02e47b78f651e5e2d041088c0a9e5f016c06080a71d923cbc2f9823b16de173c76185e11e362e327b2c5b5029e055c5e38c071eca3bf27b7cbf70b6e15fc2b5825917c2085416c823d11de0b4c0888b8c89cf0a0414ac57f0ae6057c178833485230eec14a8290894b300c2748c5e85230a440b480cf044e0eec7918f6f09ce1e842528c030a6a3e1a7c5c6d70bd93b1e763829a9f0f0eec1988f8b044e302c2988f869f1702fc58b4f87844e0eec2da83ff17fe0fcc7b4833104d207ac7c5829b0c72173c7c389371f1b3bcc7834f8b84822c5e7798b6e894b089c1dd8169019e0a442738f6f1e460cc40f584a5044e13a40c4805d066209a40f58c5f162e3e0429a8226962f089c274833104823bcc5bc4b0f814e17dc2ebc5d70c4e3b523d0c5b5178e2f5427483ff17a1139e0b480cf052213941dd822709ce2f1c2748bd100c63e2a273c2271ede05a4148833107760c9c58b80cf1e4614743d08c071cde2ffc2738f69181614741f7826903d616dc587823f061a3e1c48985cf04b206cc298863912d20c6c14c4b0f8b6e16d4587819f047a096449b47a187de1394031826902a611ec3d08bff1f170fe41ca47a18b6a1e841a583b90cca174c2fa80a701823e260858b409f0f17cc317822d045e) (ReplayFast.packedGroup 6 0x151a7ebc51d18e12e362798c0a828700c40198b6f02862e327eac39b17f9173e2da85ce9fa709d46104fd1866e0ae27e7c0b7016a13d42a3492d80b23d74345862b0392001c001892c9ebb01642f4860f1eb93c9e7938ed49f9b0fd47604fcb8b6a0ca44e94fc98b8a30827e3c6af0ca53f167da8b689f8716d41f683f1176e0ffc5d94fa384f63e8a7e0c0c91f7f053c03b830f02523e9456186149f7b3c945264fbb8bf608ac7dcc68b0c6d2f962a985408cd32f94607807f0cd13ede7db8bde9f5706347d54fb7861e30827dac07b049208d27d9c5530a853df67be80a69f6317d4053451f8a3e036a7d7cc0f061e308a7d6c07f17113eae03f8247046d3ea67b285ee9f4b032407a4f8980ca1d8a785c27b06651bf609a89af1e161bf27a6c31312d13c2e067857f0ae6056c0a08f0b05dd3bde29d857b0ae63d3237ecef71f4a26bc06781350dfa15fc2b982ef1e0207fc5f24ef7935e01f437e81eb026a15ac2da857f1f523bdc7c481ba9def033c2bf8573004e062c77b82f49f5301f42da801302b604e27d2c1fd0df93e062db825f04ba3d1613b823897171abc31a49af9f022f2c4d78b8b0dfa04447a24f819e0204d42bf857305de26bc0828b8a9db315fc2b982ec9da718dc75bc68b0be13a9612782b29c6313e41ca49af826a1bf44d782f705f63a947184eb580f6093c4974ea58afe15cc08b810d16720bbc0ff8e9b9e022f2a718c0d70b7215ac2b9857d088216bc5738ac501b205e442049af81ae15fc2b582db0b7215f471889c9135e11045eb846d132d26be2da89af1d362f6426384b09d37129c4d24e318b6a26bc2b585730b5e11d44d284b1094e2f625c4c19304fe08e24aac637001a1a2c2ec471f84f2078209ac71f1e4a3b4c2da8a210eca05e40b9817f026a28ac2508e4717b1240e2aa85428eef14ac283476384f23ad238fc9db0e3e1d8c37e81eb0ad615fc18a895505b20b6c7ca8eb71c622f1c5e581f704f62ce419a8115020e05b45eb8ba117b2112c50a471f8eca1c7c4f685b51d362f3239ac15f1e0215ac2bf8f951dee050416d802700263c1c0dd46878db21a1a38fc71f0df91cc656186328e3f0cdc197856b0b6a15cc17e8a3f144216bc23a8a150962129c62246fd8e6a21fc48180f30afe15cc17786fd02b61c7c48180f30afe15cc76c46fd8e6a224c38f88a506522f34780815f06662f2c1308281050a2f1c752823b0df91c7e39a887f0eee2e245e687351e0215cc2bf890301e60bc4398832d02be16d4464871f0e4205fc46780bb094210245ec4b898b6a1cd43908e9a8eef240c07987350afe15cc19387768d9b1b3c36649038e6a15ac2bf8573120621ac16d8b8910fe04141774b898e6a240c435857f0ad60b6c06b8b889e1b17ec0534b89820a1dea48fcbcd019e2eaa481c2cb0e6a224c39085b512062e840ad8141027204d40138013019a2e241698ba3037605e445283291e162eaa481c0cf0e6a16e42b585730afa043408285af17ae110446e88b308c223023bdcba11f2a2e2233ac6d90ce91dde177887e8e6b1ddc3bc877b123e1cd478680cf1756016c61185b502b604e409a8141004e00a4066813b16ea2e4c03980bf0072021c2f686d70bea240c11c80b904c20a0c1e38c4b18820fbc0538f7f9c8e055c62249038afe15cc2db825b05de240a79fc23918213c360678f3f1e1a15fc2b982ee9e7f15fc2b98f1985de3c9248fc77b179a247c78c8f25866e29f653e89da9e331dec5e6891f0ef23c361a18ed29cd718bc7358296923f247c3bd857f0ae6075c1764ea580ba2f2479181891f01247e3bd87790eee247c7528bc6923f2f3439a8f191e1a244c1948343123d3c362db8f3f04b13b4e53e8a4c9d4b1de43bd81c706863a9239ac5b700fe01ec12d87349d4b1de45e5877b179a3dfc3bd8bcd0afe15cc1768a7c957f017476a81c912622f223bdc7790ef63b4c5e5477b908e16d403e8f248ef31ddc78087790ef62f3419487790ef62f3475282ab14fa0a84156857f0ae62afc753c1db05d92afe2a08abf17bd3a963bd857f0ae63c344814a7d865227b23bdc0cf00fa16d474d857f0ae60bbc3bd89ec908b0824624477b86261de648982ad05560a845268fa915060cbc19980b702d2150c1138ea50a62076c54047778afe15cc18b8ea70ef6211c3bb80cf1f4a059419982f10562076c5418a810a8221123bbc77b04763b4475383170ef21ddc5e48a7d178e09ac0c48f2894fb15ac2bf8201178a0b6453e89689d4b15fc2b982f113b51dee75383171f5608ec3bd8fa9149a0a9c11a8bc90afe15cc4ed8ea504020bb27d4c56b0afe15cc4ed82ed0402082416c85ad12d20be45424ea7862e3a9c7d58fa894fb069c53e4fab819e15fc2b982ef13b53ea618b8ea7179a2f2c1a18f7f867a2932794cf7f04613a9e11d8ed11f522f245e5823d04822f145b5804b000a211c2bf85731e520cbc1998ea702d20bc2794c77b1e513ea6423877b0b6a3c960b28f250269172e2cc84a30b953e9e62083ef18953e8603e8fa09f4b211c7d1c16506693e8611b8235004e02d47564f8985b6056c06681389d4b08ec2b5857f0ae62f1411e824317962dac16c8ea51e1b0bb41048bdc9d4b25541698ec317153a6e0ad81790269213e06782ee82c7090c1208be7041a308a067c163019d050e03e85b5019a)) (q (ReplayFast.packedGroup 6 0x1647e980a70bea1b5c318830f0ca608ac11d8fe88ca73ff462e9017061e056c0bb8fad1e4640140a680591fa6029c2fc86af0ca617cc36a85e107022f0405a80af03062fcc7d68fd30af615cc0f184fd0aba3f441954fe99ffa317480b830f02b605dc7d68f23200a053402c8fd3014e17e435786530be61b542f08bc1016a40645f9c05903d608041048fe917e5406615983370655405e0bb8fad02b6405637e90139f322f7a808cb7b170e11ec807c51d077140362e28c74a0170584804c5c518393f4e1368fd298bb02dc05485b507520f0c1e88c5c9fbf0e6c6094c5d9ffa3f7c1cd85c518b93f7e0b08fdea00b3ff41f983f102c2321a800c3c718313ff65e08fcf816e02d44814fb782c2057c6224bc182ee2f047db8c231f9e0eea7dbc17717823edc7a88c391f9f3f3c61b43b184da0c3c004800b025e0ec41184fb782b605dc7d68f231782303c136814d00b2029c61b85f70d8e182c0ad8bc1179605dc0a680591f9e30e42e28c3302d63e945d44ec18b8a30ca5e0c15b02ee3eb4791814d016e02d405480590b6a3b042a38fcf09ca13ec7db826702ba05847fe80a70bee1b1c32c8c6b190a2f04798845318e60e2c1a283c69ffb31ac1f88c849f6f3b040bb8fcf02be3122760c15b02ee3eb4791814d00b20eec7d98ec102c22f346258c11188a05748028bab014e03242fa8ffd0dae11ec309830d025d3b0680081771f5a0eec7d98ec11f6e40161f790049f6f05840bb83bb1f5a3ecc8008ec102b63c8c0a68059014e17e435786530b8a3fcc7f38c1c9d83056c0bb8fad1e46053402c8fb702c2321c76080a70bf2401e35786530655400602c815b02ee0eec7d68fb3067a40027efc0b7015216d47ef50058b6a0fd41f981611db5400e1ff8c70a0033eb4791814d02c22f34622815d1eea2eac05380c90bea1b5c3098ffd08f60c7c0954ffd829a3dd42da8c4107fe30f422984e69eef3ddc63683eb18e93fb6622816b17553f162f980a69f873bcc6204fb39fc2099c608417782ba05da7cfcf23179206245d74b858b6a0fb41f88b849df33be42f944f3986e13cc6144abf957e2f727bac5b507da0fc462083ff18793d9e55f8c489ec73d8c139827517f53d8e606827118953c961cd8c5c9db73d8c6384ed788f630b25d1c35307362f3a2fdc5c518210a7628e8a7682ef05840bb815b029a02d4054805917422e945de8075053a3f0c2fd8ba7047200ac0c68ba303e23b5c5e182731db62ebc06080bd1f8a2ea276dc0b7015e1394274839117653b5e0bb815b174205845de80a9016e02d42fd8ba704722e940c68ba303e23f0c14e8075029a01642a3854309ca3b845d78271052a2eaa5d7ced7039517ee0bb8161177a3f0c5d2829d02b62e8403a814d016e02d402c826b175e2f0c2a3854309ca3b6c0e5862b0d1617ec0538ee1818215545d44edb83ea2ea455f8bc0975f05dc0b08bbd02b62e842da8baf176e11ec764c51d1ee92ebe05b80a90b6a0ffc1e38bb306a60e6c5d74abf816e02d47d9429d816a02a40c1818904722e9a0bbc57f0ae603cc14e8f251ece0c9c17a81f7157e3b2476d80bd02c209c40a680b500b205dc6198b811f6a3e947708c1c82ef032413880b7016a02a402c8fed061e03f40e781c909ca060c2a382391f9103f60a685b50c561a2c30780fd0946129c7f8817714353b6e0fb8271029a24b2764c29d1e4a3d9c079857f0ae60c9c17a81f7157e09c402c80c11ffa3b6c0b08c8700ea09c42da8ec9183a0c3c4e989db1f3e21c2764c14d016e02d405485b5047208d4015823b078e3b241f78c709db7016413881f701823ff455f807502b6053405a80a91fda171476d8fb7047608d27fec0b7016a151c2a184e50a923fde7fe81ce957f09c40ad80b7016a02a47f98abf0c461b5431c85c517be150c2a48ff71796030414f4ff7816e02d42a1815b0aa62f727f6c5b51fda274a7b3c29d03ee056c7fb8bcd1ece0a727ffc51d18213ff6736829e9e4b03cc0ad80b51e4a3ff414a8bcc9ffb0a740fb8f25053a3fdc7b346c18db21b042b34f679e7e053402c8f67016e02d413282731846240c6254ff781e602d414a4fef852a3112792c337053a03cc0ad857f0ae60c9c17a8f251fde3fcc0b08ff69ff703044964f9f829a02dc05a85b51ff6073c315868b0bf6029c1d7853718e2321c1ff8f9e9ff702dc05a8ffc9fef3fdc138814d016e02d402c8ffb0d1618ac0e78ffd89ca14d42a38c869ff701643078fa49d6f021c75b862a9ff30ca44384ff7816a07ac0fa8c33190a3fd62ae82b89fe705845ec4fef9f960ca47f6c4a102ea275214ec0f302b602dc05a80a90b6a15fc2b98bc7052a058417a8bfb180e0a747e5847b18060ffc1e38bff0056114c11c8bf7061e274214ec161180e173c05a80f3052a2fec2bf857305ea056c5e38075029a02dc05480590b6a3fb460685430a923fbc5fb8239046a00ac11d83c7180611ec7f882af17f20304133829c9fe316d44f24fef82c2301c05a80f3052a2fec0ad8bc70b6a0c3c0b98a47094e29127f6c161180e02d407982950b8a2fea7f5c05903e23fa601a806c9fcf0c3c1954fe59eca18f279fc0b50152060c0c48f3e871f0d441c74fe398423eac5fa4fe184da098c6114fdf98e20ffc7eec3c718ce0d4c1cd8c569fb702dc05a83eb07de319c6438fd989f6) (ReplayFast.packedGroup 6 0x8e4601801d0056060c0c6827317d607c45d784e507221292254c335184a12a46014c2580b207dc76a43c3815a006423d8c751f9a054c03a8059171208e4601818d04e62fac05381f1006a3be200cc5b50786006404083ff08063f724aac081080616d462e40198786006403a805918e23094130827d050e0a241418c33180e311460e80c1031207d40a88955075e3ca24aac3fd00b22ebc27289550a7d30961fe83c30a8625562a88c848bab07d414f8e6d1da912a61728fa520410f0e4aa8283050e09f413080b9015611ec0a980750b6a17541ff83c31de60f446408b7309521544635839b18b512a602c853f09ca2ff45ff8c2903ea12a25fec05907e23dcc5fe4b73818202f45b94bfd80b2189c1cd8bfd184a06240fa81ca990311ec7ef8f928bab0a0c143827d04c202e402c8c19185a300c06081f50baa12a60c4853f09ca12a45d746418b6a32022eac55118e5089603f8239003a0492093c0810175049603f80ba803304940938225003202c414485d5188900665de807502e200646228333066e3fbc7808fad1866307406081ff04c63d747af868b07d219042a18549053d006618785d5183a007400c8238844b0484092807500b208944aa826104fa0a241418ee118223dd461180bd006209047be808692ab0ff40b885b512aa32060408c5d878e007c05d495587fa150c2a8847b18e5089623d85b5061e255400e8019003e02c405982392001049e0b8805900c6049c2ea8c4505120cd419982e5066e301c0fb83fd0a86151c2a4855509ca08946194c439e0230ca2eac171061e307403f82831f39049e03181710b6a11ec4aa81272016317436d83ff18e5089606082651fed049e031895508f6049c090812500ea05c402c85b507020fc462183fd18ba3b8462080bd006202041e183c707920d1404485ef0bda1b1c36b85d50bea003411280a698bb0ff42bd857305121b6c19a854705ca140a621c06302e20ff43298c191822020414480ba94c73c04616495588f605c4187895518ba01fc1418a6318be29c61fc80ba94c701fc1418239005616d420183c692ab0c3c23d8121024a01d40b880590b6a0e041f883fd0ca6306476b8081078602f401880bb079202241308f7c8ca70ff42bd857300fe2e2414181778a86151c2a8850282e302d405b815b0ca6030405e817117962dac7798903202d05c632980bd018205dc05b80b50b6a057c0b0817116f225545e08fdb14c631146388c87061e0a72531cfdb12aa194c05e80b702e22de40af85b5188629dc53185c52009298e4aa85b5188602d405b81770ca603040b88bc102ba2f0c531844b094632042668a7098873f6c05a80b702ee194c06081711782255405e8b7902be05742da830f1756312c620851d204e3e3c621502782be02dc0bb865301823f6c1878fad1f5e133420c8ffd8aba31227edc0b5016e05dc32980c102e22f040b0815f1e333eb48134bc18a863f642aa8c2892ab194c05e80b702e22de40b0815f018202d48058955203e40940b88161016a02dc0bb8653018202f44aa901f1f5a31740af900b061e05742bf85730a3a05cc78c8a4c92ab25542a1417182c2057c0ae8653017a05dc7d685b5178205c48138ffd061e29dc531901b0a3a3f6c5b4501b990e114c5e14ffd8b6a31145d58c4b16ea114c779900515d905c65e0816102be194c05e80c11dc23f6c5b4847b02e230ca7edcfc30b8a3bcc5c04fc39de62e1a5b4d02518e905c60bb8fad0ca602f40b08ed702be3b84187815d16d203245e0809f02b63c8c05a834b08f6321c5c0851d0e662fbc1008eb502e23a92770cc4516ea11ec7e14b69a0423bcc5b44ed7983a2dc423d8ef318312f060b0815d02be194c06081771f5a02dc05a85b50a863b845e085551f5e30cc2298a629783194c06080b7016a150c0b080bd12ab15545b98c331de63b5a399c059006a061c4aa82308ca705dc0ad80b7016a16d4329873317a20ffc7ec90168e67194c5e0815b02ee3eb4791814d016e02d402c8ffd02ba057c0b0901b1fb6029c2fa86d70c2618c4332902f1fb240a4095902b0e6540a62da902f07fe409c816902901920c64097502d978640b4625502f9766305461e902d81920c3c097502b825604b4064830f175540a65d58bb70762403a7ebc5c51fad409e7e88c108bfb17f40534ffd8ca62f040ad81771f5a3c8c0a680b7016a01642da815d02be0584805901b18ba3f6c18780a70bea1b5c30986311ffa40741ff901f2042409c0648128a04f408c812c5c518e1408e187851d064a08ba810cbbd08f62eda80fcc8708f63afa80ecc6d0b8a319a80dd01b04da09bc61e8fd91895406e7d68c11182a3f647e950199f260fbc6104fed9fa63fb27edc0b7016a16d44818fcd18ce3f6c8014ebf8b6a3afa805c5b5187a31141ff847b188131767c9847b1839194e3298c5ca00b1474620473381922e9a329c7330ca63ff40bb8fad0b6a057c7db8c111896402c5d584531882147423d8aec9fdb30441378c4a8e67194c8028ffd02b605dc7d68f23029a016407981691fda3044625826f014e17d436b866520161ccc620500b8ca602dc05485b5078e3fa61cd835318753f468048c2098bb3ff40ad80b7015216d480b8ba3078d2fce1e483c28ca705dc7d68ffd0ca6402c61046539ffa317480b815b02ee3eb47919005029a)))) (q (q (q (ReplayFast.packedGroup 6 0x13a4283879d0f3e2c4453a80bb0a5e09dc5898c11054a088c49a4c5387622fec00c85b50af615cc1fc83fd187a141c62584e9162214bc7fe8b12876305c41d883e91fc63c946298c639cde313e2da83e902e212dc7bb83bf098a313c1cf8c6298a716d41f48171096e0e047bb83bf18a53f8e2da8fe31f9a321c1f983ef200640727f1c3e9202d0ec662e83b092630abc11a43b19262405c7f1815100ea016449890171ec6029c00c85b5201a0e041ff83b120460c3c7eb8a76a047019c0b890208763054403a8059014e17d436b86650c62184c00c85b517123afc187818907620ecc3b8812d04560f24042813b047602645c3500d9ec600640b885b50af615cc283901d201a13a43ce8a75061e40862e28125183940362fa86d70c62184c0a8801900ea403280bc27d120524c61fe8f6312620fe480e49318af615cc1c085071fc6054403a8059014e17dc3638627017202b400c85b5202e13a453a830f0b8a307449881d0a02f054403a8059014e17d436b86310c260064806cb89061e40160c4812d20030c941154ff78cae3fbe36b86649fd30e4427281d0824b09dc0924fe3980e17146064fdf97ee0cec5b74fdd96ea0cec6084fdb85da040a7ecc151003201d4004834b025e0c3c5874fd58af615cc13081769f9316d47e1c081078d3af675e80ba9eb316d47ac48db91b214d446d4fb584d209cc5fc4f8f80ca09e405d4f7398420cec5c34f298af615cc7944c53898a0e741cd8c529eb305c425d4f53850e3f62792c57b0ae609f42a185471cde3c9279ccf39097513ce02c84e5175e07d42794f39880a10246364f2984fa150c2a38f258aa6140a5f7c40107523e4c0b885b5096e0e745f7401998ba006277cc1710b6a3aa45ff4ee1800601b2722c07f0be61b542f08059047206345f0803503f601b2635c05909d207c45d74c5d82e2315e2da8e44971317cc36a85e1184201fc5c48c0d1fd63f8a621c54709ea307a612c1f512592a0e1c083eb1505306e133827117f12ff61418224895716d40b884aa97df131460d4b0f87022a0e3298c188957102425d43c3847606fa00cc3c30032047e2da83ff18ce0e6c1df8c56803300641e18c8700ea31c408f80c1017a30cc5c08f01188a0cec60e851d061e12ac64282790412157444982b503fa093c5f744ab818230cc05e8b810676307404f8c87180e062411886330d8e189c255853115062a062ae8c848957027c02c806b07950f166038c870af615cc6338507075713a4540433b84ee3ed208fc0190786321c63883ef00ea046c0b88059023e311413a8c1d04de147419d8c07050a0cd41728f391eb2408219dc0190786321c13a8c1d00ea046c7808c33000a07d458784ab112509d60b8805900fe2e241408ed1180e08e4199823b04e6060c0c6833717de07c40e486230daa18e414b8c42823f00641e18c8707de01d402c815104ea029c2fa86d70c2618c408f8fad183a147418790230462001c094411f80320f0c64383ef00ea054402c8275014e17d436b8631180e047c60e851d061e0624118411f8786301c00c8c8707de01d40a8805904ea029c08f8c3303ea0cec2a483ab017210541e483ef014e17d436b86650a5e14c41da800b175d0eae61981f500fe05c402c8239044a060c1fc8baf09d2319a19dc275014e17cc36a863906760a7a08fc07f0bea1b5c2e885f30daa17ac1e1807500b209dc7da823504722e0411d81830062298c04383ab023e00321e1c01907860f145fe8c2518ba02f47928ee098bb0f1400c83c317fa3094625826f01023f340a9807500b216d405385f30daa17ac63583bb184631747704bf384822fca635c3c317fa05c413c8640984b054c03a8c2504f23be461282790b8a3f341368059014e17cc36a85eb187202042da8fc318bb09041fb8bf397e6298a5fec3c3003231746358bfd017a3b8413d8ef897fb00641e183c518ba31ac62580810b6a02e41e3835304c20ffc7e6815300ea3ca413d8f5317fa13a47ea4f299e52402a635c0810b6a02e41e3835307fe31aa7a9cc4b17fe39b46144c5d984a0f0a320c3f70c8130962da808102e20fdc62e43c580320f146128fad18223c9678083ba984b0f141e180810b6a309479280b905020f1c7f4900a9e530e6c61d4f25984a0f0c2da8081047200ac640c3f7078d312e1138c4a984b16d41e183ff00323f340a9807500b230845fb8273190230947b98ed699030f0c04085b501720f1c1a98c809daf189c13981f71f210f161e280b91dad3be67798b729daf00642da83c307fe02041e3835318d7171462dcf2518d90f161e18019184a0f147d68fc8984b02040b880bd1dae08e400e8f52878b00641938f6307863f340a9807500b2029c2f986d50bd617141e24a638062022a1e2c08100ea16d46108235047208ec015818d078a2fd41e483d5006a022c5c343c388f600647e6815300ea31d41e18a6318323094620828504f612a477c4c2588f600648064a638786006423d8c6a8953030453143c3803211ec63a83c3183209bc7e6815300ea016425480a7018230b47808c5a8953006423d8c7507863064137815302e201642fb86c70c16189c80684a918810f0e00c847b18ea3f340a980751e520f0c6124f29818202f46168fb516f53be66018c2d1cdb07d45874c6b98ea0a0462dc5c51881309602c807f1712) (ReplayFast.packedGroup 6 0x171428e829d1cde317a08fc653077e319c03a8059126a0ec41a48fad1f66029c2fa86d70cca17cc36a85eb003216d408f8c4b161231040408ef307ee2fcc5ba411f8ca60efc633807500b224d41d883491f5a3ecc05385f50dae19943188613003205c42da830f0ee204bc0968009000e031c09d822b0476090411e8a3d155a171425d811e955b2e7c5c38bf5009e024a51ec5b500320c3c3b8807507f60fdc08f90110b8a024c5cf804f17e9194e1df8c6700ea016449a83b106923eb47d980a70be61b5431c80190ca63082495c0651c61194e6088fb30b6a0d0c19e81ff15fe2ab21dfc349050e0efc32983fd0a8e13d46244653850e019400c81710b6a0c3c3b88f9c877f0a1c7d683fd18850d266338935003201d402c85b50ca63d8c05385f30bea17dc36a86d70d8e178430986310cca189c1df892b147a30f45fd8c4b07fe07d462083cb201e13941a48e4d187528f600c821f204e3d8c63380750b6a0c3c53b812f000e08ac1208b79175e28f46064baf98ce01d400c830f025e000402c81f500d924ae1df8c6700ea01643298f63126a00642da892b187a400c5fd8c1100ce0ffc0fa8c41072a01fc05385f50dae19942728baf0306002c11b83b304760f247638a758a921052495c3bf0ca624ac6068ef91f6924ae1df8c6700ea01643298f63014e17cc36a8639126a00640fa8a75125631e405880b909ca2fe42da85350a6229dc194829e97f30e546364a75877e194c00c8c2118ba408a495c07f125624d21dfcc6700ea01643298f63014e17dc36386270bea1b5c3188613126a0e041df8a75061e2fec62581f509d20f2a53ac5730af6141c00c80750b6a29dc3b8812f025a29d400380c7027614d41158b9f18b608ec120805101262e1a1dfc5730ca615ec1c085071ec6319c49a801900ea01642da83bf17f6304462581f500fe13a45888baf030614bc5f0c23704763b1a1dfc65318ce01d402c8f63014e24d41df8c0d17ee17ec7ac8fb48bf702e472243bf8ca6319c03a80591ec6029c2fb86c70c4e24d40fa85fb17c201fc1df85491d8e08ec11b818303910efe2b9857b0702141c00c85b5077e13a47578b12877f00641c0807500b2029c2fa86d70cca16d462d83bf18ea0d2c7884be187023e4461045fb8ca6319c03a80591ec6029c2fa86d70cca24d405680b907f617ec495cbf9047117ee61085fb023d194e63383b100ea194c1fe892b1fc22f845fd818909e614fc2a88c4897c301d402c80a70bea1b5c3188613126a00642da830f0ee204bc0968007027608ac11d8241047a2f84609c059014e17dc3638627161d24ae1fe817112562ff4608492b98ce194c1fe8935003201d402c857f0ae6099c05385f30daa18e47608f9317ee07d44958549053e0bb47e5492b80ea016405385f50dae19941fe83b1003214fc2798415001624aa329c65307623f8449a801900ea01642da80a70bea1b5c309863118262fec1878771025e04b4003813b045608ec120823d17c32dbc4978be0982717dc363862700b22c3e0fa8ed48ca70e0400c807500b216d41fe86531faa30440a880a70bea0e6c36b8c1f1826184c3328551077e3f645878f1187660f2420a4bf983063c4249ac3b1003205c42da8ffd200230e41dd800517f219a46148f3707f20894607851d03ee2322112c281044919a61dd8bf9000a30e42da857b0ae616dc1c084e90a0e2c4453a88c703e219a410f851d044630b449a8ef304b519a660782810cd140067fe83b10db630da7fec3b11ffa31745e04ffd87620ff47fe82870a86154461b4ffd87620ff46118151003201d40b8805918362fe405385f50dae184c3188bfd181e3ebc8024f378b6a3cda7dac5c5180d3c4603a8059014e17dc363862703ea0722760c17117f93abe2978b109783308c7608c38962b30cc2298ba8962716d458a853516252e267b18fb51d5d1e8e05c80ad047208d40c1823b1e210ec600c81710b6a0a2c1d880651f5a09e45c483e91ffa2f048008c4b017614dc3d150019f9a00640b88c6305393ff61f482790702190480b8f7697132e247808c679dce3ff25c4cf0117120ec413c8fad00ca0a2c00c8171204e2f048008c67201a40a2800cc4b0c82400405d500d8b6a4032814c5fb1841409e1fd83fd1ffe400c811c5c50539400e1fc8c3c9fff0ff41fc8c6c9fdb0fe460a4b899e020ec413c8fad003201d40b880591ffe240c7f680a70bea1b5c33290031712317408f4b8980ea01641d88fad04f23ffc4818fed014e019400c81710b6a2e24806c30f0ee202ea7ffc3b11f5a01d402c8fff07fa3fb405385f50dae19941fe83b11f5a0fec08f4fff876209e47d6801900ea05c402c83fd1fda029c2fa86d70cca3ffc801cc11189619045848c409fff01d402c80a70bea1b5c318861300322e241878ffea0033c946204c679f5a00640b885b509760a762da8c67183a321c1ff830f053a31c208fc01900ea321c60e811f18e22c261a5900e95db2c242518aec9d933b246204b898b8a2e227ffc12d025e001c8004ffd82a2054c6224fe384f6089c7e683ef0c823ddc7378c7087633c041d84c5380b207dc0368003039109d613a8c1c8f3f09ac76a43b1876200640b885b518a6405c625879f187a019c1ff8c411e4a02ec13b8ec918213c962da807f1ffe1e8a3cfcc4b17f616d42bd85730702)) (q (ReplayFast.packedGroup 6 0xa0c1d88c2d0b9f300c6128bb6898b00240b885b50976002a25bc17102822dca1d8c34b07d601e460d85b500fa05c409c80c3019e016405385f30bea17dc36a86d70d8e17842e8860b0c4e0a741d88291974a0a4407b43b18b6a01f40b88139019a030c02c8189001a00cc5878b90853b16d403e8171027203346078b8f162e2fda0e2c5b500fa05c40e2417787fa00245ea8177050e151c27a8bdc82ef00640048bcb02e216d40bb84b7073a13145eb417780122f1c0fa817705062f240c483eb00f2099c060805900163b7a0bbc3810af615cc0bb42259fc23ecc607401980121bf40b885b5014a08945e68c4b00fa04e401480190a3a09d66408c408033089400c827718210896052817104ea0a747d68279044a1dc214ec3b1014a3d8c13a81710b6a0a7411284bb0b9d211602c8bc318423034636815503121dbc30686af0c523fa22e7c2770012002c2e783f10f3b16d403e81710272030c06780090dfa016403c83ef0a3a2e9c07a860d0d5e17e405380bd02822dc22e7c009001616d403e81710272030c06780591842321c3b780771f9a183435785f90b9e029a14ec00902e22f445ef8e6f05390ec613a85b502e212ec0528275001205c42da879d01020f1c0148ead07611e7605283811ec609d400486fd02e23ddc1df822504ee3f4403b8fd70db716d403e81710272030c067800900162f0c80d84e70b9f02f42e742258b6a089219dc009202909d600486fd02e202e419d8fad04ea1e747ff4275817202cc0528fad0ee2033c2da80ad02e204e401382750afe15ec2b983810db51dc600486fd02e22f7c3208f98867700241fd80b9015a1bf40b885b506763ffc3b88139004e08e43cecfed0a3a19041fc8c5e8ee30fe45e8433b817205c43208009001602947b180b9015a1bf40b885b50676033c09c8027018608e438980bd1fa2173c28e814116f50cee1f480b9015a002437e8bdf178e2f547cc80791f560cec11c8bc516d6060c05e8c6a87e317141f8471387d2002437e80590e2601dc05385f70d8e182c3b7851d01ea2eda3b7c05901ea2f0a389c3e9017202b402c806b00f2029c7a58f828db713f4104866985de1c7a332c15517862edc2fdc51d174d173e0a08b86895330842748bf6877f00241d8cbdf053b17145ec42758afe15cc17781e8844b01f40e2c139003602ea052c3fd202d006600481710b6a2f34608807d003101ae00481710b6a2f5460c80199ed604e2005c15502b22ef40678bd8801305c42da80190012030400580a516e601ec77984a9038a089c002866918520fe41128c0f0a3a01ac46441c585120ff475e40a59e02002e00480c100160a7413a81710032002c2da80a504f219041d88c4b188214740e2884511910ec60b88019014a09e432082750b6a0c3c53b87711f1e0fec7eb8019001602942da81c511fa222a052c2750032002405e800b0b6a02945ba8c4b1de63b22052c01904ea0c3c0524275801203040058275053b3b9c5e04275801202f40058ee71fba3c6400480bd1fbe3b9c0058f7302e2006413a829d203a019c810429d8b6a15ec2b9838109d2141c3ce902084eb006400585b50af615cc1fc8507203a13a4588852f0b8a2a04589400b87fa405c00480c10032308c2fd817107fa405c00480c10016308c18780190b6a2dcc03d876f01760a1c76c41c580d60022052c5b50afe15cc17689d2801300640b883b100120fa405281c504ea089c1dd8005077e0fcc49b8225203207d414e4275838a00241f483b1003205c403485b505120ccc19a85470a860cdc2a482750db625542e7806503b6391c05d83b71d961c4a2e7c0a51dce0edc2ea85cf180d175602c85d4876f30b41f68c3284eb0a240b8827512aa30641f68ee71839071600480190b6a0edc3328fcd118e0c3c53b85370389231e00486651f9a16d47d38c4b188a0ffc1f98c4e8ccb0edc00483e902e219940328f53050e25544638c3d07d63102463c3e902e20064806466580120fa40b885b50cca3dd43d1c4bb1889199600c83b10ca73b642fdc34309573f2c7f843b7801205c41db8fcd1dd20fcc1f78c6307e316d476d43bf9ea230e21dbc00902e209d41db8f9307da12ac60e43b787e22a0c5f78c1c84eb0fa45fe400b97fa303a004c3b1003224d4004800b044e0eec0028b8904ea07fc14ec05900d216d42bd85731116232429a82230a3a14bc463893f07fe141a13ac3b10012002c1dd8b89000a089c49a801900ea046c0b880590b6a15ec2b98275044a2fdc0fa88c90a6a231c28383811f263bb479d8c7884eb00241d8800b07762e24113807500b20fec14e80a702a609d214ec171001202e41998337126a0fe41d8800b07762e2411385f70d8e0a742fd834980b207d43d1429d9dae2fda005c009126a00640b880690b6a0a2419a83fd0db6151c005806503b63b2c38980ba8017002400586db1815002e49a800b04c605c4004812d85120ccc19b805903ea3b5431186d50c720a7c2a4811f87fa150a005c17100120ff436d8225183d002649a83b1003201d40b880590b6a319c1a48fad1f66029c2fa86d70c2618c433283bf0ca6047c0968c4b187a0ffc6208f250a3a403c1db800900160f24095822d027608ec120809916e904b68138fb318ce01d42da830f14ee1dc4097812d000e031c09d822b0476090411e8b79155a) (ReplayFast.packedGroup 6 0xcdc2a485d4824f00640b885b5024e01f409c8027124a16d4093807d02e204e4009802704ea006400486fd049a089c002829102823c1c0be8b6d03760b2c096851d04822dea096c5b500fa05c409c80c31dfa04ec00c8f9504ea01ac04e8b8f053a00cc28f412784ea01ac04e80a3003200240b88059178e2f2c0fa812700fe3b44140823904760ccc0c18f16824f0024035809d014600640b8833b025a2f22035c01902e201ac0a1817704ea049c1dd4143828600620bbc06b010205c42da8177027200a41e380b9044905de03581c50b6a0ffc00c800900b215ec2b98bc717a22f2c0fa826502ee089c002850707e613a47cf871d1e29071600c817104f61902035c01900d6050e0e28f01096d01ae00c814302e20a141998fad00d63d5c00c80091792098c74d406b8032050c0b8828500ca01642da833100fa04e4061827501760fa41c880a700ee01e4035439180b217cc2fb86d50d8e178430580f5003205c4142833505ca002402c80690ef62ea47a18f1a866300640a18171050a0cd41728fad00122f5419d8f23174209d45e58f5f07d20fac7a98bd084eb3c0400c4143803215fc2b98143038a033c25b82f11f450716060801900123a6a0a1c01902e215fc2b9814304c20cd40e280cf05e107160048bc704ca09cc5e580a517bd050e0a1801900121bf40e28537044d07160e2824d8032033c14482948287071400c82250502050c03b80791831050e00486fd028600640e2822505020a24148822700b2029c2f986d50bc20a7428e8e6d180508960678295003107160a1800917962f545e381c507da3b9c5ec41c583ea00245ea8079003201640538f150bee175c5e44143803200240b880590afe15cc13d833505e2033c5ea8bc700f2050c05383e912063f8a0a1c5f30bee1b5436385e10c4e314a00cc00902e216d40a18bcd00fa04e401482750012050c48f8bcd0b6a01f40b881390186006425b86fd00f207145fd8fad1822089428e8c4b05363dfc02c824d014d0a6e1f483eb1ea630f20e2c0090286247c0e281571dce31120e2c0190286308c0048bcd0b6a01f40b88139019a2e4c25b8b170bc21b542f9826500f2016405383e907da1e8a0a1c17102860a6c09385b507fe02041d4800902e2071475f8bd1027200a41e3840107e107162da808102e20cc40e2412780ca100c1438126853716d40a1800902e20a6c79e800a8537006460d85b502860ffc1d4800905363cdc5e88bff0182033c3b8429b828616d4040817105360cc609c802919010a6e0bb81c5801207145d18fc8838b10041df41778b6a0ffc004817108063f2401483531d5a2f3c1cd8bd08287002437e817702863eb419d80cf0cca05dc0a18fad067616d403e81710272030c00c84b7019e3f4c02c81c5176e306403b824d014e0fa47e684bb18e1093602c8f46838b05dc0a18fad067616d403e81710272030c0148019096e033c7e981c500b201e412680a707d20fb41f78ece849b002437e8fad00b217dc363860b049a14747c1424d80ca31b464584f90725050e0e28177003200240b885b51ec60cc40678efd028605540058bb3080a3b320a1c01902ee07147b18331096e033c0a185cf1e6d050e0bb8f6300320714198807d019e12dc2da81710272009c06183910762050c1f683ef1dd1050e7d0823b00f216d403e81710272030c77e813b096e033c02c80a70be617dc36a86c70bd61784305876f076e0a6c0a1808716de01b41268f96853701e402c80a70bee1b1c31385f30daa18e411d80090dfa07d414d852d039d0ede02c80f517510ec62da807d02e204e406180290036033c3ce8844866300240b88bdf06762f2c5ea8bd1178e01e41f783311cde002a198c1f5018201fc00486fd00b2029c2fb86c70c4e31e40e4852d03062f820e2c1770032002437e81c51f5a0cec06784b70cca3f4c62e833b0b6a01f40b881390186033c1c08f7700121bf402c833100f2029c2fb86c70c160ec41db851d203603da1dbc0591e5a30721d8c5fb17850cc602c8c19176e31c403b845306610a466168c0f0a3a30e20e2c009038a002c1fd84c4838b00640bb8f63038a16d403e81710272030c01380cf096e0e4425d81771ec600640e2807d019e12dc2da81710272009c061839107023ddc02c83cb014e17dc363860b052205dc00c8f63038a033c1e585b500fa05c409c80c3096e0e047bb83b707610f2e2b983810af6141c03c8c75176e31c425284530f2d0ede0fa80590db613a463c43b1985a2ea458a807909cd0e4605c82390e2507161c08f77001216d45ef8bd5178e0714723800a838b13a403c8009179607d4060805918f105de004817107fa05dc0e28065050e3d4c5e8807d017507161fe84c507fa05c42da84bb00320ff40bb81c500fa05c42da8139003600a41d88bff171a0e421d8c01907fa05dc0e2807d019e05c425b85b50272006c44582830052306c1d881f5076e13cc1c883cb125a2eda279c92d17650f2e0c4807700b2139427983cb07da18ac5de868b1eb90ec600c8c2d185201e41d88396911705c405d4771984a2eca1dbc92d174d0ec660783b7031213ca0e2cc1b001205c42da8bd5178e12ec004817117fa2f2403c8bcb0182002c5ec8b85182505de1fe81710b6a05dc03e81390036071414380ba838b0ff40bb80cf098a006425b8c1b038a))) (q (q (ReplayFast.packedGroup 6 0x14741138be704b208f40fc8854844f00145a680651e9108966118fad182201942db828703c2062c5f382591dce08f40fc8ebb188904b60028b4d0662081c03285b71f5a04b20e2c0090afe15cc0e2822b061e0894185820b068630dc08582ef044d0896115830f038a00247d6857f0ae60c2c19d810b05de0e44113822487230a1c032857f0ae60bbc25581e709ea3b9c1c8822718590e4623d8c84867707141a1430b84560c3c0e280050b6a2d241a1830b067a291a185c0051cbd08ae0048fad000a2d14115800500123eb45a281c5181e15ac2bf857306860cf408582ef022e04442d782db13e221cc17d8944838b0024032833b1f5a071410383310b6e04b60968eff04b904b6103827900ca15fc2b982b5056604b400a830b0e3d071600285b516ce391c0e2412d840e09e4032857f0ae6042c17781730e3e079c011812d1dee3e3a19dc00905ca0e44021833a8723081c14e82791f5a01942bf85730b6e0cc412e82b506760054008871f03c60bbc77b834982ba02ea19dc2071e9d0cc610380650afe15cc3b1830b82160bba172c00516c60a7613c84f517c909d60028b4d0416312206ac0ff01a908d60c581be8457082c60f4177800a2d8a0b5cf03046100662038f52801316d4723800900322f645e58bcd0afe15cc1a182ed0ca60cf425389e2801316d40048c411c8e00145a6856b0b6a15fc2b98c4508f631241768f5b02222f9c16c8b9305a62532004c5b51c8e0022093c32902d500260048b69045600642bf8573024e0bb419e8176838b00140e2422b80320d0a112c2911f5e3ef20bbc30b139503f618b88108013002403f8283047200747ce85b70032002403f8283046a08e40c6825f030600ac00e8c1b0afe15ec2b980b702ba151c2a182f509ca08ac07e8177044903f60b0815d000a2d043808b5f167a2cdc02e8fcb0396032407e422b8056007400a80050af615cc5a4812d044b39042814177808604b62858070801300642bf8573001230b41158c18801300642da8e4702ee09d4096829d0ca609d418785b51c8e306c0a8847b00121b5c327833d02a23f9a004c0750c2618c41128008853b16d47238019000a1c04329412d861e006460d815100ea16d42db825b025a090405f890f0e4e244c23d83af180e029c0c48fba84eb16d4723812682ef16d47238176849b17e40534127824e30ca115c30f05da0d0c113c33d1395089611d8f791d8604ec5ce80c7025105de0938c1c825b2e04093c47b0ca5006600c8127179a2afc5ef85c51fe5049e00c80b5015200140968b4d024e30441138238824f04b40bb8c4b0032310409383810afe15cc28e815d05ea05842da900b144105de0968f67003104b600c80a5025a31d42e2816118e104b600c8161025905c602e8fc0825b15fc2b9817705ea02940938381003202d4054857b02e208e40158225025a13fc72141719fa20c3c2da89db13a6147480f416b8b6a276c4e983ad1399049e03a8019016e3da47948f77024e31045fd8c4b187a3cfc1a584e902ba2eac064816b0a3a30447ee8fab17ce00ec00685d10dae195c7988fb682d705742bf857305ea2fec05b8f29189630f4274857b0a0e28da093c573003202dc794857b0a0e02d4054857f02d600640b0857f0ae605dc17a8019016e3ca42bd8507044a049c0b8416b98ea12940b582f513b228dc18783290a5e30644f58931147105ae0b5902482ef057400cc01900fe09dc11c801d02ee02ec0528bdf179a17141fd8bd882ef006403f8277047200140bb8b4d044f04b46244177803201fc13b8239003a29c40bb412d803a00540964177803201fc13b8239003a3a0c0528b69003201fc13b8239003a029411385730af6141c09381770afe0bd40b8c5730af6141c60585b502e2287c50685d3203631b20b8c47b190e174c0b842279d0608920bbc01900fe09dc0bb8238844b00145b381c58b8a2d7a0bbc027003a15fc2b98fda80d73df404540198afe15cc00c82f5014a050c0bb806b038a3104625851d070216d45108ea9201507162da81c518ea17147548c70838b15fc2b982f507020c3c2da89d313b611ec28e8f39190d01ae0bb80a50afe15cc00c82f50af6141c0358c4117f630f462584e90a3a28da035c573014a15ec2838177028615fc00c82f5061e01ac63a84a513b101ae0bb80a50286006462b806a825b084c038406b861e15fc2b982f500d611ec0968c8682ef02940a1857f0ae6006417a85b5182230840bb8ea9201105de2bd8573182a141c254817186162762035c5b513a5006600c80a50286042c0354143a02626ba096c51d0789049e109855d0a2901ae00285b50af615cc5a08b4d16ae2d9c187851d14ee1c04737850707562d4a00cc0051e6900261158007031204bc601847b180d001600c800502e23eb4004827502823c1c035817d0dfe1cd45b6406b800a006413a83bb02e2002403e828500ca0cd405d840905ca01ac5d481571865002600c800502e20a1419a82e51e8201aa002c01902e216d40938081000a033c09c8029078e02e414a4005824e020413a806b013a028c00c800902e216d45e38bcb000a2f24140833304720cdc0158349078d001613a800917962f1c0fa85b5024e0ffc1d480190dfa15ec2b9812d044e001428387a11e3a3e34429412d80d60274051801902e20a2420183330a86) (ReplayFast.packedGroup 6 0x1d46f982650216335c0608b170bc21b54317823f0459029e038829105360cec09c8d6919fa0414692813d1b5a330c0fa80c100ba054403a803304ce2c5c2f085e30bca1b5436b86c70be617b431e80a701120e44093829e87230f241f48a748273041413380770272346c6b28ca519ea0624120822d071f18cc36385e5066104e603b810504ce05441878139031208c431986c7071d0cf6649813d192104e603b8cf91a3e0904063813d045e04e4094429b85220a6c19dcd6d1b6a376403a830f04e2062419d429b852201c414d8d69198636b40fa80c100ba054403a8267020a049c6928b170bc2179436a86c70be6188c31e80a7039e0a7c1f484e50a66152429f8dec867708c431986c706790a6e03b8267052201c414d8189020a0e3c363863304620c3c6528d1b06621cb419d438f84ce0cf6313833b80ba029476a433181822c5a185c3e109950a6e03b8267052201c465b8d6500b203040a8830f020a347c0ff8033018e01b42f086d50c2218bc094813b04550a460858070828314a412c413580ee05441878141025101c603881351b7e37cc6ef8d4f1ae203240a7826500ba07cc7934135826a35b46da8dd91a9201d41878271031208c431986c70c160a3209ac13506620c2c0c4807700ba099c14d8cf5048208b414886328663099c6d68d651a7e33e403b8151061e0324120822f0c6e1a2c30c8129027a0b660888d1e826b04d416c830b9ad23514146860d0d5e18a402e826703e6072417ac18505cb362c7ad8dea85b3099c14d8d3702aa03d2148c6c70c4e0a4207ac18900ee01740f98ed50c56189c34586c70c1e18cc07a822d018a08ec14ecec31a350a6e0c4807704ce0c3c11886330d8e189c02e8267052307cc76a428d82a201747d241359aca34fc02d81511b5a0c3c133828d027608ac09a8632851b34fc064805b1f7d04d6363860b1f4901c603881351ae1088e02e8223072e178427286d51ed909d601581c2844701b401b838f1c1901c60388db51b5a32dc6b282231a7d08ae03b807b046208bc0c3823b125e3612111c15101820164187807704ce3e94303860d0c161b5435786c70bc2088c31a8651045e0a347f3422380b201dc7ae868b0c6e3b8411840c3899a1062038c271018632946b68d37018207d403840c384e2017403a815104460c3c0c482310c6618c436386d70c4e193c76a80c31fcd088e1118dd8844b019c1cb422384e205446a28cc302c707d47fd4141846204e65c58616819f09c402e81511fce033c76a40a583e6029209acdbf1be6335c6a78265018207d4096c14f1259049e19e8dd8819f189c363865081870cf4052c1f7199501c60aa892c80331954335400b8daa1842004c0050afe15cc2db80090236033c038834305de04d40058b57188230b4030833d139600647d68c19044608ac12d825900863c4a00cc57f0ae6002406782ef00e20d0c0058bb7185a310419e8155000a2d5c03e85b518063a8c093815b1dfa04e409f80c317323ccc5f5821118e5002e004811b0afe15cc06782ef026a01c403e85b500f2056c0a08efd027204ec09f80270036002c48f8c2316ea2e4c02d80bf007202947d68c110a3a09046258087050e006414d85ef017607a461e86c70812139432c8f3118890296004815b0282002c5ba8efd027e2e4c01c811b123e016c0388c23000a2d342da807d0272009c09d807917f607cc052812d18223e847c08211189104b613280bf1daa090475b40a5801600240028b4d0b6a01f40ad8162801700240ad81410afe15cc06782ef00e20d0c2db80a500163eb412d812d044a080c5b6822b91ee0ca447a4225801201c40ad80a50b6a01f40b1c13900263922096c009019e01c40ad811b0afe15cc177813500163eb42da807d0272006c14882871f39002e004811b0afe15cc06782ef026a01c41a184ab075e02942da807d02b604e40618efd028201e42b5812d1836391c08b800b0b5e05ec11280f50c1a1abc2fc80a7045602fc0b18b7e845730cc618844b1c5a2862112c5730ad616bc5d48bbb02c70cf47168e2a824f07cc43940a580f2056c77e813f0276050406780050b6a2d2459b8f6f165e2ccc133805b02aa00e405280870bda1b5c2fa80a707da391c5af40a5800a08ec1208fa1168901c6004811b00e2049c0f58779040e0292093c07100ca0024067807d0b6a15fc2b9815b0272009c33440a580e23eb40028b57168a0b9428e8b6680e30024067807d000a15ac2da857f0ae60bd40ad81411dfa04e409f80271e8a01c40528b4d16ea2e4c608820d02c60b6c5f38f810455029603e85b502b604e40138f451dfa04fc0a0811b026a16e42b585b70afa089413a80a51c8e045c220829d07ce049c5b4429d8052004c1bd427582b63d5a115c2d311bd01c600480cf0afe15cc17a85b500fa056c09c80130036046c09a8071044b00145ab8b450a3a02945b341c5818a3cca093c4ab075a049c4ef4143808a3952096c05b00ba2e92004c0050ad615fc2db80091f5a04b45e68b391792050c14381c5179608941018343178a096416c833d047a238c113c315121108965e5800516722f34032857f0ae60d0c085833d05de0784439818b03f22f120e2c12d00123eb40a1829d17b904b600481c504ea0714004812d18463eb46088c41000a2d342bf85730b6e042c17782251896)) (q (ReplayFast.packedGroup 6 0x1a1634284a88cbf090c32f4681892e11021f2cd6507ca36b2323c5570c4519061fc84128aaf155c2e0412b825606020a4c14907be025231bc3511cd118ae0158378871f16242e0430b81760a24700400d87ca07cc006423f831204e678781c8801b04e400680c107ca0624131823f020a19ac12080310c8108fe00683e50ce208fc0c482630c1608b427286331eca18da095c479027604aa09cc00d07ca01c40af80c1000a0e3c025862b1d860514082823b02720cdc3388bb5061518ae1c7804b0312098c32386251dba1ab42f4822d0c5608ec33246478312098c3db84e50ce218dc2f08be3047e08b231bc3310c6e043468c4637866218ac698839d1c9a34ba1c7c6470ce234ec082823f071d18ae060833100da00dc696438f818206241318661045a0e3c68e40418c5618ca006c3e5001a02fc0208c9107c3042c3354389820a33c2147c3e1012d00f61ef86710d0100361f280410312017413180770c6e3244120860b045a13943198fb9158617c414781051936053c06480f71e1a0e241f48cdd044a0d141a8800d007a3362147cc91067a0a3c6494637822218da342c6290cf714cc17f4637821619ac12086368cd719c467946378312098c1168fb90be219c468c8cf3007204f4043428f8072021a020c3e50082044408282558ce2326a020c3e500820ebc5aa8c930ce218dc64d8cab009619ac11d8093012e051c147810d0b82338464982550a4a33641ff843315c90a3e64986371956012c3388c9b0cd608ec04b8093028e0a3c33d810d19c20f7466c83ff08662a5a33dc04b0cdf05e40494347845a18cc7c381c880830f9413180430cde08ec7bc8097027619ec063810b022e19c46ac818900ba01dc1ee8d51008210cc06e85ff1e1e12ac3db8345068e13947218d548d032edc5da81268cf7042c68c867189523bbc252466f8cd60f92336c10b1a3119ae13180771ea919a62ea84f28c733cac252413984c601dc14b81390c7a000c31c466587ba025a331c35106f519860c380350c81197e01d8187010e3b4c1164653847604ec7bc43e587ca33e412080bf0cbe194c0888d1f027a00e4330465f99f202fc120865f1a3e04f401c80870bde3d94331806d196d198e67c8d1f007202fc09e8661810e17bc561810b094a34fa32fccf9017e09041318111196e00c403685e117c60c3411743e587ca07e46c281ff0cbd194e0ff8cb687cb01c43298d1f0c6e36141f280c10cbf32dc7ad8dce86170254185818087cb012c063807b02be098c03b8655196e00cc03685e10bc617a479582290bb6129469f810d1b96195c1f28147012a12540c043e59806300432f813b01ba10cc6e082550b810d561ab83550b0d0956025825507ca025a32fc04b18063004049865984aa170232bc33702f20a5c11d80928cab057c030810b1a7e016c0a784a51cce09341f480bb051237441fa8dcd099212e2329c2631d86044411d8cb7020a030469f814f1eba12947dc8e67045a179c001806c8ca301b4325c72f0949192616880da8c8f03041318035047a061c320c22d0c6618e67b2806c8c6f098c11e803f0c6118d61ef85c08c63061c169822d035217b4319462f827a1882315cf870951189e11d81ba8c47106418584148c43031c09a42f382160bae175857905e5187e80386348273098c09c4275802e09d2035c07300d5187603b87328c2f03a4728413584da04d2309c3ed1e6118460338a708c1b01cc531460b84d61eca303c0050e010ed60028e4e80db0164036412980ea04a20e4c05d0391022e039808a845b01dc116412b80ea04aa097c075025d021e039808680f301e41da438b80be0e2a0e6c05d0399074602e81d0839701740e541cf80ba073a07bc05b01ed03e602d80f881f7016c07d43b380f20eca044c073011108c603b8230877301e41dc422f80ee08ba301c6cf0d4517ee36786808bf31b3c32f45f78d9e1a6a2fac6d90cd917ce36386468bdb1b1c30f45e58d8e180a2ecc6d51f8912ae36a84aa8baf1a5434945d58d2a1a122e9c6950cf5174634a86708b9f1a5433145cd8d761aaa2dcc6bb0d4916c635d866e8b5f1aec33045ad8d761a72262c6dd098915ee36e86a68ad71b7435045678caa1ac22a3c68b0c9514de34586208a671abc32444b78dae12da28fc6d70c3913ce362856689cf1b0c2b344c58d7e159a006c5d9001912de2e8800c89571734006432b861e0544136832a895301743cf44a58192016c790448987f224aa243c0650e3d12162c48e608907014c729448180ce390204bc07b012d0b762c682dc83c301940f043c181020f020f4c06503d1079603281e483c701940f141e780ca079a11cc07f047108ce03f8232846f01fc11b44418b161102223c5b5090511162da8484888716d4243443f8b6a1202081c0630205025603d8094812701ec049409980f602621ffc58b088d0fce2c5844287e3162c21f43ef8b16111216dc58d05b50b7e2c682de879716242d643c78b1216c2099c07d026504c603e8130826f01f409b43c58b6a12221c9c06707250e56033839486b30d6473243bf80ca38ca1dbc00516bd0ec60028b5a875f00145ab43ab800a2d4a1cbc00516910e460028b448677001459b429b800a2cba148c0051671049e1f085c0814f0a247ce407180e2029c0938dbe827339ac11641279ae204146958ddf0312) (ReplayFast.packedGroup 6 0x32dc6d68dbf04da036c67c80bd000e00c46b281cf000207ac2f58089010e08ec1e4815100b201d46018c01001a04bc05c83e9056609347e3832a825f104c20a855b0995001e6b28dbf02a236b4187826d00e232dc06d8cf9017a00c402c807518063004006813b069e01b40f581fd1b0a001c09782b30476094411786ad1f723ec42f883e90c1a0f242658412825f359467c813d1a3e013c0f58dad1b7e0c3c136832b0c9e1ab4118822f03060f0a003cdbf00b202d413e8dd1000e0cac0c085c509923732003cdbf02a20c3c13680750c9e3f1c78486ad049a08c417a800708f204ba1a7cdbf02a20c3c13680bd00b201d42f0800b17c619342ec8231045e001c0c3823b025e361423c82f506560d3625982b286570cdc19542f584fa37441fa8e471b9906ee2ae841881b70bd40dd81eb001a01c465b8c031b5a3594600834f028a051c68f803301b636fc13d8341069a0aca06dc0c7039e04d42ff8183030e036c6c282cb08650bd60dd800d00e232dc09d82f4869f01c465b81bb001a0bd675a81fd1b0908ae24b85c08003073c2f0806d0002000c09a41cf861e09b40058be306ce001c11841bb801a01ec0388cb7180636b46b28c0106aa06ec6df827b0682057c0528d85006a073c04f86111b8a08ac0a28d1f0c6208ec15982b70aba0862115c181099a0d3a052c34104f63ad4025824f0149073e03685e304520bd40a28d1f018e073a0ddccb70456051468f80c7006604d41b38183030e18546c285e50096093c06d82cb037612ce1078dce8867012c12781ba86cf0c3c0a8812886ab003403d8071196e36b46b2813b045636fc13d834102be060430884cd1b8a0d3e1ce8dca85eb00d40c3805900da0bd468f81050ca234fa17ac5e30a3e08a42f08075018e0b4c25581a90356037c11d836705e908ae65b8eb51b0a300c600826d061e08ac68f81499d8601240a4834d84a61702115c22b0c6617b401a8187018e0b4c318861d035608ec1b182f5812601346e04071801a01c417a8d6519f207ac6d681111a3e0d347808dbe869b04f401c80c704da0c3c0a8862f0252060c0c386150c3236142f28fb9008a036c11782cb0c4d0c2e293825c85eb01c40f582d980863922053c27b02da3a0a050c04304f6083475a824f056a025c2928e3e80e300346d68d6500e20d040508cf90216044469f8d1f05b2027c053803905e90b6609e80c904f60b641378dd10616361410683118572154c6e7430b8072090c35142d98cbe029e0a18d8481430d0413d8c031802044468f80a1013e029c6c2820d1d49029e021834104f600fc318823b1ef2029604b82b7028e14942e040a180c2057c03d80bb014209bc1fe8dd08143359403d80750ca901c66d68d65001a36fc187807119f202846c2820d02160bac43840a1830e18bc16c40719aca36fc0a88dad061e003408581111a7e347c0648ee500e218246c28f091d6a04ec0944071830e09b4063803f026a194c318400d801a35b46da807106aa332c0528dd90ce235240c4807504d6017418580a1017a340403d80a71c0210cc6fd84e90c161edc11d86250c5a3b0c35685671a4e08c429c80c700660c442a484b71cb20d3c1a68dff0a9e170c2ee84e6886701ec0538e011bb209ac6158c2d07f20f9427287b70c5a159c29c85490c450f961fc83948617062403a826b00ba0c2c680803100da17842f18be31f1608a41168243020a363c69380c7027a12ac06e8089068a10bc1e483651bee0dde0298376861705a4031818904d6017403d83e509ca0c2c6ff85db096638042748dfa861701ec03a815308660fa41fa830a88673ec42ec86ad0bc208b4036823b00663b0c69343e584d6182c3db823b1dba3b0c2f48d27006601b2053c16900c6029a1aac00d1b6a0d540f581ef1ec2363a1aac00d1bb236d46b686710216352217ac2430c610ba601f81cf85a6036a095c35506f500361f2800d03e635a4132812b01820bd4661412b87ca00340f98d6904ca1a6c661812d1a8a04ac67e803100da178c11481cf02a637a408681051bce3494063813d01ba10cc6f08cc305d20e746f142e9880a18da0e7c1f3198600c403685e3045217840058265025a35140828d25018e04f4094831501b504ae00683e504ca35a40f9869b198604b46a2806300e2057c60c8c1700f600bc09581531bd2176c6f681051a4a0cc42f08f0f039e13942748de3080a0894014835d06b6040c17482e30b0d176e1448e62896710141ca402f80ea01740178049009601340368d251b1637842f180c7030a0b4c114851f096e037c1b381aa825701ec13281f3025a3514031815f00ea01740828d25018e0cc42f085e9001617642ed83e90cae02ec1448ded07ea37a4264812b09651a8e16986a1810e036c2f285ee8d3b129477781ce8d370f9400681f31ad2099417ac2f5029e03d217ac1111a4a031c34d82f503911a6e3148e671dca03d60858d44801b0f940c48265001a090411686331f0e07cc254400d87ca00340f98cf50312099407a8ec304760d1a07ac00d19ea0f940f9807101ea329434d8d1a81eb03d434a81f3008606241328157095235ec31286ad045a08ec049817b02f23a4207ac1f304ca03d40888ca5020a03044968d3681eb346c0f980f5194a1a6e349833081eb03d434ac10b1a6d03d613280f48d271784345cf0f0951))))) (q (q (q (ReplayFast.packedGroup 6 0x36e2ff8605095614dc1b181aa819701d461f800500d20864053c1cf1d6901060c480411a5500be0008007005e3294088809d1a36029c0f7816a814f12a43148e67021634dc0628ee4805f0034780802e810f170403ac253051d00be01780070002027c0888105014d00be0038189001a000404f802f010e01d205ac1890081021e09780870ce20882043c1ef1c263d6c6cc407599ae1884649402f805e04ec09a8075010e042c64840879d6a042c0f78caa80eb0624053808703123ad47bc823b045a18cc5618075051a02d2043cd07010e33ca053c18919ae326c043c30f051a1cc4118402f8276029c09a802f1d6a0f82017c0a7027604d4017810b010d029e0c48cd700830c3c0208230810f055412a866b007e3de4038c23b0c6100be06d8c928003001c00680011ad201c40fb80871a4a029c0438d25028a00ba053ccfd006201b42f08f2b020a0542017c0871a4a07dc6b48c19182e00bc75a8093012a362c11d8253030a00d47f585e10bc63cac28f84a50352351416580cb045603c2043c1f71ad2031c019806d0bc608a432481f7006601b42f1851f027604f467e802f1d6a024c6c5823b030a3e6a038c001001a01c413d8cc301ba029c1a082b3022235a467e812d0476349401c80870bde042c5618151894a3512096c13d02223492091c4070449037606e82d9198504761608e7081bb330c053c2131bd501c600680011986001c03881ef011101c6000800d00e2001a052c20d02160bac43f40719bbe35a466180710113050c6c54071998609c40c281c90c52399c14680f48017031c1744001800e0034005800100e2022467a81f7006209ac0c4806d0bc22f8c1188317045902260fb807117a6001434585e11fd602946af407183ee0224038814f02a6001403d80dd023a018c0538da318de029208ec155176a029206ec6931fd501c60fb8071011309ac11f85e100da00c401983890cd501c613d826b068201c42f0823f03e20222038c15f068201ec13d80051fd60224036807100660fa405d806302aa029475a8145172d02260f58ea5057215746d2400180160004003808903ee088c67a408984d606240fb84a90c4a3b7435685e9045a01b411d8033053901de7d480888003002c00381f70016001c135818900ee0174006812d000205440b88d07006201b42f085e317c63e2c1148231045a04740918243020a02242558d991a560f241a280dd085e0d941bb8e0c82e30544135818902e23b0c695803300da17845f1830d0461073e0a385c08003001c005826b031200040e78231061e341c111c0310d2601b20e7c26b00ee017431986ad1eca3e1c7d8806d0f6e0fa401b80310706139468484b51a1900060068007001604b4135800102e2018c135818900ee01747618d2b018e00cc03685e11e1e176425587b707d20d141c382231c210006135818900ee01741878001046204ec31986ad1d6a3d947c38fb11fd601b43db83e9006e0e0c2728d9d096a3682096c26b031204b46a7830f000208c409d86331eca3fac0368d3b0062073a096c26b0259073e75a8cf282e308ec12786611b31002e0068f01001505563388d3a816b07bc69d407184d6062403b8ef48017001c006800b1ae2329403880b50d2a051468d813b02aa0314772860904520ba40b5cd5f1eb635f2038c071016b33d434a8155016a044468d40b584d6062403b805d0072031477286090c1e399c25b8edd049a0d140e883e9070e13941128d7680e309ac0c48eb51ef2357c11d81ef068d002e003800b031204d40388cd70c5e05c405a407184d6197c0388d99008a073a038c1890c5e05c40384135810609ac0c4813d01b6335c19e830f046218cc561828d020a326a06dc0db022234aa06dc26b03120c3c118863315860a34038c10b02223462005c071000e06240058cd7026a05c406380b599360414649400b80e2001c0058d0702e2036a005c071000e09ac0c4800d001602d40a2812f02d618cc116823b044201ec030826b00ee01740a786711ee207ac1f482b302e602ea005c04300e2001c0058145025e073e0e782218216353a0e7c67103d639220b5cac3021601d2097c189026a05c4063866c80e301c409d800704d6062403b805d016a335c648830f02a201ec11886330d5a2b0c7d8828d07d2326c094c063069102d6003826b0312003405a8d07061e08c43198ac3051a036e0858cf2816b09ac0c48eb51ef208ec116863315863e1c0858075051a34ec0f784a880eb12946a740718276001c005c00d04fa02d4135818900ee01740058181099201c466b8ce519c60c3c0a883f502d501c6006810b05d601c453e8d0680e33de402182a11c91002e1358189066e0a8c0058d07061e054430f823080173ad47bc8cab19ae07bc0674007801a35946d68071196e036c67c8007025e09ec05e8031068208bc03a80a304de37440e785e10bc6002c7c58087044204a4064826c80eb00346d6807101b633e403a800685eb156c2e0426d820a34fa117c3411aca32dc097827b017a00c468f80c700ea028c1378dd1045e073e03681eb062101d66b28cb7068204bc13d80bd0062197c6c281cf017a0d0413d803100e908be2f085e300163e2c0948221010d073e2f18f8b010e08ec1a6412f84f602f4018813d1a3e0d040828d3f0c9601d603681eb057215746e7400780e2) (q (ReplayFast.packedGroup 6 0x12d603d807f055612ce0d9825687730ee43948179064a1bc2255c11105bd0ee60bc83b8895316741e5447d8aa210621dcc317077111e623a8e84887b38dc2e4443389e610be2e9843487c30ac419a834287870db421a43b986321baa1d9c07b00fe0abc1c34395875a11f21c5c421086d0e26018806c870f149c12d43838b5a13721bfc4d309bd0dde01080a902050dd613f819303c50d9e1008234833722c41b588a8833306640cd858686cb0fac1a5838b1fee0ee21b1c4c709710d7607482de86ab165c2e4434f880e0e521a6c55d06930fe420a4347868e33440fb8dba868f07cc0ff8cbc867b1804364432b89a61382188cd271a521474691430388f60eca172c4fb03d1089603f82810175088626b85a10b0d08362cf82210af20b6c1068313062a251418c831502f21f92106c2e5044208940bf857905b6258c10682e5864608942cf81790ff90836112859d044208342bc82db0b1e258425181790fce0c94470830d06860abc172896b0d6614c4181430d89460c9c2e586e50613175c23184be85cb0a2c15782e512d50896110857905b6167c112831b128508962bc822105b6256c184822514910c26190890906462044522859d041a163c2b4857309460c442e386e50bae0c342e085270612293a188c53514990c3624c8a4308ba12f2112c57904420b6c112895a860738dc2e34225864605ec4084221844a0c0c2cf8943060608842cf831b139508860bc83030b3e088419187fc84430c0c11280d712c21f9c19288e10442257c127817f12c50886112830312c208842c785690ae611cc0bf896309460c342e08527061225aa186c96112c6128c2468497087a12c44ae896508c60dac70d43098a6239ea181c225062a0c642cf87e5044a05e418a83130b3e2512112c59f0af2073c11282e985d20c4c18c87fe85d31ff418f89ca851f128c74a428d90260c7c52142258af239c4076822101ae163c112832506320a3414782e9049e2432174c58f044203b42bc8e71044a0c9418c828d051e067c06b859f05d20d0c19382230b1e299c17a86971c6e172429a8a6a85d30a2c15780d705d2275c17ac4d109bd0ba634f86990ba61ad414e8a6d05cb14c42a6429d883e117421b428f833e296448584a314ba134426f86971c6e172c2e383270a620d0c1578a5e851b167c112831902fe2752136c4d10a62137c27682558ad61a5a111c41f044508960768579039e088406b817f044a20544098817049f107c22e84a3049b3a2421b42258af203b40e7859f044a200211fc6df09a208c634c84de844b15e473881cf0b3e163c401841f033e201c11788090612134477842218b3e16742bc8221063208940e7880a845f1174115c4a31d2d08a62eb86e4844b0c5418c831312f205e43fa422388ba172c21b86770dc108862ce820d8b3e27620e7c0e505b5028624c80a0835703b416d41718af20b6a0b5c0cd0261055629785c882a7067c738415180a20de20a4c375002e0dfa0a3c5dd0a9d04d62468425088104be3658e8c825b19d434c84dd0aca10d2093c42507dd03de158855e81eb16342e040ef886e037e2e986d30b51037633a84a30131036e140833281a71b2c2d440cb8366047205ac0ef07dd029e23584c2814b15a42e040a181ce110204ec5b10d11026e155834281331a3c25f4097891e110a044c05b08a6184c32d80f6810f16340e0407580ea37f41cf8df480eb0e6c1ce8df88087010c04a40718a520f9a020c0d3026100fe066815b027e04c201ec1bd037e0b0c16d400d892e3a7a005c4990b81001e1ae835b0b0d00161ed85c0800300340038001013e001460b8c190016330c05e8cfd029235a460c8c17007a01c46c5403d9a4a306460b81f1007a09ec1a0815f1bd6157415b825300ea132c09d8180807b07c40c28d250066031c6ef802f1a8a0b4c0e486250c5208a429980df060611b40868de6805f0a3477781c8801704440038001000a002c67e802f1ad2027c0068d25027a01d4044402f83de0b92005c111001a001c0008005005e35a460c8c17013e349402080a11b1600fc169803d0276002c2ff8f2b094a03d201ec18502163de46a2823b007a1292017cc19182e07bc0178d8a8083377c6928041027602946c58075830a002c0e48f0f0bfd01060858eb51ef235146c5823b051a061401f82d3007b06a429b860e805f010c03a80a6800b000404e809f000e00340178005017a00f45e98cf50082052468d404183ee2f4c0028189008234dc25486250d5a08b411d8087012e051c04c82f5056d02665e980b90c8e35f204bc093021a01346bc839f1ae5021e5e983370d0a0b4c6af80719d6a012c0a38086808303142548eef1dc900f6000802f017a027c003800d007a0104683827b068201c40f58ff51a2101c60208d070cd60d0413d810d1a1e34441cf839d0aba342468682b71c9a08ec272860a808307dc05a403d805e001c02081f700920514082803d012901060068f01005e001c0fb8001005e001404d809f000e003402080c7006602d461f809700e2012c6cc8631047602640e7855b02f20aea038cc3f013e01d40e78eb5012601c46cc40978066062402e8097009601346cc8e0d05a618c411d80990276036c1744099987e001404c83df024d025e019818900ba032c1078d9905a618c411d8093012e04ec1ee82e91c1a) (ReplayFast.packedGroup 6 0xffa48ec32112391d7e250875e90a3069c0d288509263168426c8586925f129c2508afa925b0bf443148ed92f20c7447647ed86461fb2495c2fb10f5249624c80e707dd248e71e85a8923f129c5794151891a10941f8813506a60542487c2ad04bd243620f890386da10d2217c42f0d3d23f60d381a5109118660bd8618878711a41e148d38636234a46fc5350b2e171a422c36f025910d642286790869234e190892291930c7447948c786362ada456c31b157522a617c88a0914b15a42b684fc8f471e8c34f4899802a121a445c3250fe51b3e25185c689ab135429a86ce9103119c56a487f85620d0a42ac5d70d8d214e2d082f08f671ecc2d8480b8b3e202a3fcc5a10ff121162d6856690230be4413480b8a1e0f2a3fcc50907951fde18d8321122d1fb619087de8fd3012c04a472f94161cbc4a447b785f6227a3b7c2f90edd1c4e3db87130ff51ede18f832312fd1ece71e8e8c8f47174c21d469385f21a4a3d0c2f711591e7e17d88988f3b0bf442f479787ee0f023bdc2f915151de658d845d15f91dc61b78e748d4f1b2c353476f85ee234a3b3c461106d1d9623385a88ec70fdc20c47618b3a141a36dc6db15891d7e2518ae8816b125c1b980b48ebb11cc1f8475388de119c57b46d98e721b643a8474982ca0cca398c31b0e611cd64b1831312e91cce17e88608e630c54528472f85f22782396c31b15311c9e17c89e88e3f129c4cf469b8ac216a2053c6d30bae029a25dc69b097513b60f784ec8e3b174c34f471b8a623aca389c31b10551afe21086898d7e10da201c4030a85186630c86888e031ad42a546ff8b2e14c42e346fd82263a1237bc9ef05ee2202378c4a109462b32375c4a715e91b86029837a8dbb0c8c3ff46db85ee0be446e46d985f21da236bc6d7062a0c6c52146d792be0c4c4b846d588ce3aca367c38509d51b1e25184be8d8b036414e46c386da39da35fc5d30da63a3222bc0f308ad1aee00a82388d6314bc75946af85f22a82355c2f915491a9e23085a886ab14c41aa415b82b602ea352cb2105f22aca351c2f9155d1a6e18a832310351a563fc831912d51a4e17d88a48c330c8c18d88288bfb17f430c468b8d160c8c18d88208d171fb418f89708d131fdc18f897a8d07118c568467388c62b52338c2af068519ae335866d86460c5440b466b92c60c643f846698e8a0c8c37b4661862a0c8c409465f8fda0c644af461f862a0c8c18d88108c3b056c09846198fd20c644ad460d92ca0c643f945fd863e0c4c3f344bb92d20c643fb44318ff60c644b640878b76021a138c5970c3d00be138802e82c709940b1408b8076022a02ec05d0bf90d8e30c861c84f709ec78f416182c20d8a172c28705c90eae05e860c801316d409b80291df602dc7e1816500110cee057806100ce0eac2da80b3067612ec1db42d5887610d416a84308cb713442ad46578a1a12a232ac4d30ab5079e13c81e683cb062c0f2465385d61da2100c58505e107461008f88839306140f781c8831306240e8428d851a0c4c18c88208c9f0c4c18c88228927124c220464d89961532325c18d037d192621284468c8f1364016463b8b2238e42e3463386a21202318c033018201b22a0c18b03d114fe29f80b90a8118be317878b08ca1e22317c46b08c21e4a316c49707dd18a621084348c4f1a3c26143d7803e003c1eb83788c471b2c33a8e768c43162c23b460780ce31a22fec07304ca02fc2fe433b893a02cc057806300c2007c00d85b506763f2475684530c0e1e42045c2450115187e29884ea8c3b38641cf8e228c330e6c1ce8e1c84d709ac3db46158a3e18ea309c2451d8d182e1cc8cc88ab3162c1bd41ed83da32f2282c5590a35140628285750a0118262c885c68bdb0db420f85ed1d29181626884dc8bff123c07a447d8b3e17aa226c06700c601846738c9d089a337a0ddc47d00ce018c03085ff0376339c64e8cdf089a3a3c3ab41bb88fa3a1423e85ff0b3e16cc0dd87050c03143c30041bb816601940fb81ff037636e22ffc0b3015e12e22f4c5b50166104c74385e5816610642ecc525082511f62ff85e9016602bc033806500c212e4300850f08fa32ec6e4855d1b7207fc2f2447d8bd217fc300850f09ca116c23e855d08e61762300c0b3083117fe2f485ab016602bc23984b90832007c007801d0a1e142438d875f0f1a1eb41bd85eb06da07043a481a51b3d17a6239845b0be212a42f4875e8be3167c1e541ed83da33422f6c673086917ae032806305820bc22f4c75b0eae17143aa45e5870a1c322edc0650bb607fc0fe8d828bb701940308cb303f2329a2ecc01f001e0dec03085d90f1a1eb438d836d03e607dc66345d980c2176427483850e1a07cc0fb8cd28bb3176438687090e2e107c1b68e95074216bc34145d980ce01840f981f71991174629c80988b93166c3348e948b8b107c74a84bd0cfa1a3223ec0b308f9021e043825c833b16042c2819c84e7061413981ca832b06540f041d184d607422e1c58d1cb516c61b6856789a613722adc36b09b908960af82248a7311a429bc36d025910c62b2843109c113ce2e8869e89cf14a4048825a896f0ee43b0875d096e134403d807f05ea13740cf825d0a520dac3a944b78772139c3b084b70d321ad405580a9066a0d0c145854c89cf0ecc3b344cb8bee1ada25bc52d0ec9))) (q (q (ReplayFast.packedGroup 6 0x127438a83d70aee018c030801b001e1d5c17d870d0bd604640bc803f01e21c6e24684468bd7019403182eb064e16843ca83d70b4a15a4030800f003a116c38d87990562085423b81c3091a149c2f54455883e11523a2c2eb0e730c9c19e471580ae1d0425183d708ca019403186e7867a0c9c17587388b8f13a431d43d780ae0f5c3a587410b1f128c0dd43d780ae0f5c33486d5016602bc25c879b08ba019c03286e71ba63884260858f0b8e13a43b485a10f691b9e1eb84770cd306ec25785690bd112be02b84a309421e421ebc57700ae02cc05784b9095e16fc33486d5094612843c8843f07ae1d7236ac4a30f3519a60dd8600895f12bc300c3150ef917ae19d85c0899f12342e044af80ae06ec19d84a309421e44246838e895b128c3ab445181b210ea02bc0570f25113e08982da866314ac759405780ae1ea430087ab00ce0194031875b0b420bac19883270a0e14ac36a433180ca018c2c1857505e1015e198874500ae1dca198c75b0c021eac08e819f0f4e134426f85ad0da2119c74e40578eb6019403182eb064e015c30087ab0b2a0afc3d3846709a23a7419e86cb08a21b0202bc06500c6015c19887450eb60bac1938773057e19a422d85eb0c021eac2ca806700ca16a419e8eb30d92113c29584e9098a1ea42678b84866319a40898e930eb5015e033806300c232642f586010f561b9c05980af00ca015c3ad82eb0e2a345c749874505f21e0c1a084b91a8e355c0608265066212b42578ec48e2b044c334c6010f56165403180610232035c3348b910f1519a60318061023203b407386688bd7018c03380651a7a17ac38a80b3070a35043d489558a161062300c6010be21d6a300c5eb0c021c522f5c75b0bd61eac0dd81eb00ce018c00f800f003a11f4747874503821e9c0d284730f261e2c1bd836d12a917ae2f587a90b260bec3a2875b058206ac16d878b01ae1e4c5c8c62f083e03ba5c7c6990d520bd45c6c521033e087c12c4b8b8a4e0abc2af4b89812a097a2f5c2fb0e8a1d6c2d085ea970f0a2c1a14b858b42141a22ec62f0f1e11743d5426d8b2e09b2038c09100e12bee24c8afa811702fc0454b818b3e11e25bfc06d0006072a0c7c045031d2dee0d98e7096f3040c16282da892711c4249433d867a3a325bac07b01020f9a5b9c36319d12dc607f82f0969316840ed847e8db32d9c36c495f92be253a586c16d0665276e21284291d5525d624c80e713b524be497897516192636059841292df097412f82a504711e863d0898c8f3f1e7c4b74221858208821cbc31311c10a6e2368b4882fb0e5c0be829a888b02045b84243888a376c68182431b211116222823d048a33fa222ccf704823632159c0ab05650e4625c844482fb3b440be8241072108de0c6823696e30d4c0164b6f855e097a5b6c281047108b628e822c96d7161416d44018802110a5b1cb630abd2d4e5a989f094930d445b448739ff221ca3dbc4250f6d24b6496897305f62272399ca490e6625c25b4c2c3058a00b25b3c06501622d32332c04d0cc924ee49d846912512d8e1fe841295e30fec2094adb9be2385c1878d80925b0be4496497589462bc2378c6f115b51dbe3b7897496bf108c2538e94956f29ac17c8ab696b7052c0b78eaa81cb039416f4b578b0a0bb253aca6b156e0be453a8a0a956f29c454d8469156d29c62368a7095b72b3c2538ada96a70ca44ee4b398b222ce2038c49b00e11ede248843e8edf1dbc3db8ab692eb26e443282fd12e92d3603180af14ef0ccc1754883949e220c4ac4a4f949e29da493c46d08ce249a440c46d11012d262338a8e959b11b42338acc8a47087c1d485228db71b6c4e44b45834e069442b4b418af23a1259ecb131ce11c0634c87009673166450c4b37881602ea393c72712a1191e26b864683ab13640ea8502966724c40164b2f88ce267a58bc37107dd2c5601581be81e703cc1754b13835e06dc01646a38d4626c2588c2f913250b760db82dc961f16a471e837e813b02741e646b385ee232a21ec43d0d65174623485d09613173c34f4aff9f0a0dfa4bec5dd0a952486490897c95df12842518aee9237246c4bb831d11d52bee073847308812486190892092f312844bc452189a6148248dc31b0642246a579c10d05e12ba6265854e95cb14e43804ae18e3a138a143c28703292b4654184bc958711a455fc0dd1ced2ace1b48469155b3a243144aa589461bfa541c5d70d792a06003850294fb165406f8e7691a70da473b48c991a623244bf4a7790b20bf44a24a7588d228ba538c46f152129ae52e8a63937211a44cd4a5d88de11b44c84a599106293e17c82fb10e5292617c82fb1135100620084b8948702b420c4a3d948611a42378a3c948729242368a4294932b3c2338ae0948f018c03081189487117c57d4a3d88c62b6251cc06100ca086a49bc49901ce11cc49b8440946f239c18e8972933b128c250899c9443217418e884293b701f403d814a93b316544f1488391060bdc4f84935893224d24e9c59d1d4125e62518a9c92d71684753496587fa1062304c4a70c11258e298854a92bf28bc17c89e688ff140c27f84071cd1046e08d847e926b11cc49a44858a1a121233bc6770d6d25566cd84531a7109c61c28270927f134417a86970b5a38dc2b586d10dfe09c42248e9c926f15dc750493581ce) (ReplayFast.packedGroup 6 0xbb24a3c2891e3d091e13b8246818715441fe80c287833f0c1e0848f088d09be13e8f9c845b09bc11644fb8aaa1062204c199047102de05b8418848f091c15a416188120582091c4fb024505a60b481028c7f14cc31f429984760a62454c0610175226610388991c91219e22080a102d51ed61138317063a256a3c1c9e90652275a328c4d109dd089e18d8321044d188626686208c0f22a4433427b8b161d6a017c185005d06362c4858b081e28f2092c5690ae20bc2043c55d010e316409282ad0b16052475884110c422d84634839d18f5049604382a50a4e31643368939002a014c11c825c810f06341cd8c6907f20abc15687830c0e15a42b882a5024a0bbc043807b04f504961fc81011cd200943084087831a2e0c05e82af055a1e0c1cd8c6907f2181c01b85690ae22efc1778125010e1202092c247024a2fc40b281fd0ca22f6a0c6c56d0ad215c415682af0a4e2d843c18555031a0b644a384fd04ba31a41ba83990f69021e0158017010d251e156893b9c92005c2404939809a19b2450cd8903fa32f242ec85d11fa228239ec47509611c9617c870287230ac410e438787221cf418b8724827f0c2c09f83868e53107c230843687230c541908728861701ec03f830a827f0044011813f0381020605680a9010201f41c849238a5238fa25ac4b5077121be2bc858309f921460ed821a870f01ec03f838682e316cc08a817107950326658851d197d02260a780c9011103960d980e49077149c1c746538b2a205a04bc0290856025c329843e902f248c2b347b58f6a0bc23eec56d0ad2162428d85110412141a3dac10f18f50eae7d483aa8c4f14e431347ab8b7601fc03d825b07711ea628385108f4f0ecc1dc479b82fe11da310c5890c411e661cd8c508f27154c28d47918a0e145a3c5c2fb129d03e623788ae818b031407c47838b12163444144f390ca26c40d188e88343214449c81a111950f3e1e784f309c506362c68045038206340de85bb05b2050c12d47818aba146a1eac3d507ee10523bcc5890b161dce0bf8a3c8397061413281ca8edb0e74626475b87ba05223a5c74502fe1d142c4858d0e96162c14d858d05f211b44c7474b82f626a42c4858b15b2036441d47458b12162c51e41a78b1a16242c58a6b1276069c3bc8ae2808f011c331466d8b16198a0aacaff02a9070e14581c28017162c00542e18a0e18ac17085868c570a140ca412d825a034a30ac0150c5508f60fe81ff15d2138a0f6c23d03da32ba11ec23d03ea07c46ca423d9b1207ec6dd40358182098c0c38035047a07ec14b8615035119a633481fb0cd9133e2c585b5099d1d0e2ca849f1cf11d062df825a8e7716c423689228e7339d438dc41f1cfd0e5621183948e2b12641f747058a623baa380c57716ad1bbe1418238861f0c3c53046ed83b6085a373c50f0b651b8e46b886f034e215a36cc1a1034626fa334c0350cd11b5614485428d1b00941bc46898482098c14b466d9fca0a5a334c1fb00d909fe009827e8ca7059c098427f80520de20c9c19304fe0782326c1bd046a1926160804f05b518ee29382588c5f277c17c89468c1f2da401680e105b5180620f84610d1117fe2da8491071d08862c682208bd714bc380837e8997152c26584dc8b9b045c10e45c781da0b7a2d1c3cb0b6612b62bc844e889b1f24226866d0fe206cc256458f9246138a257c5310c9a0bd2256c7dd062e205a226c807102e0c5408e87f087af16e43714355864e2e1a11fc23f06a9070e26985ad0b9a2e3426f41bb8b6a17fa0c4c053088905166b58d3508a635ba09fc2ad038504862468648813f19d432e40038242027c001859500ae116c0328063027e0bac193805708b608aa09fc4ad1cf104ce251833c8243027c00183d70e82169422d80b3015e12e4032806308ee0be43c0875705d60bc43b983270b0a0cf438d84ae813f048404f87408243000c22d805700ca018c07886d5097e1a3471b85cb064e194a078c58f00ad000e03180610006046204fc31b06461e040bc86f4800702cc05784b900ae006c007800301e2027c251844d037611740318d5b00ca374c0fb813f028a35fc68980bd0062194204fc01b001e000c078805707ae1d04090809f0b4504860dd879b013f0be40bc87808007000c073876d06321bd2001c5eb095e06ec05980af097204843008121089a015c057806700ca018c00d84651c42374c6ad85c7031204ec0998d7f094a183c76e82fb0d3a073404f80030ca1062602b846500ca374c0318d5b00ce38842e38121089a02c4057801b003a039c37781331afe053c252860f1dba06246f782fb02c608cc5a686e90556380a090c1bb00ae1d2c232812101ce1bb2090c743015e006c09d81331afe048439d45eb816602bc25c8425091a111c05080af0ee606022d1ce850da90f5e33483d71cba168c2f5857708b6028431745eb87ae39742d185770f36116c050845c8b47168c1eb81bb0db1168e2d180570eb61e6c2cf84ac8b470f5c2f585a300ae128c3c045eb85f2168c02b84a30e81168e1eb806500c6168c17c86e68b47019403187450ea10f5e3c185eb0e2a0f5c17d85a50e72168c31d87048e731ce43ae478380ae11bc1eb463b80ce01943c185010a5618ea3c1c0b312a91dce057801b02f204c23aec06500c60baa2f5c5eb0eb7128c02b45eb895e)) (q (ReplayFast.packedGroup 6 0x242c2c2857f0af2160c162845b08e6104c589818f090205e404e80b1015e12dc1f086f8896f1d3c2d480650a9212dc3bb87428e9f16543ab474392fa1b4225bc0650a22086c14584b70df30c6437c44b7896e3a742d485950f2912de0a386d08827242c0bc816908e6020c04e890b02f23a4c209859511f60c94401441385be242c0d5858512de05e40b4845b0106067c209831706321f641b587de88270c5c18c858f0fbd0a1e14381ab0b0a03b416f841307e60fba209c28701da020c7498499062e0c643e943f380a600f2170c4a31cf10a1e1dc81ab058a16144ce80ed05be06e4016896f050e0d6c24c82e105be3c043f482810e810b8607681ab058a0ee44ce82df037200b42c2896f092619c420d42878b1606ac2c2857f0af2160c75083b901da0b7c48582e1050e0b144ce81b909262e2c2c2802d12de106a143c3f301da3a4c485858b035616142bf85790b063a841dc82e10826162c14386710a7d0fce151828906850a1e2c185790afe1614281828710dd0b8628d85170ce21edc17043b9835615e475085830afe16140768e930b16009405584b5077212040ca84b70766146c281416981da0b7c0d5858507e6110424b85bf058a124c749899d02d2106a241c2050f51104e0b9833485030a0440e416980a605a40df867102e6104a0b4c2b110fe2d8c24181690231104e20983cf81720cd204ec319062e1f8a041c17f03561614076808307de12341f9845b0c5a26ac2bc8ea105be067c74983cf14fe295c5378a7906d6027454243cf879e29cc3a18a66879f27442ca874314a602161b5858e810703b4749874f035615e475082df033e0b142c1857f0b0a26742c5836100a62924042890b0efa007c4b7891114fe225c52b83cf0106106c75882af0ce2149c12d896917420b8428b4911935603b416f8e9306c2067c23789d70b1e16544e8477d8e9a00b2042c08502f2062648883251031021607682df00a60d844d58e930e9e06ac2bc8ea1033e0b142c2899d031224543be802d12de05e452b881f010a0f3a0c4c0ed05be3a4c3a781ab058a16144ce81888f6f14ec4a3418980a60d840cf874d031200b44b789cd0ab62cac1e7849d09321edc0418b5a965723d419287fc935703b474989d4933b0b0c0d544f389320ffa0d0c1a109e5056e7d6825880fb01f40ad471f933a1c7c4d54b298b1628f463d420384063d82131c26304d23792590c0a906652c5e71a83ee961321dc50c82fd13c50bbe16082ee8b0f350c6a6851d1a9110b62da8587085710b4215802c951b0c7c18c89ca90f728d443d82fd13d120963de87ff05fa203a3d0c7a11519208e230846b11750e8e5c08825104627ec4108b09158507c626886790b5a16bc2dc84e1074607c42774b0986da209a4fdc59f1d411fee18c83150ff5242e0d982de8fab059402046a194520e14507424189a20694270413d862a1f52063c325121500e601c80bf0482031c09e86a09393142c2af409f88be39dc04f83a0938f2e1c28345c988c6108c24f85c881ab0b2406a49c18a560ef2346c0110d190e260d681b5005902f605e83888ef71dec4c3479f91ae2aec17b89be8f3b1e7c17c879c937b2c7c46f8b20936b08247d682568c5f18bc4fd481d8af215c42bf858508111a5634a8315064620724d2c32306322582068c0d102d106662c185790afe16140cc8fad0dde13fa4cbcb57088521564b083190fdd027624f809c81c7038c075802c8d9f117c42a43bd8b321b3a04bc3bd012d1a2605f86888ca3164c328497b8a5206ea1f6c27907d91ed611d87b492df125c58b417d9e0e05f231dc2af0c7524c62938b6e831f01840c7469b8a4e25ba163c2c712610d6e1a8835b07dd184e05f8612840315dc100412d86de11ac096455b88de12f434786910d321b3434d855a8c330a2c2a74525961238a2184c3091e9a25ea184c309139218644da89a5032f128c2cc81968613269430c89b509461494184473986da1ce236dc38509461ce2292c6db0ce226942928619136a0c9c1154457883a115c1d643098612271a292c61908c626d2184c619136a0c243728aa5138221ac23989bd0ba2265a184c619061226d2267c525099d23be47786c28ecb16643b2496987fa251a30cc17f0c3123be38e84dc90d7167474246db91de0c5c4b446938db61a4c43582fd12f529064ab89ef05f229022f0c5e1165214d459545e18a5e14c459344fb87fa13ea07dc0bd006201b42f08f2b02ae114c07d4ba19f5a0d1a21ec43d0a950e562988394973f125c1f84b9d842a2e6614281e896832d047384b979d260474074823497270d843294b918652172a3ebc41f0b2a03ba07ec0fd0fae0c4c3ea40fd863a03f25c6c32506322452524c06714912d5e098813702ce10fa0cdcb57033622aa5c3c0071cd1066e1b4819a970b01440954b5786da066a5a6c50d0be10fb610381e286070fb41814b3381520602585c2c104422cca583c527099d01260248094914322840fb81ef195d2bfe1ef85568027009c00981be95d7149471d490f8a4e06d44874ae9884e2d2256cc3730c591926324811c808b013c022811894d714a412f4a6195d6128c58344cb95de2c2a1d6c5770b0a0bba1cac4d1099502761d6809d072914b6296854a908f211c199477188c21dc24adc16d097125560168e3506e21c52176c5830aea) (ReplayFast.packedGroup 6 0x73c2c280a105360c74493464f836603942e3846d05190ffe32783ff0ef9018603080fd1d320e5a030c1b301ca171c3b9828d0f6601823c4c7ff064a23da3bec64f14891dde48b832510411dce3b98a4d063220a21d4c57707511dce18f83131035050648581b3055605047d684b3822208520ecc1d9054208521eac50b136a13e41ea835e8807160c2bc858506be100c28341998542085a021c21d0332010c259476b8afe2dea30bc50b0c2d184e1b689f285bb16345c282dd025501ce03986128ed3119c5c94767833e2c3a3afc5a50ee51d760558b20892703b45b58492826337c43428dd4804f04c4013475793320c5452f475594420c8418d88488a97152c48e88ec8ea31fdc472831d12e11d3e4d3831b154d1d0e4f4873786362542396c9a106362a82041c36101051cae39689988313062418b83190fbd01860308819063e292a391c5290e4501861898319104d009e0b4802700c11c8e2c681b305562dec0cc825886bb06dc1ae46fb8df61f4418b87e68e2f0364394461f91a2119446144418ebe1102046c08d121d17f630f85fc8e2300540d68b888af7149c2bd863a8dd7298425086ea8dd31ba43e0831d0f711c364f582f912a51c26384832306421ee2384c7bb064a210a2a0c2b1043a086c2a08285068505963ea816502d705ac16d4397872e0c7418988f4872f272c18b88f6844f089c3da839711c51bee192831911c11bd62bd8258819b033409a400d8a520032379c921063a0c6c47846e9864a0c7c42446cd93c60be44a546af864a0c843f3464791260c643e6461790fe0cbc0bf8173066a02e429e80f68c1f089427f443f867610fa2f4c869062a22422f2c2fb138503e641180f88bb7227c18d88648bb303644cf45818ece20c22bdc7e904b5158e5c5826f0ce1103620680ba833b0674001454b863623b226cc2f9134503f607e854b06320c9448444438056005c0df4441923e2c12066c425091a265c066844287ff0c7c40a4371892e0ffc22083f106e2038a1ffc497084e03c4071837307fd12e626c856282cf12e40b384428ac7160426b80e30881152e18f80fc816b039c05a42c985922dc2290c6af1341144e40887f28a0b0c7c191897688fb0b04749811b1ce1117655c82f913750ae6297854a81ef176407b404d809a024415c40638a5e018a041c49b010511160a4835e850f12542e1418f81da063c143442d8d2e15ec290442b81da3a4a214cad900590ae624c8135088210a45ad404d893204d422083ff0852109c02641ab8572095a05ac0b5035501361bc804d16b50ee62c08ae8875316042c289c68007000c58b4389800610b219dc00308550a1e0018286854b000c1c440e38006038a137c00312d1089600186468387000c58541bb800609ba0d5c00312a905a6001860e8267000c222413180062da2096c003166d049600182248243000c73e411b8006185a05dc003017500b6001802c81e3000c71a40d383fe32d2059c529071d02c62c682c1170d02be1b7812d0ac2158c21784dc813721140694083812201c40a583a9023501f6089890a80cf0c9c04d40658a52024412e40638bba070c2a6406180062cf202bca830a95007e1b88b9e803b000c048874d054a126c0a5840d00f9006e5a0800f82260b7a001c5130006003c23e87570a2603c4007c01f0a26015c00d800f0e1a11942ca85a90d9619d400e80d700ca1d4200ec5130036018c03080830039003e289800f015e083c05887770242019403386f2816302bc007820f01620aac289801f0eee015c2358e8d0d9619d405980d702430b7c00140b3853a1cac19286f480cf0c643b5400f801e007e05780b100361c8c15587370eee0c9437d400f8162019c030801f001e048405981690a26015c237837b16e5048605980b102fe006c23b80ed010502be05780b3835602c2057c0b102fe02bc19d85e5001a2632057c057015e02cc3d7878f01eb11a431340b39472015c05984190a1611bc26186910d9a1a3c33a8e9d0b521eb43c68563078502be00d833b0e46144c02b85e5131a11bc00681bb0e121c4421084c30d1e19d41e18716810702c40bc8003010602bc18c86e8815f0ee4058406581da000a00ec4770231006e00d801d0b7a144c02b898d0bd2125c3d2878f084211a4261868f0cea0f0c3d7401d83d60194030801d068e176c3ca851a803b07ac19d806500c2003c00e80af01ea14143c488a0815f006c0f5833b00ca01843a188a10ed21414092401b816205fc00d80af08ba11dc2ca8057148e035c09080df053904863aa875d064e04ca057c01b0162019423b874f0efa1d5c0ff81f70eba0d046db401b8036144c00180ed1d261d5a00dc51300ae11942ca80b1015e006c001817901da04c47498e79093a127c09047958676003c00e8743082606fa3c4c251037d1df60308065197202c40f98ccd0eae0d043ae4125824a17023a1c00f003a0702092c06500c604922edc74303ee176a3bbc17901611d661b684d111dd144e0bf80b0824f123409341ed8a2607b23a6c09114d504860908758870713441c140b196ce1d3418980b08ea31c3439487088e9f11b423387888e8701842ed81ef0df307cc65444b790d61452209c52701e902c605880af00ca018c53b875087c31fb444588ea8773063c0d5c17f0005063e2c581ab05be020c0b483b91d26)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c57382e9164905061c781410a3614542ce818908ea163408985c305b5062674982c10c9a04241784141828215fc22741418a3614540a0814f08ea16740dc81b10b1a0624278819305b616140ca41b788f62bb20c9c58d05ae038427b41898b3a044c16d8583058a141c36a83430546150c2018190829f074475c83428283044c74940cf87ca2dca01acdc30736371a002c005006a033c25580418b4a0cdc1658143040605fc51e84771baa38140f98f61036608dc0984035800a0104738811d0586033c01a8043043a086415381e8806b0b2c00285a50082047416f8e710586033c017c33702fe044c01f8105147a36046ae8ce91b4e053c0fe802f1c0a00d40b18df103263752017c341090e385c0178dd4819f0024002404585fe1a143218c950c723282020c0050b4a0cdc165800902fe28f423b802703d606dc0d98093031219ec2f3402782fe11dc51e8ce902e60cdc16580271c0a07fc02080130282040c0228235019d050619b82cb0c921934067c64b0261010670280c103fe05fc19b82cb047606c402080cf1baa099414b863d0be60bfa067c1e101721062051c0c104ca0a5c31e8f651f0e2dfa020c0c103fe0cdc1658e9305fe04142f985471aba18f47ae80a3052d009e0bf8477147a33a40b983370682091c70b8df10082360401382b504f237540fb80ce804f05dc2c68251004e1704063c3d9029100262d285110086146a002c14105be04440a0811d00120b7c07480d71ce20b0c002817302fe044c51e80c7043a086425a82a71f1e05a40f4838d09f621ba063cda719d207f4063414182fe0cdc165814103d60c1c29985e70be618f400481b3036e001451e847701260d7c0a18237061d0d7e23b8a3d03d60622187cd151be21a24702418999d202f468a4141800a00240b98f6102fe28f423b8ce9028238140ff88b7118a243446b41418682091c70b8df10082360456d830f14de243453f40c7916e1cec46b4027947a11dc6748e4b06c500163af8005096a0d7401382df01ae39c42c1858500121444063817f147a11dc08882151f5a05043b38ec3048505060a0814907a9031e00280090ebe0b7c06b82ab02fe28f40c480c6800b00243af817f08ee084451e83b10a2206dc2c6841b12ca106405683f907ee009c26b84830aee0d7c1ec800483131cec0c4476792521cec49e475f8012146a27bc4f7000e06445c340b185821634058800703211d0e27b8006801300242d142919ec20a423a0c1ff03fa07dc6c146d58d361b52004c7430b3a3a14004858d02fe044c16d8e930b8716142bf858303290f8e0a485c307c61d023a1c0090a2914766628ceb0a3a3382064c0c9196d1a9e10d8b99068502de32b83e502fe0d7405b841b08323a1405683f70aee15cc2ba80270d4e0d7a004c17f001112b66608cdb0a3a3362230cb9d06850146028805305bd002600485a306ba195c05b8e85096a15dc2ba802708320f941fb835e87b700dc68540b787b602dc1a181131d2611821edc20f001d0ebe64684a5191d00260f5833705960c1c3228fef0012168a1c7c4ad07950026004830384220a4608b8b40801305241ec835d06f60d4c1a2814907920f6c72b838f076e00241488303075d10f6297843c89972bbc265473b86da1e8c2d846a787b60f641c744cb95f2129c265469b81723cba0b6c16d079e256a339cad10a9d124e22f8b0288d7063c0bf846b08d2117c57b446b8ce62b7a230c3cf08310ba61b68ae10d850656061841901720fe40ca8506813f0da404f42bd9526118455041538b261654551406180c227b40a9831f1019054e0bd8061142a065c515412f812a1a6a030c4930b4a0184249846b057a04bc0bd86af0ebe0ba44f181530d4d1b7618f8802892711ac2d2872f0e4e164439d446b825e124c393812f0dba11c407386cd0ed213ca097c3970e8604bc3b382e913ce11ac3b942e986260bf417480e510e11dce3d989e88ecf278418f82fd1002039443a4743825e0af47168767072d04be2d2895f08de1dcc09786a90d321d0c11384d30ace0dfc1b0819f00ca1b723afc9e1063e200215ec5950b4a0af236ec75f0dba25123b9c77305d11abe35787888ee71dcc3d28313072e039417e88708f4b1dcc2c8831b1296253c170c46505c11dce4ef89e913ce278c4ec84650ee509760538a9681070e2c31480d7010505ae03f807b04b90106020816a8efb2a34412476b8ed61df23cac46d08ce263a3c7c467105d1e36237846715e90186030887a8efb1634293890b03660ab457580e917110af60308b0882a7054c20f83fe82a7134c34c86c106fe0af40a9476781da169448585c70ece21ea3b9c36b102d122e5448845151d104e2da848b0825068e47e885d0346238a30cc6190e991d7e18f831b0fc91c8e18f831d0fb51abe18f831d0fa502be23580ae85c70c5c3574097891e025a068c2e301a11c36213896e838716340e1466993b6219a329c4670ca5160606086688a471c3451d406580ca148c03844b38b0211ac232882e8087010c030818f0ebd010e030817900c2063c021864f018e1ecc0c4404380c20d7425a802709ae063c0d9890b16f60aac0a080430b0a05241ea84b2818f1c8c18c80c68e47204c18b87da8c9f193c19283171035193e48983190fc1010e1558b7b03661634391804280c3018422d864f01fa) (ReplayFast.packedGroup 6 0xc7c189881e818f004406340c9870a1942063c02506f62dd2062c749161a111a05cc5a5147902de1988506813b0544066407d91be14d45c786de80931d8c1f3404389a213ac12a84de804300840728001072d00f613e82b6804302040d98021168201f40404021810200845bd857f050e0084040876b0102242c06b81b30b8e0004197814900860184044803d0a22178429f8e1e807b2dec16185790afe161448581b306ba163416584e5007a02746cb403d816e012401e40b78222076204ec23b03d60a8404a82391a0a377401d81870352186c28f8f0f0bc609ac05e8dbd11323352010c08116f60274000835d058600840d985c71216035c197804300c211dc51e84b1125e3852021c78316a6010c05b836d087619e42e985ad0da616a42b084dc813b02040d98b7b05860d74097841a8113022404e8ae2816f2d4c236804393c20ca44e740218086025c010816881630bd41958b26813b0da41b68ac881130dac1b68ac68103000407e40758e461dda025cb1f09462c02022c36b0009010e04b848f010200b2020c401088d00f620482568073146c0bb4035813a2e3440f402f843a13e410a40278b22163a00dc36d1585004e1378342800305e40c78000801333b40fb8dd6800b184c4fb4001800a000400484ab02863d84088817f06863a4c0b984b504de0f3c07b40098002001400983911ce20b0c004811d0af20f2c165802e80270014000800901c2013c16b801316f605fc43f82b1035e3b0c089821b02fa16cc51e801b0d4e0b9c05882dd16e5006e15888510c2d002616d857907960022009c001000a013c0b9817f022616cc51e800f00260d0c1b3801b032a033a00dc3430f4e0484154853b0c221402009c0050002044c2d9817f009e0b2c0078e73068228f419b8235068e04c2007c3b30ac500060008f5b09550006002800102fe0ac4285850f08ee05cc009800f023a39c41618460801f0014000887f02ca0014000810505ae0d740d9809310fe39cc102850f02fe11dc51e82b107620cdc2c68557018e00d2000c0050b1a0004007811d1ce20b7c2c2857f0af2035c074801b02fe0d0c51e84770c560a0407d863b0126090c42b884d0fae212a00dc00f000a04743d382df01d239c416181690b0615e40008553090e05cc0908791071a145a007c00102fe11dc0b9800f00273a4c013400f801e0d0c0b2804f000a0004007817f08ee28f41d8858d0686004c00d81951ce63b0c08282d7066e00d607d83b10a921634165803507ca1d0c2404035806a011403a8265018a00c41ed401b85ae03840278173068605fc2c683b3036202dc08d8517017214ec1fb84d709ee0494283401383160a1411c81bf0a4e096c57f857a80133a4c0bf847702e6009a000c01b000a1424004817f002611ac0078343064e010401e80170726012c749814f05b603441f9857f0b0a39cc1a181650b1a0b2c2a880c9000205b401c864703ee07cc64b8cc919a6333c65184e9011100e6021800102da0f140db80388087358c6b0839b193d010606b804f022608d407d88b31182088c4674009802611ac00280090281004e00285090b4a004c22d8e8f1d0a053c2b9857905b6013c2ae8043037e0654325802b03060e4c02040c98192155a020c549066e163416585510aae0324020813704ca07cc18381390c8504de22d80750c1612b2064c3d30f2d010622d80c900820e74131807480870d0c22d8e8502e615cc747858d026d004e00280131d1e3a140a7857905b6013c0a081bf032a192c015804281f703ec0f981f7199903ee65c81ff1b6d010e7478e850af20b6c28483930aba0d0c76181730aee05fc2d28549066e0b2c2a88035020a00fc0b6869b066a0f0407d82610a3a07cc0608042806b00d465c41419d1e0ec42c6867102e604de1e780b681f733346a58dfd1c06340c0fb80fa824b15d42bb840d0c82111205bc527055e049412d8aff0de9004e002850902fe16942a48337059616ac00480130312053c08982db007a08dc2c283f3002e012c1c9800f068605cc086861d02da0cd434d83c104c20a2405b40399a4236e46b38cfb007236ba062c0c103ea01b614f8fe500d902de02080b703e60c1c32185f31e5618f414f80c1017e0eba05bc3110b0e0c043218f2b094a051406240418192010406081ff00870a7c31f8306808336c41cd8db2801f15740024009800a0abc293867102260b6c2bf8281107615ec1ef825a800b002425580050012003c02180510366010409b40519ec212aa021c009008608442554043801212ac7b08008801f0a44181817080130024007800500a2050408e8e71043a086416182a703d2010c05b4141800a003c0d9864e80a3168c004c05105be00140898b41001202de420831915090146004819f000a064c05b800e804f2de408c400f801e0b2c0288027023a39c416f82c30a3600ba095c88109262b9a013c00f00a2146c0134051896e16ca007c00f028201440958195962a0dea09bc841064a2502095c12b0282052409b847702ee0a1a09bc38f025705040288005066e163416586630012145428d814906f6135c1e4802b00520d141a981bf12f604dc095857f0582053c3b086ef07c60004151854307d201e433385f3060104ae1bd835308ea167409589af0e7a0ed457683b6828305042d2879a8283067c00281410327)) (q (ReplayFast.packedGroup 6 0x2c0ce85a1044a00041c4859102a216a458786cb0da619d42eb80ef02d22b52077c38b0e5222e417e8a9c815f002c0c381a901de02bc0be81ab8ce205cc144417d925a04c60be8732815f002c0c380af0ce205e404a8f05036d03be00581870b4a067409880ef125a1dbc0bb85950b52128c364833d0cfa0c9c22b86930ca60d843168113173d03be1578671065a03bc00684f5077504c60d5809502f216940d7892d02621dba0d5c527033e06ac15786711e0a05e437a41ab8b4a06bc0e1876e83530ecc0b8419d8b4a002c28b4187801604962d2851a814f03e42d2892d0ede1ccc2ca80a70b51033606682fb035503fe0118011038102de146860107fd02be2d281af0ede02bc399409b82f2149c155801d8e220a1a005c0b702f2169400580b7003a0084092817b012f007404b8091079207ac11d84770762248c5be80bd16b1025e10982110e990076294849b0b16039c4ba870d02de025c156801d09ce081415280ff01b60baa04bc51104021702005c0b702f202dc0bd802102ee002c74686cb0cea1a640bb818705f2026c2b3809681370db41b58a86804f0dac0d4400b813600840bb81db016e039c24c8975004e038c1008295042a3a3400586cb0496094c34c819d06c2138c2b382cf06110a560738117009908062bf884712d5009e0cf81ad036a000c1b08026813708040108153024a06a404d86d6840302dc2d28511055a149c0bd81d1040a075c0e9823904b10746010817701ce054c0758b0f102e067c1b08215124a13cc087820081d705dc74680eb0d91051634a86b1097502de111817f016e0a540e881450b4a28f414b4145844602dc14a81db0b420b240e88145052a074414bc5290042018a0a2c17f14860aac010845b0b4e1d4c00f82a5028a0c9c21e8694852b05cc2d2851110fe0ecc144c32d081903be2948497001a02942bf857d052a2bcc0828680816f088c0bf80ef012a08142d281ad050e14442d082c9055605cc0bf858b052e16dc2df8343064e0cb405b8025015a1a34734854303720ea42c18af307e102de04a81b50042089415280bb071a0a2405b429782fe0084148c28900c7018c25d428988de19aa143c2ab0a4e21fc5b686f481d70a1c18440e38202057c1754097861205b417c86c3152d023e2da858b084a025c16380e30851015604780eb06e60152143c67d1c6e0be40bb81530b4a1a940b68abd0b96128c1c2832701e61162140c28105f226dc053899885032ad40538a9884af054c0b285a90da6175c36586750986095a135c02102a605942d486cb0cea0be4245826b05a21ca2135ca9504d62a6213cc2cf03d909c64d986c7134508c62d486cb0d320bd43fa831912cd07b633a869905ea137c2b2832305a210dc41940ef804208c40f680ef0cc108c633584b308ca2692077c2d10b223a3407786cb059e1594118426f82f204e2135ce8d0da217744b140a58ae6029207cc0f905f62972131c79918c1095e4cf89910ee226120c3c6990612195429b89808273169412b81870271095e000813880c73a3436880630d290956010813c844700842fe41398272088a090c36d02410876416831914a90746285800e838716441b5846f0b1d033e30088b0812b025408e80ce835306a417c8a8702fa2a220d4c98102fa260a04ac0950b4a033c0c3c0210ef9033e2fe8095812a033c08e818e819f087404a800103a1025610e80cf023a02540c382fb0351061e42f83230f8504c6251855a812b033c08e813102fe02540e1869504aa095c35a86b70d7a1a642fa85f90bae061a12bc695057212ea12ac5910487258c2988242838704743354131819e08740ca811d04a90256067811d043a05fc04a870905f616440e182e10261091e43281d986461f22067c00103b103360668319019d076612381d88487090c35b41d9843a076412ac7bb0632216a123c2fb0445025631d89310ce20cb435d8094848713442fb860309da0bd2111c94306321f9210ec21d08de088c0bf823783d608d6191844c844708740bf8021025d087674686d30bae00840bf84c30cd507b6010859103d906ae0d5865e83eb0bec0ca41ed8b521b2c32f8845035105f61b6817c83c3134413841d986461ef20e8c92b12a1070e47383250fdd063e0c7860c837f14b432a8988803f109c00f41b98906146a0dbc2af0af506ce2c48b28835f1e743d0419d87de01540ce41ab835202bc33541a98fd60c644ae419586460c543df419386c2000a0c7c323062a20620c4c37503d9061e23784bd06d6195425084a3079a0d941d0417d88da29f2099c133087d05de71782f9025d05c60b882fd0e4905c639f82fb0e0d05b6355830882d31b1c56f41538b2a164c26c815282cb169455b415194e20bf407c414d9a660b4c6d54041884a1234020413d8df60b8c191813c828b0bcc10a40418cd201020a0c999131e2a944c8413986460c543fe41378f1621e2098c7f1064a0c8c474412f88de2cba05ec3ab0179049614d82f90f29040e08c815d02050486236862880bb053402e411b85e2042474940fd8676070a07dc07f00f602ac0d540f788ee146470240e581c203a401640d1885a0dfa067c887111e22340578884819b1f2c3e487c5015e1f0a02bc05709850206066882b06322942010c0811d320082021c3850085032e5c88b02810300840658080819b) (ReplayFast.packedGroup 6 0x106c15685270932000c1b0800b01621a5c34f8e370bae012c49784bf1379012e13f8133093a26f4025807d014d02360738499036a06b4001837906b60d5c07880a104fe162c2d081db0a0e038c100865916b605840994065926e02140058065096224bc04680b50a4e0ab412c80e7009a3eb4071821501b6028a05ac5110bc214fc713408d925e12c407384990b1616840ed829505920edc10a85c104a62d6a032c08501ce1264010800b026a10940b780b7011a019406280b50196032405440cb8a4e0ab40ad40c98a7e17840a6408d824e185413f84990a22149c156808d04b204cc7458238816f039c0b7813503b60a5410a8f0b021a0baa042c1790109012e02584bc816b028c10c40a992fe0c4c4b640a7958a032c54240a3821e0baa042c021001623242398935090a1b9c1b086f3072a152a00fc1db10a5002e00f80010016021409e40958226043438682eb075a075c0e98ad901aa064405d408582f2007a03ac5a103b6142c307406380422e5a020c6990cea0b5200fc01f0082164474c80750536018a03ac00b003e008474c82fd0dd1018e2d486cb001614dc03a40418856007e113800b8016000400f40258b6a03f200fc00b1d2603b474c80d7016d002e012817f004a05e4042801f01f2033429480250016003c031401f81460214012800b001e169402080950a5205ac00f84970b16170408b8038803f007c24b85a101690106012800b001e010412882908083002c012804108b6003c1a18327028901060128173010a002c1a180410962029c71281f50e3d029e0cf800b004a003c0778327014d028e01281790146169451e800b08ee02a46d38085004a003c19b80950a5216442d486cb0da219d42dc80f30516037c09080eb05f607bc06489a681e728f423b8da7047603dc12f825905b20dd46748dd504ca1602075c7cf10da230c38b88b481bf164407c85a90da217742a685310b2203e42d486d30bae03ac36540a3804a05e40548085004a002c00780950b22028c14580df01de16a436886c90b7238dc33e812109a203cc17d89a709aa0c22079c8c311a20e142e584a309de0c9c22c81c701e504862f288d881df04bc17d861e81bf164406f85a90da217742a6853102420bec45f80ef119904864d189b301df128c33940df8b22116c097878d0a6212bc268854d059a1ad43608699083a18141b08b9e8147009405480950b220214005800f0a52169412f825905b2062406f85a90d9238dc05188c311a2236c1de40a38476002c01283370152021404a852904be0b6412c83750b4a003c0c4859101be16a436586990146009404a85910b521b2471b85a50016003c294825f05b209640c485e9059e091c5528854814736546578d8905ea028a06fc195025d02a60128179010a067c2c8800b004a003c05481f5046102a6097878d01520bec191893f0f8d021601282ab0016021442881db05e60c9c376819f001e05e434a8145014f169c0aa8752810b002c01280850a52029c2d28a3d08ee0aac63e8c7b01be067c31a825e81d709e413840df801600942d28591014e28f40bc85a90d9607b411840a7801e021452185910556009c1b8845b0b521b2c34c82ab004e0dc42e682ab004e0dc40cf81b509c603c41b081130c5902160bc8591001e02540cf80a7015216a4365869905ea021456540a9825e0c8c2338838814f02540cf85910556029c2d486cb0d320bd4042821c814f1e34136823f038e0c9c179821a804f074c0d68216804b00944968171004e002c05380a9026212542d08471003e02d625c847f03ba0dc2054c4670b2a16940d78085033e05ec04a40a7804a24b42ca85a505c21dba012c00b004e076c05382ad0a4e157c29e80df004a02a405a8b4881bf009c0538527055a002c2d081db0592085c0cf81b501be157c29e840f02ea02ea06fc5a502ee3a3436586c90d3238dc1bf816d06120be435287871382183a053c0a702f6088a05ac33305d9029e01385a103b60b2400585a5044605dc20d8a43014e11dc0d98c7d1245029e2d083b9124a02d431981d4804f009c0bd85fc809f06d4027407f8afe15c4491406583ae0662013c153004e01fc0b885fd12ea04fc0b280650b52139c36882810516051a013c027014e17f42d280270ede24b423281530b521b2433e8e370b96128c1938457124a0d8440b869280ab0b3c4e1402782a6169402a81650bfa037c15680270e9a067c7468b0f06120be412e86a4804f01540b2800b0b4a11dc0a480271c39037e2fe805502ca054c2d486cb0da21a642ee8065050218640cf854f05ea0cfc5878abc80cb09ac12b405582a617f4073849900ca0ab404681770b521b2c34c805503a2159c0e9819280cb039c0a981770b521b2c36886c90d321aa42ee805509a60dfc2b3819f06c201941b0836b09b61c5420e84c5059a0c240df898a80ab05dc74686d10b7203ac0b68309038e0be40648abc809f01bc02a400b824a00040c3804f024a104c08e819f1d2603b406b8e99001604842c88b0f01be03ba090c5a505362b34095837f0d3e0c7c2e981210f1d03be0778a9705fa22ca092c04f02fe002c4968595009e04940bd846702a2104404a41518b4a067c5878692815f1ae4178404f815e3a4c0768e9901ae061c02783b3016d013e0578e9301c203b41608e710362067c02780d70b1a))) (q (q (ReplayFast.packedGroup 6 0x2be2cc88df07ae1352055c6cf0dca2e42013c02716bd02a65888a92814f264c17b8a92814b11a404c40a3932602644dd40a195722a4c04cc4a30b89023e4d886b3155d02064d08aa105ee22f203ec4bd04521bfa013c5fb0d221b1a011c4690d05004605181fd03f2333a005c1f31c0d000e0088e990006008c005808080470004008c00b0006004401180a8804b05e42184023800600440058730802305e4001800b009d000e2cf8e8500060094000859f1d2604243ae82ee8007009405580110046000c07f8027011e01f47408e4903c6028418582b280fb000c013802501fe03ec4fd8b81016e01f2047c025004e000c383831b0e05009e4fd8003004a03fc0558011004617c47248027011e3a040f1855d0141023e5c080de804f1c2c387802d0e4100965c08003004e3a4c08e8043004a0474000819f08563a6404780d505d20c7c41b408f95220c7c41840438b3e3a047428109008500962cf8e85014a009c08e847d00563a4c07480e101ae167c0018109022a0bbc0218327004a116c000842b1d32000c39e808f01322bbc1db8221083a093474b8ad6813303d4378831f0f8a0a4c339408f92f217441158a8e80eb010c0848515078d010e16080af05dd009e2cf800313f603347408e8508b6009c0218075011e0db404c899f13661b0c1c2859b03e102661b682f715622a7c120871d0d85023e4668759117501d606d88ae8087167c742845b1d0205e4053804306da02c433c85ad0b622c7412083088087264456e8acf15be02d40d28042804f039c03a8027019a167c742845b014a023c077897306262582047c36d0b3e3a1422d85271d020bdc04c8aa309a2165c120808f0d3e2a742e984510bfe0e8a073c07513f61b5a03ac59f1d0a116c4fd817900e9010618a8a68804f02944fd80cd1d02167c742845b01d6039c001836d004e218c0428868804f0db4020867f0636228c013889c81d7167c742845b000619c40bc8327032a08ac43140cd93f6000c06f80eb0bb603340d2873481d703ac36b8469018a03bc55382f7134d03be06e86c2818b11a406240eb81ea039e00188610636226a06fc9fb0006037c07380ef01d503c60d282e881df03bc4cf802d061103be0d282e9062a2992075c991062a296a073c88d062a219206fce8f08b6037c07380eb01de006c4d340ef81320c54536409989460db4020809881d73a3c22d80c481cf3a3c22d875701ce038c4c740e78646038c0bc882e81c7128c11583550ce5037e00180f510c20c8c0bc87c481b7264417b8a908197165c12140c586da14e432e823d074d0296052859f018a3a12064c1f10d850316160859f00c6046a052c0a5018a27ec0018755019603243a882e9064225ca03ec00300fa033606680db05ee267c174899081b72a4406ac2e9153d033645782e9117501f63aa807d01970bdc18e88e705d2239203ec0c900fa1d441908ac3146d032648b82e91231031605289fb016f000c0d081a306361d4419c822f146d0126024841a814b05e405240b58b2e166456940b186da1b0c21d85d9106d029e45788cf005a22ea052c0010279028e6c981ff1959028605087410df2329a050c1f903de07f4659409586260c544bf40438a6a010a047c421086618a416686790b5a1382032c36d010900361b585250cb5000e010800b000600340bf8179011e167c7508064811f1fec3bf400d8042000c1c3813f015a17f40bd84188007000c0bf800b0042000c5c0800c805b107c22f89028007000c016806580ca3a3c22d802102f219ac03ac6270cc2197a032c00b004205e4027c7fb12da0c8c40f4035806a23cc18b896c806b0c8418a8914805b002c0108003005a202c01a88c9055a11dc51e806500ea19e41c1804e80eb07ac27285a103b6142c42882c900de01d4112853b0a7a140c05d86630202370c6fc8d5305d6099434e87491ae9023624d8091012e01fc711407d86da1d4201ac36d006900b6001802d06c2106c1b680210ea21a2c3b1807080ab0a9403e402d800600b402a408588d2165c36d407f86b218cc1f3407d842e086403784fb0c1d01560018021001600d407a805480cb015401a806514c639d44d4406585a20c6c14e8aa880ab231c4dc404f95820c6c4e2403595360c6c4cd402d805a2d340108035072a008407a8ab1063626ca01ac0350c0a1a5c71b856b0282078418d8a8e806b2a5418d8994805b2d34010872b0e9e117c73a86790b5a0ba43028054804f11a420f828e803b128c3824003800605fc005800317020084006c17b0e25000e005800300ca27ec0168027056209542938b07022224bc25883b7001a0072013c02d00ca27ec00180350556106c0278511004e044c1b8404f855604440ed8021042a12ec34a819f0bd500b60328003005a013c0b984cf1df6103419681d702e61c0404a8680809f0ac412a8527003900b603289fb001607ac19b83050a66179c3218f0f0c8a147c00180350556106c01685110a7e17840138d331c120dc4318811719dd00b6027870d047607ac27285a103b60b2404782a5005a12c44978183039a34847718d86806b002c00189fb006901960018021001627ec389400382f202140258002809b039c239804c8097039c24c858b02de02440a585290b82029403f8847109d000e0428065035a06d407880a108b6039c57d819f011a) (ReplayFast.packedGroup 6 0x402007c003001e010c5088a17018a27f2021c49f0142010c5018ab3064212f44fb88ff0d1e19d404180d90715010e0768a090086281a076c49f0ba102864a485d112a1003e0018e81001e127c050894912a617b44a840a180063a0400780a1140a280c26885c9057e273a050c0031d02003c0788011814a28c2007ca111426252c4fe81a506da1344210842f09c100260f5800f0022002422d80258a36000c00581eb01da02a424f8321023619c41938b390bbd00460f5800f05f6000c2388a0b015203c451a400f83d6023c012400983d6023c008800f001202840018a3502660024008800303d6023c517800f014206f400580a9093e12c46d440098016000c23a84a90e7a033c0044011822611d4254873d0012110426580cb0dd500260f58003001207940f38117002104ce2388a0b05d202a2089c1eb011e000c00380fb864605e440740ed800603ec51740cf8942129c50740099bae07bc0048da88017002c00180cf144a049450e8001129a06942398a0d05d227fa067c00300160bec000894c8017000c4f282fd0226033c50d800b08f1033e00189e505fa044c0998e81019e0bdc4a681350af2283416d80d701da093c4ff41358006287475089ff06da02145064133800628744f282fd0226288c0658a1f0b3a11e47508a1b018a27fa005c5790006279417b894d039e0c7c40240098012375c0a1800a819f000c50f401d8006086c1a3800f019e05fc43c801d10ed02a600180a910ed04c6046836d016503be18980ee816311d40924075800601d2046c0b1011904be09c8712825709bc49941278b3621f2092c20d1d0903664a880d91011048e001887881a7034c66381f71b61034e0f980d2824302dc001826f0091047e1918806823b0c54077411b84de241a054c0030152286208ac00313c1033e08a886d019e0c8c3e740cf822a21b40bc80ce822b000445383131129044e17b8006819f000c37b408f819e023a087c00314b104260018a74820f07941df863a8203000c4a740838cea1a1c04140fd8006257a07dc003026d03e62ed80f78006279c17b894e81e719dc2a640ef80062752075cb61015f31a41cd8c58808714bc0574039800618ba003c003000e203c02180030071001e00189dd02f2001a074c94b004221da073c9eb010a278a072c0031481020e21080828193117c06440e18006280204dc6570135037e2648af081b7059c25840d5848a02f2067c00304dd033622f80a6816f000c51d40b58f960c64447405180420142059c0030e5d02c60018726815f128c26083bc81530bec4a540a780061b3450c40a385ca00ac09140a18dc6028436c8b4511e5028646b86d91279027623a84790b66167428a409b8dce143c08b8540811f000c52740818006220a03ac26f00c1018e137892e8097000c03040498006148a021c31f13e100e60008958800f0c4c4f84003800e00e4010804300962e0400180488097010c00380391d322cca024c7190f0a0bf43d84043800200e600380030e8e0c543ba400780860124160809b000e07740828852800f000c02480210096010c00387f901da3a6406b8075013a039408e80810885001e024809b01c2010c07482250b420b04010858d00c611f4047800710a6041c28d80391501001e024809b011e0384074804300c611f4112811d0406077c01085a10582163428d8039000e047c27e408f8086026c2d086fc80c7000c0248021013603b406b808f00ea012c15d80430582146c03180a110a5023e024809b0086168416080a3011e214a051c0630091010e0248e99008502860838346811f042474240818826023c17e8081016e2a4a04ec0030142027457e8ae3049e2c6a050c8bd1196093c458409b9d260122021c0490086012c01080031d26035c07680750136027617e8aa10c022a4a04dc003011f20fc18f8aba81030bf415e4075917a033c46b4043809201d40108e930086047203ac0490b3e008474980750239012e0008049800601245c0804b010202d43cf408182fe012605080d5009602c4001809d016a023c040879f1d0227ec04d8049014602461b48ac28093023c294809109362b0c1b0804881472a2c45582f7130d02860258003013a02d404780810f3e118c4fd809b0142028c17b80a511a902760bc80d48137029c458404d8b6a123c059404b8162013406d80af1016000c04d80df00961dec2338527055a3a3436586c90cea38dc33e88d3015211c40bd809d019a18245af852b1392039a06dc0af00060134405809b01be065c06d409b809a02c404d804d035602c2057c04d1016000c4df88ad02fe01344058003137e02c457e880b00062c6c456830d0ce1025e25184630bbd025604a873112d9015625180ae809b01545c0817f02f6000c02640558096106a013c463004d012e02a817b0095023645689be80ab000c025817f1702013638985050a25012e00180b101aa05e4294849b012201fc02680db01be118c04b804b08ee02342d081db0a060b2426b8054811b000c06f80db08c614a4046838501cf1174591404b809602c2026c0d5000605e43968003009a26c418a8a7a809b02c406a8179009a2d34001802304560ce405040df8a422bf206dc6a316350356001818e80fb128c03e40cd95560be44d640b78d7e2aaa05ac60705fa0bec4bb40b18006246c001817907c1)) (q (ReplayFast.packedGroup 6 0x2d8463d801987f218dc02a40178032005c5b084cd18f60e7402a8e4d18d1006620d800d001616242dd801904be0f7420c851107f203aa00cc41907923964006800b0b120fa41fc851100862d8461a8bf1188e320c01880bf048a0164133815900d5005e2c48510801b067c0068017169e00641c083f9002a16242c5858d011a02cc271869f0b9e03341d040198ada15a42c480af189a06e41ce80c318a1005e2c5858d00a619b400b8b51004a09d411d8149000a0f2403140178056014c00e8b5506960fac0058b470cda005c0cf85bd0ada15a42c4858b0b7616340a486e10792031c1ee827504b62cb410f8b61040a06e459f852b00220a0c072808d01662b9406880fd00f204b400c805c8057162c0a4858d004a09d411d80530cda00142b685690b120f241ee80bd073a2e0c5be80c3037100960298558803b162c1a983d106f9003600680178b1a06f407f800b0ada15a42c480030102053c008851b003a13fc090400d8b12162c2c6813100160d0c0af800d00061eac00b820503160a140f486111149005e005800d0ada15a42c4821b002a0fe40dc401582fe1062006c3610b7a16ec1fe800d00262dd400840138b12162c2c681308023002c009400d801a05fc20b400d8b12162c2c6808d01660dbc01c400b80161624006801104121e4a008c00d006a020c5b0400d801600342c4858d002200541a7801718d2000c01282ab02560e1409040258b12163402080a6802f002c2c485530a2100560088035001a162400a820f0426142c59d8003010e000c005852b051616242c5858d01ca023405980a7083e0db422f86230eca256416980f308710056008800b04fa00d4012856d0ad216242c5858d0a0611fc5b0840706a222a462c804b002a0aac0984015801605cc01e4011806a15b42b48015002211fc5b080171c910056005855507fa1512005c0350b121634015800b0a2e2d846448e49002a005c1f68393181231a4274808f016d002e01a800b04120192005c02b07ca002c109802b0b1216346348c89181213a4090400b812200ac01a8589016e0f94005402b806a00342de85690b1216ec2728071010a07ac10782090426142c0038b6516762cfc1ac818504e62d5431286ad045a2d0c048804900fe09240154091800600342c48061010f0aac08d4085802201c2041c003113101c601a856d0ad213fc452807112762d82024c0350b12162c0244071806a01961038b60809305240448b4e806b01942de85bb010601fc49c8359009201c42c68035055617f2024c04900c9020e0328349006a012e2c4858d010e0ac402588c8806b019400885890b1618cc01a4065810600440028064810700940f580650aba1f747e781ba80cb00342c580af02920f241ee80bd1705018e1ee80bd16ed012631985890b16012401ac03500ab0e7c62c40498902005c2de85bb0aba0d34725807f02f6024a021cb830cca03aa020c385009100ae13b8481005608ca01acc7b099a11da013c0cd0165003603a823b00190096012858d070d0096056858b0b7616f406380870829008e2c6808e8037162403140118b121e02006c5890b1a00d2005cb3f16a213a45b24009801201044d140098042001445f40078ada1ea2002c0050162001a002c0070022000c0078005145a03847408a290b2e289c1b68a0f0d420322002c007001e00940088003000a27bc4f089e91d020db40734005800e0024007800b004a00440018005141228cc00d8a16800b003c0018e81000a28c4509801b140900160078003000a008c50180991421001600780270d5e25ec002800d0db900164f989f5000a0212013c5b5092220ec1cb400b8016001c0088003001e009c51680e11d02000c5148597144e283c35080cf0105009e003800f0016004400184a1004e2824234842114663a241e140278016001c74084a1001e000c0138a1113fa11a41b68aac804f000c2318423004e28c450280dd0785002601280070b4a0024008800301ee255c0018e8112a6252c02a8308804b001c2d280090022000c00081250202255c2398e81129625244a9806512a1001e00382fb004900460f5800300860004047800912b2003c008404383d6010c022c10f000f01d40034043800601140078042802300440804045801e000c022846913c2013618989ce808b000c0224043808601164f3831313a9010e001804313d2284450180ab13ad010e00180c513fa278419c822a8023000c4a480c512a100260128043001e02447408003001228440088a028013010c050800f059600240488e8100060114026832112010136001832111f6029447c4045801e3a0409281eb00060abc083804d022e052402280d28123010c16580a10012003c00180cb1422280c1908091158623fc02680048197028402182cb0012003c00181a5019603142f58a068197285c50483210122241402689f88143010c17b800313d202844f780cb018a27ac4e981148143000c17b80431d0227ac4f1805513d9010e02182f700060c544e5408388be1ce2021c12508ea000c0bc811e804b000c0f580fb021d003e23981248013002409281eb0152002409281eb0006023c007846302fe28ba007c1eb00120494047800702fe002409281eb011e002c0018a2f093e003c2588e24801f002409281eb00490026005845b001211cc23a800f023a) (ReplayFast.packedGroup 6 0xc0048007002a003c005845b0002003400e84a3157e0db4010838508aa175437280250b9500060028009001607ac000801106da0c6c0808ac301d1004600087368013005c0268022800f0044002801f001100160058001002a006400d8013000e0014013822e800f001c07c4027800e21ca012c0070f0500462ce8010801b001c0064023800e0452010c0071571007e2868010803b001c4f3401b88e60042009c005000621d2004c3cb0021001e00b800b000e002407083230041002600e8179000e002400983231071004e0088009003a05e4003812508b6004c25184bf0d1e19d473a86c506da20f2009c003001628b2004c01b001607ac0bc80070012007c07a82348013006c00581eb02f2001c11a801100260024298812508b6015a00fc0110036002c009812508b6007c58c802300ce08aa00fc011024a116c03e801e804705e43f680068043004400e8017002605e4092845b106a20cc03e882e803f001c0bc801b001608da00ec0110006026c00dc011000a02c40918011003200140098179000e049422d8017000621d443e87bd024e128c1c2871b0d890066002800310ed004e008865702f2001c00b80050026006407a83230f89006600880050cae05e400380b103b1004e008865702f2001405a400f8b2e1664004400782f2001c000860c801702c400840078022001c005880b0135002e0008003000a2162003c011000202c4080800701ea00440008017131e049422d80e2800f00440008017024a116c4d38999083e0db421a8308800300840008005000e00341898888800f002c0098021000a0004003889f01de001e005801100a2000423c859d08ea000c19780050ae6003c010809d000e05240cd8e0f19aa0e741f28e0a8017000400180210015005e0078010802b049400840138b32025a008c01300020042009c01300420112008c01102f2004e03a8094802301d4027400d8006278a003c00715d5002e0028872800f001c2c4858b0b1a009c3bc8007800e042c00640078c4231ec00586210036001c00c840518a20054009400b8022188463f800b185e09a400685bb0a92157c7ad8bed002e07ac1058c05039201bc7c3863d1ef62df413d8c5100260cdc14c866e800f0044003401b803600347ad801f003a045c5f6401f8222003200ec00d002e07ac00e827b022e2ee463b8c511736055c00983370389007600681170b12005c00e85110a9207ac008800b18fe30bc5dc8c7716fa09a41fa805b02ae01ca00ec00d002215b42b485710416007c285850707020fe400a800d00d20e942d786d10cba1a642c4858b0b1a023405985b11d1a28fa00dc62118f5001e00685690b12146c1058006802300440bd858d0b1200440bf8003025d00462c5858908ee16242c58a3d00ea006c03d80110b16004c3ad8c508037002c00685bb16fa007400d825e803b002c617800d0b12163400e8bed048a23cc169811117350076006801b9eb631ea00cc00d0b16011a006c019001a104400e40198e8a00640118b588033006c00e800d003210442de84050ade0d6406d401b8036007606f80188037007400d80238b16162423b84c70031007600c800d0b7a15bc1fd841107a2036a00dc263073e1db200cc01b003200342a4800b000600141bb8023066e05fc0828011021a0094019874518fe30bc134801c804b16242c58a3d1735008e2c4858d0b1602cc00680190036008c0128149021a04146288b9508be1d2a012c00d001616242c5858d082204240128477185d00962c585890b1a003420881090032006c011800501820f24086815d020a31445cd818107ba00cc318813b00ee2df2011c013006e000c1bb80050a920cdc008810d0046007413082690252063463f402380160e7c617401d818201b200dc019001a006c00e8c77004631942c4858b08ee0e6c208814918a9008e00185890b1618cc23b8c55082205fc0308088803b006c00c839d18ca18cc1cf8c5480370064011801b003a0e745d8401d8c660e7c5d6401b8046006400685890b16006c5dc801d08ee0e6c20881491759008e00c800d001616ec0ab801b0896114c001801d185e31840b18c05014612242af401d8b12162c23b85890b161634208817f0072027c059401b803a16f42c4858b0b1a15bc00180a7003611dc223803f023100760bf85890b1a029a00cc5890b1616345ae801d166a18845ac844b003228f200ecb5d003a0414598401d821a2d6400180d70e96040c224802909022d4200cc17f014d005e00b80050b12163400c808f11ad00662c4858b004622dc01688dc802f16242c680a8801b005c006800b0b12188400c85110a3613940f5801d16b200945a78399005e2d42012cb3b16b2002c5a385bd0b1616ec0a483dd0792031c12f8b2d004a022c20585ef02ea3e1c05d81cb050a2cfa00ec589001a188400c851b0016144401781eb0016162c00e802b185e00d4630401996c22fc463d80190055005e3108017001a002c2c5801d00622d646178c6103f600d61cd8c5102920f741e480d516f900c6005858b00562d1c5a58b5104ce017c1cc8b4f02920f441ee83c916aa2cb41f5803b017e091403581591cb22d72015c00b0b160e7c1ce8c4d184e05241ee81fb079203545bb401d96762fa41ce8bec802f002c00b800d003a1624017851a804b162c05c81a6803b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29990 : (runProg 6 (evenMask 217) (s29990,get4 s29990 0) p29990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h104 h107 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s29990 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4956 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R Z5466 u27 27),Z997,Z997⟩,⟨(R u71 Z2018 71),Z6426,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3413,Z7722,Z3413,Z3413⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5099 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2342,Z6700,Z2342,Z2342⟩,Z3719⟩,⟨⟨(R u76 Z525 76),(R Z5217 u27 27),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5809 u107 107),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨Z2662,Z6986,Z2662,Z2662⟩,Z4124⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z5363,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u121 Z2961 121),(R Z7393 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4981,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z5484 u27 27) u117 117),Z1025,Z1025⟩,⟨(R u57 Z2089 57),Z6492,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3495,Z7827,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z306 7),(R Z5121 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1209,(R (R Z5619 u107 107) u114 114),Z1209,Z1209⟩,⟨(R u63 Z2404 63),Z6767,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3784⟩,⟨⟨Z609,Z5244,Z609,Z609⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5848 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7104,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4176 u117 117)⟩,⟨⟨Z875,(R (R Z5384 u107 107) u114 114),Z875,Z875⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),Z6172,(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R u121 Z3059 121),Z7546,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5052 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5506 u27 27),Z1079,Z1079⟩,⟨Z2185,Z6580,Z2185,Z2185⟩,Z3550⟩,⟨⟨(R u7 Z340 7),(R (R Z5161 u107 107) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z5645,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z6821,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,Z3835⟩,⟨⟨(R u80 Z680 80),(R Z5308 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1640 80),Z5980,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7225 u52 52),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4278 u107 107)⟩,⟨⟨(R Z914 u114 114),(R Z5408 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1920 u117 117),(R Z6228 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7606,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5078,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5549 u93 93),Z1129,Z1129⟩,⟨Z2245,Z6638,Z2245,Z2245⟩,Z3656⟩,⟨⟨(R u76 Z469 76),(R Z5194 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1378,Z5772,Z1378,Z1378⟩,⟨(R (R Z2585 u54 54) u58 58),Z6870,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3883⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5331 u93 93) u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,(R Z6022 u52 52),Z1712,Z1712⟩,⟨(R u57 Z2939 57),Z7324,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4352 u27 27)⟩,⟨⟨Z964,(R Z5433 u27 27),Z964,Z964⟩,⟨(R u104 Z1966 104),Z6352,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3351,Z7661,Z3351,Z3351⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4960 u27 27) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R Z5470 u27 27),Z1003,Z1003⟩,⟨(R u71 Z2023 71),(R Z6442 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3424,(R Z7732 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z269,(R (R Z5106 u93 93) u107 107),Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z5599 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2347,(R Z6710 u52 52),Z2347,Z2347⟩,Z3738⟩,⟨⟨(R u76 Z576 76),(R Z5222 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u30 Z1448 30),(R Z5819 u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2697,Z7010,Z2697,Z2697⟩,Z4150⟩,⟨⟨(R u1 Z823 1),Z5368,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z6104,Z1782,Z1782⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7499 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4987 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R Z5489 u27 27),Z1041,Z1041⟩,⟨(R u121 Z2119 121),Z6508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3503⟩,⟨⟨(R u71 Z324 71),Z5138,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R Z5623 u107 107),Z1217,Z1217⟩,⟨(R u63 Z2415 63),Z6795,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3803⟩,⟨⟨Z620,Z5275,Z620,Z620⟩,⟨(R u63 Z1557 63),Z5866,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2818 126),Z7127,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4200 u93 93)⟩,⟨⟨Z885,(R Z5388 u107 107),Z885,Z885⟩,⟨Z1871,Z6192,Z1871,Z1871⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7564 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5514 u93 93),Z1105,Z1105⟩,⟨Z2194,(R Z6596 u52 52),Z2194,Z2194⟩,Z3585⟩,⟨⟨(R u1 Z398 1),(R Z5168 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5741 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6832,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3858⟩,⟨⟨Z696,(R Z5317 u27 27),Z696,Z696⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2878,Z7242,Z2878,Z2878⟩,Z4294⟩,⟨⟨(R Z938 u27 27),(R Z5413 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1924,Z6248,Z1924,Z1924⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7615,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4914⟩⟩,⟨⟨⟨Z141,Z5083,Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z5554 u93 93) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2253 36),(R Z6646 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3666⟩,⟨⟨(R u76 Z480 76),Z5201,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1386,(R (R Z5790 u107 107) u114 114),Z1386,Z1386⟩,⟨Z2632,(R Z6879 u52 52),Z2632,Z2632⟩,Z4050⟩,⟨⟨(R u71 Z748 71),(R (R Z5336 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1723 36),Z6036,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2949 121),Z7337,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4362 u27 27)⟩,⟨⟨Z969,(R (R Z5437 u27 27) u114 114),Z969,Z969⟩,⟨Z1977,Z6374,Z1977,Z1977⟩,⟨Z3357,Z7675,Z3357,Z3357⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4966 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1012,(R (R (R Z5475 u27 27) u107 107) u114 114),Z1012,Z1012⟩,⟨(R u104 Z2070 104),Z6460,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3441,Z7776,Z3441,Z3441⟩⟩,⟨⟨Z293,(R Z5110 u93 93),Z293,Z293⟩,⟨Z1198,Z5610,Z1198,Z1198⟩,⟨(R u126 Z2384 126),Z6725,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3760⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5229 u93 93) u114 114),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1464,(R Z5828 u117 117),Z1464,Z1464⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7025 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4158⟩,⟨⟨(R u65 Z847 65),Z5375,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),Z6128,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7518,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5014,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5494 u27 27) u114 114),Z1049,Z1049⟩,⟨Z2145,Z6520,Z2145,Z2145⟩,Z3519⟩,⟨⟨(R u71 Z328 71),(R Z5151 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1226,Z5633,Z1226,Z1226⟩,⟨(R (R Z2448 u107 107) u127 127),Z6806,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3825⟩,⟨⟨(R Z646 u93 93),(R (R Z5281 u107 107) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5958,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2830 63),Z7159,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4224⟩,⟨⟨Z895,(R Z5397 u114 114),Z895,Z895⟩,⟨Z1888,Z6206,Z1888,Z1888⟩,⟨(R Z3121 u92 92),Z7580,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5066,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z5519 u93 93),Z1115,Z1115⟩,⟨Z2202,Z6614,Z2202,Z2202⟩,Z3609⟩,⟨⟨(R u65 Z427 65),Z5175,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 (R u28 Z1300 28) 30),(R (R Z5755 u107 107) u114 114),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u57 Z2509 57),(R Z6837 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3862⟩,⟨⟨(R u7 Z719 7),(R (R Z5321 u27 27) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2910 104),Z7266,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R Z4318 u27 27)⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5422 u27 27) u93 93) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1951 104),Z6268,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3319,Z7622,Z3319,Z3319⟩,Z4921⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5088 u27 27) u93 93),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5559 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),Z6664,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3677⟩,⟨⟨Z491,Z5205,Z491,Z491⟩,⟨(R Z1391 u92 92),(R Z5794 u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2642,Z6895,Z2642,Z2642⟩,(R Z4068 u93 93)⟩,⟨⟨(R u80 Z787 80),Z5342,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1743,Z6056,Z1743,Z1743⟩,⟨(R u121 Z2953 121),Z7364,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4392 u93 93)⟩,⟨⟨Z973,(R Z5441 u27 27),Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z6394 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3378,(R Z7683 u52 52),Z3378,Z3378⟩,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4973 u93 93) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1020 u92 92),(R (R Z5479 u27 27) u107 107),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z6472,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨Z3447,(R Z7801 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R Z297 u72 72),Z5116,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1204,Z5614,Z1204,Z1204⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3776⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5238 u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5838 u114 114),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2717 u100 100),Z7047,(R Z2717 u100 100),(R Z2717 u100 100)⟩,(R Z4168 u114 114)⟩,⟨⟨(R u65 Z854 65),Z5379,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),Z6148,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7533,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5026 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5500 u27 27),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2160 u58 58),Z6532,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3545⟩,⟨⟨(R u71 Z332 71),(R Z5157 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u72 72),(R Z5638 u114 114),(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6814,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3829⟩,⟨⟨(R Z651 u93 93),(R Z5292 u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5968,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2848,Z7207,Z2848,Z2848⟩,(R Z4254 u27 27)⟩,⟨⟨Z907,Z5401,Z907,Z907⟩,⟨Z1897,Z6218,Z1897,Z1897⟩,⟨(R u126 Z3198 126),Z7585,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5073 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5542 u93 93) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2214,(R Z6622 u52 52),Z2214,Z2214⟩,Z3645⟩,⟨⟨Z459,Z5184,Z459,Z459⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5759 u107 107),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2548 121),Z6857,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3875⟩,⟨⟨(R u7 Z725 7),(R Z5325 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6014,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2917,Z7279,Z2917,Z2917⟩,(R Z4338 u27 27)⟩,⟨⟨Z950,(R (R Z5426 u27 27) u93 93),Z950,Z950⟩,⟨(R u104 Z1961 104),Z6284,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3325,Z7637,Z3325,Z3325⟩,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5095 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5564 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z6692,Z2295,Z2295⟩,Z3712⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5212 u27 27),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 Z1407 28),(R Z5799 u107 107),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2649,Z6965,Z2649,Z2649⟩,Z4110⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5347,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6076,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2957 121),Z7384,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u28 Z981 28),(R Z5461 u27 27),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6408,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3386,Z7708,Z3386,Z3386⟩,Z4949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4957 u27 27) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R (R Z5467 u27 27) u114 114),Z999,Z999⟩,⟨(R u71 Z2019 71),Z6428,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3415,Z7727,Z3415,Z3415⟩⟩,⟨⟨Z247,(R Z5100 u27 27),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5581 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2344,(R Z6702 u52 52),Z2344,Z2344⟩,Z3721⟩,⟨⟨(R Z545 u107 107),(R (R Z5218 u27 27) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R (R Z5812 u107 107) u117 117),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨Z2663,Z6988,Z2663,Z2663⟩,Z4128⟩,⟨⟨Z811,(R Z5364 u107 107),Z811,Z811⟩,⟨(R u36 Z1771 36),(R Z6094 u52 52),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2962 121),Z7490,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4982 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5485 u27 27),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6500,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3498,(R Z7828 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z314 7),Z5122,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z5620 u107 107),Z1210,Z1210⟩,⟨(R u63 Z2407 63),Z6768,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3787⟩,⟨⟨Z611,Z5245,Z611,Z611⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5855 u114 114),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7107,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4182⟩,⟨⟨Z877,(R Z5385 u107 107),Z877,Z877⟩,⟨(R (R u36 Z1842 36) u52 52),Z6180,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7554,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5057,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5511 u93 93),Z1082,Z1082⟩,⟨Z2186,Z6588,Z2186,Z2186⟩,Z3581⟩,⟨⟨Z387,(R Z5162 u107 107),Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5647 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z6823,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,Z3839⟩,⟨⟨Z683,(R (R Z5313 u27 27) u93 93),Z683,Z683⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5982,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7227,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4282⟩,⟨⟨(R Z915 u114 114),Z5409,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1921 u117 117),Z6232,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 Z3228 63),Z7608,(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5079 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5551 u93 93) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2247 36),Z6640,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3658⟩,⟨⟨(R u76 Z470 76),Z5195,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1379,(R Z5777 u114 114),Z1379,Z1379⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6871,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3884⟩,⟨⟨(R u71 Z742 71),(R Z5333 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1715 36),(R Z6024 u52 52),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z2940 57),Z7325,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4354 u27 27) u117 117)⟩,⟨⟨Z966,(R (R Z5434 u27 27) u107 107),Z966,Z966⟩,⟨Z1968,Z6356,Z1968,Z1968⟩,⟨Z3352,Z7667,Z3352,Z3352⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4961 u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,(R Z5471 u27 27),Z1006,Z1006⟩,⟨(R u104 Z2058 104),(R Z6444 u52 52),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3425,Z7769,Z3425,Z3425⟩⟩,⟨⟨Z270,(R Z5107 u93 93),Z270,Z270⟩,⟨Z1182,(R Z5602 u114 114),Z1182,Z1182⟩,⟨(R u126 Z2377 126),(R Z6712 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5225 u93 93),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u30 Z1450 30),Z5820,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2699,Z7012,Z2699,Z2699⟩,Z4152⟩,⟨⟨(R u65 Z840 65),Z5370,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6108,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7506,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4989,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5490 u27 27) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2126 121),Z6510,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨(R u71 Z325 71),(R Z5142 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1219,(R Z5626 u114 114),Z1219,Z1219⟩,⟨(R u63 Z2417 63),Z6800,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3806⟩,⟨⟨Z621,(R Z5277 u107 107),Z621,Z621⟩,⟨(R Z1574 u27 27),(R Z5869 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2825,Z7139,Z2825,Z2825⟩,(R Z4218 u107 107)⟩,⟨⟨Z888,Z5390,Z888,Z888⟩,⟨Z1876,Z6200,Z1876,Z1876⟩,⟨Z3105,(R Z7566 u52 52),Z3105,Z3105⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5063,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5515 u93 93) u114 114),Z1106,Z1106⟩,⟨Z2196,Z6600,Z2196,Z2196⟩,Z3586⟩,⟨⟨(R u65 Z415 65),(R Z5172 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5744,Z1288,Z1288⟩,⟨(R u104 (R u80 Z2495 80) 104),Z6833,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,Z3859⟩,⟨⟨(R Z703 u94 94),(R (R Z5318 u27 27) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z5994,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z7244,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4306⟩,⟨⟨Z940,(R (R Z5418 u27 27) u93 93),Z940,Z940⟩,⟨Z1931,Z6252,Z1931,Z1931⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7619,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5084 u117 117),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1141 7),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z6648 u52 52),Z2254,Z2254⟩,Z3670⟩,⟨⟨(R u76 Z481 76),(R Z5202 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1388 u92 92),(R Z5791 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2634 u52 52),Z6880,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4056⟩,⟨⟨(R u71 Z749 71),(R Z5337 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1724 36),Z6040,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2950 121),Z7346,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4382 u93 93)⟩,⟨⟨Z970,(R Z5438 u27 27),Z970,Z970⟩,⟨(R u7 Z1990 7),Z6380,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,(R Z7676 u52 52),Z3372,Z3372⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4969 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,(R (R Z5476 u27 27) u107 107),Z1015,Z1015⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6464,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨Z3443,(R Z7785 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z5111 u93 93) u117 117),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1200,(R Z5611 u114 114),Z1200,Z1200⟩,⟨(R u126 Z2386 126),Z6742,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5231 u93 93) u117 117),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5829,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2714 u114 114),Z7031,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4160⟩,⟨⟨(R u65 Z849 65),(R Z5376 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6136,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3020 57),Z7519,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R (R Z5496 u27 27) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2151,Z6524,Z2151,Z2151⟩,Z3521⟩,⟨⟨(R u71 Z329 71),(R Z5153 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u72 72),(R Z5634 u117 117),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨(R Z2449 u107 107),Z6807,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3826⟩,⟨⟨Z647,(R Z5283 u107 107),Z647,Z647⟩,⟨(R (R Z1603 u93 93) u127 127),Z5960,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2831,(R Z7172 u52 52),Z2831,Z2831⟩,Z4236⟩,⟨⟨Z901,Z5398,Z901,Z901⟩,⟨Z1893,Z6208,Z1893,Z1893⟩,⟨(R (R Z3123 u92 92) u128 128),Z7581,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R Z4693 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5534 u93 93),Z1118,Z1118⟩,⟨Z2207,Z6616,Z2207,Z2207⟩,Z3610⟩,⟨⟨(R u65 Z430 65),Z5176,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),(R Z5756 u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2512 57),Z6838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3863⟩,⟨⟨(R u7 Z720 7),(R Z5322 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6004,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2911,Z7268,Z2911,Z2911⟩,(R Z4328 u27 27)⟩,⟨⟨Z945,(R (R Z5423 u27 27) u93 93),Z945,Z945⟩,⟨(R u104 Z1952 104),Z6270,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3320,Z7627,Z3320,Z3320⟩,(R Z4922 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5089 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5560 u93 93) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2284 76),(R Z6668 u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3707⟩,⟨⟨Z493,Z5206,Z493,Z493⟩,⟨(R Z1392 u92 92),(R (R Z5796 u107 107) u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2645,Z6911,Z2645,Z2645⟩,Z4082⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5343 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1756,Z6060,Z1756,Z1756⟩,⟨(R u121 Z2954 121),Z7371,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4394 u93 93)⟩,⟨⟨(R u28 Z975 28),(R Z5454 u27 27),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1996 7),(R Z6396 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3382,Z7699,Z3382,Z3382⟩,(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4975 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1021 u92 92),(R Z5481 u27 27),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6480,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨Z3488,Z7812,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z302 7),Z5117,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1205,Z5615,Z1205,Z1205⟩,⟨(R u126 Z2394 126),Z6758,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3778⟩,⟨⟨Z599,(R Z5241 u114 114),Z599,Z599⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5841 u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7062,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4170⟩,⟨⟨(R u65 Z856 65),Z5380,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),Z6154,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z3032 57),Z7539,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5027 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5501 u27 27),Z1076,Z1076⟩,⟨(R (R Z2162 u46 46) u58 58),Z6572,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3546⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5158 u107 107),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1234 u72 72),(R Z5641 u114 114),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6815,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3830⟩,⟨⟨Z652,Z5296,Z652,Z652⟩,⟨(R u30 Z1608 30),Z5974,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2857,Z7209,Z2857,Z2857⟩,(R Z4258 u93 93)⟩,⟨⟨Z911,(R Z5403 u114 114),Z911,Z911⟩,⟨Z1898,Z6220,Z1898,Z1898⟩,⟨(R u126 Z3204 126),(R Z7586 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4905⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5074 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5544 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,(R Z6624 u52 52),Z2242,Z2242⟩,Z3647⟩,⟨⟨(R Z461 u12 12),(R Z5187 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5761,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2570,Z6862,Z2570,Z2570⟩,Z3880⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5327 u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),Z6016,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2920 104),Z7287,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4342 u27 27)⟩,⟨⟨Z952,(R (R (R Z5427 u27 27) u93 93) u117 117),Z952,Z952⟩,⟨(R u104 Z1962 104),(R Z6286 u52 52),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3326,Z7639,Z3326,Z3326⟩,Z4927⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5096 u27 27) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5566 u93 93) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z6694 u52 52),Z2310,Z2310⟩,Z3713⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5213 u27 27) u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 Z1409 28),(R Z5800 u107 107),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2658,Z6968,Z2658,Z2658⟩,Z4114⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5348 u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6080,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2958 121),Z7385,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z982,(R Z5462 u27 27),Z982,Z982⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6416,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3388,Z7712,Z3388,Z3388⟩,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4958 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1000,(R Z5468 u27 27),Z1000,Z1000⟩,⟨(R u71 Z2021 71),Z6434,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3418,(R Z7728 u52 52),Z3418,Z3418⟩⟩,⟨⟨Z267,(R Z5104 u93 93),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2345,(R Z6704 u52 52),Z2345,Z2345⟩,Z3722⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5219 u27 27),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5817 u114 114),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2664,Z7001,Z2664,Z2664⟩,(R Z4130 u27 27)⟩,⟨⟨(R u1 Z814 1),Z5366,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1773 36),(R Z6096 u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2963 121),Z7495,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4984,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1034,(R Z5486 u27 27),Z1034,Z1034⟩,⟨(R u121 Z2115 121),Z6504,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3500,(R Z7849 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z316 7),(R Z5123 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R (R Z5621 u107 107) u117 117),Z1212,Z1212⟩,⟨(R u63 Z2411 63),Z6773,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3789⟩,⟨⟨Z615,(R Z5264 u117 117),Z615,Z615⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5858 u114 114) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2812 126),Z7112,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4192⟩,⟨⟨Z879,(R (R Z5386 u107 107) u117 117),Z879,Z879⟩,⟨(R (R (R u36 Z1843 36) u40 40) u52 52),Z6184,(R (R (R u36 Z1843 36) u40 40) u52 52),(R (R (R u36 Z1843 36) u40 40) u52 52)⟩,⟨Z3071,(R Z7555 u52 52),Z3071,Z3071⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5058 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R Z5512 u93 93) u107 107),Z1088,Z1088⟩,⟨Z2187,Z6592,Z2187,Z2187⟩,Z3582⟩,⟨⟨(R u1 Z389 1),(R Z5163 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5648 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2485 104),Z6825,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3840⟩,⟨⟨(R u80 Z689 80),(R Z5314 u27 27),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1659,Z5984,Z1659,Z1659⟩,⟨(R Z2876 u127 127),Z7232,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4286⟩,⟨⟨(R Z916 u114 114),Z5410,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1922 u117 117),Z6240,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u63 Z3231 63),Z7612,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5081,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5552 u93 93) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z6642,Z2248,Z2248⟩,Z3663⟩,⟨⟨(R u76 Z478 76),Z5198,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1384,(R Z5783 u117 117),Z1384,Z1384⟩,⟨Z2613,Z6873,Z2613,Z2613⟩,Z3885⟩,⟨⟨(R u71 Z745 71),(R (R Z5334 u93 93) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1717,Z6026,Z1717,Z1717⟩,⟨(R u57 Z2945 57),Z7326,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4356 u27 27) u117 117)⟩,⟨⟨Z967,(R Z5435 u27 27),Z967,Z967⟩,⟨Z1969,Z6360,Z1969,Z1969⟩,⟨Z3353,Z7672,Z3353,Z3353⟩,(R Z4937 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4962 u27 27) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R (R Z5473 u27 27) u107 107),Z1008,Z1008⟩,⟨(R u104 Z2059 104),Z6448,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3427,Z7770,Z3427,Z3427⟩⟩,⟨⟨Z290,(R Z5108 u93 93),Z290,Z290⟩,⟨Z1193,Z5606,Z1193,Z1193⟩,⟨(R u126 Z2380 126),Z6714,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3758⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5226 u93 93) u107 107),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u30 Z1455 30),Z5821,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2701,Z7016,Z2701,Z2701⟩,(R Z4154 u107 107)⟩,⟨⟨(R u65 Z843 65),Z5371,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z6120,Z1803,Z1803⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7508,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5007,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R Z5491 u27 27),Z1046,Z1046⟩,⟨(R u121 Z2128 121),Z6512,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3506⟩,⟨⟨(R u71 Z326 71),Z5146,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1221,(R Z5628 u117 117),Z1221,Z1221⟩,⟨(R u63 Z2418 63),Z6803,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3821⟩,⟨⟨Z623,(R Z5278 u107 107),Z623,Z623⟩,⟨Z1584,Z5954,Z1584,Z1584⟩,⟨Z2826,Z7146,Z2826,Z2826⟩,Z4221⟩,⟨⟨Z891,(R Z5391 u114 114),Z891,Z891⟩,⟨Z1879,Z6202,Z1879,Z1879⟩,⟨(R (R Z3119 u92 92) u128 128),Z7572,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5064 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5517 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2198,Z6602,Z2198,Z2198⟩,Z3606⟩,⟨⟨(R u65 Z418 65),Z5173,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1290 28),(R Z5753 u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6835,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3860⟩,⟨⟨Z705,(R Z5319 u27 27),Z705,Z705⟩,⟨(R u1 Z1674 1),Z5996,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7247,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4314 u27 27) u93 93)⟩,⟨⟨(R Z941 u27 27),(R (R Z5420 u27 27) u93 93),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6260,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3317,Z7620,Z3317,Z3317⟩,(R Z4917 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5085,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z5556 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2256 36),Z6652,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3672⟩,⟨⟨(R u76 Z482 76),Z5203,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1389 u92 92),(R (R Z5792 u107 107) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2635 u52 52),(R Z6881 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4058⟩,⟨⟨(R u71 Z751 71),(R Z5338 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1726 36),Z6048,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2951 121),Z7347,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4386 u93 93) u107 107)⟩,⟨⟨Z971,(R (R Z5439 u27 27) u117 117),Z971,Z971⟩,⟨(R u7 Z1992 7),Z6386,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,Z7677,Z3373,Z3373⟩,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4970 u93 93) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1017 u92 92),(R (R (R Z5477 u27 27) u107 107) u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z6468,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨Z3445,Z7791,Z3445,Z3445⟩⟩,⟨⟨(R Z295 u72 72),(R Z5112 u93 93),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1202,Z5612,Z1202,Z1202⟩,⟨(R u126 Z2388 126),Z6752,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3763⟩,⟨⟨(R u76 Z587 76),(R Z5233 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5832 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7032 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4162⟩,⟨⟨(R u65 Z851 65),Z5377,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6138,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3021 57),(R Z7520 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5018,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5497 u27 27) u114 114),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6526 u52 52),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3522⟩,⟨⟨(R u71 Z330 71),Z5154,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u72 72),Z5635,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6810,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3827⟩,⟨⟨(R Z649 u93 93),Z5287,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5962,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2836 63),Z7177,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4240 u117 117)⟩,⟨⟨Z902,(R Z5399 u117 117),Z902,Z902⟩,⟨Z1894,Z6210,Z1894,Z1894⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7582,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4702⟩⟩,⟨⟨⟨Z87,(R Z5069 u117 117),Z87,Z87⟩,⟨Z1121,(R Z5537 u93 93),Z1121,Z1121⟩,⟨Z2210,Z6618,Z2210,Z2210⟩,Z3613⟩,⟨⟨Z436,(R Z5178 u114 114),Z436,Z436⟩,⟨(R u30 Z1305 30),(R (R Z5757 u107 107) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2518 57),Z6848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R (R Z5323 u27 27) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6006,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2914 104),Z7272,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4330 u27 27)⟩,⟨⟨Z947,(R (R Z5424 u27 27) u93 93),Z947,Z947⟩,⟨(R u104 Z1954 104),Z6272,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3321,(R Z7628 u52 52),Z3321,Z3321⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5092 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5561 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),Z6672,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3708⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5208 u27 27) u93 93),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1393,(R Z5797 u107 107),Z1393,Z1393⟩,⟨Z2646,Z6926,Z2646,Z2646⟩,(R Z4086 u107 107)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5345,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6068,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2955 121),Z7373,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4400 u93 93) u114 114)⟩,⟨⟨Z976,(R (R Z5455 u27 27) u107 107),Z976,Z976⟩,⟨(R u7 Z1997 7),Z6400,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3384,Z7705,Z3384,Z3384⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4976 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1022 u92 92),(R (R Z5482 u27 27) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2083,Z6484,Z2083,Z2083⟩,⟨Z3489,(R Z7813 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z304 7),(R Z5118 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,(R Z5617 u107 107),Z1206,Z1206⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,Z3780⟩,⟨⟨Z602,Z5242,Z602,Z602⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5843 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2735,Z7089,Z2735,Z2735⟩,Z4171⟩,⟨⟨Z859,(R Z5382 u107 107),Z859,Z859⟩,⟨(R u36 Z1827 36),Z6160,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z3046 121),Z7540,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5044 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5503 u27 27) u117 117),Z1077,Z1077⟩,⟨Z2180,Z6576,Z2180,Z2180⟩,Z3547⟩,⟨⟨(R u7 Z335 7),(R (R Z5159 u107 107) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5643 u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6816 u52 52),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3831⟩,⟨⟨Z657,(R Z5301 u114 114),Z657,Z657⟩,⟨(R u28 Z1611 28),Z5976,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2858,Z7220,Z2858,Z2858⟩,(R Z4260 u93 93)⟩,⟨⟨(R Z912 u114 114),(R (R Z5404 u114 114) u117 117),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1902,Z6224,Z1902,Z1902⟩,⟨(R u126 Z3205 126),Z7597,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4906 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5075,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5545 u93 93) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,Z6628,Z2243,Z2243⟩,Z3653⟩,⟨⟨(R Z462 u12 12),(R Z5188 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1339 u94 94),Z5769,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6863,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5329 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),Z6018,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2923 104),(R Z7288 u52 52),(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R Z4348 u27 27) u114 114)⟩,⟨⟨Z958,(R (R Z5429 u27 27) u93 93),Z958,Z958⟩,⟨(R u104 Z1963 104),(R Z6288 u52 52),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3335,Z7652,Z3335,Z3335⟩,Z4930⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5097 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6696 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3716⟩,⟨⟨(R Z519 u27 27),(R Z5214 u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1412 28),(R (R Z5805 u107 107) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2660,Z6976,Z2660,Z2660⟩,Z4121⟩,⟨⟨(R u80 Z800 80),Z5349,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1763 u114 114),Z6086,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2959 121),(R Z7386 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4414 u93 93)⟩,⟨⟨(R u28 Z984 28),(R (R Z5464 u27 27) u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6420,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3390,Z7714,Z3390,Z3390⟩,(R (R Z4952 u27 27) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4959 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,(R (R Z5469 u27 27) u117 117),Z1002,Z1002⟩,⟨(R u71 Z2022 71),Z6440,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3422,(R Z7730 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z268,(R Z5105 u93 93),Z268,Z268⟩,⟨(R u71 Z1174 71),Z5598,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2346,Z6708,Z2346,Z2346⟩,Z3735⟩,⟨⟨(R u76 Z574 76),(R Z5220 u27 27),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5818,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2665,Z7003,Z2665,Z2665⟩,Z4140⟩,⟨⟨(R u1 Z817 1),(R Z5367 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,Z6100,Z1777,Z1777⟩,⟨(R u121 Z2964 121),Z7498,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4985 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z5488 u27 27) u114 114),Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3501,(R Z7852 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z317 7),Z5124,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1213,(R Z5622 u107 107),Z1213,Z1213⟩,⟨(R u63 Z2413 63),Z6793,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3801⟩,⟨⟨Z618,(R Z5268 u107 107),Z618,Z618⟩,⟨Z1553,(R Z5864 u117 117),Z1553,Z1553⟩,⟨(R u126 Z2813 126),Z7122,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4197 u93 93)⟩,⟨⟨Z882,(R Z5387 u107 107),Z882,Z882⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),Z6188,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨(R u28 Z3081 28),(R Z7562 u52 52),(R u28 Z3081 28),(R u28 Z3081 28)⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5059 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5513 u93 93),Z1103,Z1103⟩,⟨Z2188,(R Z6594 u52 52),Z2188,Z2188⟩,Z3583⟩,⟨⟨(R u1 Z392 1),Z5167,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5715,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u80 Z2487 80),Z6831,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3854⟩,⟨⟨(R u80 Z693 80),(R Z5316 u27 27),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1663 1),Z5986,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7241,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4292 u114 114)⟩,⟨⟨Z917,(R Z5412 u117 117),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6244,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7614,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4912 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5082 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2250 36),Z6644,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3665⟩,⟨⟨(R u76 Z479 76),(R Z5199 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1385,(R Z5784 u117 117),Z1385,Z1385⟩,⟨Z2625,Z6878,Z2625,Z2625⟩,Z3947⟩,⟨⟨(R u71 Z746 71),(R Z5335 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z6028,Z1720,Z1720⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7329,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4360 u27 27)⟩,⟨⟨Z968,(R Z5436 u27 27),Z968,Z968⟩,⟨Z1975,Z6368,Z1975,Z1975⟩,⟨Z3355,Z7674,Z3355,Z3355⟩,(R Z4938 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4964 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,(R (R Z5474 u27 27) u107 107),Z1009,Z1009⟩,⟨(R u104 Z2064 104),Z6452,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3428,Z7772,Z3428,Z3428⟩⟩,⟨⟨Z292,(R (R Z5109 u93 93) u114 114),Z292,Z292⟩,⟨Z1197,(R Z5608 u107 107),Z1197,Z1197⟩,⟨(R u126 Z2382 126),Z6715,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3759⟩,⟨⟨(R u76 Z581 76),(R Z5227 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1461,(R (R Z5824 u114 114) u117 117),Z1461,Z1461⟩,⟨Z2710,Z7023,Z2710,Z2710⟩,(R Z4156 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5373 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6124,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3018,Z7516,Z3018,Z3018⟩,Z4582⟩⟩,⟨⟨⟨Z35,(R Z5012 u107 107),Z35,Z35⟩,⟨Z1047,(R Z5492 u27 27),Z1047,Z1047⟩,⟨Z2136,Z6518,Z2136,Z2136⟩,Z3517⟩,⟨⟨(R u71 Z327 71),Z5150,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,(R Z5632 u114 114),Z1223,Z1223⟩,⟨(R u63 Z2420 63),(R Z6804 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3823⟩,⟨⟨Z625,(R Z5280 u107 107),Z625,Z625⟩,⟨(R (R Z1601 u93 93) u127 127),Z5956,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2827 63),Z7152,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4222⟩,⟨⟨Z892,(R Z5393 u117 117),Z892,Z892⟩,⟨Z1885,Z6204,Z1885,Z1885⟩,⟨(R (R Z3120 u92 92) u128 128),Z7575,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5065,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5518 u93 93),Z1114,Z1114⟩,⟨Z2200,Z6604,Z2200,Z2200⟩,Z3608⟩,⟨⟨(R u65 Z424 65),(R Z5174 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5754 u107 107),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨Z2507,Z6836,Z2507,Z2507⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R Z5320 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5998,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7259,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4316 u27 27) u93 93)⟩,⟨⟨(R Z942 u27 27),(R (R Z5421 u27 27) u93 93),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6264,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3318,(R Z7621 u52 52),Z3318,Z3318⟩,Z4918⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5086,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1145 7),(R (R Z5557 u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2259 36),Z6662,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3675⟩,⟨⟨Z484,(R Z5204 u117 117),Z484,Z484⟩,⟨(R Z1390 u92 92),(R Z5793 u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2637 u52 52),(R Z6883 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4062 u27 27)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5341,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1729,Z6052,Z1729,Z1729⟩,⟨(R u121 Z2952 121),Z7350,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4390 u93 93)⟩,⟨⟨(R u28 Z972 28),(R Z5440 u27 27),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1993 7),Z6392,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,Z7682,Z3375,Z3375⟩,(R Z4943 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4972 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1018 u92 92),(R (R Z5478 u27 27) u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u104 (R Z2080 u72 72) 104),Z6470,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨Z3446,(R Z7792 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R Z296 u72 72),(R Z5113 u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1203,(R Z5613 u117 117),Z1203,Z1203⟩,⟨(R u126 Z2391 126),Z6753,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3775⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5237,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5833 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7046,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u65 Z853 65),(R Z5378 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),Z6146,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7531,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5022 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5499 u27 27) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6528 u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3524⟩,⟨⟨(R u71 Z331 71),Z5155,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1232 u72 72),Z5636,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2451 u127 127),Z6812,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3828⟩,⟨⟨(R Z650 u93 93),(R Z5288 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,Z5964,Z1606,Z1606⟩,⟨(R u63 Z2839 63),Z7182,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4246⟩,⟨⟨Z904,Z5400,Z904,Z904⟩,⟨Z1895,Z6212,Z1895,Z1895⟩,⟨(R u126 Z3197 126),Z7584,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4709 u117 117)⟩⟩,⟨⟨⟨Z88,Z5071,Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5540 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z6620,Z2212,Z2212⟩,Z3644⟩,⟨⟨Z440,(R Z5181 u114 114),Z440,Z440⟩,⟨Z1322,(R Z5758 u107 107),Z1322,Z1322⟩,⟨(R u121 Z2547 121),Z6850,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R Z5324 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6008,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2916 104),Z7275,(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R (R Z4334 u27 27) u107 107)⟩,⟨⟨Z948,(R (R (R Z5425 u27 27) u93 93) u114 114),Z948,Z948⟩,⟨Z1956,Z6280,Z1956,Z1956⟩,⟨Z3322,(R Z7630 u52 52),Z3322,Z3322⟩,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5093 u27 27) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6690,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3710⟩,⟨⟨(R Z515 u12 12),(R Z5209 u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1405 28),(R (R Z5798 u107 107) u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2647,Z6955,Z2647,Z2647⟩,Z4094⟩,⟨⟨(R u80 Z794 80),(R Z5346 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1760 u100 100),Z6074,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2956 121),Z7377,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u28 Z978 28),(R (R Z5458 u27 27) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6404,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3385,Z7706,Z3385,Z3385⟩,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4977 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5483 u27 27),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z6488 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3491,(R Z7817 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z305 7),Z5120,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1207,(R Z5618 u107 107),Z1207,Z1207⟩,⟨Z2402,Z6766,Z2402,Z2402⟩,Z3782⟩,⟨⟨Z606,(R Z5243 u117 117),Z606,Z606⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5845,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2738,Z7101,Z2738,Z2738⟩,(R Z4174 u117 117)⟩,⟨⟨Z864,(R Z5383 u107 107),Z864,Z864⟩,⟨(R u36 Z1833 36),Z6168,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z3048 121),Z7543,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5045 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1078 30),(R (R Z5504 u27 27) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2183,Z6578,Z2183,Z2183⟩,Z3548⟩,⟨⟨(R u7 Z337 7),(R Z5160 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5644,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6817,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R u80 Z679 80),Z5305,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z5978,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7221,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4264⟩,⟨⟨(R Z913 u114 114),(R Z5406 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1919,(R Z6226 u52 52),Z1919,Z1919⟩,⟨(R u126 Z3207 126),Z7599,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4907 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5077,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5548 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2244 36),Z6632,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3654⟩,⟨⟨(R Z464 u12 12),(R Z5193 u27 27),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5770 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5330 u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1706,Z6020,Z1706,Z1706⟩,⟨(R Z2926 u128 128),Z7314,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4350 u27 27)⟩,⟨⟨Z961,(R Z5432 u27 27),Z961,Z961⟩,⟨(R u104 Z1965 104),Z6292,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3341,Z7654,Z3341,Z3341⟩,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5098 u27 27) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5575 u93 93) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6698,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3718⟩,⟨⟨(R u76 Z522 76),(R (R Z5216 u27 27) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R Z5807 u107 107) u117 117),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2661,Z6978,Z2661,Z2661⟩,Z4123⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5350,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6088,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2960 121),Z7392,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u28 Z987 28),(R Z5465 u27 27),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2016 71),Z6424,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3412,Z7720,Z3412,Z3412⟩,(R Z4953 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29990 ok29990)
