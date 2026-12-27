import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963856088204754972) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 126450951569460) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 1130485979237498892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453))) (node (node (lf 9887797112474035109892) (lf 105557411708968) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669463) (lf 1080980466318344250) (lf 135802102669463) (lf 135802102669463)) (node (lf 1576312102422495310) (lf 1130512368456482842) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3244363) (lf 7969849205141493235732) (lf 3244363) (lf 3244363))) (node (node (lf 963870386419851398) (lf 16643981352) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042021443) (lf 8855392030659290234956) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498665) (lf 1130512369932877872) (lf 57731273498665) (lf 57731273498665)) (node (lf 954848892238331932) (lf 90166933454884) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 15235080355) (lf 11543593004) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 1080990361923141722) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056439) (lf 5682227753418909384712) (lf 2056439) (lf 2056439)) (node (lf 7822194192156302082076) (lf 130854232637544) (lf 7822194192156302082076) (lf 7822194192156302082076)))) (node (node (node (lf 1335431) (lf 1026906484061798428) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 7896071254737473241142) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 134699570495500) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277089) (lf 7969687071156861091852) (lf 3277089) (lf 3277089))) (node (node (lf 1302673) (lf 1026926274868150312) (lf 1302673) (lf 1302673)) (node (lf 4228341787) (lf 1080990361923141690) (lf 4228341787) (lf 4228341787)) (node (lf 15101313244) (lf 1103489671851704356) (lf 15101313244) (lf 15101313244)) (node (lf 3424599) (lf 828752501456273430) (lf 3424599) (lf 3424599))) (node (node (lf 50031738724379) (lf 8412535047308448284716) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 9150666036628746534988) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630361895557480490) (lf 134704671424600) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 117657073008692) (lf 999900283486847014) (lf 117657073008692) (lf 117657073008692))) (node (node (lf 94569074278532) (lf 116553870164020) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 9150666047623862812768) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 828744803935240200) (lf 8121147479) (lf 8121147479)) (node (lf 1035913683047710748) (lf 130849266532432) (lf 1035913683047710748) (lf 1035913683047710748)))) (node (node (node (lf 4630618117) (lf 954857684640038952) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795126824) (lf 8855392018564662329398) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120901719) (lf 1130512368053829652) (lf 8120901719) (lf 8120901719)) (node (lf 3195179) (lf 6124994653782087483412) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 116555346772008) (lf 10403094675) (lf 10403094675)) (node (lf 1432179870104240174) (lf 8412679173491640680512) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 57731139018789) (lf 1103478676869480486) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506533) (lf 1071957876451164182) (lf 3506533) (lf 3506533))) (node (node (lf 1946329101) (lf 9150449846254446313516) (lf 1946329101) (lf 1946329101)) (node (lf 15503843527) (lf 123159530176596) (lf 15503843527) (lf 15503843527)) (node (lf 132507192058063) (lf 1130525565414785092) (lf 132507192058063) (lf 132507192058063)) (node (lf 475147) (lf 1071957877793341482) (lf 475147) (lf 475147))) (node (node (lf 1035927981061849222) (lf 1116998268757737524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513271052884099148) (lf 16643981418) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 206716307046488) (lf 8191102041038283653128) (lf 206716307046488) (lf 206716307046488)) (lf 918820090991296540))) (node (node (node (lf 1630343) (lf 123151745187880) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 1130507970141470742) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 6494001592850987663380) (lf 3277119) (lf 3277119))) (node (node (lf 85771907383428) (lf 123152416636968) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953567408) (lf 123158187999296) (lf 12953567408) (lf 12953567408)) (node (lf 108203214782563847118798918) (lf 1130500274902138922) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391859) (lf 972878684917268506) (lf 3391859) (lf 3391859))) (node (node (lf 532509) (lf 8855401020266358947884) (lf 532509) (lf 532509)) (node (lf 58829979639883) (lf 8855446079352376918102) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990128) (lf 1130534361910591562) (lf 132507124990128) (lf 132507124990128)) (node (lf 819740897712603164) (lf 1071953475720249392) (lf 819740897712603164) (lf 819740897712603164))) (node (node (lf 58827831877675) (lf 117653784674356) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 134702523547656) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 882780300735184904) (lf 3219847) (lf 3219847)) (lf 105563585773596)))) (node (node (node (node (lf 155659) (lf 8855401011470265925660) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 1117024657037197364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 666609716033650700) (lf 3244303) (lf 3244303))) (node (node (lf 112710479126669) (lf 6040272936) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968320663) (lf 14362001466) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926440472734) (lf 134700510019610) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178833) (lf 7969876226739257507860) (lf 3178833) (lf 3178833))) (node (node (lf 5972877333) (lf 918828887084269612) (lf 5972877333) (lf 5972877333)) (node (lf 11953940561512599404548) (lf 1008918473160212556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 1103500667773452336) (lf 66528037642341) (lf 66528037642341)) (node (lf 105557411561483) (lf 1071946878650482724) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 1351717) (lf 100059450884148) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 16107044954) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 5534689829625983565832) (lf 2056419) (lf 2056419)) (node (lf 8412490002516081475612) (lf 8781560015069509140550) (lf 8412490002516081475612) (lf 8412490002516081475612)))) (node (node (node (lf 1597579) (lf 1035913683316555804) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 7822338321638029361206) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571270) (lf 1103466581033435156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227941) (lf 7453250294686092181516) (lf 3227941) (lf 3227941))) (node (node (lf 1302663) (lf 1116998268757737512) (lf 1302663) (lf 1302663)) (node (lf 483381) (lf 1117024657037197370) (lf 483381) (lf 483381)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 7231871356900223533078) (lf 3440987) (lf 3440987))) (node (node (lf 10404369013426366930954) (lf 954857684640153644) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8412670172895966150788) (lf 8412679184486756958292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 16443179112) (lf 15906676941) (lf 15906676941)) (node (lf 864791188308672523) (lf 8191246172719034187814) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 1026915284114751620) (lf 7114014772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 8855473108646722584676) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 6125057697579801018376) (lf 7986667575) (lf 7986667575)) (lf 10469408796))) (node (node (node (lf 10000343173) (lf 1035922479140667432) (lf 10000343173) (lf 10000343173)) (node (lf 106114751766673) (lf 8412679167994082541622) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967257) (lf 1103500665894404116) (lf 8120967257) (lf 8120967257)) (node (lf 3244337) (lf 6051225691885624573972) (lf 3244337) (lf 3244337))) (node (node (lf 12013723795) (lf 117653784674344) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550622) (lf 117660629778496) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603338648727093284) (lf 1130507971215212582) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457383) (lf 7969876227838769135638) (lf 3457383) (lf 3457383))) (node (node (lf 86321998758028) (lf 8486421102795223040044) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277897) (lf 8855473099850629562452) (lf 13356277897) (lf 13356277897)) (node (lf 16108085454) (lf 134703462613062) (lf 16108085454) (lf 16108085454)) (node (lf 1117004867103031372) (lf 882806693846089776) (lf 1117004867103031372) (lf 1117004867103031372))) (node (node (lf 22542605918217) (lf 1008918473160097844) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 1103463281693196296) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 7969759126551875895304) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 85769020981276))) (node (node (node (lf 1138699) (lf 136347495333928) (lf 1138699) (lf 1138699)) (node (lf 1387137825643986964) (lf 954868679756480570) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305037) (lf 1130522263792844822) (lf 15101305037) (lf 15101305037)) (node (lf 3195205) (lf 747678908983590932) (lf 3195205) (lf 3195205))) (node (node (lf 116558702747780) (lf 1080989262411497512) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 125357211287616) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1130512369530224682) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408249) (lf 7969741127546529169444) (lf 3408249) (lf 3408249))) (node (node (lf 158336117375004) (lf 1080958476085837868) (lf 158336117375004) (lf 158336117375004)) (node (lf 99740291233317385855918090) (lf 8855464093750886432854) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 16845176912) (lf 974947) (lf 974947)) (node (lf 963856087935942684) (lf 107764488405060) (lf 963856087935942684) (lf 963856087935942684))) (node (node (lf 90068884532267570048622602) (lf 1080981565829988404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 1130511267736879112) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 8191327221019652587528) (lf 3350935) (lf 3350935)) (lf 8486421093999130017820)))) (node (node (node (node (lf 548883) (lf 1080949679992815644) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 918834384642457654) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 134702523580428) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 8781316788803793485836) (lf 3227927) (lf 3227927))) (node (node (lf 6346382602072256233604) (lf 131948912001064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653868811560468630) (lf 7114276922) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3293521) (lf 7969903248337021779988) (lf 3293521) (lf 3293521))) (node (node (lf 172041) (lf 1026915279751774252) (lf 172041) (lf 172041)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282160193960349040680) (lf 1130534360165761072) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 94567328596012) (lf 792724800862027814) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 55528357437477) (lf 963870381587218484) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 9150612004428334268512) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 6493920521460625080328) (lf 1859763) (lf 1859763)) (node (lf 819740897712701468) (lf 8781650087062056714310) (lf 819740897712701468) (lf 819740897712701468)))) (node (node (node (lf 7158066364012550996100) (lf 10469851164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 8486421108292781178934) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061472918) (lf 1130494775867523092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 882806691430170636) (lf 3227943) (lf 3227943))) (node (node (lf 9731940489) (lf 112157300195368) (lf 9731940489) (lf 9731940489)) (node (lf 532525) (lf 8265060184905422045248) (lf 532525) (lf 532525)) (node (lf 15504023779) (lf 1130522264732368932) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 8191102048734865047574) (lf 3318163) (lf 3318163))) (node (node (lf 85772310036618) (lf 94565114003500) (lf 85772310036618) (lf 85772310036618)) (node (lf 1468220762757849154) (lf 117661971955796) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856929895) (lf 1130512370872401982) (lf 62129856929895) (lf 62129856929895)) (node (lf 112159514787898) (lf 1071947978161913894) (lf 112159514787898) (lf 112159514787898))) (node (node (lf 56628540203047) (lf 918839882200645684) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 9150666049822886068324) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 7969732104954111623176) (lf 16577781975) (lf 16577781975)) (lf 819740900128636956))) (node (node (node (lf 11074117765) (lf 11543085096) (lf 11074117765) (lf 11074117765)) (node (lf 105564995944592) (lf 1035927976699183158) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272279) (lf 1130488178931875862) (lf 15101272279) (lf 15101272279)) (node (lf 3391797) (lf 6272631656766815633428) (lf 3391797) (lf 3391797))) (node (node (lf 7748434236364146507923) (lf 14362001448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819284126) (lf 105560230543424) (lf 12819284126) (lf 12819284126)) (node (lf 1099004218327990436) (lf 134701315129382) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3441003) (lf 7969903249436533407766) (lf 3441003) (lf 3441003))) (node (node (lf 120956816359564) (lf 7896161321232462676012) (lf 120956816359564) (lf 120956816359564)) (node (lf 118760544960648) (lf 9150666041026793046100) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856913489) (lf 138001997692998) (lf 62129856913489) (lf 62129856913489)) (node (lf 131950724382810) (lf 101166881767472) (lf 131950724382810) (lf 131950724382810))) (node (node (lf 57727112241161) (lf 13690830900) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704933395) (lf 1130488177992351752) (lf 5704933395) (lf 5704933395)) (node (lf 2056413) (lf 792708308187611144) (lf 2056413) (lf 2056413)) (lf 7896071240443822080028))) (node (node (node (lf 614411) (lf 954863182198259752) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 105560230330426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832738461) (lf 1130534358420930582) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 792714905257377812) (lf 3162439) (lf 3162439))) (node (node (lf 1252047979033059346) (lf 1080990361923141672) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 14161584323) (lf 12885770304) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 1130525563669954602) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506553) (lf 828759099465662500) (lf 3506553) (lf 3506553))) (node (node (lf 6644080675) (lf 9150593961442522431532) (lf 6644080675) (lf 6644080675)) (node (lf 113263389532298) (lf 14362165334) (lf 113263389532298) (lf 113263389532298)) (node (lf 811059) (lf 134704670769240) (lf 811059) (lf 811059)) (node (lf 85769020833820) (lf 972888582535184458) (lf 85769020833820) (lf 85769020833820))) (node (node (lf 94569476931722) (lf 737332) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522401300) (lf 137997836746760) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 1071931485487693832) (lf 3211529) (lf 3211529)) (lf 7896161312436369653788)))) (node (node (node (node (lf 1204357) (lf 1008892085552283676) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 1035927976698921014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881991) (lf 1130514566540247052) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 675616915288408076) (lf 3162395) (lf 3162395))) (node (node (lf 7527046286980775231620) (lf 954868679756480552) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16644513974) (lf 15033172026) (lf 16644513974) (lf 16644513974)) (node (lf 6510288977) (lf 134702523777060) (lf 6510288977) (lf 6510288977)) (node (lf 3473749) (lf 972858890352525332) (lf 3473749) (lf 3473749))) (node (node (lf 1261056275651919880) (lf 11543150636) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13758931077) (lf 9150621000632472748108) (lf 13758931077) (lf 13758931077)) (node (lf 61030076604459) (lf 138001998348358) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116987274916986924) (lf 891813892429758502) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 88253503491431971867082756) (lf 1080963973643681844) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465227) (lf 9150621011627589025888) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 666607518621007880) (lf 2007269) (lf 2007269)) (node (lf 954848888547082268) (lf 1071967769371410506) (lf 954848888547082268) (lf 954848888547082268)))) (node (node (node (lf 2483101701) (lf 94561490010152) (lf 2483101701) (lf 2483101701)) (node (lf 62125695672361) (lf 7896161326730020814902) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 134702523645972) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375401) (lf 101164465848332) (lf 3375401) (lf 3375401))) (node (node (lf 1204243) (lf 116554273030184) (lf 1204243) (lf 1204243)) (node (lf 368669) (lf 8486457142587358347328) (lf 368669) (lf 368669)) (node (lf 15504007331) (lf 137999715991588) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 8191147084731138834454) (lf 3514795) (lf 3514795))) (node (node (lf 1946378253) (lf 7822284272944942678060) (lf 1946378253) (lf 1946378253)) (node (lf 13893165251) (lf 8486511196778003169364) (lf 13893165251) (lf 13893165251)) (node (lf 61030076833871) (lf 1130525565012131902) (lf 61030076833871) (lf 61030076833871)) (node (lf 123154631229498) (lf 8781650069469870669862) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 10847144912193109418018) (lf 1026926274868150324) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1071978770998051014) (lf 15435907174) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2039929) (lf 6494001586253917896712) (lf 2039929) (lf 2039929)) (lf 819740901202378780))) (node (node (node (lf 13221798021) (lf 112155286732840) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1008906379203444790) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1130496975025029142) (lf 16711950553) (lf 16711950553)) (node (lf 3359031) (lf 738671708118220820) (lf 3359031) (lf 3359031))) (node (node (lf 5704687637) (lf 136347495645224) (lf 5704687637) (lf 5704687637)) (node (lf 532529) (lf 8486511185782886891584) (lf 532529) (lf 532529)) (node (lf 61029942616135) (lf 134701315325990) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309935) (lf 972859989864153110) (lf 3309935) (lf 3309935))) (node (node (lf 12819095703) (lf 963864884297777196) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1080981565830021206) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 1130522267282505802) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 136348770959466) (lf 972874282441506864) (lf 136348770959466) (lf 136348770959466))) (node (node (lf 57727649128457) (lf 116555346772020) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 137455329968348) (lf 972878683709308936) (lf 137455329968348) (lf 137455329968348)) (lf 8486367050803601473564))) (node (node (node (lf 1663115) (lf 1035927976698888232) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 954875276826345530) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909938767) (lf 1130500273828397082) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293511) (lf 972878684514615316) (lf 3293511) (lf 3293511))) (node (node (lf 118209782210711) (lf 136347495776296) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 134702523875376) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3383707) (lf 101166076461092) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 1035922479409578028) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 123152416637018) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 1130534363252768862) (lf 2056437) (lf 2056437)) (node (lf 774704901304713244) (lf 12348883024) (lf 774704901304713244) (lf 774704901304713244))) (node (node (lf 3288703019) (lf 15033172020) (lf 3288703019) (lf 3288703019)) (node (lf 121510599237781) (lf 137997836943368) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217)) (lf 954848890023739420))))) (node (node (node (node (node (lf 155653) (lf 8265105201110486532124) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 1080990361923141684) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 1130488178260787212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221))) (node (node (lf 9887797121270128132100) (lf 112155286781992) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015642841255) (lf 14227767354) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 1130514567479771162) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260747) (lf 855765300040679444) (lf 3260747) (lf 3260747))) (node (node (lf 7896026205551422750854) (lf 819749693805723692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042086981) (lf 116561923440716) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 1130514568956166192) (lf 66528037642343) (lf 66528037642343)) (node (lf 85771235835932) (lf 8191327236412815376420) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 12013887651) (lf 9150666019036560490540) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 15435874394) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 6124949611188743929864) (lf 2023651) (lf 2023651)) (node (lf 7895981168451274506268) (lf 107759119499332) (lf 7895981168451274506268) (lf 7895981168451274506268)))) (node (node (node (lf 1597575) (lf 8855464061865049227292) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 8265006136212335362102) (lf 4228259887) (lf 4228259887)) (node (lf 118211661586583) (lf 1130534357749841932) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326241) (lf 6494001588452941152268) (lf 3326241) (lf 3326241))) (node (node (lf 1695889) (lf 1035933474257109032) (lf 1695889) (lf 1695889)) (node (lf 3959775259) (lf 15435874362) (lf 3959775259) (lf 3959775259)) (node (lf 15101313240) (lf 1130511269615927332) (lf 15101313240) (lf 15101313240)) (node (lf 3490135) (lf 7969732112650693017622) (lf 3490135) (lf 3490135))) (node (node (lf 50031738707987) (lf 100067101294636) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289221) (lf 131955086458956) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177957) (lf 138003206307928) (lf 16175177957) (lf 16175177957)) (node (lf 1105972) (lf 101166210678822) (lf 1105972) (lf 1105972))) (node (node (lf 125355869642914) (lf 117653516009524) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 131956428636256) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7969669054559328321544) (lf 8121147447) (lf 8121147447)) (node (lf 85769020932124) (lf 999917871512141912) (lf 85769020932124) (lf 85769020932124)))) (node (node (node (lf 4630683653) (lf 963864884028997672) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333678124) (lf 116560447045686) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526963769429) (lf 1130514567077117972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 828744804740546580) (lf 3309867) (lf 3309867))) (node (node (lf 12013707411) (lf 1080980466318344232) (lf 12013707411) (lf 12013707411)) (node (lf 1432179870104207406) (lf 8486466149786613104704) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1603338648727339076) (lf 1130500274633703462) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539301) (lf 7969849206241004863510) (lf 3539301) (lf 3539301))) (node (node (lf 237589) (lf 105564659515436) (lf 237589) (lf 237589)) (node (lf 15503909063) (lf 9150611997831264501844) (lf 15503909063) (lf 15503909063)) (node (lf 131957436235982) (lf 134703328591940) (lf 131957436235982) (lf 131957436235982)) (node (lf 12885426187) (lf 972870984980430890) (lf 12885426187) (lf 12885426187))) (node (node (lf 126456052375686) (lf 12885426228) (lf 126456052375686) (lf 126456052375686)) (node (lf 12396716473473078771788) (lf 136355548954736) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 136905775325369) (lf 747672311913824264) (lf 136905775325369) (lf 136905775325369)) (lf 954848888547131420))) (node (node (node (lf 1122313) (lf 125351036878888) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 12214681654) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 1130512368188047382) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887))) (node (node (lf 954848892909928580) (lf 1117015860944044072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953518256) (lf 8486529200181396406336) (lf 12953518256) (lf 12953518256)) (node (lf 108203214782563847118798886) (lf 138001058709546) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506547) (lf 6494001601647080685604) (lf 3506547) (lf 3506547))) (node (node (lf 794653) (lf 117659287601196) (lf 794653) (lf 794653)) (node (lf 58829979607107) (lf 9150593984532266614870) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124990128) (lf 138003205521488) (lf 132507124990128) (lf 132507124990128)) (node (lf 864776894657396764) (lf 104465953521726) (lf 864776894657396764) (lf 864776894657396764))) (node (node (lf 58827831894059) (lf 1008923970718318644) (lf 58827831894059) (lf 58827831894059)) (node (lf 963886882651390098) (lf 138001058430984) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3227907) (lf 7969903241739952013320) (lf 3227907) (lf 3227907)) (lf 7822338307344378200092)))) (node (node (node (node (lf 286731) (lf 117658213859356) (lf 286731) (lf 286731)) (node (lf 130303739125901) (lf 16107044916) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 1130496974353940492) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 112711552868493) (lf 123151745237032) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925158) (lf 123151745499194) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269340830) (lf 137999044902938) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211601) (lf 7969885233938512265236) (lf 3211601) (lf 3211601))) (node (node (lf 188425) (lf 954857684640104492) (lf 188425) (lf 188425)) (node (lf 11953940565910645915652) (lf 1035940071327088716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454227497) (lf 1130525564072607792) (lf 62129454227497) (lf 62129454227497)) (node (lf 126450682626059) (lf 828755801064947750) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 29139809902627) (lf 864791188308672564) (lf 29139809902627) (lf 29139809902627)) (node (lf 1062970472097464516) (lf 16643981402) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 5682263782215928414216) (lf 2056403) (lf 2056403)) (node (lf 8855211860285916020764) (lf 108858631127110) (lf 8855211860285916020764) (lf 8855211860285916020764)))) (node (node (node (lf 1335443) (lf 8855473069064303984668) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 7896125297933001785398) (lf 7449468971) (lf 7449468971)) (node (lf 8191327264458147414166) (lf 1130488178797658132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 828759097855049740) (lf 3309861) (lf 3309861))) (node (node (lf 1695879) (lf 12885426216) (lf 1695879) (lf 1695879)) (node (lf 483373) (lf 16107044922) (lf 483373) (lf 483373)) (node (lf 7181475939) (lf 134701180911652) (lf 7181475939) (lf 7181475939)) (node (lf 3473755) (lf 7305658333195195957270) (lf 3473755) (lf 3473755))) (node (node (lf 10404369013426299748362) (lf 94564040261676) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1630279) (lf 8486466160781729382484) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 16845832296) (lf 15906676909) (lf 15906676909)) (node (lf 918834388870463542) (lf 909818391173873702) (lf 918834388870463542) (lf 918834388870463542))) (node (node (lf 125355869642884) (lf 131948912001076) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 6493992579054663139336) (lf 16712130791) (lf 16712130791)) (lf 7527091322972686172188))) (node (node (node (lf 11074084997) (lf 94565113888808) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 963870382929657910) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622509781) (lf 134700107366420) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260721) (lf 6125012668180596998164) (lf 3260721) (lf 3260721))) (node (node (lf 14161207443) (lf 1008923970718318632) (lf 14161207443) (lf 14161207443)) (node (lf 12886466742) (lf 1008911876090445888) (lf 12886466742) (lf 12886466742)) (node (lf 130307497435301) (lf 1130511269750145062) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309929) (lf 882787997316579350) (lf 3309929) (lf 3309929))) (node (node (lf 120956816408724) (lf 8855355984270085161004) (lf 120956816408724) (lf 120956816408724)) (node (lf 14564253833) (lf 126458065109076) (lf 14564253833) (lf 14564253833)) (node (lf 131957436235982) (lf 138001997496390) (lf 131957436235982) (lf 131957436235982)) (node (lf 117656804606038) (lf 909828291610361904) (lf 117656804606038) (lf 117656804606038))) (node (node (lf 57727112241189) (lf 1035940071326974004) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839167571) (lf 1130484879457419272) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 828759097586614280) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116978477548388380))) (node (node (node (lf 106507) (lf 426024) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 105559156588602) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1130525562327777302) (lf 15101304989) (lf 15101304989)) (node (lf 3227973) (lf 6494019607249497178132) (lf 3227973) (lf 3227973))) (node (node (lf 1237015) (lf 1117018059967332392) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 1035933474525855808) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 1130514568553513002) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424633) (lf 8191102056431446442020) (lf 3424633) (lf 3424633))) (node (node (lf 1335331) (lf 1116987273641672748) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 125358687682646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 134706147213392) (lf 974931) (lf 974931)) (node (lf 1008892084880736284) (lf 108864000032838) (lf 1008892084880736284) (lf 1008892084880736284))) (node (node (lf 90068884532267569981440010) (lf 14362001460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522516036) (lf 1130512367248523272) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 972852293282758664) (lf 3482023) (lf 3482023)) (lf 918820093004709916)))) (node (node (node (node (lf 548899) (lf 10469720092) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 963870381587251254) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 138001058463756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 6124994649384040972300) (lf 3277079) (lf 3277079))) (node (node (lf 7526974222789667537028) (lf 136347495383080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136902151184567) (lf 131948912263226) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 1130496975964553252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 972858889278717972) (lf 3342673) (lf 3342673))) (node (node (lf 729109) (lf 1035922479140732972) (lf 729109) (lf 729109)) (node (lf 125908377182403) (lf 8855464088253328293964) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196226605860044840) (lf 138001461477438) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 94567328858156) (lf 8781442903887011250214) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 55528894308389) (lf 100061598367796) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854107422429315212) (lf 125359358771296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 828743704423596040) (lf 1728691) (lf 1728691)) (node (lf 85765799706652) (lf 1071965570348154950) (lf 85765799706652) (lf 85765799706652)))) (node (node (node (lf 1089541) (lf 9150666010240467468316) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 8855355989767643299894) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1130496974890811412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 891813890684928012) (lf 3260711) (lf 3260711))) (node (node (lf 11879456909) (lf 1117004865827602472) (lf 11879456909) (lf 11879456909)) (node (lf 532509) (lf 112163071557696) (lf 532509) (lf 532509)) (node (lf 15369789635) (lf 1103503965503078436) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 7969759134248457289750) (lf 3375457) (lf 3375457))) (node (node (lf 86871821664394) (lf 1080958476085575724) (lf 86871821664394) (lf 86871821664394)) (node (lf 1468229558850871362) (lf 1035944469373599828) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 62129856929871) (lf 1130514569895690302) (lf 62129856929871) (lf 62129856929871)) (node (lf 116557561364538) (lf 8191327237512327004198) (lf 116557561364538) (lf 116557561364538))) (node (node (lf 10846928735012546469922) (lf 954868679756480564) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14966972615) (lf 131956697071716) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 8191093033839028895752) (lf 16577781943) (lf 16577781943)) (lf 8264961085922410414108))) (node (node (node (lf 13221601413) (lf 100059182432296) (lf 13221601413) (lf 13221601413)) (node (lf 131954281685164) (lf 12214550582) (lf 131954281685164) (lf 131954281685164)) (node (lf 16711885015) (lf 1103472078725873686) (lf 16711885015) (lf 16711885015)) (node (lf 3473717) (lf 6493992585651732906004) (lf 3473717) (lf 3473717))) (node (node (lf 1220629) (lf 123151745499176) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1080969471202115648) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 137999850012710) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457387) (lf 972859988790345750) (lf 3457387) (lf 3457387))) (node (node (lf 10671579287) (lf 8265096202707324796972) (lf 10671579287) (lf 10671579287)) (node (lf 13289160840) (lf 131955623329876) (lf 13289160840) (lf 13289160840)) (node (lf 62129856913457) (lf 1130534361642156102) (lf 62129856913457) (lf 62129856913457)) (node (lf 1106010) (lf 1071957878195994672) (lf 1106010) (lf 1106010))) (node (node (lf 26940786647049) (lf 1008922871206674484) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 1103472077786349576) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 891813890416492552) (lf 2007277) (lf 2007277)) (lf 864776896402423836))) (node (node (node (lf 1155211) (lf 963870381587218472) (lf 1155211) (lf 1155211)) (node (lf 11437512780695877238806) (lf 1080969471201902650) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008927826794610844) (lf 1130493676758532122) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211591) (lf 891813891221798932) (lf 3211591) (lf 3211591))) (node (node (lf 100615985488019) (lf 1117019159478976552) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235326147) (lf 9150666030031676768320) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 134701583761450) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 8855464070661142249516) (lf 2886000675) (lf 2886000675)) (node (lf 112163810721930) (lf 131955757547606) (lf 112163810721930) (lf 112163810721930)) (node (lf 679987) (lf 1130534362850115672) (lf 679987) (lf 679987)) (node (lf 1080949679992406044) (lf 111063023288394) (lf 1080949679992406044) (lf 1080949679992406044))) (node (node (lf 11476942986) (lf 1026943867054456884) (lf 11476942986) (lf 11476942986)) (node (lf 119311307530437) (lf 1130522262853320712) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913)) (lf 954848888949997596)))) (node (node (node (node (lf 1335429) (lf 8855446047466539712540) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 100062672142390) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881943) (lf 134699570298892) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 7969669056758351577100) (lf 3195163) (lf 3195163))) (node (node (lf 647215) (lf 963875879145439272) (lf 647215) (lf 647215)) (node (lf 136352328261814) (lf 1117018059967332410) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457315920) (lf 138001058660388) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490133) (lf 8781623037976501747732) (lf 3490133) (lf 3490133))) (node (node (lf 1269787) (lf 819749694074175532) (lf 1269787) (lf 1269787)) (node (lf 15369674949) (lf 126457528238156) (lf 15369674949) (lf 15369674949)) (node (lf 1630363545429098570) (lf 138002266783818) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9328607284) (lf 909828290939273254) (lf 9328607284) (lf 9328607284))) (node (node (lf 88255274378863047984037892) (lf 12214255668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 126458870415456) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 6051207670890045292552) (lf 2007253) (lf 2007253)) (node (lf 963856087936040988) (lf 118754235842640) (lf 963856087936040988) (lf 963856087936040988)))) (node (node (node (lf 4630585349) (lf 819749693805658152) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 8412670160794827784246) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401685) (lf 138001058529300) (lf 5973401685) (lf 5973401685)) (node (lf 3408169) (lf 7969876222341210996748) (lf 3408169) (lf 3408169))) (node (node (lf 1812111379) (lf 1008922871206674472) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 954868681233039424) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1130534359360454692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375461) (lf 972878684648833046) (lf 3375461) (lf 3375461))) (node (node (lf 237595) (lf 864785692495446060) (lf 237595) (lf 237595)) (node (lf 14430036163) (lf 1008922871877861460) (lf 14430036163) (lf 14430036163)) (node (lf 61030076833839) (lf 138001460822078) (lf 61030076833839) (lf 61030076833839)) (node (lf 126452897726522) (lf 1071947978162110502) (lf 126452897726522) (lf 126452897726522))) (node (node (lf 127005875298467) (lf 1035933474257109044) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 9150666050922397696102) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264484952) (lf 828753600028393480) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 8855256896282189807644))) (node (node (node (lf 1122439) (lf 116553870114856) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454570708) (lf 1130500273559961622) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408183) (lf 7969732111551181389844) (lf 3408183) (lf 3408183))) (node (node (lf 46732801187861) (lf 737320) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691389105) (lf 1008911876761583680) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 137999850209318) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457393) (lf 828753601236353050) (lf 3457393) (lf 3457393))) (node (node (lf 14966579351) (lf 8265105209906579554348) (lf 14966579351) (lf 14966579351)) (node (lf 50032947060803) (lf 14362034262) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657386792662138928) (lf 1130525565817438282) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 16644137080) (lf 8191327243009885143088) (lf 16644137080) (lf 16644137080))) (node (node (lf 10920940888539839889416) (lf 1080980466318344244) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14295916739) (lf 1130496974085505032) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 999900281473581064) (lf 3162371) (lf 3162371)) (lf 864776897476165660))) (node (node (node (lf 1155085) (lf 100062672109608) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 13690830906) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913153249393756520526) (lf 138001058578458) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3342663) (lf 999900282278887444) (lf 3342663) (lf 3342663))) (node (node (lf 819742003734659206) (lf 868392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 8412670172889455689804) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 138001058758704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 774704907143184412) (lf 7969849213937586257956) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 15033172058) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 134706147213416) (lf 2007267) (lf 2007267)) (node (lf 6715389547731715719196) (lf 999917876880851032) (lf 6715389547731715719196) (lf 6715389547731715719196))) (node (node (lf 26941055131661) (lf 1080989262411497524) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1130534357481406472) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765)) (lf 8855392004271011168284))))) (node (node (node (node (node (lf 286725) (lf 8412679153700431380508) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 15435874356) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 1103472078054785036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 9887797121271134789642) (lf 116553870164008) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 105015642841239) (lf 117653784674362) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162911) (lf 137999044706330) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391821) (lf 7453367392674450538516) (lf 3391821) (lf 3391821))) (node (node (lf 188437) (lf 94561892728876) (lf 188437) (lf 188437)) (node (lf 46734412128261) (lf 8855401037858544992332) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129454243881) (lf 134701986218032) (lf 62129454243881) (lf 62129454243881)) (node (lf 85771235967004) (lf 972867686445547556) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 15235113123) (lf 131952938975276) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 131948912394330) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 6493884492663606050824) (lf 2023635) (lf 2023635)) (node (lf 774704903854850076) (lf 1071964470836527172) (lf 774704903854850076) (lf 774704903854850076)))) (node (node (node (lf 1204363) (lf 9150611967044938924060) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 8412580088802280210486) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068487) (lf 1103464382010146836) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178789) (lf 828753600296828940) (lf 3178789) (lf 3178789))) (node (node (lf 1302667) (lf 105560230330408) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 131948912394298) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101296856) (lf 1103490771363348516) (lf 15101296856) (lf 15101296856)) (node (lf 3359067) (lf 738672809240461334) (lf 3359067) (lf 3359067))) (node (node (lf 10404224881745549475850) (lf 864785690750566444) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 125907840311429) (lf 136353133035596) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177933) (lf 134705074077790) (lf 16175177933) (lf 16175177933)) (node (lf 425995) (lf 1071957877524906022) (lf 425995) (lf 425995))) (node (node (lf 1026915284114751620) (lf 123151745237044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 136354475212896) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 675614717875765256) (lf 7986798679) (lf 7986798679)) (node (lf 1080949679992504348) (lf 1071975465952804952) (lf 1080949679992504348) (lf 1080949679992504348)))) (node (node (node (lf 4630814725) (lf 1008900880973791272) (lf 4630814725) (lf 4630814725)) (node (lf 11216124835161333678120) (lf 963870381855916086) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510288981) (lf 134700107169812) (lf 6510288981) (lf 6510288981)) (node (lf 3178801) (lf 7969669061156398088212) (lf 3178801) (lf 3178801))) (node (node (lf 14161191059) (lf 1117009263874179112) (lf 14161191059) (lf 14161191059)) (node (lf 1432179320012849198) (lf 963875880487796800) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1603338648727339044) (lf 134702523793446) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359079) (lf 7453367393773962166294) (lf 3359079) (lf 3359079))) (node (node (lf 86322065875085) (lf 7822338316140471222316) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 125358553464916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16108085478) (lf 1130534361507938372) (lf 16108085478) (lf 16108085478)) (node (lf 112159514902604) (lf 999892582744703018) (lf 112159514902604) (lf 112159514902604))) (node (node (lf 1035927981061849222) (lf 954875276826345524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513271053890756686) (lf 1103458883646619656) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136905708437720) (lf 8781397851398063046664) (lf 136905708437720) (lf 136905708437720)) (lf 85767947239452))) (node (node (node (lf 145138219294724) (lf 126450682724392) (lf 145138219294724) (lf 145138219294724)) (node (lf 3557187621) (lf 131953610063926) (lf 3557187621) (lf 3557187621)) (node (lf 1558295504352788506) (lf 1130514567211335702) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7969741118750436147220) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747794) (lf 15033172008) (lf 116558702747794) (lf 116558702747794)) (node (lf 1597507) (lf 1026926275271098432) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1130507971483648042) (lf 131407143526599) (lf 131407143526599)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))) (node (node (lf 6510092317) (lf 1035922479141044268) (lf 6510092317) (lf 6510092317)) (node (lf 99739700883462732043010058) (lf 123159664394326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175186096) (lf 138003608223824) (lf 16175186096) (lf 16175186096)) (node (lf 918820090991149084) (lf 909834889216999492) (lf 918820090991149084) (lf 918820090991149084))) (node (node (lf 90067113590792198824411146) (lf 1026938369496236084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1130507969201946632) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 972852292208951304) (lf 3252619) (lf 3252619)) (lf 8265060165114212745244)))) (node (node (node (node (lf 548875) (lf 1035913683048022044) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 16643981364) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1103478675124649996) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 112711552835717) (lf 126450682773544) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 125351037190202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 1130534358689366042) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244369) (lf 891794097059708948) (lf 3244369) (lf 3244369))) (node (node (lf 729111) (lf 963864884029063212) (lf 729111) (lf 729111)) (node (lf 14295802051) (lf 112157300310092) (lf 14295802051) (lf 14295802051)) (node (lf 66527500738601) (lf 134701986414640) (lf 66527500738601) (lf 66527500738601)) (node (lf 131948911853579) (lf 828759099599880230) (lf 131948911853579) (lf 131948911853579))) (node (node (lf 55528894275619) (lf 918834384642424884) (lf 55528894275619) (lf 55528894275619)) (node (lf 990904631520952460) (lf 8486529217773582450784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 6051198663690790535176) (lf 2056371) (lf 2056371)) (node (lf 9150359765465805717532) (lf 1071965570347958342) (lf 9150359765465805717532) (lf 9150359765465805717532)))) (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 8265060179407863906358) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571222) (lf 1103472078591655956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 792710507210866700) (lf 3162407) (lf 3162407))) (node (node (lf 1695903) (lf 1026932871938015272) (lf 1695903) (lf 1695903)) (node (lf 483357) (lf 16643981370) (lf 483357) (lf 483357)) (node (lf 7181492323) (lf 137999715794980) (lf 7181492323) (lf 7181492323)) (node (lf 3162463) (lf 747680006884605974) (lf 3162463) (lf 3162463))) (node (node (lf 711654513434574986) (lf 1008900880973905964) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687883331) (lf 8855401042256591503444) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906480301) (lf 138004682702958) (lf 15906480301) (lf 15906480301)) (node (lf 100064886997046) (lf 8781559997477323096102) (lf 100064886997046) (lf 100064886997046))) (node (node (lf 1368103) (lf 136347495383092) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 126459138850916) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 828752500516749320) (lf 16712130775) (lf 16712130775)) (lf 7822239228152575868956))) (node (node (node (lf 13221568645) (lf 1080958476085461032) (lf 13221568645) (lf 13221568645)) (node (lf 132503030833297) (lf 8855401025763917086774) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384981) (lf 137998642249748) (lf 14564384981) (lf 14564384981)) (node (lf 3309873) (lf 7969687075554907602964) (lf 3309873) (lf 3309873))) (node (node (lf 12013756563) (lf 1026938369496236072) (lf 12013756563) (lf 12013756563)) (node (lf 12886466718) (lf 1026926274868363328) (lf 12886466718) (lf 12886466718)) (node (lf 1099008066820260036) (lf 1130512369261789222) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342697) (lf 7969885235038023893014) (lf 3342697) (lf 3342697))) (node (node (lf 120956816408716) (lf 9150503889449974857772) (lf 120956816408716) (lf 120956816408716)) (node (lf 14564237449) (lf 1080980466318524500) (lf 14564237449) (lf 14564237449)) (node (lf 16040902862) (lf 1130525565549002822) (lf 16040902862) (lf 16040902862)) (node (lf 1008923970718318603) (lf 101166881570864) (lf 1008923970718318603) (lf 1008923970718318603))) (node (node (lf 26940786663433) (lf 1080976068271767604) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 7969786148149640167432) (lf 136905573990584) (lf 136905573990584)) (lf 10469457948))) (node (node (node (lf 221195) (lf 100059450884136) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 1008911876090232890) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 134700241584150) (lf 14832804045) (lf 14832804045)) (node (lf 3293509) (lf 765693307493105684) (lf 3293509) (lf 3293509))) (node (node (lf 3691175955) (lf 15301640232) (lf 3691175955) (lf 3691175955)) (node (lf 13356277955) (lf 8855473088855513284672) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 138000118448170) (lf 135805726941351) (lf 135805726941351)) (node (lf 3449251) (lf 747687705076613156) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 8855473100950141190230) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 138004682096720) (lf 974899) (lf 974899)) (node (lf 1026906483658653724) (lf 1071965575314260038) (lf 1026906483658653724) (lf 1026906483658653724))) (node (node (lf 94569476931722) (lf 126450683035700) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522515988) (lf 1130514566271811592) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 8781623031379431981064) (lf 3514795) (lf 3514795)) (lf 9150503880653881835548)))) (node (node (node (node (lf 9518817198302440800260) (lf 8412724189696705167388) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 792728653582860428) (lf 100061598400566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 1130507969470382092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 7231799293808627335180) (lf 3326231) (lf 3326231))) (node (node (lf 7527046280383705464964) (lf 475176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886417590) (lf 136347495645242) (lf 12886417590) (lf 12886417590)) (node (lf 6510338137) (lf 1103478676735262756) (lf 6510338137) (lf 6510338137)) (node (lf 3375445) (lf 81370840432660) (lf 3375445) (lf 3375445))) (node (node (lf 5972860937) (lf 1080958476085526572) (lf 5972860937) (lf 5972860937)) (node (lf 14295867589) (lf 9150611993433217990732) (lf 14295867589) (lf 14295867589)) (node (lf 13282196226605860028456) (lf 134703329247300) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 1035922481624170540) (lf 855785095410728998) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 55528894341157) (lf 1026920777309929524) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 1035951066711900256) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224480056518695862450) (lf 7969660047360073564168) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 864776894657495068) (lf 972888577166475338) (lf 864776894657495068) (lf 864776894657495068)))) (node (node (node (lf 872488965) (lf 131951865233436) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 9150503894947532996662) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 1103478675661520916) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 11879456905) (lf 13690830888) (lf 11879456905) (lf 11879456905)) (node (lf 434221) (lf 954868680159297600) (lf 434221) (lf 434221)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 7305703369191469744150) (lf 3408225) (lf 3408225))) (node (node (lf 1286173) (lf 1116987273641410604) (lf 1286173) (lf 1286173)) (node (lf 1468229559387799623) (lf 14227816532) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 62129856929839) (lf 138001460625470) (lf 62129856929839) (lf 62129856929839)) (node (lf 117657073008698) (lf 972868785957175334) (lf 117657073008698) (lf 117657073008698))) (node (node (lf 10847144907794660253730) (lf 963875879145439284) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 16040714439) (lf 136354743648356) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 738665112659066888) (lf 16577650871) (lf 16577650871)) (lf 8412535038512355262492))) (node (node (node (lf 11074183301) (lf 3892740136) (lf 11074183301) (lf 11074183301)) (node (lf 131953275011216) (lf 8412724203990356328502) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272277) (lf 1130493676490096662) (lf 15101272277) (lf 15101272277)) (node (lf 3506485) (lf 828752501322055700) (lf 3506485) (lf 3506485))) (node (node (lf 3557007381) (lf 7114276904) (lf 3557007381) (lf 3557007381)) (node (lf 532543) (lf 12885639232) (lf 532543) (lf 532543)) (node (lf 1099008066820014244) (lf 1130522264866586662) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162479) (lf 82470352060438) (lf 3162479) (lf 3162479))) (node (node (lf 12819095707) (lf 8412670155297269645356) (lf 12819095707) (lf 12819095707)) (node (lf 14497136776) (lf 1008923970718351446) (lf 14497136776) (lf 14497136776)) (node (lf 62129856716849) (lf 134703731048522) (lf 62129856716849) (lf 62129856716849)) (node (lf 1138778) (lf 7969876242132420296752) (lf 1138778) (lf 1138778))) (node (node (lf 57727649128485) (lf 1026937269984591924) (lf 57727649128485) (lf 57727649128485)) (node (lf 5839151171) (lf 1130493675550572552) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 909828288926007304) (lf 2007261) (lf 2007261)) (lf 8265006121918684200988))) (node (node (node (lf 1269899) (lf 1008906378532012072) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 1116998268757737530) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1130494776270176282) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 909828289731313684) (lf 3227975) (lf 3227975))) (node (node (lf 118208171532435) (lf 15435874344) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624729795) (lf 131954281152576) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 138000118644778) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3219847) (lf 792723701350400036) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 113263322349706) (lf 136353804124246) (lf 113263322349706) (lf 113263322349706)) (node (lf 1666396739890462770) (lf 134705073422430) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1116978477548240924) (lf 118759604551760) (lf 1116978477548240924) (lf 1116978477548240924))) (node (node (lf 1417261) (lf 1035951066443415604) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 1130525561388253192) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681)) (lf 8412670146501176623132)))) (node (node (node (node (lf 1597573) (lf 9150593952646429409308) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 12214288438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441649815) (lf 137998105182220) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 6051225687487578062860) (lf 3277083) (lf 3277083))) (node (node (lf 148439304617994) (lf 105559156588584) (lf 148439304617994) (lf 148439304617994)) (node (lf 16644571321) (lf 15301640250) (lf 16644571321) (lf 16644571321)) (node (lf 123710025212121) (lf 1103486373316771876) (lf 123710025212121) (lf 123710025212121)) (node (lf 3539285) (lf 999880488116797460) (lf 3539285) (lf 3539285))) (node (node (lf 32437539397651) (lf 7527091331768779194412) (lf 32437539397651) (lf 32437539397651)) (node (lf 14295801989) (lf 1117004865827848268) (lf 14295801989) (lf 14295801989)) (node (lf 1630363545429098538) (lf 16443179088) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 112159514787892) (lf 101166210482214) (lf 112159514787892) (lf 112159514787892))) (node (node (lf 125905692565667) (lf 105557411708980) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 1080987063388291168) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 6124994647185017716744) (lf 2023543) (lf 2023543)) (node (lf 1008892084880834588) (lf 1071975465952673872) (lf 1008892084880834588) (lf 1008892084880834588)))) (node (node (node (lf 1409392645) (lf 94561892663336) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 8486457137089800208438) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769431) (lf 1130507970007253012) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522857) (lf 1071933684510949388) (lf 3522857) (lf 3522857))) (node (node (lf 1812127763) (lf 1026937269984591912) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 8855392024062220468288) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 1103475378334548006) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 999900282413105174) (lf 3391845) (lf 3391845))) (node (node (lf 15944730714125) (lf 8412580083304722071596) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503777987) (lf 8855446078252865290324) (lf 15503777987) (lf 15503777987)) (node (lf 13503521126143666798638) (lf 1130534361105285182) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 9329000506) (lf 828759099868315690) (lf 9329000506) (lf 9329000506))) (node (node (lf 100066766635142) (lf 105560230330420) (lf 100066766635142) (lf 100066766635142)) (node (lf 12396716473473078771788) (lf 136354877866086) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 206716307161192) (lf 747672310303211528) (lf 206716307161192) (lf 206716307161192)) (lf 100066027552796))) (node (node (node (lf 1237127) (lf 117653515960360) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 125356540198966) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 134702523662358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 8191093040436098662420) (lf 3211583) (lf 3211583))) (node (node (lf 117108525670547) (lf 1026943867054456872) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272048) (lf 8855446067257749012544) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273252903) (lf 1130534359494672422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3482023) (lf 855785094605422618) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 8412679162496524402732) (lf 14966841503) (lf 14966841503)) (node (lf 58829040083011) (lf 8412724221582542372950) (lf 58829040083011) (lf 58829040083011)) (node (lf 1657386792259289136) (lf 134703731245130) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 774704900767809564) (lf 972874283515314224) (lf 774704900767809564) (lf 774704900767809564))) (node (node (lf 10920940892388331929608) (lf 1117009263874179124) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14295916691) (lf 1103478674856214536) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 101164197412872) (lf 3187075) (lf 3187075)) (lf 8855301932278463594524))) (node (node (node (lf 42334217805837) (lf 1080963973643681832) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 963886874261880890) (lf 101717107859607) (lf 101717107859607)) (node (lf 1576312652513886286) (lf 1130507970409906202) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3162443) (lf 101165002719252) (lf 3162443) (lf 3162443))) (node (node (lf 963857191810515078) (lf 1117024657037197352) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8338874188302428700867) (lf 8486457149184428113996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 1130507971886301232) (lf 62129454243941) (lf 62129454243941)) (node (lf 85771235524636) (lf 7969885242734605287460) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 11476983971) (lf 1080958476085968940) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 15301640282) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 138004682096744) (lf 2007251) (lf 2007251)) (node (lf 7084324429206577840156) (lf 118759604682840) (lf 7084324429206577840156) (lf 7084324429206577840156))) (node (node (lf 3020251173) (lf 1117018059967332404) (lf 3020251173) (lf 3020251173)) (node (lf 121510330671253) (lf 1103463281961631756) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149)) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 548869) (lf 8486466129995403804700) (lf 548869) (lf 548869)) (node (lf 130304007577771) (lf 868404) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834291348) (lf 1130493675819008012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 95118293082253) (lf 117653516009512) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642742935) (lf 1035945568885194810) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269340878) (lf 1130525562596212762) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457357) (lf 882786896194338836) (lf 3457357) (lf 3457357))) (node (node (lf 1543675913) (lf 864785690750517292) (lf 1543675913) (lf 1543675913)) (node (lf 11953868503918561476612) (lf 117661435084876) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500754985) (lf 138000521101360) (lf 66527500754985) (lf 66527500754985)) (node (lf 3489988619) (lf 999889284209819684) (lf 3489988619) (lf 3489988619))) (node (node (lf 8338730055520019054755) (lf 136350985551916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 868442) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 630578721601978376) (lf 2023603) (lf 2023603)) (node (lf 8264916049926136627228) (lf 909835983359918150) (lf 8264916049926136627228) (lf 8264916049926136627228)))) (node (node (node (lf 1335435) (lf 125354795368476) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 1130485979774369812) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195173) (lf 747674510937079820) (lf 3195173) (lf 3195173))) (node (node (lf 1695883) (lf 1080969471201902632) (lf 1695883) (lf 1695883)) (node (lf 532539) (lf 868410) (lf 532539) (lf 532539)) (node (lf 1859683) (lf 1130512369127571492) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 828753600967917590) (lf 3391835) (lf 3391835))) (node (node (lf 10404368996933625331722) (lf 918828887084318764) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177901) (lf 138003608961118) (lf 16175177901) (lf 16175177901)) (node (lf 100064886734902) (lf 7453376409769309945894) (lf 100064886734902) (lf 100064886734902))) (node (node (lf 125355399856260) (lf 126450682773556) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 1035953265735155812) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 828747002958528520) (lf 7986798647) (lf 7986798647)) (node (lf 1116978477548339228) (lf 1071978764487688286) (lf 1116978477548339228) (lf 1116978477548339228)))) (node (node (node (lf 9463472261) (lf 1026915279751708712) (lf 9463472261) (lf 9463472261)) (node (lf 11216124835161333661736) (lf 8265105215404137693238) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120901717) (lf 137998642053140) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 675621314945531924) (lf 3211569) (lf 3211569))) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372703) (lf 8855401031261475225664) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603336999258325028) (lf 138001058676774) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 882787995705966614) (lf 3408231) (lf 3408231))) (node (node (lf 121506572181645) (lf 7896125292435443646508) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564253893) (lf 1035944469642133588) (lf 14564253893) (lf 14564253893)) (node (lf 131957436235982) (lf 1130514570432561222) (lf 131957436235982) (lf 131957436235982)) (node (lf 1008918476045942860) (lf 1071950177185366058) (lf 1008918476045942860) (lf 1008918476045942860))) (node (node (lf 26940786663461) (lf 963882476215304244) (lf 26940786663461) (lf 26940786663461)) (node (lf 1513271053890756684) (lf 1130480481410842632) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 136905708437688) (lf 828755799051681800) (lf 136905708437688) (lf 136905708437688)) (lf 1008892084880883740))) (node (node (node (lf 79174032212100) (lf 131948911951912) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557072917) (lf 136351656640566) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 137998776270870) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 8191102047635353419796) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 1035953265466703912) (lf 116558232961156) (lf 116558232961156)) (node (lf 4765294659) (lf 8855464081656258527296) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1130511270018580522) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375481) (lf 747687703466000420) (lf 3375481) (lf 3375481))) (node (node (lf 794689) (lf 94565114265644) (lf 794689) (lf 794689)) (node (lf 99740291179273090748661770) (lf 8486529212276024311894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175169712) (lf 16442523728) (lf 16175169712) (lf 16175169712)) (node (lf 954848888546983964) (lf 107764488208452) (lf 954848888546983964) (lf 954848888546983964))) (node (node (lf 90068884478223274941366282) (lf 1035945568885194804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 1103489669972656136) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 74773770665992) (lf 3318163) (lf 3318163)) (lf 8412634117704157593628)))) (node (node (node (node (lf 286739) (lf 85769021243420) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 864791188308705334) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 1130500272888872972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 666609717644263436) (lf 3326223) (lf 3326223))) (node (node (lf 112711552966797) (lf 7114014760) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 126450683035706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609909481630) (lf 1103473179177041956) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260753) (lf 909808493958610964) (lf 3260753) (lf 3260753))) (node (node (lf 5972877321) (lf 1008900880973856812) (lf 5972877321) (lf 5972877321)) (node (lf 15369543875) (lf 8486511192379956658252) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642281) (lf 138000521297968) (lf 66528037642281) (lf 66528037642281)) (node (lf 94567328546860) (lf 8191147093527231856678) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 29140078370853) (lf 954863182198259764) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062962225558880396) (lf 8855464099248444571744) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 6124985639985762959368) (lf 1859795) (lf 1859795)) (node (lf 94568469331996) (lf 999907975907491910) (lf 94568469331996) (lf 94568469331996)))) (node (node (node (lf 1597603) (lf 1080949679992946716) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 8412634131997808754742) (lf 7449468967) (lf 7449468967)) (node (lf 9076770979996205891734) (lf 1130493676355878932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 855785093665898508) (lf 3211559) (lf 3211559))) (node (node (lf 927828394321723526) (lf 1035940071326973992) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 532533) (lf 7822338327135587500096) (lf 532533) (lf 532533)) (node (lf 7181459523) (lf 1103500666968145956) (lf 7181459523) (lf 7181459523)) (node (lf 3277151) (lf 7969741119849947774998) (lf 3277151) (lf 3277151))) (node (node (lf 86871888846986) (lf 1035922479140782124) (lf 86871888846986) (lf 86871888846986)) (node (lf 56630687948871) (lf 9150548947436481200212) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 1130511271360757822) (lf 1957999) (lf 1957999)) (node (lf 100064887128118) (lf 91266445082662) (lf 100064887128118) (lf 100064887128118))) (node (node (lf 56628540153895) (lf 475188) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 15301689444) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 738665111048454152) (lf 16712130743) (lf 16712130743)) (lf 7896026204447548293148))) (node (node (node (lf 10000375941) (lf 1116987273641295912) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607889) (lf 117659958689846) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043093) (lf 1130534358286712852) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326257) (lf 6125057704176870785044) (lf 3326257) (lf 3326257))) (node (node (lf 14161240211) (lf 1117010363385823272) (lf 14161240211) (lf 14161240211)) (node (lf 105565935550622) (lf 1035933474257322048) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820260004) (lf 1130514568285077542) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391851) (lf 909809593470238742) (lf 3391851) (lf 3391851))) (node (node (lf 990878240020267148) (lf 112161729380396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14497136836) (lf 14227947604) (lf 14497136836) (lf 14497136836)) (node (lf 1974385) (lf 134703462809670) (lf 1974385) (lf 1974385)) (node (lf 123154631229530) (lf 972878686393663536) (lf 123154631229530) (lf 123154631229530))) (node (node (lf 57727649128487) (lf 1117004865827602484) (lf 57727649128487) (lf 57727649128487)) (node (lf 5704933443) (lf 1130485978969063432) (lf 5704933443) (lf 5704933443)) (node (lf 2056429) (lf 8191147077034557440008) (lf 2056429) (lf 2056429)) (lf 7822284264148849655836))) (node (node (node (lf 352267) (lf 918834384642424872) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 1035933474257109050) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 137998776467478) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 7969786154746709934100) (lf 3342661) (lf 3342661))) (node (node (lf 5838921751) (lf 126450951569448) (lf 5838921751) (lf 5838921751)) (node (lf 13624713411) (lf 126456722931776) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1130522265135022122) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473785) (lf 8781397866791225835556) (lf 3473785) (lf 3473785))) (node (node (lf 2885984291) (lf 8486511174787770613804) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 126458199326806) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1130525566756962392) (lf 811091) (lf 811091)) (node (lf 1035913683047612444) (lf 111063023091786) (lf 1035913683047612444) (lf 1035913683047612444))) (node (node (lf 11544125578) (lf 136347495645236) (lf 11544125578) (lf 11544125578)) (node (lf 1531270608053633044) (lf 134699301863432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 999873891047030792) (lf 3178761) (lf 3178761)) (lf 112160655638556)))) (node (node (node (node (lf 1138821) (lf 8486511165991677591580) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 1008906378532044854) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748119) (lf 1130512367516958732) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522841) (lf 7453160222693544607756) (lf 3522841) (lf 3522841))) (node (node (lf 7527046286980976582794) (lf 918839882200645672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 737338) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338129) (lf 1130500274499485732) (lf 6510338129) (lf 6510338129)) (node (lf 3391829) (lf 8191327227616722354196) (lf 3391829) (lf 3391829))) (node (node (lf 729097) (lf 1116987273641361452) (lf 729097) (lf 729097)) (node (lf 15369609413) (lf 8855473095452583051340) (lf 15369609413) (lf 15369609413)) (node (lf 61030076801067) (lf 134703463465030) (lf 61030076801067) (lf 61030076801067)) (node (lf 1080958477897957420) (lf 882806693175001126) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 55528894275589) (lf 1035927976698888244) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695823) (lf 8855473106447699329120) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 8191020976244990836744) (lf 2040053) (lf 2040053)) (node (lf 918820090991247388) (lf 999910174930747466) (lf 918820090991247388) (lf 918820090991247388)))) (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 112162400469046) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 1130500273425743892) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 101164465651724) (lf 3326247) (lf 3326247))) (node (node (lf 96766755176584) (lf 963886874261880872) (lf 96766755176584) (lf 96766755176584)) (node (lf 434205) (lf 8412670166292385923136) (lf 434205) (lf 434205)) (node (lf 15504007363) (lf 134701181108260) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 7969786155846221561878) (lf 3490145) (lf 3490145))) (node (node (lf 1946378261) (lf 11543199788) (lf 1946378261) (lf 1946378261)) (node (lf 12027736550504854511682) (lf 8412724220483030745172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856897071) (lf 1130522266477199422) (lf 62129856897071) (lf 62129856897071)) (node (lf 9328869434) (lf 999890383721447462) (lf 9328869434) (lf 9328869434))) (node (node (lf 10847144912193109426215) (lf 1008911876090232884) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040845519) (lf 1080990361923174502) (lf 16040845519) (lf 16040845519)) (node (lf 1117028512710705334) (lf 8781388844198808289288) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 8486322014807327686684))) (node (node (node (lf 13221666949) (lf 105557411659816) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685136) (lf 8486511180285328752694) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711885013) (lf 1130494776001740822) (lf 16711885013) (lf 16711885013)) (node (lf 3522869) (lf 7305649324896429572116) (lf 3522869) (lf 3522869))) (node (node (lf 5704491029) (lf 131948912263208) (lf 5704491029) (lf 5704491029)) (node (lf 4362592305) (lf 8412724209487914467392) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 8191327228716233981974) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 9150539918246993887276) (lf 14966579355) (lf 14966579355)) (node (lf 14497120392) (lf 117654858448982) (lf 14497120392) (lf 14497120392)) (node (lf 62129454063665) (lf 138002265931850) (lf 62129454063665) (lf 62129454063665)) (node (lf 15435874315) (lf 8191246178216592326704) (lf 15435874315) (lf 15435874315))) (node (node (lf 57727112224777) (lf 1035944469373550644) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839151123) (lf 1103473177297993736) (lf 5839151123) (lf 5839151123)) (node (lf 1941725) (lf 101164197216264) (lf 1941725) (lf 1941725)) (lf 8412580074508629049372))) (node (node (node (lf 1400971) (lf 1026920777309929512) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 12885426234) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 1130496975293464602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 101165002522644) (lf 3260743) (lf 3260743))) (node (node (lf 118209782145171) (lf 131948912394280) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 136352327729216) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 1130534359763107882) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3416479) (lf 882806693040783396) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1035951066443415642) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 138003608305758) (lf 2023669) (lf 2023669)) (node (lf 10469310492) (lf 122058139484240) (lf 10469310492) (lf 10469310492))) (node (node (lf 26941055131685) (lf 1080987063388209204) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 134699302060040) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449)) (lf 8486457122796149047324)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 7822284278442500816950) (lf 3288719403) (lf 3288719403)) (node (lf 135804250415255) (lf 1130525561656688652) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178785) (lf 6125012663782550487052) (lf 3178785) (lf 3178785))) (node (node (lf 1187979) (lf 1008911876090232872) (lf 1187979) (lf 1187979)) (node (lf 4228341803) (lf 126450951569466) (lf 4228341803) (lf 4228341803)) (node (lf 123709958095064) (lf 1130507971080994852) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359063) (lf 1071938082557460500) (lf 3359063) (lf 3359063))) (node (node (lf 50029725442067) (lf 7896026213243641315372) (lf 50029725442067) (lf 50029725442067)) (node (lf 15369543813) (lf 13691076684) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545428901930) (lf 16845832272) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 116557561364532) (lf 972878685722574886) (lf 116557561364532) (lf 116557561364532))) (node (node (lf 125905692565637) (lf 112155286782004) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 15033253984) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 6493929528659879837704) (lf 8121147495) (lf 8121147495)) (node (lf 1026906483658752028) (lf 122052770775120) (lf 1026906483658752028) (lf 1026906483658752028)))) (node (node (node (lf 2483134469) (lf 864785690750451752) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681343016) (lf 954863183674900534) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510288983) (lf 1103489670777962516) (lf 6510288983) (lf 6510288983)) (node (lf 3162411) (lf 6051207677487115059220) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 1035944469373550632) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935570990) (lf 8265105220901695832128) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 57731139264549) (lf 1130496976098770982) (lf 57731139264549) (lf 57731139264549)) (node (lf 3457381) (lf 101165136936982) (lf 3457381) (lf 3457381))) (node (node (lf 1946378253) (lf 8855301941074556616748) (lf 1946378253) (lf 1946378253)) (node (lf 14430101703) (lf 9150593983432754987092) (lf 14430101703) (lf 14430101703)) (node (lf 13503521126143398363182) (lf 1130512371275055172) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1105978) (lf 101166479114282) (lf 1105978) (lf 1105978))) (node (node (lf 126455045701766) (lf 1080969471201902644) (lf 126455045701766) (lf 126455045701766)) (node (lf 1513262256791076940) (lf 1117024657037197418) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 206716307161176) (lf 7969741112153366380552) (lf 206716307161176) (lf 206716307161176)) (lf 864776894657544220))) (node (node (node (lf 1368199) (lf 6040223784) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 8855473083357955145782) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 138001058545686) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244351) (lf 738671709728833556) (lf 3244351) (lf 3244351))) (node (node (lf 117108525670533) (lf 1035951066443415592) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953567416) (lf 9150593972437638709312) (lf 12953567416) (lf 12953567416)) (node (lf 61029808136231) (lf 1103478677137915946) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 101165405175834) (lf 3359091) (lf 3359091))) (node (node (lf 999903581552459926) (lf 8486466138791496826924) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829979623499) (lf 8486511197877514797142) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186156) (lf 138002266128458) (lf 16175186156) (lf 16175186156)) (node (lf 85765396955164) (lf 8781623053369664536624) (lf 85765396955164) (lf 85765396955164))) (node (node (lf 1400875) (lf 14227767348) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1130500272620437512) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 1071957875511640072) (lf 3195139) (lf 3195139)) (lf 9150449837458353291292))) (node (node (node (lf 9887652997285959254020) (lf 12214255656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135802102669479) (lf 116555346772026) (lf 135802102669479) (lf 135802102669479)) (node (lf 1576312652513853518) (lf 1130511268944838682) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3195211) (lf 1071957876316946452) (lf 3195211) (lf 3195211))) (node (node (lf 963870385950048390) (lf 16107044904) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 954875278302806092) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1103489672657010736) (lf 66527500755045) (lf 66527500755045)) (node (lf 85771235573788) (lf 999889283538616356) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 12013854883) (lf 1116987273641803820) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 126450951569498) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 5460866824533992112136) (lf 2007219) (lf 2007219)) (node (lf 7527046286976412385308) (lf 122058139566174) (lf 7527046286976412385308) (lf 7527046286976412385308))) (node (node (lf 24741897609229) (lf 15301640244) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 1130484879725854732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301)) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p36413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc8278713206634441028cf700de089c81e82d1059a09ac16d81b30c621b944b58609015e0e5c04e503d8e26415c1028cf7044e01bc0ae8d7912fa027430485e50c621c5c135903ca0c72fec0238fc8a07b40f416550338c6632ec66e816d20ae01cc38981f50b9e08cc10b81f30056409c646806d2066406282dc42901f940ce82b807303e60084827839712fa02bc0ae8d78a033088404e902d0c120b4c2f282cb0c6209ac0d94633a0ae413c38981f5041208340288cf71a2201bc10f9033015205746bc897d013a18242f2863120323374319902d0e2e0b4c13582ca8c6707343195033a0ae1c4c1068d11041233dc10f806f03ea416c16682d320651c5638a862ca0b7415c389820d1a220144827901919ba073482d501980be05d480c81bca0c30d04278505f847e3f740d9505d8de618b282dcfc917f5415e82b80a520b5415e38990550b9e415c10d905b02b231c4085810520b9416e389905b20a941766278bfb00aa3f9282dd03d0599409622e9024a0b31bd430d505798461c4c82a806b03ea080c0f98cbb005600bc01f9027191a04e403f85fb0bba186482b82cd015a05740ac83751af231c46b080bd08ba049a82bc713207a41562e78219043a414603b9050a09f1c4c2e7809f01420b34124904f0432414e10e905182ee07ca827c71301420b341248d1105a625a4051809f03ea022c05883711ada0b8c5fd8d6104f201c466e8221039a40a27e1c377162e0e1c6a98d451ada0e6c173904b1af20ebc246848f092210247e1504d8de619c2825c39b013a181430485dd0bca1a2433a83bf08ee0cc2824c61b208f1bd430347138e2634b2341c61d0dae1a0a382c5d100e601d40a6870503c21bfa822c075025d406e80d813900e6308a4b5c58d0b02017402f828f12d51c4e389805b20891c4e3898d1105b60b34820c0a104a11c4e81c8cf70e2607dc65d81fb18464104822cbfb208a0564821504585a209ec821c10b18e14106028903b8162019a813c155203d256605f80fa8c67019c5fd46138c261b5c31947158de617ba389c9591a5a0b6c688871310a21c540d18cbb038e337413c82d092b30b34389d03b0e2640e467b858b0b0202840ae815902aa35e46388c8d017a409c6b08b171aa610cc2088958a07f1be436f503b8b1616040ae815902aa35e46388c8d08ba358458b903b1aa540f616d8d2ca07710cc2088962a07301dc0f74fd580f23f5281bc5e70c6940d602380668d9f1bdc3675033a05235b2818c27b01f506ae31a809d0bce18320d1c1a3003606aa817c075205d1c5e0b981b28e2b1c544b58716a05f031c099502d847e40ae04e86450de61812814c23f0c8a1774302809d07320e6c4bc5027991a406c4be806d08ba259c49581e3204b049c30d85e18bc2408e303809ca03704d409b8139189e308c80bc04f012125f61d383a312f3354c58b8d6092d702a416847178e2a25a4168815918e21c5c0858bfa8e2f1c5c033496981420b424b2c05f129705d40de47158b9e16242bc896b0e2a2fec1a684cc8e2b1c544b585cf0b1216042bc84cf099a171c02c827b18e206840158107189e0fec07346db80be05d40df45eb8bd61b6a4a4c0b50e330b8c16647178b9e16242bc804b009a134a38ac96b0b9e16242bc84cd0e321c542af87168e2b35f42bc85cf0b1213342c085030e2a0d1c27847178e2e25f44b48317061e406c4a547158e2a25e44b28317061e406c4a447198b1215e42e78719099925ae80b896a92ff007401781a092d7173c2c485810af213342e28719862e0c3c4bf896b0e32253480dc37306be358280bd017203540862e8858b0af20c6c1ff501f80ea04ca80dd0191ae6162c2c4858118e235f4279901b085a10bc0ae83b3203b3ef4246501ba03610342078d791aa605741d9848ea037257c2838842a03309e4696501784f634b280ac5890b0213ca809c59b062a11b41ff417f82fe06042ca4ff188e23fc2808c59708ae1712807c3ed201b1a6c2df85ed8bda1bc2805c6e90ca31bdc32850098b5e165c14985c8a00f3f5c01846598df21962802c2af1221400e1e683eca00303bc1384fff8b5a165c22985c49ffb1a54352c6f90d493fee2cb85c49ff31a5434fc6f90d3d3fde1708ff5849e02ba7f9c02b005a12ea0f6c18503d93fc6044814c9fdf16a421f80ef08293fb62c4857b1f753fae2cc84cd0bae0ffa7aac3cb07d538ee71d82011ea93fa603b817703d93f9e213842101a13f9602d8fe3816a019a58cc0c301c10db617a836c962f01e41d682f506e92c4e05f80e096232c4458984fd0a122c62589cb2109fe2c5a588cb151626140c5884fe181c200ac0d34fdf84823f7631686f30c8919de33b8fdb8dae184a7ecc0a7015600c27ebc17902f616527eac3af06e93f4e2d684869fa301842e285ab0b5a0d127e7c55f1f9b0edc0574fcb818a0f8a2e5c5ab0b953f2602d80668d5b1bcc3564fc7817e038a7e2c469072917362cb85cc9f870cc47e0c3bf1f7f19c4218c6f30d110db603c83ad06d910ae218858508553ef62e884a489172fb422e8bf4890f122c05684869f7711c42ec451f86be147a7dcc5bd098a3ede37486bd8dee1af27dac35f08c93ece2d084410b7d3ec67d88b3d08722d827d8c43d08862cb27d7c3db07ba00c27d6c5330a6a02727d5c17d03893ea623b83d308c1) (ReplayFast.packedGroup 6 0x41542b1903921c2073c6a890c9176e33d25c0c05b00d218cc11285cf0b1215e45c08067014202c41a482cd20aa158c26690c905a640e44c282450346435c0e38c06970301a434186330ba200640238049204e054465885cf0b1216042b084f3219232146b484db170132c60239055009a012c31985cf0aaa158c1a583c5078212641bc89851c7632c27ded0190c6601a4341906b20ae2c5c2c48581069613cc6af8fbd1ab2073c26d849911bd41ae02d80690d0618cc2e885cf0b12160427d856320d6431c03c837506e20074177903b0729431e6ab90bf0aaa23c40e78d5ea0d7016c2e885cf0146029c033801d008e012c0269055072a0dcc6a890c712f5415e58b8d56a03318cc03490cb21de41ac3198069219643bc80c8bdb00de415c0e78bf8a03301dc0f781f303ea4154104802b02d64364813901900da2f42877c1cd21de01dc0f9802b005e409c87890eb00da042c62850f1872e0e7c1d283751aad43be87890ef073e0e941d490c321eb042c63250f399d62c5c67450f180de43b2877c1cd20ae43b60858c58a0af05cc80c905711f543ae03b81ef03e607d40b59018a1d30e7c873c3a5075243968618d56a1c705cc26f81b8a1c31c5c0db84df19d1437e04e90dda0f21c5a86dc6e50c61431e8638ca8a1b3071c0e68bd4a1af08040fd8c92a1ab1b942f950d397da2c5c5f5406980d2432e0ac8ccb84f60b42034c683199601a4036806f18ea32fc0aa908499971a0c62b8633219a089404e86090bca19d4866810b020a04345ec8c3119aa01241a5834d1f92333466580a10146336c17390cb09b20cda868c519199d433e6678b17199943361cf8cd2a0f7027483d80f0a1971024208848f19ad43262aa85531ad1354626d84df1aa12ede5db897aa18f07d40fb903919d5431605682d0a1872c5c6a550c183ee301a85fcccf09be351a85ec6f50bf942ee1358716a17331d464184df162e320285bcd4b2102359281fc575207e1aea85ac531170d42ce0288090a1171bd43205079a0f218c2840c3b321012ede8458bb6a16304e404e8081215f181437985faa15b014c04a50ab80e6011c0484b8197022a84090882aa15317440238049029d429e01a85e700ca06d42f780130bba19c419950a5874a0ea46a345e98cf602742f4860e8bcf18b431a85dd0bce17bc33c9070a1471794850c6090139427e112906719d22f6c1d4909d813a181430485dd0bca17bc33a9071a0e2019284dc09d0666182484cc6e50ce9425e10481eea12301bc1129091073e15545db8aa103c242568158240a1271774302809ca123334c6a5908d075218d42f3867906660cd417584091aae0ebc247508f82d607ca846c1730369422e0f08aa0a1130bac2088336a10f137c1995085a03e00ac0f9508383661c5c0b581f319c14206213848ea0ff0e941d4907d9a062c5c6804c9b8a320bac22e836a8e332c5c6a646838d06415481c86330e32326c6715077817202f48138c76a0d3320458b8c829937326c31986830e3241548348c1291ef23dc0f08890a0eb0e7c83a5073a0e60272835c39f17e141a60fd85cf0ac6347c2aa8984a0c701fc11f85fd20c31bd43234c9b8c661a0c38c8cfa909701240334719a0aa40e402f85d104f20b2c4b482d1037a0b4c05280ad02ba055400d802f02d605d40a683750e3231e46078c9719c2342c681813908ba07fc3c247198e32212c83481f703f6301a425cca920d6418a38cc5d1029a302c6498c7719d633c4100813908ba1e12341c05f0d0605d442586830e3241840ac907700a2326a83dc61120f31b94304507798be042c5f150618e321a0c0ba807300be02bc0df85890b02418283ac09d0aaa41ce30682430c9b179c3265071800e0cca837c51918c9419e036806f18ed1c4e02881a08d071a0c16682d104f20b8a341c68300be02840ac906f0e2606f413c903520cd41be02f8c55020a042c6178bd5009e019a389c15901421c4c62d810b17be41b60238c9b80be019a389c63300e64194341871302ba017c0fb884b1935409620880f0993708ac0378c9b0c8a17743028d270756027264dc22b0482155468f496780be212e13c81bc8e27017c0de827919c51a0e2e7807320ca085c319801b005600bc813884b19360284056815d012a02441ba8377026a1a0c0ac90248d0700ac813816b0036017c037822b12ce1c4c8358c791a16340c05e83ab08ba14641b48683024d187636b861ca0d7074c0fb906900ce2fb2834c22b00de0e9428c81e70bc21902389cc73196a1c4c6544c9b80be0b4413c871900ce326c833ccfb03a62f8a4b3c5cf20ca085c4b382d104f20a1c62f49678056409c01780ad02ba05641ba8c5b18aa31446328c6b03ee146422e8966a04b409462c484b8b9e01cc83282170c66212c13c885111f6415c671471981421c6282bc1e11129212e0159027005e006c2e7807320ca085c165896905a20b4c04880ad02ba056409a83751096316c62c8c6b18aa089403790569097173c10b90251096418e115806f1a0632a46ad905783ee0eac816484b8a32212c155888ea04b338463b8cf119d608940368713817a0eac81246338b9e1c4c82b80730c6640cc831821720cb05f40f95063a06640f4696504f83262d7281ec2db04f20b2a819c6331976415c8278cdd2066072483150338c6632ec66e816d20ae)) (q (ReplayFast.packedGroup 6 0x7aa7d6c65f038a31440368c6104660b8487e8fdd18e214e48d1465f814a05ac0b981f318b11806085815b02ba31840e28c5118ae423c036822d0b1a160414880ad0c6a18b435886f30c1a1914300916905c2091487e854f1f5a1524638460182b6042c0e28c5118ae0574630822d0c6a1ac431886e50cbe18048d48c59054a0b028d4c1c502b6314403680a503de45640fa918d1801423e036822d015a029484786350c621ac4372860d0cbe027415f82a518b207cc017837518ca0e6463351a7807201928bbd177013946961528a1ca34708bc04e86050c121bcc37286450c6209140da853115e13f7611080ad0a9a152426b854f036a3f7412246e18dee1b842ba51a183a235da8cfc173054a46760fa81e4a3371a241df519994a6465e15e8a96a32b07446875193854a0afa87fc0a502d605cc87f519188121244243518d806a46328c7c4d70a99463609c807ea31733dc8a78cbaa31315346885121a24231e23a6c5d10b02162c037807119d643cc58b84110866128467684970e99461e114821f19f9461605683a1074a35346bc918389de15328c0c54d09de352a8bfc23119ed45c6304806f04520272838c2d70489309e20883308e534544649835d8152252a0e2c10b06ba44240ab8155205e315c6308c6b22a245bc62c806f0452027430286090de61b942f786750e5209ac0e28c650a3231c46139070838b02b405480a5162e0dd4631802f05ca071426b83328e5340bc0ab8c6b22de0554630835d18ae454462c822900de027430686b10db2182c36b86610c121b9433a86050de617bc88480ad01520294394907118e214641618c6505ae0dd462d802f22e245f626b81bea0e302b42a684ef09ae41c46314729a05e1ca462d81d918dd1ca6817815718d645bc0aa8c6106ba315c8a88c59045201bc04e860d0d621b6430586d70cc218143798689015a02a43948c5502ea06fc26b917118e215242a78c6722e7125c1e25171814214fc896c2c30a9e0b4c12b4729a05e1ca2613d02f06ba315c054894b18aa1ca60eb8c6e86bb44240ab8155205e02942c68581035a0a44613810b18c231ac116916f0e5245c4896809d180218143038609006a1bcc37a86e50bf6177c318908f039231548a78c5902e60d74098813500fe078450e508f814a1c5c0d9908f18b11ca68178155021631841168c270b1a16040d6829122120b8462d81cd05ae1ca48b9517ba11e33c28bcc3ab12f941e683c81b6a2ef182c36b8660984f042c613517583a234ea613d10902aa40bc630822d184e0b848b481cd05ae1d0c8b9d02f02aa318416b815718d645bc81681f521d231640f08a76984f40bc0ab8c6b22de0554630822d015a02948b8809d0c0a1bcc2fd912d180200d40888c27018204c409a808106ee0dc4632837b18cd0d7681780ad014a00b405c80c106ea00546138c6506ba0504040512da05e433c896517180de01ac62c9159180145be1d183a718ca2c5c631516d874602728b5c3a3073a0e9c878516999fa09b462d5047802a027482385de8c871ac43214c97992e4144670516784f6442a8b0d1611919453e0bb914ea2cb0dd4654516380ba056c20d80fca2c30a9467b515f86ea340a335c6e50cd545760bb8218a2b702fc5db467b8cca19ea8acc073040a07ba8abd0af01394556028820902ee0682824c2a5013a41240924431813a0f142188604a2a733841528cfca2a301dc832514f80ee080c0f8514d85b60a42888c27905c1259e0ba896697e744445f9514b80aa40628a4c0bf00ba056407d5147854a04928a2d0d50bfd450e15281e4a2830f4c23b8462a27f11dc5c9513d82aa0b3289dc3cd07d544e603781e4825f01d42e88251014202cc0979137a03e03040a8513580ea174400c805500a24452899c2a9126144c615482af14e144be80f80c1205e042c896c111184d44ae02d80491fc544a633a8332a24f1a4c3328602a24b190c3588600a24700d401c8c03224331cc88fc0b3041a094288ec7a322370aa43e450b380e602cc10690b2a23344644ec80d70f45446606a80d90ff1445e00c8047222b054409851138dae182a888c10d022e2f3a5f9cc6902162fca887c0a10152212a886c2eb0661403e1e68447201d17b62f6869aa2134424553510b85b60b2a034c06919851a9e37b86a6a2130aa450346eb8dda1baa883c60d0139441663e902f18c1440e8178c7a8d2f1bdc34b510186ea34ca87fc1f319c943e616990f9154d43f687c8a70a1f70b6c63d50f994c60af457850f78a9e1512878d0c31a6543be69983a51a7943a603a81eea1c3055416850d780760192817c153205d433e03a80c1028a04c2864cc770a32320a4a4c0a11291122e2458bd0a18f173c1db8cb0a183087c1108cbea0ef33c46749077204941ae1758014a0af0e9c1d190cea0630304813501982ea06827dec0a1014a405a615cc2b17fe04dc6014c2b828204e46154e3b855a24d2658c5670a912ede02e815920612e062a2854d0a9e0e5c83945dd8466177231fc6f30c7d179615489188bbb18cc0348225203243a47de8071013a18142ee85fb0bca00cc023804b009a415481c8b8110a2071c6038ca306fa020a5c0d0d72182302a2f2c6830b02162480c863300d243a47de822500e2027430285dd0c8a1a245c084fb0c121794318805b0b9e019c4b480b104d6) (q (ReplayFast.packedGroup 6 0x4921b1c229054a0044009812b06c607aa687c1c50c024544833835d19c208a404e86090dca19d405680a51a1e45ac19982e505d6457a8b5c0ad09ae13648c4516583b2427287ec5e9066943c61528a76a08702b40528d5b162e0dd46a682e5066534b658b8d5a91ef104483d47298c02454467281c520ce02b4052803902de00540f382e50a3244021aec601015a234c2a4868311ee0d7416b8d3d0aa634ea1aec8d30c0202b42a4868305c223dc87891510e8607142e7835d0e52323467b8fad042e05d430080a9037a34b413e90428e530714300915120ce02b405480a522d640b40e9917b037a1ca487e802f02ea14648b2517b838a18048a8906722d6027430586d70cc209ac161435d838a18048a890671a7a45ac1ae902ca2d714cc57850f1847208ec45548f78c0202b446985490d060b848788af522a20b5c11b88f719c943c63009151015a234c2a486830e860b8457a82d71a7a45ac1cf83a5075243c28b5c2d7038a18048a89067212a0d760e9835d02163182852d0a51aa60e846b050699a72056c6305057800a01927d6c2d7054a2492469c5cf0acd0d7664f8d1304fa0d723a1d18704463392300c8d3038a31d40368fad0c02335c82b809d0c0a1bcc34480ad0e8615242a7917319a5234e7d680ad0e86153426b8601038a234c643806d22d641a4056854d0b12160427b8d65162e0e646ad516b91a618048d05069813a18243728631014a46c4846917a91a73eb405687430a9a135c0e280a511a645ac83491af03e600bc0b58375236201c464151afa0ce31dc8c6c173236141a61d183a720d145ae03688d31f5a02b43a1854d09ae02942c4858109ee0cac58b916b02d6003c0b981f321e60e8c22e809d0c0e182c37a86d70c361abc093916f82c611f28b5d1b1073a32e61d18d5691a7234c3a18601038a07340e481d11916343c056854d0ba216242c084f7197212846b48b17229e125c6af8cf508ba421e1528a8a91a73eb405687430a9a135c46981590c02042c88290ff1a7201b48b5917523613eb646981590c02042c0e285d1210e08b41108227220a34e46728cfd22b234ec0a68c15094234d40e88faca10f234c0ac8601038a174463a8cc919ae08a41118cbf198645648a78cdb029a302464884a119a6075c7d6c139092e1daa3a1c8d302b21d0c4bec97d045e08c4664497d99ba08b469e474391a6056430081c5014a1d0c66e8c8d1a7a35e44be806d013a181437985ef1f5a33dc0f98177197607248d34fad838a3234036897d013a181c37a86410c3602b405080a5054a05cc0f281f520360494094801108ba358458b83711aa60ddc8258d6c8e87234c0ac8601038a1d0c66b8d39190e3eb467882a5210e0e941d487198e32356a843cfad19e205cc0e28c8700da02b4052809d0c0e182437a86e50c8219d40f585191ab62c5c1ba8d4d05ca421a7d6c1c5190e01b405680a503e600bc0bb8375196a356c0e48039074a46e23a1c8d302b20eac7d682e122de1d0c036809d0c121b9433a91af231a332466791a3198546368dd918d039a072464b51bb82b20b84052816b02da43fc0f98c9719d6468e16b845d15a946361d5806d013a182c36b86af0c121b94318815905c246c40d984df04d6463426b83ab015a02a40528d331a62339422e81f3005e0d142048480a31b468c16b918d2331468e03683ab15aa468c8c6c45d1a051d0e469815905c20eac0e280a518ea31f463c8c77039a0b5c0f9874302d6468a8b7c8d302b23eb417083ab038a01bc8b78c7518fa31e40b981cd05ae468a7d6c3ab038a02b4052918d221231d48dd906718ee432404e8519162e0dd430490b91f5a32028ddc1c522b2453c6018c7300d600d40e491b9813a46de30286f30bde01928c6c3ab00da027430486e50cea45bc8d7860b0dae1abc30286f30bf602948db845d19d607bc8ac81f5231a30628dbc47d092e33b40e285d122b205340b18812a36b0a8454b51b399d611745c151af815a02941ac8375005e0b940f98cbf210e43ca8b7c3ab00da027430586d70cc2234c0ac85890b0245bc58b84fb0c02234c2e884a1014a02b40ac83ab00da027430586d70cc245bc1b883770c0a1bcc34491af054a2a8c54c84972186137c66951af9a6a46ae24b83bea2df45bc8d78d32a2df0a9416a82c0a1f3146454848d382160714628860118d6029405690f918b207cc017837518ca117462b817718aa07242e88c670942125c46950f982161804635916f18ae197c0e28c5100da02b411391ab18e2153426b90f9236306ac0da51ab8216315c113860118d645bc0e28c51235631948d7c45d235b14641518a90a3570714628806d015a029458b837518c60b948d4c4df21351806085815b18ae180487cc1d118dd423e63885890b0207ac54f864109f61bd458b860718ca0e9404e4fad85ca18d637291288c03042c0ad8c570cbe0714628806d02ba3184116858d0b020a4405685890c0243e48cc8fad18e2153426b81b509ee319c31a8b170d6231943068fdd873202727d6c65f038a3144036822d1f5a18d4358860d013a0d841cf83a9218631927d6c22d03660af444a46018216056c62b865f038a3144036815d18c208b42c68581052202b430081b509ae3eb42a68c5b18e2137c6318b1718ca0e9404e86050c0e1bcc37a85fb0c8246a462c82a50a32) (ReplayFast.packedGroup 6 0x18040e280ad023a04ec6408b172306473a1aecc6319d234c405e815f854a04aa09dc13b023a0714300915120ce02b40af815d02b641bc1b4835d228e2c5c8e191f50c361bd430391f9013947d60938129017a0a94630435d86d2057c0ae813b023a47d41ae91f7162e47e68f390eea3ef354c8528fbd873e430a1aed1f506d202b4300811d02be0574837815b02760d740e2915120ce028404e86070dea186c320867f22de3ef458b810b18c231941b191ca9f7b34c41528fbca3eb470c0af4369815a18040af9183228d057e300915106d2057c056811d20de18cc115835d230b40f4671436982be18041ae811d230a04ec0e2915120ce02741b4903d02b247ba1b4c60b0dae1abc30386f50cfe190430d906706d204a409380111a1e0a946988d3d162e472c6994d0f8c161b5c3578cf108fa125c67643698142029409a8d0f22de479c6988b17026e04e46998c3d182a1464027836906ee024a8f3c2a5152d45be69e901b054a07d4095800f03c9343e8b78cf082bf180408e9185038a454483380ad1a1e057c34981590cca41bc307c60f013947761528519057207a28e0cc6b08ba3192821cd7908ba25e209dc11d0c0202b4821815d02b641bc09d9147162e460c085917b98e20e94632514782b64702837d06f045208ac69891831a7941be8a88ce519d2460c8bf413b8276410c0ad815d023a0714300915120ce02b404e86070dea186c3209147162e460c8e1917b024a003c05e81eb20de31c28bdd0432386057423a82a522f5451e6318ce91a6202f48a351c7873235b28cec6e50bc543d68bf91c69f7b04d409b81391882305c8598fbd233a329a821d04321ea475e0858c6aa1eb410c22e91c1162e43d28e0c11d0216318a0afc35d0c0207140af903d023a02b48c18d18a087180408e918522a21ca40e2906702b2326c1528229013a410c30386f50c361904092800f03ca07d40e2860122a2419c04e860b0dae19841ae80a123ae0b028c2c0ad231245e46a691851a5946268c18d4d073a352a821c60122a204743948159193608a40e29067013a182c36b8661193608a415281610581343e08e8601015a15248c1854f1a9a45cc6a54c9b9a6234e458b845d1a651ca6879845d19e104760e2860122a2419c82191c1023a323463b91e70456027208ec11d19362a5a08ec11d0e5247748e09043038a18048a890671936343c04e91f7065616042c5843302be47d43194d0f8e5247741ae81c50c02454483386070dea186c09380bd1a1e318264dc72923ba470482181c50c0245448338c9b013a46248fbc15d238f33941158d3ca31318048a881c502be18cc11590ec993747748c4810b0e52470430080ad01520294635845d238e3192394d1dd2382410c0e2860122a2419c075815920d2339469e822b013a181c37a867f0e52326c6994729838a18048a89067238247748218d3d19ca08ac04e80ad015202948e3411d823a1ca28fac22b23e7316467891f188222d6a394c72902b20d74300903d23df042c62f4729826a47748e0904306ba0714300915120ce339469e822b026e04e404e8c3d182a181c8598fbd0dea327c0fa85df0c821ca28eed1c120860714300915120ce45fc04e91dd23cd47b654b82a518b233c42088480a3d709ac16251e7a382410c30080ad015202948e791c7a38e0dd28eec1c50c02454483391c1208645fc04e860b0dae1abc8ee8ced23ce470c67891e9892e11f28eec13b038a18048a890672382410c8bf809d0c0e1bd4320861b054a477409251e7838a18048a890672382410c8bf809d0c0a1bcc34480ad014a33b48e18cf108ba125c67583bf23cb0ddc1b851e3826e30ca8eec011001e07940fa91dca3c30ddc1df519d82de46728efc497153147760e2860122a2419c8e0904322fe027430586d70cc21824372867506ba028405491db8666135c8ecc1c304a209ac16982bea3af0b4c12851d5803606fa8e9c58b08ea16041958433152e2a2422e91d1882231928e7c60122a207148e6d109219232328e5c51906d5470e30091512385472622e8812a2ff08a48bf51c78c121b9433a82e5005e45f419951c581c630aa8e0d043237b0ea41cd8d6ca0870cac05680a500c6410c1d0839b1aae44061ba82ef06a5410e05685490a9e153426b8601038a454483380a52202410c67a8d69045202748de860907821b941bb867506e20ccc1758d5ea37f117454b5043814a02b43009151038a419c2a684d7220246f42a4854f237e47041e28491208619d43728609013a08a467891c382b643b2821c335066610241758487208547068df8d6502b6042c63351bf814a02b43009151038a419c2a684d7220246f415d85490a9e02a423a815f22e633b4114909d03ae32b468f827d129546f634686930dca199433a860f0666027417282eb04520dd467551bba0ce31dc64282292343125c2185101a202462623a815d22f7042c834510186ba18048808d3922d740f46935101815a15242a7854d09ae44040ac810b22d5440605680a51a6a125c1e2868d0dca19d419982e505d644028b5c35d0c0207140af8d0fa07a317a1aec35d1a1e33f40ac810b18b5343e1ae80ad0b9e343c83f8cb11a21343e300915106ba338411481c518f20a9483380ad013a181c37a861b0c82343c6808b171a06460c688915f8a3207ac0f4800f0572)))) (q (q (ReplayFast.packedGroup 6 0x13ec55191792096137c9118cd2a097412c6665223954e487e2989172a14733741148581162e162427d9179013a182c36b866115460b14825c1af11293f0e08e8fc32096454467282d1050e43b2825d0a30bb63f0c69e8765023a412c4be8225045e0b34661921985b6331a825c07903e600bc1b9837702ee07bc0fa8581162e162427d917900da027430286f30bf6488490c838722b2412a69ec6331a79428e7e18765162e176c8bc806d19ee32fc672822f2146184408e82d104d641dc62c90cb19c5412e2e885cf072a158c047921d02422a9c55185311555351666e8d111a8a073486b4fc38eca176c7e191510e5245448bf807919da483c051904aa41f4544676917900da45fc04e860b0dae198467b85cf054248542b1920f19c148568a8917f05820b4c2e7855f04ad3f0e2ed82bb12fa16043b28b170b1213ec03c917900da173c04e86050de617ec7e1921503de07cc0fa802f02ee0dcc1bb921f02422a9c55185311556158c8ac9219244300d4041521f86ee07d404e86050de617ec2c0858909f6173c042921922b2023c2b1921d906a20c490dc531105948666048c17180e485e26f81c9213948562ed85810eca2c5c2c484fb0e5232fc26f82a115453f0e03c806d023a33dc0f781f303ea00bc0bb837319760ddc7e180390106308a909cd610b12160427d91c3a17e2a8a3b2c45d0bb635848bc806d023a451c675822b013a181c304860b0dea1b9436b86410c6219848e192111a661d941685211854a4832907c555155548366ab91f58ba2477e25091dea38708ac08e8ccf238634cc16882cd04d645928e1cccf02e608ac03682a503ca0ac4160514780ee41940f98ccf02ee08bc8a351658e2e073468d82db1a05176e8e185db00f22c5c1d8837106ea35341bb82e51aca0e6c2a4854d0a9e135c1e08fbf066535061d091648bb7470c6ad8d650732176c6a08cf10a9a135c8e18d5b073201b408e91fd1a720b448fa92011a9a460c66b8d77044e05cc905c1d1236148061cc82eb066547f62a684d7073201b4114809d0c0e182437a86e50c36190433a863106c60ccc6a6918319ae482c6bb4d418a92153c8e1806d023a01dc83281ef03e6335c0fa802102ee02bc65a824d0392342c11090948bb7470c6ad8d65014e028c1da8d4d05d6480469c85db1a8233c2835c6f309ae19148fe85449a83047416682d12386356c175839920d601b48fa833309ae15142a78d41043e342c903c2db1a4d35061cc809d0c0a181c37986f50d1219046a051f59ab60e6403686750dca182404e822719ae1d9614391f48bb70474168826b00da41940f98cd702d605dc65a81c9007201942f786f30bb6005408f8764a403470c1da8d4d05d6028c053839920d601b43008cf10452027430286070c121bcc37a86e50d12190433a833309ae15142a78d4187820ddc1af837906f607a46a08c1f215b07d48564601a0ca07cc66b8177045a180465a51ff83f20792825c37106ea0ddc172904aa3f7027430286f323ef1a241e051d3839a46c28e1c11d0ba2173c8e98549238601e41b891fb06e9470e8e9854920d6470c22e811d0ba234cc6ab82cd11a647dc2508739892e1ce28fbcff505b625aa8e9d06b238611741da83b11a8e47dc8e951c3823a17442e791c300f20ec41b883750a9247ee01182ef23f602ba8e1d1c30452481c22e906b00da47046ab80bd073a027430286070c121bcc37a86e50d12186c32086750c6204948ff85490a9a153c26b92091a8e460c667826d02e606e28ffcd57073a029c05580a3076a351c8be920103c9470e22e806d23fe470c03c83b100460dd27d6c1fb1f59481e02e906b023a17442e791c30452481c03c83b106e20dd4057854905de47ee8fd8394a40f11740368d57073a027430286090de61b9434486750c62481c2a4854d0a9e135c9048d472306333c6af920b83a24232904c39d078a11dc19a520780da11746ab839d013a182437286750c0e1bd4320861b00ba047405380a3076a351c8be81e52402049405c8011240b0cc4901c40901f945f60b5801302e60ccc8be8ccea40304d42e885cf03ea4804048809700a60e2a900c5d10b9e0e4460c807d14f5405e09a80a3014e04dc09c8c43202e30628e1c45d00da47fc8fc91c321e547fe6ab839d236d47f62a78244a0d7173c835807907620dc42e8837505de0e5401191fca0d741ac8fac10b238141ae09191f520d634e48658d268ecb359403683990eca33c411390de8ecb35941cc835900da046c2e885cf21d6342c8ac8c1f072205341bd8764a0d701b41528cf100ee41948fc81f319ae356c0b58177045a32d40e480391aca0e648d8809d09ae181c2a686f5076a177c8358d4ca3eb01748fa85cf08ba47dc03c83b106e217441ba82ef072a01748fec11d0a9202bc8fdc0b30acd47de69990cb1a3547d622e806d054a47d4394807720ca07cc0b5817723ee47e603b81f3005e0ec41ba51f79a8e355c6678ca9076a0e7411681c90a9a135c8d851f5854a470a8f9c4f70a99470e1d3845d00da04742e885cf236e01e41d8837106ea0ddc01782e505de0e548e1904b239f07cc676504b80da412a8e1c223015e07cc0598ce0a36f33ac03b906503e6333c0bb822d228f32a4300c09d039200e48db43699af2104463841c58b161604195843323e504ee1c38352823b) (ReplayFast.packedGroup 6 0x1b404e86070dea190430d82a52426457e152822900da457a8eacfbd045201b404e86050de61a24160811d248247546b083b70a9212342a78d57244312441e251d580be3ef4114806d013a182437286750c0e1bd4320861b0c0a1bcc34482a5058204741b19221240246f419884d706ee0d7c1bd840923aa1cf40f4848f03ea028c1db80951845490619582c10b1216049208d61076e47ca920cfbd045201b404e86090dca19d430386f50c82186c30286f30d120a941608363244204748de833106be10240f5848f02e60edc66e5221823a49048f5c3b71ad946f61989191077d3ef616091eb06b2488492191f9237a3ef44bc524386b243cc1cd8ceca4430ebc03c8375005e07cc08e83af091a124403c837505ca0dc41bb835921e648ec33886f30d120efc67651eba3d648841cf83a51aad48868f58231058201b408e809d0c0a182430586f30dca1b5c34486750cc248848a88ceb225a33a484083b318b2123c20c923f821e33ba896d15105d648ec8968ced19c215541e29191066148ee08e9240a25b0bac8a8805f0462028c67692010662135c20484870922070c1e2826b22590b0e16982c2a44347ac11882c1240e047c91082c100da48ec66ac11d199a42041d98c57091e10640878cd4a47708c404e8077023a17440f781f303ea05ac0bb923b0c0a1bcc32286250462340465381cd00720664157823ea44301dc118806d013a1824372863106560d6c66790bf2442340a1adc06d013a0d6c91f8cc2a483123c2048330a47f01dc30286f30bde07cc0bb8c910072474e0e9806486b701dc04e86090dca19d426f920103e6341c0b591d2823f01dc036809d058204748a7915903de07cc0fa816b023e48f41ad8d46a47b174491dc3b3246f123c65a848c86b7181c37a85df0c0a1bcc2fd806d194e305c01c835a823f01b404e86070dea177c30286f30bf648dc01c9239199e3024175811ea473137c0e491b0a46f181c37a85df0c0a1bcc2fd806d1952301c1758035023f047c03f5207846201b404e86090dca19d408e8ceb197e48d467490810766481c62c523589be480467651eb858247ac6b091c719ee01dc8328cdd057625f4036809d0c0a1bcc2f7918b1a22425e0e69096a40f123c05e826d081241ea84bc07700ca00d401c8c23212e32ea8c5c6090dca18c467b807720ca337415d897d023a462c0e4816d03e606cc010802b04d609b407d8c70a3d701b408e83b7091a12448f591512306152467492330a9e481c33886f30d120f146765233a45e351c918c3991a9548be1d0839b1aad48b6111822d198547ae08e91eaa457173c6585229999a33a46808077244307cc0e6816b0369481e08e83b7091e102488691b6a3d70edc8b5c48f091a17442c485810a9a13dc65ac41909491d9605e85db84da41ea160c5db05821d9458b8d4d196a1cec69c8d7922d608ac1d4806d02e63f0c26f922123611cee03682a51af21cec6858d650b9e15542b18aaa8e772c5c6bc8d4d075208ac04e86090dca19d4318873b00be182c36b8661240e0ccc26b91eb0385481e03c82e506ea028c90a473b9af208ac6a683a9023a16242c08cd709f605cc26f81b90e760cd4135826d081204046354cb58bb60b046bc8765162e35341d4806d19e232d49038d38a4430734685520780f218028fac4d9153d477627d904b89be2a7a3b2c5db058235e46ad83a50eca34e465a8cf10a32412c8b5ccd722d61a0a825c2c11f86342c0e688fa9f87047490382cc996b01b408e807720ca335c0f982d1045e05ac0bb826b196a07240d581b28ecb176c1608d79074a01b4118809d0c0e1bd430d86410eca45446788519054a47740f5800f02491d962ed82c11af20e940368231013a181c37a864119ae1d946788519054a05cc0f547658582335c2ed8d79074a01b4118809d0eca342c0e68fc30aa635da7e1c231013a1814379864520e11d9603b86070dea177c30286f30bf60b04036915903de07cc60f81f502d600d41add22100fe0d6c08fc11f00290b067e185db0eca412c1608d3d045645e4036809d0c0a182430686f30dca1ac434486750db247d43418cfd193634d429ec555129614f28fac5db1f861d9482582c1054647d4914494b80f24784298894aa3c301e48f052299a6a477e81e8d1e92970f141e0847706ee0cc41728372858301b4152822903be45e404e86050c12182c37986e50dae1a2433a8661129648a4160922b0b9e158c8ef8d06a4572a9c58b807922f2173c2b18aab0a62155468091e186660cd4172847723c20dca914d1790452027430586d70cc2173c68885630582477e555823d1129252e8bc809d0c1a1ac436c860b0dae198402f91df058a0b0413582d32452017c2e7853f0a9e095c059894b0436094a8efd179013a182c36b866100be2c5c6a98d6d058a0b0413582d323be48a626b81c2a3bf027430486e50cea1814379868900f20ccc90482e50a9e0dd40518256a147333426c8cda80d301a4663504b8bb645e40368fc3209634f4115809d0c121b943188765162e174485182a323bd489e69882cd05b63462851d0a31a95486608e8cc924320b32912c26b05a1428e115811d19a634d40b984df05a209ac0dc504b8bb61d947e1806d054a08a48519179013a181430586f30dae1a24330904b0589488e17780b30729412e2c08b170b12)) (q (ReplayFast.packedGroup 6 0xab4093525fa3960d94672837b22b230528bac00722ea01928dac11f236946de6ad8cf106ca45641bd8c1ea33f1744250816316f534fe11680a3014e01b41bb837906f634fc60b915900a633a48cf8094994f01b4003836300ca33a40e4914f194d0cb608f85890b020cac8db91dd09f60cb4664925b1a790cb619591b723ba25f41cd806d065a027290fd1cb06f642d665f91591811421e26e8d7c865b0e6c19591dd0c121b9433a92530c0e1bd433f861b0c0a1bcc34485810b1213ec08f9087065a01e41b8837506ee0b941e090b506650cb62e884a107360cac08f806d065a0ccc85f84df06d6487c66b50878ba2128408f8d792316125c843432d823e01b4008832d024e058c5bb525386560cc419a82e505d6470c85f8d60a36f0cac08f85890b0246dc66492531a7a497627d925b89be2e0a929c39b023e01b41d88d3305d648e490084dd1a7548e633986750dea1b9433f860906ca02741bd822723db30548ac8ce4a36f0e6c195806d236e25f41dc809d0c0e1bd430d925b081247b4055811f023a494a8f6c06d013a182c36b86af014e047c8f683690c02453c0f9841118aa05ac91c8c56a4b7182437286750c0e1bd430d86050de61a24053839b023e01b419882e500220dcc093837702c60efa92cc6070c121bd4372861b0cea494419851b787620e6c08f806d0ba2173c2509259013a08a411691b719ae32fc8ac849707223024584c37b161149661d880ab0736047c08e86070c121bd4372861b0cea494419883330812494c92bd25709ba335c2088c56a4af35dc2088c6ea4ab02ac929c0fd23c7029c036802b017202fc0f9812b024e0a948f15251823e01b400882eb02560a948db524f8b9e158c6668d01039a155447f523b891a123c2e8858d0b020b3416884a505b6106c14752359a62420420c8c61021e34da913c11d22d548862a7854389ae150a160c28705a1047e08f82c1023a123c24685d1243311442524cb1873615242a6854f09ae32c2848c3a906560474247840921220b9417591c3217e0cd28e1c07906e942461d4923a99630cd47df83c4823f32c416085cf07660edc69e811f1a6249248488d010ac61a0c2aa8ccd039a23fa848c11d19620b041d99227023f32c416083b71a7a0ecc2c48581023e34d48488d070d06334c27d84df230b073447a5091823a32c408f8d35154b0b3416d8d1e823f32c416083b71a7a0ebc2e7811f230a158c84886831a6633f428c855505462a92848c2c1076e173c8c28563196234f408f822b075e0ecc1cb806d0b12160427d909123860272848c11d1a06333c85f81cd2121470e30486e50cea1814379868905d6480419884df0812330c24385552441461665882c1075e46148e18d33207a346a8e1d1c319620b041db8d3d22be047a8e1c2a3023d461665882c1076e34f408f822b075e0e5c036811d013a182437286750c6248640b984df240206e49128d32823f0b041db8cb1023e46148a8868319c9461616083b7023e32c469e83af07660e5c053811b0bfa07bc0fa835ba13e01b41ad8d03199e07342aa9094a13f08941178cc28bfb018c6708cbf039a137c84f411f9962047c8a8918519c9047e65882c1076e34f41d783b3072e01b42c4858109f617f48e1924f023e456465f822f0bd248d2927c5d10b9e01ec1bd839114f517f665882c1072e01b408e8121249e17f408f915919ca0b3416d8ce2823f32c416083b71a7a0ebc1cb8c0b023e3022927ccb105820edc69e83af072e33ac667811f845e047a2fec03505d60dec04085ff0bfa1b9437a86750d1646f2926c26d2497146450d52498766352a917c05f015d35666ab8d6d0a3235628f9cc1d22b233b28eec5890b0247ca8afc519154d358e30d864122bd356619585890b0247746694cb1858204746ac8359075e12346b1922f1f7a430c2e7839f196225e2917cd63058204746ac83af091a173c1d4839b1ada32c47dec07906ea0bbc01183710b9e02bc0598fc49ac7356403c82c1075e0dd408e848d06e20ddc172848f08123ef4114806d013a181437986890c121b9433a833109220efc8614d599f7a0a94160811d1ab20e5c9178d631a8e420492491831ac20e7c6ab524998ca0aec2c68581199e0a44920c26d1439358e1608d59245e0e6408e8397091e11d408e8d4b083249140878d62a02f0b5c5384d599f7a08a4160806d023a027430386f50c36190480b924122be351c84083b318ca123c20c810f1ab1490680b8fbd045201b404e86050de61a24160811d23b6123c2048d732486335492087651a8e42046325243823a123424892489ae704748ed848f1aa6490c20c810f1ae549268c092478a92153c1e2524185823ef4114806d013a181c37a8641054a33540b981eb06be4902922d0b718cd490e6a9908118e11d960368764a483476c04e86050de61a2408e9241241648f46a9520b8a9a135c9058d68a48304748ed848d09220efa8edc3b3076e354a80bcfbd045201b404e86090dca19d430386f5054a0b0408e9017091e102419891d58c82186c0368011002604948bec2b903c9405e7de822900da027430386f50c3619048ea915f2482017c30486e50cea0a948be81e503ea405c0fc8d02a02f028c02f806d013a182c36b86610c121b9433a86070dea186c8ed806d0022405c0925241a3aa14bc1958fbd0452) (q (ReplayFast.packedGroup 6 0x123c24684091f7a0cc469f801102bd1cee08f806d1af233c439d90791ab54246195832d22a232c48488d3899630474247848d081212446585091823e018c67891fd054a42446ad5101813a182c36b86af023e47a2866c11f216d1d161bd8744a16f11d45bd50918e6e4402552c32d023a2a9481ec2d1207a0a1c8f74d19876a346283cc2eb2395344e198801105d603c46324b558b16160419584330ba2128462c849708222d52552cd13065a4544552811f236a33946988d3d162e46b46994fc399e20ecc6744d13865a454455290f5023e01b404e8d130c0e1bd433f8fc31a7234f41d78d3305d6497a7e1c32d22a22a9487a806d013a182c36b86610c121b9433a86070dea190430d8d130146017c08f8fc3054a04ac008800f0666079426b81f523b13f0e8a88cf1075e34fe30586d70cc2182437286750c0a1bcc3449151231644b46754d13954a0cb408f806d023a027430486e50cea3f0c83c8d3f1a2541e623a832b0b02162c21991f118c13f0e051811f23ce483c1964d3f80be09f40de81c30056135c081840906692a961969151023e01b41da8aa51a6233a4696c2a50452027430386f50c361904094812b001e45f25bdc5d1092e12845bd4aa5954a0cb48a88ce31a2633d608f91e6954b0ec41db832d22a2047c03685d109422a9404e8b7b092e34e41148cf0954b0cb402f86050de61a243aa84d70a8a070c2a7827d22e6475a3aac6090dca19d430386f50c36480419992511a650cb608e858d0b020cb416682d105b60a3c552839719ea34b48ee90810ea934b63199179075242da67ac397073648ec8cf4c138a32338a552caa518260cb408e923b19e9304e6098aa5865a04745524c1398260cb408e82cd05b633d491e8d1899eb17442508fc3023e346a609cc13065a18cc08e82cd05b633d46634d1b892e2dea67ac11d065a0b4413582cd05b601b411784df19de07446954c13823a0cb416682db1826347a677d0790139304e19683b5023a0b3416d8d19065a047416682db198e0edc196811d059a0b6c6098d2699ab089c38b4c13865a0ec4053811d059a0b6c0368cd5044e33bc68d82eb18264802677c4d709ba151412581ef19e9304e08e82cd05b6047c03686730dea19fc1b2837b19c645646094cd5823a0b44135809d0c0a182437986e50d1219d4318862519730ccc00981b88c4b135c2a2854f22e50cb619686251a6932d669e8cef19911d4e69e82eb23511896196811f023a16342c08625072e1d4c8b58cb51a962c5c840829122f635b4866826d14a532d61d48d6c8ea70e5c3aa91791af20ea41d28d2d0ea51d561cb91dd162e32e46b24625865a01b408e86250eaa45ac4be809d0c121b9433a8cb521223354312832d0eaa01b408e916b12fa027430486e50cea32d4848848f081211d43b29244996b0474247840924a635ca3aac11f0b1216041d983b723d6492492e8cd28c4b0cb4669806d065a189465a897d013a047c69f8d6d23ce2c5c195806d1aca1d548a390f28eab018408f811d0eaa02bc08d85d1016647cc0a6909d8272472269fc97d023e04742c4858109f61d4c92d86070dea190430d811f00da34fa65ac11d23ba1524030926519a633b4116817324151896196811f00da029c65a897d013a181437985fb0c4a334c54b82a519da47cc8a781f303de00d4656801b005605ac0fa81c9033201fc06a813501c2311a69fd18b054a05cc8be8128996b0cb403683b1076a355c6698d4b05d608b404e86090dca19d41998a8f89ba35a2196c32d151e0e5c1cd839f0732489c4bc4a8f951e3324196811f023a32d424792271a7a48d4677c5890b020cac92e4cb5823e01b41d983b7075e34c469e8d3309be0bac900925f0ce6305e37a867e951f0cb408e8a8f072e0e6c1cf839922d625e2547c32d023a1744547848f091a45ac4be8cb5023a123c204916b00da027430486e50cea494c30386f50cfe190430d86050de61a242f7848d092233346a983bf06ee305c6a38ca780f20dc260bc11f00da329c1bd91cb182e45646744a8f865a047c03683b3076e0ebc4be809d0c0a181c30486f30dea1b94344867f0cea2a3c6668ccf19ba0bac90f91bc951f01b404e86070dea19fc320861b0c0a1bcc2f78581076e16241d984fb075e02ac08f8a8f1a8e34fc6538364951f01b404e86090dca19d430386f50c36047c08e8cef054a04ac54780b9002202f426f8331240631c2677c06d013a182437286752316481c26f914f213a48040e48ca8865b047c036832d24c2467c6778cc91a62018458b8d33236e25f469e809d0c0a181c37986f50bde19fc8ba925ea36f04742a4854d0a9e499426b8ce5044e35da8cfc39d07321c62677d261065a047c08e926912fa1d4c036809d023e467c8f38b1700c2182c36b86af0c0e1bd433f811f00da04748c591b708fa124c677914724ca0d941dd8b8899df43cc6778365068e0de4673519f8c0e1bd430d811f00da00448cf81268ea716242c08d5309f62e0c54b8b870ea614c41528b8924ca33a2934c11f023a47742a4854d00c2153c26b926524d2479c65f526980da08b46bbc09d0c0a1bcc344926703a245cc6bb5267813a181437985ef00ca00148d8526580ee07bc931c24d015d4986196811f00da0e5c8da8d31162e0ed4699897d1a7a027430386f50c3619fc92f80110256) (ReplayFast.packedGroup 6 0x91c3419033249e0d6c0368cc3013a047430486e50c620da4670807703e60b4464b816b04d607240d94369962e340c08f8519232a2352123c15f0b9e17cc2b1811f0c220cb42f9836922a243d4036811f03c6057c2e785630c22091c04e86070dea190430d86050de617bc08d861486d317cc308815f0b9e158c08f83690be618440af85cf0ac6047c196836b00ee17cc4be806d013a181437985ef03c618444bc8cdd039a0194036809d0c0e1bd433f861b023e00cc0038003000a00d41b281270e2e308c1bb813503ea02621b5c5f312fa0dac30842479a7a34c46728555162e091a30accf722c2185238bc06d013a18243728631023e0734816919703650dae036809d0c0e1bd4320861b0c0a1bcc2f7815f0b9e17cc2b1811f06d518460af85cf0be6158c08f8cfd1a2218440af807720ca330c0ef8231023e01b40f98c9702d607248d88b870a622e222f9c1e302be047438b82d10be648ac13c8d188be7057c2f9922b023a0b44135806d076a33340e6822121d6027486e8ce88e2f078c0af811f00da1d4438b915124561d0c1da8d3119d2027415286070dea186c320812b001e47fa38bc15f0b9e159c0f187510a92057c08f806d014e0ed46668d31045a073404e86050c121bcc37286450c621d5426b85450a9e425412281f5233207bc135871719d11d56666908d24511d460af85f39a020ed491541e382be047c2c485810b9e0cac2f9856303c61a0c81984fb065a496c6614369865a34f20f1c5f306d2454487a811f02be173c2b1861103c601b404e86050c0e1bcc37a86890cfe1d5469e8ce50aaa41e43a883c123ca34ca3aac5f306d2454487a806d013a181c37a86410c36181437985ef023e057c2e785630c220dae1b582a50c290da60af85f303c6047c036897d013a25f42e78563023a181430486f30dca17bc33a863124a610242478755065a0da402e8409023a33741b481cd00ca00140d9826b02011d5619585810b1213ec661925b1a2117ce0af81e32455091e69985191709078e08f815f048e45440f186830b9e158c30890f500da027430286070de61bd42f7861b0c8217cc1518615823e01b40958a930006003c032823903c918468a98a968be7173c2b18ce106d733dc196c5551711078e1d883b7048e4544195815f023e04742c0858b065a0b3416882d304d609e414384330be60dac10f85fd16ae078c542436b82be01b404e86090dca19d43088d130bfa349c1b591d08bfb342c2088c5a8be70cac6788ceb18b20bac83b84110c2a19ec198432d8762057c03685cf065a461c3aa432d8762091c8a8815f00da173c6728ce104461d52123c15f048e0d6c036811d013a0cb430486e50c6217cc168903304d6438c03445f382be091c1ad832d03be057c1ad811f0be617f48f38cc88bfb01b404e86070dea186c30286f30bde047c08d81cd24ce019426f80031a7a458409545f3a3ce33f21adc97d213e40ca196c5cf02be029c08d82470be607bc0f98177043a07d4017806d013a181437985ef0d120cb42fe835b212e33722fec37306ee0e1c1e085551a8917ce19585fd19ed0cb66618c97242e3442123c3b702be01b408e832d05a209ac1238cd71a160734110809d21ba40f2123c15f048e077c2f98b81a182089c66145f3848e047419682d104d60b3416983b102be01b404e86090dca19d431885f306d64594667436b80da027430486e50cea181c37a867f023e0bac900836b09ae18065c081e1152d17ce68182eb066233ec20890cb18b5091e08e832d059a0b4c1d880a702be01b430081f303de00ac0bb81f5207a41ac1108ccf192200e40e980650bde17cc37986e50ce21924900824709ae43da835c0ab02be04746618d03192e0bac01c81c900ca17bc37986710662102420880fd18b540f6053811d059a0b4c30081ef03ea0ec404e86090dca19d4318903d170240b426b81cd2402333a81ec11d05a209ac0538cc3192e0724841460199c232fc11081cd013a499c8358604865b0edc053815f023e01b41968cd71a1634e40e6860119e235ce1528888865b0ec4053815f00da35cc19681f302ee40f46648cfd193e08840e68039237140f60af806d0b9e48b43aac09d0eaa135c7dec5670a8935ce1d880a3014e057c0369187013a18143aa86f309ae1a242a2854f078233d41bb8cc91a6633f41bd8379039a425460a90ad1a5d0cb61d8815f023e01b408e8ce119ca088c04e860724b21bd420484110c36495462c415f823a0cb48a8815f072e35cc81e918122f241bc69e83a51f7941be8bc811f023a424491e8d4aa07b35cc1cb83a1074e3ef66b28d571f7a12326b9c39707360e7c1cc919f12f212348c18fbd1a8d34fe67691e71a6934b66b6873b876a352a0afc15f065a477c39d4aa5876e359239dc15f065a454408f806d1a6a34b4676415f82be0cb408e903c82bf2a94196806d023a057c837809d0c0a1bcc344873b1a7e35cc69c923d1a6135ce8a8811f023a4244247848d1ae63ef486682a51522146491e8d46a19b33a42138419247e3162848cd4d19e235e458b82a521f2356a69fd1832486353239dc06d154a0cb40af906f2201057e552832d22a2047c036811d219a424487a809d0c0e1bd433f815f19ca34f469c9079091a3ef4699415f8c121b9433a86070dea19fc30d832d22a2047c036811d0e76))))) (q (q (q (ReplayFast.packedGroup 6 0x407c64690b907520ccc3ab85e891af0ee408e8cf50eaa235a67ac71712fa0ee408e8755065642940348c8d18ea320c26f86148eab17443aa475180d247321dcd10907721d448a88cf51a5a33b428c90e499eb02ac38b88d7014e0474099802b037e16242c0832b09e1235e0348c848ea301a41dc88d7014e1c5c08e8751190a40bc099802b018207cc8618cfa91af029c0349109023a47ac1d78c851aae04cc28c802b239d1d462c087170b120cac27d83b900d2162c6b68c8519a6359426f902f18ce10cc2088b6e877302ac0538717023a1d4446b8d7322a245fc67a902f026600ac06081bf1a320d041dc4d738ea21c5c4be8d7291af029c884811d23b648f41d788d70a32351a6b9c0a7023a33d48178133005603040f98cfb1a332c5c620cc4118c533ee8848d13129614645bf4cf5872e029c03491091902323458b90c91906453c8ac81ef00e231cc60181f5013a00e41bd90af010530ce1cb861516ff30cc63247518e2e1d442edc11d225d0716053811d026600ac0f980c1205e16342c08291038a0ebc2ed45f38a3231622edd17f2212176c65885f309be252e638873b820e313a2edc32b0b02162427d83970c2a333c5bf8c64838b40bc2c6858105220cac053811d026600ac0f9917f017200b41cb83b906e60ddc39d85db038a01bc04e86050de61a248d5473b865616042c484fb1af2335c63584df16fd176e8bf91090e7632c4037809d0c0a182437986e50d1219d41df894b08ee31c42ed8cdc996333dc26f8cbe8e770cac2c0858909f645fc658806f0e7532c665f8c5916ff09b45304751872e028c0348c8d04621d448a8906718ee027430586d70cc20a7c90a475180d23234118832b072e44242c4858109f631d426f8b7f21920ebc3a88b8296ff01a48a7915918e6300c0e490a68ea301a46468c7509be0cac2c0858909f608c41cb83b9190e1d5c39dc09d0c0a182437986e50d1219d48f0471799f601a408e85d10e2e2dfc38b873b00d20474552875119ea4774658923d233d33d62a48069023a017c8c1922f1fea3204126812e99631c5c2a4854d09ae1cec034811d0b1a16048ee806124ca3fd40af8291205e31d4645822d03a246ba3a8c54906560e6c8ee8cb10ea12a962e885cf00ea01cc03c8c0307221d14641475180d2454402f854f023a48bc7fa824d025e46ec64347178e7601a42c0858b076e0ed467a8717190a2a94817875118cd33d603483b5014e33d238bc069076e0ed41d8873b0b02162c38b8c831ab640bc6328751886647c238bc75122a20e5c05580a7023a1c5c8178133005603040df84d70c2a08a4689ca9318b11c5e038875122a201a41cb80a3014e08cc63b82290e2e185404e837706f20dec26b860518fe300c2a286f300a602542f7824b1916448c8908b5783ae01923a8c069076e0ec41cb80a7023a344c66787511906356c116806f16ad344e1db8397014e0474689902f026600ac0f98d19045235161168cbe9a330bac0388615013a1824372867524ae0cc2689c069072e31d411686151a031374645473b8e7633ee0348c43a20a31f403a811d187b04cc060810718791cee034811d0ba2310c39d8b7f990a1d5603a90450266007c0608b7f015d1cee6218069023a174439d87552306320403a9045026648bc0608b7e8eab310c8ee8b170e7615242a7854d09ae1d54114806f023a45ac8cf809d0c0a1bcc3448cfb1aee333a67dc54f22120d7c1e0473b988615242a7854d09ae1d54114806f00d20e6c658809d0e76181430486f30dca1a2433a92090782321c6ad837700ea0dc2621c069076a0ec41cb80a70eaa08a408e8cfb18863214817813318ce0304623c107188d33ee0348cf5823a325e640902f0266318c0608c41820e3102621c069023a1cec641902f026631940608c33820e310a5c2c069076e0ec41cb80a7023a1cec6418d5b199e2d5e817813318ca02e447bc26d11ed1d563aa915116ad2dfe059815096af01a463b902f18b201d408e813301822a4e0838c32951f41342f74755823a1d548ee854d0a92018419584d70a9e49948798ced197e01c41cc822d247a35da3aac0a707620ed43aa88d70ea208b4038839700d2027430486e50cea1cec6428aa5151e40bc8448c6691af01a408e8c81210a33a23aac069023a31d48428cbe8ea301a408e8c83210a33aa39dd10906be1c5e0388615013a135c30285450de6153c8fb468399d6453c654461580e217a49004611999234f42c4858109f634c426f8b7e86d30b5c535415fa3322b52034c15f00d1078e16b8ad480d301a40f190e71ad9091e83f8d1082bf01a40af811f872e48aa034c15f023e0da412386110d0601a446d4611848e0da40f1815f023a0b44308821f0c2a09ac0368cd3050e48ac633873b154a02f447b461586d2184410f811d048e0b44135806d039a437a308c24706d2078c08e82d104d60b341698ced00ee419481c81f319a607d40b581cd0442417a123c1e31a6a33d4123915103c633b22f9d0d119b90dae0f881f52129091e1b5836903c6047c66982471a690dae1b481e319a633b469a822d00ee07cc0f7816b03ea1c5a1b4c1e302be341a0f1c15f03c60e5c1cd839f073248ac4bc435b854a09b450a4247839a35ca0f1c15f023e173c2f98563048e1a0c81981e30aaa235c034c1cd00d1078e0f1815f0be6) (ReplayFast.packedGroup 6 0x17403486010916326c22e80b5054a355c39c80ae8c03174484084a100ba01a454b82a517ca34d405a84970e9e02ba2fec36b0659120615291be86e316242c08ce909f632c48d941b799d60dc467b83a518ee0dac83381b7090202722edd0351815120667b83a50c121b9433a84812102123c674840905d632c419b448199ee0e94678845d1a1d06de6758cf7074a0dac04e8cf7074a18243728675036e3f0c1758cb1066506de30586d70d5e181c37a861b074a339422e81b709010dc60348bdb016a01741b891dd0a9a02bc012834301f90dc66758ced07320dac83383b7076a0dc404e447b808e40ea1b8cceb19d20bac63b8cf108ba0e640348bdb20ce181c37a867f06ca0de41bd8ce71816013481d436b86d608a41138cc886d73514672432d876e0e5c0519067013a181430386090c161bcc37a86e50dae1a2430d86310cc20cb41b5847b04d60dc48848c7d19063214643815f092e0d7c1e1854f04ad14f622e8d2686e30e5c04e86070dea190430d86050de61a241db80a304ae09442a781f506e20a9469a91731a7111ee1cb83b5013a1824372863108f631d464081731a0206e223dc397013a182437286310c0e1bd4320861b076a0edc051825103ea0dc41528cc91a6234ec0b984dd03710dc60f2800f02e604ac667845d19ad0dae1db80a300ba01a41b5826b06e211ec5e8437181460174034837117ca11ee033801901f50dc6051805d00d203ec00c91e300ce122a1b5c2d3076e0e5c1b8919318ea32141b58c8686e30edc1cb8cc91a6a34e41b5c1730c4a06e2196c60b0dae1abc30386f50c360e5c6728ceb18ee33b4678845d092e11ec0dbc40924a904761db91dc80d3176c08e81b70a7a176c1b8832d162e06dc03485890b0231d46408c79039a08841b5863309f60ea426f91af0e1643aa1b8c5db036e0dc408e853d85a209e40348c7a86eb44f487082db051d0dc60db811d0b1a16041b882cd05a20dd403a902f02660a3c01582db03e62e048764375836e0474166806918ea088487d8c7886e3176c196806918f2320c63a8371073232121b8c1cd00d2320c03881b7023a0274875860918ee1b9431890bb05a10cb60db8069023a16342c082cd05a20b6c881828e836f01a40db8c42838b0e5c1d091831a6106de1b881b7038a017c8a887170bfa2c5c03c835900d204742c085cf0b1614f44bc907d190243cc817813300de00b41ba8373072e0ebc1bb809d1a96158c38c84330c0a155419686f316e61a2423b83c28a7b01e408e86150a7a04cc01680c106ea0dcc1cb83af06ee235c4a58601013a01bc62c874d19e1180630286f30d1218042aa83c08a7b01a408e8c5120ce32341d4809d0c0a182430686f30dca1ac434486750db214f48e182e506621024208848f190d1856034811d205e419c64683a9013a1814304860d0de61b9435886890cea1b6429e91c3005a0b94902453d80d232341d48c790b9e0ebc6428563190e14f419645fd876248aa0e2c1b7162e01e4034811d192e0dc40db922d06d62c5c03c811d0b1a16042c585fd205e04cc148802d06ea07141d78c6719a63594219826d0822293a2fed22d06d60d640348c8d18f231d485c83a9039a179e93385e70773002c0da436b962e01a408e83b123f2470c01682ef203e31fc63c8c8118ea31dc01d81cd00ca17bc379862d1a0242320dbc3b9036e45443a88075023a04cc060902f16fe0ee40db91510ea201d408e8133018240bc88491510be61cec28c8a92836f0dc41dc861512fa0dac03a811d026603048178b7f077225f41b8861506d640bc2c6858105221d540db83a5238d06de8748075023a04cc060902f1296235c2fe8071013a182437286310c0a1bcc32285fb03ea44240e68241205a14c48cc91b1036e0d7c002816d04da020c62a82091801235e62d8107186d0dae0348c8d0ea231e46418c8118ea01c41d281cd00ee01a4884809d0c0a182437986e50bde191431888d718a209b467781b30a6205ac1b548d7839a01dc03488d7005607c40fa82410aaa321246bc11d00c203ec1359057036518561dc861522a21d4403a811d026603048178b7f0eab4424817810b0be717cc63847439a06338428c8d108c2b0dc41dc861500ea047409980c1005640bc0f98cfa8c2b0cac2c0858909f601a46468c7509be01a48c28c788bfb315c0838c3087730ee41b8922a87730dc408e80a7076a0ee48178133018231041b880a7023a0ee4099802b03e61c5c060902f015617f40df84d70c291c5e8c3874319c118566198d6919da355c683806f1a8117f6053811d06e20ee409980c1205e18042fe8b7e8c03311c63345fd85d60e5c1b8922d076e029c08e83b9026600ac0f9902f0182344c037809d0c121b9433a858d0b020a448848c33170a0cc426b91990c0217f21dcc069076e0ed41cb8c79190632146438c81044601c430a809d09ae18142a286f30a9e1a248b9437180d204741b88c7d220a01d461e43718e2e04742e885cf0772235c8a887550ea201e41b88375244648ba46bc3b900d2047446b8cf500f22c5c1ba8c81005a04ca67ac8d70e2e25f41dc811d0eaa33d268cc60b013933d60349109023a32046468c7519061d440308071074a453c9328c7302da07248d8853111fd235e2c087170b120cac27d897d077201a408e88d706b201e41ba802d05ca)) (q (ReplayFast.packedGroup 6 0xe440a68729054a1844396826d19a61b64604472d98ce1b64600472999da32fc6058c5906f604e413687aa8c1b17f4308432d8006028405480a502b60cb48a7915903e6006c033806d00d22f645e38bf517e22f5411683a306f61832196c00302b602ec195832d0e520a9430a80a1015240d2394c5d1094233b43948d1b19e10cb60ad85d10656173c1c8814d065a0a948df870b983e359436cc13906f61f0230ac5d1094201a42458bf517e2125c5454611943628541af8a10865b17442508ced18161ca46788497161102ee0368003015a4774852897d017634cc6648d3d1a6243fc175832d18c202f4308851919ca47b48a78c9f007e411a308c581199202b48ee8d3d1a62137c0348be50b1213ec2e88611153e0484414910f02950cb666480ad23ba34f469884df0b02162427d85d101d641a422e86110a3233948f691590272053440640bb800602ec05691dd1ac242fc2c0858909f617449098b83054a0484675882d22b2053205dc003015a47744be85810b1213ec852806d014a17442c680bb05221c2c19681df229e45640f781f3029a07d40b586d90e5a333462b90b519220bac05e8139007e005430a807e8e5b09b46318c5509be31bc38cc1cb23611b6636c90a31aa21b6650c8a5102421eda196c5810b1213ec19686d9199a32fc66d82a50a3247d2385c5810b1213ec2e88cdd18e2354c1368d7d09ba28645289161024245640a687b68db309b438582a518b10cb619682a524950dc60348bdb054a1b6205dc003015a4774052815b0e3202ec395837119e1183601f90b08007000c034872d17a1000e00180690e5a2f92001c06d0c1a000c03b81ef03ea45648a7872d00d20d6c5f6472d800601dc395c72703e50d6e0348bfb074a0d6a393c0b50c011c662c0858909f601a45ec8bfb17d6122c92d460d800601dc0f980690e32028c306860117a118360018719076a028c03b81f300d218343008be48e3301dc0f9802124ca1522306c06d000601dc0f781f522b2453c919860d23ba028c316c0770c0207ca30ad19d0bfd1836034835b17d9180601085e18036019a1adc06917b22fc45ea8bc7045a00fc1bd81b7a2ae020a001d0670ba2000c0db91cd06b617843068d331a7a146430092370656326c316460187661802306c58d0b020a44152860d199e4904632460d854a0cac2c6858105220dac30a87270c1a2a442f9851904da3372306c32b0c2a183438c47278766479c38cc45d238209b466b4615854a285450d836108ba17cc28c8cdd1af2476c24784090ec917861ad81b7239a1604034858909f617845f28d33199234c469e805b016a137c28c86150c2117862c081b70b1213ec1ad91cd0b1a000c14882a50bc2333c6328d61217e09b450c45e186b606dc8e6858d0b02000c148836b20ce1782385c26d18c631c42f9904a8bc30a94852870b0e32178466e471982e609b46318c710be6137c847470b8b02162427d8a1b1432146466e90871aa51b660348bd9179e49345fd435b836e47342c6858100060a446728cbf18b209b4196832b247a0d6a306c48f083240722fec34907150d6e3948a52865b16242c08ce909f632c41508a18836f16342c08003052201a42e885cf036e442463e8c8317a231d463b8c51190a016c05a826d06b60ed40578073065a2a921adcc7518a209b42c0858b023a32042198c8708220a7c50941b7800606dc2fe806106560ed42a6835b0686123a1adc58d0b020a442e885cf06b602d40578073072218346998c9b1a6a1d1460a460d854a1c9c39b873d0e6247041af826d199d17f62c6858105220dac833858b23ba04741cb84330bfa34cc6648d311a72318469a82eb0822117452288c9035e48e419b45fd823a477415283970ba2128454b91c10bfa02f46678d4711ee356a2fec39708ba470466b80bd04da285c04e86070dea186c0b1812486b716342c0829100d22f645e78be509160d6a0dbc58d0b020a4403485d10b9e2f6c6728ceb197e316402d80b504da06dc1da80af00e61cbc396832d87220d7c39541b798b216042c5811d19d210cc678841108ba2912001c1b7065a473400185fd21020cac1b5860d1a66326c69e85190c5b34e42e884a11a6a125c5bc460da1020cac8e69067054a1834312920d0e3118961d285e08c1b4204195904323cd17f62c0858909f617f405a805d0c1a34cc6648d311a7a32d426f85190c2b2a7c09088292152019a306c2a52426174405d848d091e106c25240bb854a457c2408d78800706dc196839706d6419c3009081000634cc6678d471ac20a9426f809d0c0e182437a86e523aa44a2001c32d20ce06dc2fe860121020e5c1b5800319921d4c6984003872e028c15280031522146404e86070dea186c320916f0251000e15283970bc20e5c051805d19ba05cc04e86070dea186c32081e503d607d41af901b024a000c05d90b1189e308c027903a8c03180469992111ab518062e884a1072e0dac3008d391af217862f08d628c03117469f91e71a7a125c28c8b788bfb01a42c4858117b22f945f68bfb054a1464548848b210213ec8258bea865b01741b580690ba2173c2fe910919062f4464280b5065a4774057908100e62a942508c8707220d7c24b87468bfb06dc02e80690bfa4774840860117ea02d4057801700d22fd402e80668c03174484084a10656) (q (ReplayFast.packedGroup 6 0x2ee0348bdb054a1852001c0bb1906000c63e922d18f20b8463e8c752212091c1b081e2848f01c412382d51909091e04e86050de61914123907085ab155c6454247839e322a05dc0bb000634cc17082471a7a33f42e785611a76154c16c8af4848f431c67e8d3908ba0b842e88d350942125c16c8aca83d714c45c140bb8176000c916858d0b020b840f58247199e340c16b847d1ab6056c1488c6504da289a123c1eb00060b84123815b05aa0b5c1508a7685ab16342c08291198645a416a8736848f000c17080bb06d21cc4123832d1a15187e5358a7108ba07be28c8d7883d7000c17080bb245a01b42e881eb199e340c6b082d70e1611f46ad861f0d060e5c0f7461f8ba230640a681390fc111f60369179013a2b5453b860502421bcc30f8169092e355a0f5c00305c202ec0f586d90e621c6423e47378542283a38cd22d05ae1cdc66e85cf0ac61c64669473785ae01b439b83a503df01dc0f781f5041241d481681c719591cde16b806d0ba21a0c03b91eb03de07d41049029038e32ea398c00305c211f409280690916078a394c84b18551b6636c847d80ee173c82981ee865b48b4036845d15aa059c23e809d22261aba0f5c00305c202ec916806d0b9e1ca41b4872b00b60cb403980b1015e0ecc2b18731054a1ce47ee86070dea19040f581731ac633720f5c1eb0a320b5c53985571af91cc667b8ced05ae1c662aa8af4865b000c05d82e10e5217442e78219029a1cc438c800301760b8439485d1029a1cc41b4858d0b020cb40b982a5245a01b41d987370dea181c7ee87399ab2352a39bc2a500da19046b181e503f6308a398c5cf0432302c16b81390efa0aac3df472b80d22fec5ed8519054a405a394c74322a62a9a05dc0bb00ee07cc0bb81ef03ea000c916806d0e52333c6818ca9038e0b5c08f902c8e53000c05d8729015a48aa394c5cf00ee07bc0f98177043a008400d81f5245a01b4034811f0e520edc05780b10e562f7a394d22d00da1ca481d872b80d22f6486c82d720591ca62e88d0b08ba128468d8d06817702ec05685490006234a38ccfad181102ee00180bb0e1733ac1528d0305c20b5c53b46d980d204945ef436980060b840b281250ba2173c10c814d0db20a94385836908ba3eb460f470b981e342c09c845d0f891b666708c0b19e204e416b845d0fa505960348bdb17be122c1528368817702ec65f82a50006330c2e882e105ae29ac22e86d919ad0496023805b207502ee00180bb245a17441708165024a1b661db8683891a17f690c848e824b02c4036836b054a05cc30886070dea186c32081e503ea42ac2fe81350252049405e91c08c233f748b68d648bfb011c058807300b617442c085cf0b1642ac04a814b071602fc1a6834920b50dae2e884a119c233c467682d708ba125c565416580060b842e8858d0b02173c1c8814d02ca0edc196c48d091e129420d82910db105962e884a1065a0a94385845d0f8a2a2c0b28a6a865b17442508ce1181633c4676837b05ae125c55840bba45a01b40348bd917e22f6c5ef8399013a182c36b8661054a01a42e8861505ae0edc246848f23261294136841b179d000e00180a5017631f46418c7500e208b419691cd191a453c8ac81ef074a31cc60181f5007e06dc1bd8c84865b31d41168c8300e202b4052854d1916321426b8399065a453c0f98c7302d61c62196cc83190a0e64056854d09ae322c63a822d00d22f448d781cb06e231ca05dc00300da0cb466490ff06d625f469e90ef017633948a78c9f1a76136c38c40bb80060cb405d8cc91a660dac69e851921de25f487f806917ca01b405080a50ba2173c04e86070dea19040f381f50b8a011c2fe80948b8b34d469985d10b9e30541c8814d06f604e43f5436b865a3324699806917ca02ec2e885790b12173c69a8d3b06d6077c8a7915923da327c267839106f6072c4568349098234ba1b5c32d1a6634d41cc8003015a153426b8d3b199243fc0348be500da0dac8d881cb193e0dc60258fe486b7011c7f2432d8b1a16041968ccf06b60a44632826d234a1a0c6af435b865a01a45f68003014a056c1ad82a50e5633aa1add20d1ab50cb600180a5065a07cc015801b03de07d42e89159229e160430880bb00da15e42c485cf0b160d6c1c8855f09e6133c1a583490b8a0ffc1b885d1029a471490e43718b9e157c6b68c231afa0dec588432d800616342c0832d052218441b880ba8c1b443c615437186e21b6439482a522be173c2e88cdd18e209b4306472f8e5e0a948f3845d2086307c28c81390f911cbe605909d19e11cb603485d109162fd48f38bdb22b2053484e8bc68c2302ec0368003015a16342c085490a9e18446678d5f045a1cb41488c6504da1cbc341c683039621fa397c26d23491cb66ab832b02b6356c8cf91a08c23000c0568549014202a405280690ba216342c085cf065a0a44397914f22b207bc0f983910496006c0a686110e5a019c5ec472d84da31bc6008c550e5a04e40e582bd0ec518460af861102421ef2397c58d0b020cb41488003017601b405080a500d217442e7836b0db21ca4152872f18ae2f6466980bd008e0e6404e86070dea186c09281350bfa024a397c0a1015201a4397826d206a2f3a397c173015a153426b8a1b142a06e41b081aa8e5302840548069206a2f6a36cc5d10b9e) (ReplayFast.packedGroup 6 0x2ec4b5811d00ce17440a680b5109630ac88e411d800625ac23d4067800616042c680bb051e05642e885890b9e05340339081023a13ec31991cd0a3232fc6058ce90272137c406835f07221fa2033c5d10006053409980b5017625ac2e78067190e300c1c88c850942125c1bd87290fc9019e00181330b02163405d828f02b20b344b580670ba2053405a812708ba1ca43814127814e33c40af8127183d019e00181330b02163405d828f02b225ac0338164835707ac5c44165800602ec4b58133016a17440a685cf19c6212c61587c503c205943c24067816a02bc1cb807108ba0d7c66b8cf1183e089c858803300cd04ce05d81e8824f152409c824b0e0a1bea05dc26b221204cc00182db059a057405080a9014a01c405d914f22b240e40f981f50036019c0348bd109162f545e380bd007e04e403f81270bf61bcc30c40bb80060b6c16680a1014a02ec12880a9206a173c0b2c371043502ee0348bd917b6089c28c80bb17f504ce00182db059a0574056916718ae314432f8c6b23820e8c0b2813315a20a9c54841658006459c16d82cd02ba31448e085d122b2053460081390fa60a9c3e2413380e231642f982270a9a135c0d581b8813b007c01581bc8007000c04e813303d10276001806903c602740b2915105c2000c099902f00d22f7c5e782d703de04145e541ef80d22f6c5ef85cf219e2f1c10c81fb053e24920f1c13317c90596001902f0b1a1604148809d05c20a52099c13306ba016c2e880672076028416a41338182443c80f409d82ca000c04e806917ca0d7402f8fe2813b059402f8003013a44240de801b0056407c050806702ca4544001806917da2f6c099851917f502760b2805f0006027405a81e282bf07bc678412f805a0ca204ec165000601a45f6813317f601a48a88bdb0a320e94114807117e2027430386f50c8219fc0af812f03ea079c009816f06ce2f541bd911f178d057e30586d70cc208a413582c2826701c48a8805f00ea091c0af84d70a9a06fc056802b026507a60348be282cb000c0b2806903d22f921aec04900ea174488b432d8716025216ac15120890596001902f0b1a160414881e902c90a860c98fb883d302d402d81e380ea174403390350032012488a4165a21240bc03a806917b22fb45e7822d00e209b405d8bfb074a14645ed90e9229e45640fa8bd5178e00fc0db835f14a502ee038806917e20e6404e86090dca18c405d81b902d605cc0f98bda817701a426b854d076a2fe426e8bea800702ec641800322a247341238c8105d60e8463e8c770452419c642809d0c0a182437986e50d1219d419984d70a8a15342a783b722e6321a05dc1651a66000c8a88ce50176078c69e851900d22f9402f847b0b89078e8a88ce50ba234d491583b7094234e422e849705462a2a0b2c0bb05c2000c8a881651a0633ac16b90f0838b05d40d34165800602ec170816522a2071415082a503c607a402f80670ba2028405186828543173c2b18ce119ee33b416b8555054229ca0f4c36b09020a9468582d70c3d078e2e885cf0092011c854804d18560e4c3e287c906be1f020e2c00301760b848a8871720ce173c91583b706d6184430386090dea1b9430d86410cea0d8c7de824709ae0d741998d4d1a96117485b4165a2a201a45ef8165218e1caa05dc1c5000602ec03481e317c907160e2806917da000c05d81e2838b000c8a890670176078c0e241e5868610ba0f1c5cf0abe078a0e2d15121ea01a45fd862517b502ee05d800300d20edc12385490a9a153c26b81e517ca34cc0e28d351a620bac19986710de61a241e283c109320de469b834d1a5d079600180bb076e153426b85490a9e091c8a8906703ca33ac6ab8d4704520e6c04e86050c121bcc37286890cea0f148c8833483cb000c05d83b70a9a135c2a4854f048e4544833815f016a0b5412881e5054a08a40fa835d0a9e027430286070de61bd4344861b0c8207a48a1800f000a05bc095835f036e0f04656820d183907961ae915100be079467642d58006091c1ae915120ce02ec1db85490a9a135c0af854f05a60cb416a435d874248c2196c229016a017c04e860b0dae19848c9826b0bc206f216ac0b5048e454402f8ced2466079667482eb066619c4379868907820dec2ed415f80d22f6c5f88beb04520e64175909a817702ec6998d3908ba34e45bd8d348177000c8a880bb19d60a940348bed016a356c02f85d10942355c24b80670092011c8548c2b0f8d02ee00180bb0e5a02d48a8805f0ba216242c0815f029a1cbc19584f10bc206fa0afc0b520d902ee001915120ce02ec05a824705aa0cb40f282570a9e057c68f809d0c0a1bcc34491731a4d057e05a82570a9e09440fa9151065a027430286070de61bd4344861b0c82057c6b28ced08ba0a948a1800f0255057e8a8815f19e20a948a181e9001e0f041af812a82bf454422e815f04fa0d7454b82a516a907968a8832d05aa0792196c22919e233b422e8b7a85ab0e5c1d09188848f0ed48c141e586e202d48a890670af216242e7809d0c0e1bd432081e30a9e092c26782471aca33b4656845d054a05bc546888903220792123c09d0c161b5c33086090dca19d430386f50c82186c30286f30d1245cc8a8805f19e20a941b191d909ae13bc1998d4c83c70dc405a915100be173c12a90350435)))) (q (q (ReplayFast.packedGroup 6 0x300a611c5d704312fee039807517f51c6e15a871a83cb16c40f24c1f827237da60ec4ab0989306628785bc97f711ac0a646ff8d261bfa5fac50b09891c7e1af84608e03111480146fd8dfa035c06a871e8dfb1bf406c87008dff2fd45fd86fe97eb0ab45fa4c158b524002609c3cb08760fb220ac5a901de10ec06b84151ff20fb2607c35f0a41302e318869c8d2701cc012801700ea1a4c0a44c098e86086a601c52704311d361d0874c9803005c01381a697e32fc476e4bfb85521bf25fcc5d7029914f62d6853c97eb0adc38d4bf1827238ba2f4c5e906612fb60be81be97d7014c04a4be9830606142ca4be580de087c8834be389be0cd25efc0710746424a5edc1d91e452f560278bd497b3124c23f4bd58166081404a4bd19c7200f473e4bcf89563ee25e5cfb70b792f1e1bd83791c052e162ad8b818bd61bba3a3c39b0e8e0cd25bfc45d06c92dee02a80e696ab451403f4b1980b200c2589c4b7162316cc2ca415f843e08fc0af913896130ea426c833295eb15541224ad582a6031c08142c982aa0b22568c211159702cc04a4ab188e2023c0a84a0994122ac4434850b13f92ac6287850910c5282650488670a1a27ea552c9af056a24da15dc2bb05bd2a7e25484c495270f2c21b83ec9523184435d4a8d88ce0ffa074c0c102590396074801901c92a2e2cb8ffb14e316042ec4a6b8b1e1332528c5230acd286e2c485d894333fec2c184ce942f1a5c35e84c30ade0faa50ac5990bb1284e0478394942316d4219497d863625e61ec840292d70c6c203495987b210024a5c32109a5249635a849a91ef0c6c7f548d78612234e2f0868a915b1ba42df484b81be1012406c4b5096600c23f4c455093d1f4e12582e08f93092c2b1438380e201ac1c147c780e201bc3e2438387760e0a3e2c4ab0a4111961e68464877319e484c9037077242823b2c071074a424a3aac01903411d4e0298092858b0a94162475180aa069a3a7d0bd0ce51d3617583330e8f2a3c032466f882219bc33b80f08e8b050403f47438b32069a15fc03b03b2019205dc22305ae441c05d82be8e7b11ac0a8473b808e024a39cc153018e04b239bc52d07251cc6051854881f7054c07d44eb80820dfc04144e589ca13ac2ca472f89761652396c46d0e57166c2ec472988de176238cc12502911c5e037822920911c2e38a81b48e0b0ecc08e4703873a424a37dc05d02b202ba37cc05516251bde0ad80fa8deb00647e446f3841e1762376c5250bb11b96293821a8dc705747e646df889a0f6480946dd89320efa36cc2e706611b5e0da801306651b561db854a83cf00d40f346d386fe0202366c54f0a291b2e2cb85d88d93088426d85531fbe06d2362c2ed02391afe135907a8d73084c2ec46b78e2a3352358d0d500c91abe0258fc88d471374350c2e70665189618b85291fda1332179c6250ae9079e03f912503cd0bc617982f10b291a6e0248fc88d0b08840e386848d27039c343c46f02991a1601f82010cfd1a0e2da828a8cff01ac83141b780d606da33ec06f228519d61ce91728ce3088c838466f87464222334c5971fa1199e02a8fe089170e6c199406980d2122a332c0550341020e035808283cf01bc0f3412b80da04aa03fc06b00fd0d9e0388366825301b4094436580e20d92040c06b0101021603580848cc70eec1c0466180ba212a32fc6ed0d41195e37b8684802b1b9400a46298dca18a2320c6f30da918f6379867c8c63199c32b462b8cce18f230bc6670c2d189e35c86b68c4b1ae435146218d721a6a30fc6dd0da5186e36e86c88c331b7434346158dba1afa2edc6f90bb5184637c86c48c1b1994366460b8cca1a4a304c6650cdd181e35886ca8c0b1ac431545f38dae1aba2f1c6d70c41172e37a85ca8bc31bd433445df8dea189a2bac6e30ae9176e36f8574802b178c00a45cb8bbe00520f6c07703d917262cb85ca8b8f015458c409980e6026204ac0730129133e2cc84ce837b017c0de436f80f20dba1b9c07906e5070602f81c0837f017c0df41c380be070a0f8c07703e110062cd840081f7017407d410180ba0402081c05d0205024e0398092812301cc048409780e6025a07fc05d01fd03f602e80fc899b166426644d58b321352268c59909a1134e2cc84d2880f166c20344038b36100a1ffc59b07fd10162cd84048b8b165c2e3453d8b2e1722096c075025904c603a813080cf0d6403341f380ee07ca27dc06921a512062d58ffa88fb017c7d5447b80d22fea23cc06917e90dd60348bf086d701a45f6436980d22faa1b1c06917d10d860348bde868b01a45ed432d80d22f6216ac06917a90b0e0348bce848f01a45e541ef80d22f420f5c06917c9078e0348bf8835701744ac416584460b5c11f415fa0c21902099c52d0715049e23c917705890476030834481771ac43314067800616342c08067205e0dd2033d1090006019c16880ad059602ec81c824b0a92405431981ab0006019c168815d2216047205dd1090006019c88581e90176049c023800305a202b405282cb12d217442e791dd0a920d24125832c824f304c31940bb8006019c8858c7b00ce1744001814d0176442c16881e9015a0b2c671851920661524125860d0f8a07843c240bb80060b440ae910b0a79019e00180bb12d604cc05a806700ee17840f9411d8a7a31ea033c1330006) (ReplayFast.packedGroup 6 0x24a832c233042d418e297855e9c3338644ec500ba0160dba830cc5709992a7e0c98a9e8ac314bc2b0505f89fe16f282dc1930ec5415e1818f54a0a70d3c0268354a0970f3467a50498dd21a9c7d4504381ba00c281fc02d2385212e2368323109529ce1548a72a07b00ac0f95001815a4002492c6a7124940ee15389a694db0aa45364a75855229d253bc2a914ed2a5e1548a96a06b2dec80f814e8da31b443758c18a067096c1345029862e0b02807c0d9201d407614e8c98a03700b400e80e6a033405c3e6c2a9056e1f3280bc7a9055a26ba67ac4ad0b3e33d280ac6210d81402e17d82ef099906160c28177099d40060f9802f23853ff62d884f09ff30c5c6304feb85fe31827f1c57307d93f8615b87fa9fbf0ec42a44fdd8dd217027e8c2b710693b1e15b88268fb712ac5fa47bf8f7e3b1a3d1c7db0f453f361d8855e9f8f0f842ca4465879a11947fe83ea9f870f8407b8a109f7b285c3744fb380b2069a3ebc2b70fad0a8628682a09f5b035c8074fab803a069a7c8c24b0acd158e1d885629f1f40341f84f3988860fc2794c24904393b9e15389ae9dbb14c45a549a99a2626a2763c7a90566270a192c3251c5f067c2694e21862e0d4a3eace21056e0abc3ea4e218f3a0acc4db4e19856e1fe270ac6e90b751e7e4dc82b30f3d26f64de82b7055e1f3a4dec799056626ca3d1c7a3056626f26f3c9ab055a1e926e8c177034d1f0e15482b70f8536be30f8c5a9b173a4c24b8e969a270adc88d47bf855e0adc15487be8fb70abc15b87da9a0f168c4cd479385660a9c3c94cfb854e2152656c2971a4126a64d482ad0f4531de1d891c298eb13fc63b4c098ba6302238dc5070e352f661ce8bd8858b08a416246c9839e1b22619c03f1a0d2f8e2cd8c7494270ea45f14415879610523a2c03d0e891d2e29285668cfb08a433e46bf88ce30ca1b2c39906c90da601e8d12858311c4509413182b20b0207dc0c7195902f605a82548157031c07d40a9826200b482280ad238605540014023804207cc00f80a9203e419c02e805b058607bc05e806106d2008c05591c306d60e8467d805f065a08843a58479091e102400186bf05a136061dd849a9afb35dc2f68fb29af311542524d7781b2304a5fac19317e935ce22683fe9adb16147fd4d6988b212926b2c501032218ee0ed8a9f0d7a18ea6b1c02b0032069a6b0c17503812e062ae8b810b81357e02590189ab70edc0ae848c990705cc6414d599ee63e0428c8f3e9aaf0adc15c89169aa7119c2004d518b4a16845de4d4d8b6612c42784d4b816a095a6a3c49907891cee058873a9a8b01247e34d41897200c21b2c2e906f20d9269fc17d03e134f60638bb68f1334f469f877903261e2269fc18f03221e7a69ec75d0eda06543af4d3b88d633f2218c2230aae10c2469c37f00820e6c17388d30db219cc84c85e10d1a0c1c22283be91a70dfc020843b087e0c1c46983be967f10ec21f8441167d06de1cd837f008206da69cd099066131de2cf84a918ee16f267accf50b7934de23881509a6b17fc314819a9a6711b42024d318afa15dc2194d2f8342134a5f2d1390c862f92696c3e30b29349e0a081371c41347e15882409a370acc11f4d1382820202376c4690dd934462668d0f8b1e1012685c46d07b210123a5c475015602a4030805d00b6008c00f858b0b020b0c8e1901f08661044034874a9a0f08040414d038dde1702680c5a10b7d191e113908c8bbf177c3234cfd8a4e176267dc05b06c202ac02f805b0046470c67bc06706d533d62ed86e699e312c42674ccf8b1e160c21744f9999e370a27ac4f90b0613d21c4c3890bb1284e2968a1299db33b46bf81391b1533b60a081371b0133ae29184cc99d30c242f085f081db03b48234ce78b5e0a4c2e24ce581b20fc266ec25b19b9338e751810b1b6133860858eae99bb12a454f85a7207d336e6ec810d1b41335e0828da08c27042c0888e4281e306e430980f099a7334c79b8f2909b23ce2669ccd31f1e136c7c84cd389ba137c7d34ccf838e3742359c6b31fdd33367388d9103a23982664cee703a236ba661c1cd03923bc265fc52b09a932ee0e48de6996b12c427b46b38d3e1aca549c0d9152532c67e4801b037932b60a9841d01f9327e23783fe99370efc358c6b10d191a063358680992f028c2a64c9185de0dba646c17f037904ae22e812a991702f40784c8785f61652642c01b01c1320e11381b89903015c19483fb06a931fe15789aa98fb114424f4c7b8182407a355c61f0d551fd663d80d501b21fd263dc79f01ae275263cce571cb6103c71f4c778dd21af42614c7587b216d42ca4c7188ae404a637c57104d131ae25584c298cf11ac250456d8a1215b430a84c50ad215c42de900b04d115b632986ef04d215b42de46338a8a18ca632c19304d2194c32a86150c4213142b783ec98c7175c0a6814b009e0252630c4b10999316e29884ad0a353166296808f0431315e187831f006104be00c812e98ab014c04c471b835e3c8a388c0d304d11c2e38580648e1f1c3c38d87108a7b114c29e4c5198a238641bc8e1498a30dec1be8ec6989f089c8494c478b561712387c2ab0e1d310e31083ea988301cc012801700ea039c0a74c3d8a46176261bc35f1f510e4623883908e1f0aa43874c3388aa0ffa618c6150ca5300e03980770496)) (q (ReplayFast.packedGroup 6 0xa362c88583051948d62768594a46716cc27b523187ba407a916c4b5033a133a0c2c18503e52bde0a8814d01822dea533ca6715ed48ae0568ca70005475625a9226a2c316d48b04d519aa2475257cc44915f10a06140859499af3be471c81ff1e7d184e3098cd71b2548a61548a7a9f8f16c47e352278a46133a911cc970ac9485603c9214a43f027c1285137a26e0532697cd2f06dd48760a980fca42f325c128503581460942369c0410da54006800903d20691d5601587548047008c0a6815100ea409c060903100ae000c90ac2ef0061484e1b984b305de134a496c2b51259179615585e4952b27bc1548a94a42348346ca810b1c89483e125821ca41b04140888da2a04f00bc015901f204e02b4905d1c300053b9e147828b02b203f253bca77055e3b9a855d0ab13a146a605091a8a413482480f916ea41305548b74a67955a0af453345638ac6329a6e5c5b323fa1652661cdcb1b5a330c772520793660aa45345205851e480e0658594a3ff16d47e351fd84c247f28f9c41f082e1652496c2a91259372e8f98dcaa3fb098c0184f0f8a9a15926e7cdcf1e1e07646e04dcf839e07446e751f78ad60faa536ca6d136d47d60ac82cca3e7074c0e38dbaa3e337747a881cd1e4547be2da83e104c616528f6c46f1f5e00c406e8400a3d70a9c1578854a3d30aa444a48819102215a8f3c869055e22a28f2c2af13a1478e8f18a828723023c1c84dcb9e1a330c6e54a7580ae039a4e0c9c1055e0a9c4d649c194ea27028f1c2a913bd478607c8a1094ef29dc4e151df88d61b2a061c0c3018a16528e7d1cf1e1a07446e5473788e21cda8edc29d05154766060814ca3af021c0a651d58b3e2dba8e8c2a9112522061548880a39f073c0ec8dbaa39b11ac2ec51cb87660d528e4c50d10991bde21786f70851471e1aa91c5a0a63f228e0c5a116e546fe2d18a64a377077c8dd51bd88d612928ddc3590a4146e614e828e96b30f341e58b58a36f03bc75d51b58b6613ca4ecc9d91575421e0ca9086a3670abc4ef51af88d648624ecc2af13b146b660b868aa35716ac83b51a98146123a8d2c46f080135062d88595096f12dc6a0483f855e0ad441f51978322465a681cd030989254621e844312a125662268958a33f21ac15a8850a33b14941ca5199a24e0efa31ec63d0bf5340e30a8d029f6f3edc2e04be5843e2f928cbc50d232922b62d188aca32b16ec7dbcfb71839464e34f86e6a32316a412d8574a317072408c5143a2862e8a632c50b18c94626285825b01b211146324ff19fe2095285fc977056a27fa848d091056a42fa848d0911231258e15a8962a1a711c48695187820e3ada49fc93f137d461615789fea30712ac28e51818a62281249fc2b5127d45fe0d78d64a2fb12b42d3853122f706bc27146ab8d56146a83fc02f07c50e061af83808a7b14f4802d07f137114f61589004852b0a5429e50e587a611dc8729140a2f3159c1b88352a2eb45d47485177a02a13228bac1051da145ce216842f076612328b7c14b029a45b602780e6a2d701640d046d18b3e1b4462d4b818a1e08f45c05169819603fa359c6b30935437e86f8fa8a2cb0ebc653516187be16528afc01b0056039a7f7c3d308ee3fba8acc2ff2275455e1af8c5aa2a70c7c268514783120bfc26a51438a622e6a89ec3af06dd44c6377861b09c544be2589120a25b046c0a5470181b21c0288dc5b1223544a61a18354a24712c4268512186863ff288fc52319e1447629184d4a2370d0c27b4945856a251288bc6190d31429e15a894e962316642588b10a14b429c8525115962e10a2889c449168144167cd84971f45440e2d1859f14c144064f8847713d543fe287886aa1f7215c1588838a1f3112422089e2986f30dc4f550f78166095287ac50f0a0e280a525c09502a129165258a2b06be2912879c0a3091143c60518254a1df0d7c49242fd85fa00c261ec599187935ce1ec846f1ae5249623b89251f5143b61ec8d7287e716141f98ffa9f6b046c7da50eb894e146a7fcc5291ff143a67eb81a0a1cf14a47dd50e58d52197c7f750e385de0dca86fc65f0d5143762d18a62a1a7149436550d1856a1e0a422c19503262112852d0a5138143362d984b90b29432e0ca8193109d432648c90c785721ea2861c5d70abd355e6ab87a6a0e30adc83850bf832221aa85dcfb70b7542e62918c60a16f16c42ca48dd831e2372697c5231a5d42d6291855ea0d314942af47c98a4e1f225e5cbcb18d5310e62186c08efb1df4834507d832a064c41f5069a0d241f23bec2af056e1df2858c30308c9412682485baa15f03641f650ada262281a853c2af214d42ae1578ab2915b096c37088aca1530c0c50b50a7856a2502852c2b1122d428e8518943855e0ad44a150a39232427e15889c2a13b248c0778962a13715dc2bd84f0a12f063c45e479992160ae43cc4cb1816a32c233cc6070cf142460c988508eff0adc3bf508f85721e42846c6110dcd422612d85a70bb5421e0c98840a10b16cc1475083894e062426750818b5a3fea83fc2b512791df615a877ca0fb1de41588794a0f3065448f507788b23fea82fc59f20bd41d68368798a0e30ad43c64c8785f2321a837ccf109ea35344b24d2f805e00746975069856641a2836c2b50f0141ae1d880aea0d30ae44834d2f85f60bbc697506780a2) (q (ReplayFast.packedGroup 6 0x1f966d8824b1c5a1f948e7824b1b6209342938ee30036011c92151cf8096388a608c3b51821388e2cc81c4982348b4277802f02391f966d8824b1c5a388c8f8824d0496149c33087e50b2e0a7496481131a411f962ea9163239e04941a692c925aa34942508c111a3a05441ca814106fe125c3f251cf8b2e0a7289cc39b1a8d388e2cb824b053a36c48f885770afe166c125828f239e317408292831871066689c82a9033136c671191f10b36092c8b68db09c474b3c01c8597049607d414e92d71c4601fc2ff90d500ca075c6944e238b2e04d471152d58b2e4b5296bc597053a304296ac29d1a294a8602985990b364a82969c37924da1464968c68b182e0d9a950c2ef254140762cb901ca4db0de493652cfa3e2092c2cb901d0b3604445bd92c8a59708bc0e89266a3e3165c125829d23e24b2c05f92cd82163172965d1f1049636c62cb8db0995b165c65652c98b2e0a7461c52c7822630e28f8c019049a092c77148cd887223328e7c597052e2f82771cfc91c59398689383c09c5b165c14e8be09c47166c0728db1853a044461c4a5388ee294a6c3cd871df23c8c0e48ddc9b0f361c0e881cb1b59361e77281d71b7536163fb80d90f41360e6c38db11b0a073c6c14db183a207647114d879c5a36c46c34db7a39e47c26d5c0d901ae1ea26d4c1cb03a236da693cd2702ce058c3b14d27913e05843b54ccd999a349c6cc81cd1cd1349e73081cf1b1d13e627c8da91dc6349c27c8da91dc636aa6dcc85720fa22826d4c4f903aa075c0e58db89a4f073c6d449fd879610e41f646879a4e27f203ac07300ea1a1a535c31b14d61afa4b5c31b21d91b96233845512d51aae03980770dc911861af86ab08c139860e881d91cc14b160ff81fb1ca54b0e2968fbaa583161c2c884f08a2b00d428a80650c1a17e2724c0350cfd307e60f8e489dc707440ec81d71dc54afe2958218a57b37dc2608e02a577029c052848ea57314a426652b78a4e1b2a3eec7950fba2fd43b150bba17631aa95ac315072928562958a149c5f14ac1938e2ea567086c958c0b301254aa62cc92a8a55f0c0c63552ad86e20b8a601d2ad13b91c3e601870ea55b0c0c4e74c09804e01dc00b807318121c3a953d2a713a94aae15b87f092db0acc3cd48dd90c227cc0c8890e908b211446e896ca09f413c46552a9841a068a953c19112154a960b692a3844206d2950c387065101762e9855f00ba15dc2be8fcf015e0ed4214529f815a174c7e74c7d890631f23fec449167101863fe80d90f4d01762bb857d00ba0184217525b8baa1292021c04324b54a762d98290a2f7169c8bd52619e463afc1368f628e53166c394523985f2470a50bca171c2947fe295821c9e2314ac2674ef588da0c841ff4eeda3fe00c2137c1af04dd13e677684f91b693bb677681cd03923bd2776ceed03a63c42500c913134e07845004f138456089c10f8f128bbf087c0b7803903ee074c11f85df033105a624b8168a1d3105c646475182ea1d427ccc46f24c11a0617483670d020c227c4c04724713e1e02b83fe8e3f0f4c38f4f2d8b463062795c3b70a913c9e29484d49d7b11bc2024e1f828204dc70f4ebb82ea0a1c0de4ce980760ba41be8ce900c9392e7258ef91ea2071c7914e4b9c9607540e58f0c9c973bc40e78ee49c4f11b42034bab97563cac7c384df1f312eae5d58f2709b23cb25d5c4dd09b63e22479c8f31bf127f670581391c9923ce09c8e4a91cf239c5d588eb11fa13f447948f191d621a40ca884e91d3063c0c889fc91cf389c47888e90a06239a4cacebb132a063c4904ebb8326064448148f189fe14244784e278a0e14342878ba89777012c8744bab97762ec42828baa977714042858bba9b630734713464b82d2178c3254cdb99b6045c0858eba9b37366c08b8ebc9b3736c40868d9a84ff070c0df827f02fd4a6e01580e0a53314343b9529781860382395c4670e554a5617583a106654a4e1548932a523056c080502b844a40ac57a415f82de07dc0af509da13a01f451b80ef160d4a3e0828dfea51b1824301528b8096069c0d092898a561332943c7b30ed606bc40b528582fa06f290ec0c724394a0e02480e6a5030eb417a811ca4ff0ee41998ae1801a004c8d847e1a4fa2b840b187e0a4fb059c0b0881ea4f70bbc89e527987560e7c24d52778a4e085a93ac0bf01fd49ce0ac8100a4e31a5c6bb526f9eaa17b4680526d87320f02935c4670fd149a64ab844512e14996224844712a549867d783fea3070f8421751178956185430f9183098944567ea91148cc710dc33191171ea9497e26f84db1ed5051635e86970992099c1f7412d828a04b292ec39b081e1b62886c3a12219496e17383e9060d3af60858ea289c70c6c2958c60836306c4271473f9d7a042c6ed47238e460aa439f426f84be09ba92cc31b19d5495e2c88583051d460e8c1818903be085a687c52b1a1e134a92ac52324a70c6c630525197d207ca916c4ef037d2bd61128af48e6f023c39b4d6988d235a2192c52d0649252e294894a8f270abc3c9438f8a5648b21c6c38f0bae0e32927c04b200d493612480aea4971af426452498a9a157a922ce791bb2041c75d524383e6086a794c0871e5149060568548a47f01cc03c8392a47b03dc14751ffa3fa47fa91dc5850b0e034291cc0b1012948de25983130999) (ReplayFast.packedGroup 6 0x2ffc5fe80cb05120a1c700925117b104c628884d70762381c1db8e0d076a381411380b9005600040f98dfb04523804168813104d619bc6f94511844e007c012802b000202bc0f98dfb045238040df851125b943f60df90e989ce48d2113cdf9044e40f46fd4ccb8002332a7fec00101f9150e1cf8e071b62150c28c82e925a12f661148dfa8d47073403246799c0a19e426c8e0e8cf33814173839b0666426434686750aa2383a300c079075e000496a83528503098c06582808bcf427c70745439c0e36c41cc83be877b0ed4167c0010dfe4b520dcc001001f0b6c167400b8002089496a8dfc80033824005839d1c1a00043008d7e80030004702800f1c12002c1ce8e0d02b604346f9400b801635fc1de8e0102b206e46f943bd801635fc0008e05037237cc1a58e0b02b60ef470641b980024b6c702400b801601b46fa81532405002e00581b91bf2383c0e89267045a19e4700400b89ae06e46fc80ad1c1e136c2a68e10800338240dc8df9015a0e6c0058df302b2054c0ad8e011bea3834116806d0d4635fc8d0854f000238442a185e70ecb074470740018d4600046bf46a39c120e6c0058df302a637d403681b91bf20564700822d214242640ad8e0d015a46842a7822f1c16102c19a8a1309ae1d921ded2e9077a3842005ce09073606e46fc810d1c16002c2088e0d02ba055c7008df5045a01b48509099021635fc117c34d1c1e1a8c701400b9c120e6c0058e0102aa37d40368bd921fa2f64704800b1c0205747068497073606e46fc80ad045e384419a90990d1a491a5ecc1b923e237e2005ce09073606e46fc822d23e2002a3b2c54b1c2119e60ac92028c03056c90141b9837219e46bf8d1f0c0119e60dc8bff17fa00047fe8e111bfe09f40e18bd909da43a213cc39d1c1106e6976922d1c2206e40508e0f04f2381426c867884f3383c300922d1c22473c0df91fb0b6613a46fe85531bfe384411281b9015a2ffc5fe827904ea38042ca86710c8a1d9491c52bd95ea3802916cdf30372028497781bf245a135c70292e30cf3383c7e491fb009601346fe8e03257a0b9c7048557073619e2977c0a100363f24976d2e31be54b661d392d88c0306f4050860083734bb46f980a1037235fc7e4801b25d7347c0de41b9a5da37cc6ff81b925d54bb697180a101d6383c8fd8dfd03aa1abc6fb52eb9bee075c70752e99c1602847fe8d7f1f92043400d8df31bfe4ba46fc827d03794ba67058ffd1afe04346f981531bea01b40508fc9009637dc116816d1c1e072c8d88e0b021a37cc0a98df5045a01b405684d71c124684973c54f0a950ef6050815b1c1a05647008e0f022e35fc0568fc9003600740268e031c1215441de84d709b606fc6fc4ffd822e382a000ce0f022e37fc70586410a5e00046fc810b1be609f40de81c317b2060420e8ffc800307441178000a5b3104419a5239a472381a0bec26b037900860be8dfb081200bc01380210456384496c86e31c1a104470284ef25cb0ed408e52d9843e4b946fe52cf875e38328fdc0b51f9237cc707801d0066012c02692bd1c06383c70480b525b20d2c702839b05ce4b3c33985e106120ddc1b98db097b306f401580fe837309f44b240f197b23822007c34b1c15002e1368009214241ec86d800f03710026004800b01e142562aa91fa8a2301bc2778e051c1e028c050809f0a2235fc96a81f79c1237f41cd8557043e07dc0ea90948a23383c01c81d700ca14442f747478aae3822288ce090a220e6c1cf8e0509de3842288ce09014200e426b806f17fe2ff42888e050e8e102484982290456380470884e709da040c901c10b1be5040e14381031a8f032490145119c1200e403284d7031217bc2fb85f920ba181c30592e71bf213bc7088e0f03ae15442888d47257a0d1c70552e782de089c0e481b48e2b1c5403252e5816a4b8e0858d7ea5c3383c2ab8233016e4b6c6f98dff04f634f494281011bea37e4036822123424b7e2138e0ca3430e748d052dd9bfe259c6fb52db86964b660868e0aa5ab016c05a80ae96330bc458c52cf8666135c26e8df90c0206fa965c68d24da155c7075269a2c6382a932c15b01f947c626e8e0ea39f05d46fb8601231b06040be8dfb031202d46fe821503ee0d2470784d1257a075442346798cf20cca84fc557078909060fb81c70481347e13e8dfe8cf319e42884b09875e48e257ac2791bfd1c2e037918c8d93073c7074641873e382229fc55309b6073c29f806f001637ec36481f5207114fe11091b1212a05ac0b981f503e237ea000c4db25960004005870a8863383c121c2250aaa0e6c29f864115ea073c0ea8dff1bf237dc4b38e0104862c24172800d05d610c48fd8e07092e0ddc84f42438a7e190457a81cf1bf21554112824303ea0e6c84c90a100de34fc6fd46418c82073c0ea8dff1bf237dc4b382d71c01190629f82250aaa347a29fc4d9044a15541cd86450c8214fa84fd13d1c19192e1cd8e088927383c0e583711bed0ef6118839f092614fc3208689077a0ddc1b78db082cb059416b864a98c714946314b37888e112459b4ee39286427a650ca5d15d20af454e4c05995632841bf8c049d1f499493447818b6a10b23bcce8f0f0203643bc4e8f81aa035c4854e87978e3a1a6d8cdb11d1e0df47044db186fe0de470346b18d6249b2340c3790d01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x382c24c8543075a48ba005c00b1c11069611290a08017002c70581a51c0a383c1218dfd0aa20d3470180cd0cf24264706868d0c0206e2005c2270eae06947028e0f0aa20ea437f91390d1a182c84c8333066a0bac2058e071c1a0ebc005860e844f06947028e0f048637f405a8551075214bc37f800109ea48bc1138e03069a382c89c868d21320ccc19a82eb08164b3c7034227834a381429784f51c1e1bfc00082431bfa02d49178551019a19e484c8e0d0d1a0ebc0dcd26d1c0d06960d28341034a383c70485510766383424b81b9172e0d2c25141b98a5e069470483b31c1a125c0dc90630bae149c0a8896f0572205a0dcd0c30941069670786ff00b600240d281b91bfa073c0ea8df91bee012c0ba803105da0bdc94541b9834a1bfc00080b5245e124c6fc41a58dfe00040d28df9037237f405a922e837306946fc91cf0862380416b8e09073e383c2a982330a5e38242b2870d2055069670782cf1bfa190429f400f801219c40078e0082fb08841cd84dd213e1a3484c90db0dad04c61d892d4825700247fe40f18012125c24c92691c1903361cd86a081730e6c1db8e0d092e179a04ece051bf208841cb91f124fd007e0e18dff04fa480a007cbb71bfd002601682891c0a00241cb8a12801300240078df9017237fc135809d1c020a24702800123e2007c36483a4803f003c6fc801f1bea04c4015870b236237ec0b681f1059237dc8a781f505a640b46fe40b98512381400780b91bf102761448e05013a37cc0078df904da02e605c8e11034a47c409890a121b642640078df9051232e470240b9801e37e41448e050262137c11380098012383401680711faa381a007ce09013a37cc05c8e11001e4b8a05cc01f1bea033c066802b17fe2ff487e400f8512381404e8e0f23f6090c6fe4009805600246fc817d001237e404e8df3051238142088131017241ec03791511bf5002604e8df3001209b40078e0080130a24702812b1c22137c04e8df3082204c405c800920f5003e0788dfd000209ac0078dfe825704ac0d2c02d00e217ca095c0f11bfa02746f982891c0a104409880b920f64a3c135826d03723802078c09d1be60a24702813101e235fc095860f021a19ec1178e0a825700ac03781a481e302746f982891c0a104409881cd017747c41dc8ae1066d007e1448e050c9602ec7008001244a01b40958df901e237f400f84d702621b2467740bb81e237f40958df9013a37cc13680ba81e302746f98025000209e40788e11013a37cc03682891c0a04c41cb83b1076e183c7038e0d0cf613c200fc0f11c2202746f9806d0512381409885110c1e19ec00f83b1076e381c70684f185d6309a00fc00101e23844012801f09e114460788e11003e0094000839709e3325c05740bb805613c405d81a489e30a2428840f18512381427880f11bf913c604e8df3025637e430e8dff04da380427881b88c3b0a2470283a9026201b4307867b220e40dc0958df909be32e2278c2891c0a0ea40958df909be01b4098826b044f441c30790370cf632e2095c12b044d10c657a81bc817701b415280ba82570a24702864b013a0a2408d84311be601b470281310172000468c8fdb025640946458e0d08120edc2474431a4764b04278858f01a10e960078dfc87434b6c6f942a3839a1a8c00281b2851302746f992db25c509e696a92e2825700ac0be40f18862382204ec09d1c0e04ac81f409d800203c4700809d01ee0b4204ec2a31c0a0e8470883a504f2000409580f11c0202746fc80c71bea04c4016811d09ae0a22151c3a11c2202746fc84df05450e8609580cb019200b45ff8bfd0a9a135c2728e050cee0a8e13c809d1bf204c41d0927e851301b49128cee84f30094095809d1bf2190c707412b81e2380404e8df902561b246fe91671bfd04ae81e8dfb018e37d40958e0507660eb41da8e0d1c0e384422e851911a904ae04e8df9207a37ec1cb80c71bea01b409880b904f238441db83b11c1a381c68c861d054604aa13cc3970262137c38540f1818e37d405c802b01e209e430e8289076e0ec43378e0c851303c404e8df901960324012802b17fe2ff414484d709ca38147078643034a04c4016870b14270e8433bd1c31c0d190e00081cf03a237f496a8d7e851300b407880c71bea01b4098809d1bf20a248838643017200ac0f98dfb02e61c5c15c867c8cdf381c09582a503490a261448e0d074617ce63b8e0685130a24288c64b1c090a2621392e484f303c40638df500da032c064813117fe2ff468c82791c1a38241cd83991c0a381c21384e5250106960f98dfa81e338440638df5013a37e40368131034a0a2468c90a10be64264288840901e2284c70240f18812109c20e8e0d01e2382a288c0c71bea01b4098809d1bf20a2488390370a22136c7074511813a37e4015800103e637ec641826b02010a2606480c707560ea41d28e0d1c0a381c7f39280834b00040d285b10b6604020d2c4d71c22031c6fa809d1bf2032c0648131003200ac5ff8bfd0b2a12c40f98dfb02e60a94144867d03ea190438581a51bee064454e428980da04c484586412045027668f809c844f00ac0df4131844e00ac0de82270262384411892bc8263089c05c802b0a220ed41db83b11c0a38347038131038209ac1448df30822409433b910c851300ac11381310382) (ReplayFast.packedGroup 6 0xe8c1bc849706ca46b41df431388d212920d4c055006203845bd81a906263e6250bc03916ad15062918541068241ba509c3030886285a4d2cfbd0b811ff62938728857b0af43fe484b8a520c8491b8ceb0b1e12d475e884b208509be2d3826e92e306fc36d84b5099d25be1278a508c9f149c125864f241d24d62d58cb512ca33c2492c087016d23561ab86c506a9205e20484868ffb097c60a47ef970a16f23e7c4671af11d96258894a88530d0c2d883d908511d5e22091b68e8f2ef45e1853117811c56760810b1bbd1c3618b8cea8e17111c59846eb896242da36bc42f017e1bda364c0ef04e51ac6282917c8013002414746a99d4e042c6dd46a1847a3d42348c4a9086119e615489348cef0e6c1e0467180820c1c94680808cdf10f48ca465f887a3402327c1a3034e149c8ae464b8836487217ec0df07f60bf2322c45501cd190e64083528bfb05743218d5b076e17f2321c46b1ab519062c8826304c2315c675463581aa03643e7461d874a12ec7f98c848c1f0c5c793460598a23b12300cd8501ae03544eb45f3a3860e322f3c36d06a115961d18b7e829f0154028814e89b3013c049446188ce118426c816308c1136615b89f888c320c426c88270956119c23687ef10260d7c40f85d7086a113440583d308ee249423083bb0a5e157c41a44d988ce115c41b846d0fde204c1af881f0bae1134929880b105a0f4c23b84ad08c210f42d083d31f5211dc35486eb0cbe16ec26c84128a87149c631453f901a1342288c3bb0ab10bee17d837289e31af43288c6f098913b62768f3b1e1207246f844ed9b5237140eb8eee8927124c27684f1092e3322278ceeb03a236ca276c1d70396370424b8dbc8927124c78384971e01124e24984ed0392125c79b44ed892e37ba249ccbb1e5d11fe2938f9088630c0c2614323864634ca1f6c4b122a50ef654b89f0877315ac1f643af868632d21d2c02d003a03821d0c3a101ae03643d243a18ff603544ed4391930625c41dd894c86672cfc199844708922c9a02fc07900be41aa19bc4470ff90cce59f8b63167e111459742f988ee2dca16cc157203d0b3e92282cf1c8604546d042cf821e04246c940bb80be02ea164c3151c4d0a2629584d284f3160c2c288f684eb10e482b42458aee29c2121c2ab134909061b88566845f14b41c842278b22160c14541b981ca184a0cdc0b300a202547dd90b2825b0e1c871412b818204b2081c1750db609540d1916b2171002e58b838c8003000400540bb82ea2c6200fc49708fd000609580011afe2ffc5fe80bb1bf2007c2d881031c16105c0bf92ea8207000408b8d7e817700046bf87651c1204ac20480011afe045c705841d1c0a0e6c05d822d1bfe332c70040f180761ac205cd28512ca086a04ec1c902da008601c8065033618142fb400f80721c52005cdf300024b8a004c17f037d000604e84d7001200041138dfc80033824004809d09ae003c702800b1c221bfc02d8001073602bc1d880b91c0e1a3417586348013027426b800f1c0a002c7088e0f0dfe016c0048bff17fa02d46fe8e09073606e46fc84ed004207546fb8dff009625940ba8275006243a458c82e505f2380c1998e0721324b2a010c09d001638440dc8df909da139c70780b51bfa38242ab800f1c0a0e6c26b800117fe2ff40108df301e2427c34686912132193419a86710812040c7004021837237e470780b51bfa38242ab800f1c0a0e6c04e84d700b60024117909f0d1a1a4434490990c9a0ccc06683350ce200341758e031c02424c703804d00424852117c09d0016384470480b51bfa135c0078e051c1e124424b8e0d045e088c6ad8e00845f0e6c117904d21260034199422f8aae191416c82448373003c7028e0f1c120e6c05a8dfd0146027426b86ff0c86088493f409d801e381470786ff037237e426e809d014602d43218dfd1c1208841cd927e813b003c7028e0f037237e426e800b1c221bfc02d8001045e02746fe81311c1202bc703839b076e0bac70683331f7e19d204ecdf9001e383c37f805b0002073c04e80ae845f003c7028e0f037237e426e82270e8e37f2113c00f1c0a002c70886ff00b600040988e09015e381c1cd83b705d63834199849721321a341df8bc703ef01347e441b997da06fc36d8dfb003637dc7e4806f001e381470780b503ed003e1138243001e37dc0dc822f1bf106e6707800b1c220ef46fe82271c12155c0078df703aa06e4348864d0ce23804000822104824b846fd400f8486383c0058e11077a37f470485570db637e40e781b90d22193400741b98486383c0058e11077a37f4704855703724b9496d867525be37ca121ce0f001638441de8dfd1c12155c37f805b0012135c2778df90442073c12186490c9e436c30581b502d605b46fb804b006206e617682f50372380a121c2431bf6002c70883bd1bfa383c2778df9039e089c7048557000219c49708e008487002c70883bd1bfa383c2778df9039e135c70485570c8e436c324800f801e0e82113c00b1c220ed437f805b000202ba005ce0f0dfe016c004800b09ae136c26c8df91c0a2fb46fd8e09073e15441138df7009605d401882e505da0bd470192d31c0d089e707800b09b2381426d8df909ae089c117d18d037d089e707800b09ae13647028e0909b637e45f68dfb0dfe00041a4834b1c06)) (q (ReplayFast.packedGroup 6 0x2e38685830b12163c18b860f1ff21bfc32085991776309c4258d1106ae0d3c092800a9a23388422d484b8a461bfc688884b2319388638684b30b0616242c7859901ee107402d8e2097771c342c185890b1e183c7fc85230b3211fc2af924917760ed47105193a5ca157a8c6c0bf01c201548be5187856e1dba8b3c5b507b243a27e6c6ff1f9a33ac02c8faf22ce0a427e6c5911f9945f637f84d5099e45ae193880c9bb337640888e78a2cf148c4b84fcd8db60a422f9c5f31f9a0e328b0c971051d416625885b30b321bfc58891ef017641648dc4c5598aa3e241ab515d861a3eea7d4c6ff0a4e3ea42b3515392f60aac5515139889a0cfc8e350f7a1ee467a27fc33709fe2cda892d125200d44c637f80aea24f0ad441e51258a1a225644a9107855221aa87ec0a101461232879c0a121e543de28690bea07340e40c344618806118420250e98b3616542e88400a19b0c741ab8049080d430e0e28352a16f0bfc7aa50b1916e10f445d5095824a086a845c5d30acd41fe2e8833d09ca032c6fc4c1198224a7283dc2af115541be10b8dc1043141ae3f29040a0c71074147506181ee03827c3cf87080141662c784232465410e57084048e171104385503f888211245b2503d861a00c2815c773055a2242812c44908822d82811c0dd15c1197607b865ca00f27fc54ec2a9153927ee0dd92328cdf0374337482390460adc4fd4ffd817e0a3a7fbc5b309e648cc7fac3410a912c9e5938ee69fe70b1c0574fe79046143c3b64d418bae0ffa1efc3df1a813f7615b8a069fb7034c75e4f6785fe277622589dc9ecb0b7c168815d18cd38de0478471029938d61ec8d409c6338dc71a837b06f238c271acf6506fe38d271bce371ede0df47b34fd585320b8a7d9c21704362a4e05982568e473f5c7d9465f8156052a2f6ca930bda197a04bc0b3012d19be391866e8cbb1c8c32e4ae18e462b82642c72319092a363918a8c98ef1c8c63b484b8e46212a0d4c72303510bf639182fc8a7f1c8c29f46418e46190225bc723096d35063918d409f9f1c8c7fb4dcb8e46372a406c72310193efe391929e9f331c8c7cc4fbd8e4649327ddc72323d93ebe39191fc98af1c8c62b4fa98e46498a371c7230dc53e7e3918ff49f3b1c8c7e740af8e4602ba018c72300613e463918fae8d8f1b3c3634f5f84f649ca7acc56f0861310e29686ca89870c0c50985690ad6310c2614e15a1523852783c4471e0d33760c9850119b93d5e296808f0435048e09190469e6f00ac83f4f07a1523f7233ec03f03fe05bc03f91250cf93bd60dd91b49ddf02fc07e4d479a8e03f2605cc0b20650c1e17383069ddb3c0c6f481c91e653bae0e38bd69dc7042c0828bc89d9f03bc75f4ec588763d52760d1871cdd1a8e82e85ef0d45385e2818e169c4f02540a44e1d8a561ca270bc59f0a621fba708c43924dd383e1fd8a749c1b12a48984e0b8a621562704c4391ea91e2e3c582b712293446294832108da3442703c3172571033e067814a9c0b3fec701c58309a137f623784068a3714c428d855891ef160c2c2845711ed256e06b89fc92a712d40ba84ce92a325444ad843912a52376221890a908b211446e4c1f9bfa307a700c5d30abd37fe2a885571ebd37f60a081371c3937ee88089f89bf3119c1f14ccf855224a21e1c4991f3d020e04183c297bf125c5ef46a18a1e1a821d4c3a9066919762da842f199e162c2c9865c9bef0d7c8584b1591662c842858b14846f08dc11e898297b316845ec4d5f87320dec1df8083a24e020a628c45508ce101a337cfaf080919768b08eec8c0b103c2068f56858b14c447d4129858a0a9432e9059025113a62d0866e89cf31443028df71c2d071636d8d5f02ea0714273928a838b13a40e289649bef0dfc76744e98db6357c0ba84e9251537d62968fc49b8b0c6c0d348fd957a0abc4ed48a98872110c465423b91fa213c11d88a8838b05d46e281c49be7027c7e44df185de0c5c1b74de7873e15541e24dc59a9a06fa6afd15106e2357c02581c509963f240588218838b012c0e243b98d2e0ee26e0c051034d36f615682a90f4d36ce0328b57006e00026d5c3b106dd1d3e5c2874f09d536a6036909297bf0e645ef919a8a370de428d4d89892a44126c2c9eb0872277a6bfc2b70f0535e61cf90949ab74b140004d519f3a154c7ac4d3382b20b7c8204d1fa05e0522642c52b190a0e3c62b4d1987623242680c3dd01c133be77a858f1295332e0ab904499930eec2ae4cbb889a039265cc10d1b11321664284cc991736ac3ff80d513bd034607b80d0990b20340cf84d4951b0e3c83049dd87b22a32030c06101ae03544ee4c8384ae0852640c591001131de2c8826320c12be62238af898df2e842228b5098c708b41148f0a984f0a740044bff95ce0abc4fd4bdb8b0e15fc5ed4bfd9fa2379a5edc58d0b264942209c5a107a611dc2dd919308252f662d18a4e978f0abc503446188de11820bec1cf02f92f0e22a91bc972f07345ed4b8587361b62098c20521ed01e603c813096ff07d47714b63849649da5abc03500c925f6226897c967f16e46a84b2f8a4e483a27dc4f7076a1522033c3b723ba2c5c00180670dfe0cac27d815d25a9016e02d924e964f098c902446988d2486258cc26121992bd60d181a702ee308a570c055200d2a5e106819a94e3) (q (ReplayFast.packedGroup 6 0x430c17f8f550ed1206e3fd85091d8d1fee03388230ff6206c77084e310c9206e41187fb00ce3b8415b84e30a0d1fee03387fb13b6208c0058ee111b614ac63090c305fe41b23fdc82300ce002c77082b70ff6206c3dd84430b4616fc374869711b614ac63090c305fe3d54404506d9c2227a24f8c2b720d91c7e38f89f093570adc15a878e8ef70adc4d5877a8ee70adc3bb45078ee6141c415487d8016431c43e512980ce44a44f489db10ca3fac708512980ce3f42501c2b70f75236e43288db0a06143c8c348db80ce2194501850711b540ae03385b91411208e03388230a1a40aa5accb5907d542c68588ac6a1ef0acc3da50f58b42168c52650c78a0e297a488c4671221430e1c790b3837a0eba858c2af13d141fe2268978a0b30c6c88e5043863a0154203406780ce408e23f8a7694df0aa41578a6e9c3f0d7c5d5442d885a0d1c21948f39c3e23ca7e7cb1706a51d7615b82b50eb92a96552875d056a1d7a552c2b715492d6e3af8aa5857220e2425c0511095019e033919f0a0e454a4a8c46f122117962f28aa49237246c15582a91205246e48d82b5131124462d88343089a0f6436b895880cf019c92a90f680cf3fdc4a8846b001624442cc8523223e29442af8c6712ca019c2ec49119fee254400585b905323d944884a4394b6110c5214951801643dc29190b9223e0bfc18f81a112a60ebc5ad895116ff0aac15a89ae96b72f642df86e90d2e478c89d8f5516b5250e05080a305a23f3a488c94316fe467c28689109fef37e448c82b70f1d37e615a90c6875f16c41d749ab856a423a396c52d0e5924566fc8915055626aa71ac59b1c693fd65be847716d538a61af81e100fa38a27f1d24105a13f3607280009dc31e2c77082b90f491d8e42b82b70ec53ec642382b510c51db643182b70ed93eb605f92649f5303045fc431186224ae25a4c0b309b1038e06180e295db2bb443249339186141c5a442b192862dfc1588906907b014402a815085630ac4153883d0a1e24ca432d0f510c92d2e3af850f0f492bb61578b4b0a1e141c5764f7b856e20aa770c2b50f153b1606c84471a81244e48982ab134d39e615a82a9125d2cf62238449167937e615a9292919344ec76288c880172254287800b1416143c00582a915552a061548a809a5f470422380d91a5d35062df86e90d2e19447f182689a5f16fc3748697099a0bfc1f848c3917e140c461486790ce068265ac5b3196a3fd42794d11888e110445b4cf790b60aa444248678962219a64bc0c514e9219e0dd8ff690cb21942818866967f00bc59f4c2789a213542c78d4096972d2c4534a8d8a562a325afc0a104a92d2e28188a2940720ac15b8a02967f00b400e897f0a56118246dc2b70ee522a67d8850f0a8322a48584103a1861342005c00b224a148c53581030b321bfc64280190ace09347e485b908fe0a740f48d3b0a822d2c59f88da8a834494291800b020611fc37f8c8514d616642dc8c610b66447c2a08bbb1f5203cc14e81e91a7606e25a5c52308a20f8407b87810906492246dcb5f11b6141c5c18fad1695236e4638fad11b52d7e3bb850710592ce6228912890832214155884082074494291800b0abe159c37f86410206094481a80b5192e148c7fc8c610b66447c18f830f0eaa0684697895319ee32d45888343068e37e42524103a24a002c08188950a0e2a8c1548a04820725bc291855f0ace1bfc320859918c216cc88f854122620c3c163920b020632d494e834320fe1762193c019064e45f491b85990dfe13342c785890b06410a595c44d165610b244fd281238d17b605188d488c31bfc62b880d0999002e89285230b321bfc230800b16be0c6c92c92370b1e16242c190231d790bee4bf819ba326471a063c89f055e2182005c19b0b72449400586ff0c82148c2cc84d5099e0c6c2c785890b06344417d8b390bda121c7e68c27053a116c05f80c71cf23b847bd8f711bf6117406c8b349f9b148c26a831b12de116c7e1d2490abe0ed48e34b399a22148c7e1868688c3066c89285230b722d7c18d9259246e44742c785890b062ce48c6846096731bfc32085991672309a5afc19b0b7244942918b5f014641647e6845b238e0ce48c94fcd8dfe190429185b51f9a0a748b080f7190a40d42b34fcd81460cfc8e385b50a4611fc528855f0eaa25fc36d837107622ce467b84171f99416605191250a4616e426a8d11063e0c3c7e48fc308b6464c1aa4fc3815a028c37f833f1f3a3f0a7e6c5990dfe3f5c02dc05b1c43315c1a94d118a461bfc26a91d518ad2d7e892819b0d0d2ce637f86410a463f348b082db14a11a1e29192488bdb2ce42f6843d0d0d2ce6221843916be141c4654b2b82ba45ca3f0c9b5054e268a343cb390a0e22ea2f6cb2b0a0e22da0cdd1250a4631842d9911f177612c492a86ff0c8216642dc85ed03360a740f48b1120b22c9c22d80bb059f030c06582ce8337148c630830f063e150488f92550dfe19042cc896f22620b1c90582e10fa6066c0d0875516f6254c68f929c8bdb1f84892852318c20c7c2a0911f0b6649542dc800b0dfe19044b79131058e11fc0d085ed12a60ebc19945ed8a4631844b7875324aa039418f911f0b6606844a98cb5253a0d0c1a387390d0e1ffc3d4880b0bda207a67bccf714a12eee1a481c51969212e04890b32445) (ReplayFast.packedGroup 6 0x19bc14d8c8505963df422d90c31ac2498405f865e8cdf11bc82c8c8506360e3c0cf866e8f2b07d488f91d5038212f47be911d1df23c8c1a6809d1bb91e4e42b900f11391196157879e87af0adc3c441b187ae27fc15781b087af06c43c990a303620f5c15780670b4616ec37486cf13c20a9c232456193a638544e44465934238544cf43d787ae019c2d185bb0dd21af463582ff1ae50f5e0d887930362019c2d185bb0dce19641eb82af0fc21d5c23285bb0dde16e414d85271a5634ec3f28561222d1d5e3f085b908b616e414d875712662b5493a871888cb0af4482919710a90f5e0d882af08de16e414d90a310fa27ac0778c5f0ff906c603385a30b761ba435e85b9053606c43eb8c1d07ae119407287c70f2a26cc06b8e7c88cb019c2d185bb0dd21af427487d7183a149c557885c87af019c2d185bb0dd206c43e886970d7a30741eb846511331e544ad89b287af019c2d185bb0dd21af463582ff09d2149c1eb85a30362019c2dd86e90d7a307442ec85d0f8f0adc82d41b180ce168c2dd86e90d7a13a40d885b905362ba42d185bb0dd21af427486cf09563074635818905fe217c1508451195a348c69d42a198d60bfc25585a31ae61cac15089b71362284c4d9472b9132385444b44e9a00a307413ad07d1b72064448341b180ce168c2dd86e70cb206c413a8ac1137203bc12d8ca104e109d629380670b761ba436786970d7a307463589e105fe0f5c23289b5136209d44d944658326099c44c89fd11350f5e395858b0d7d06c603385b9053606c415843d593562b020d8c5b90536019c237887d0362135c7678ac10b4616ec37386e90d9e1af43e38c1d18d601144e1832f8956168c12d88ad0542119444d41b180ce06c44518ac315c626ec56c819309d106c603385a30b76270c2d1806715d21ba435e8c1d18d6011436787c70dde186c0d884ad0dce064c844818d11360f5c1ea832f208d2abe395844b1a4520a6159882895032abc1af8ab4933b403c569425f84be267253ec0670b4616ec3748697137203648018acc94e714c428849ed8b4616ec37486bd08de43b417f82af18d627fa3ebc7d7137127868ca84ab2176271e0c482ff10bd26fe0808ad524ea028471349ab956e35f44dc47318e622af2499c75724ea37623ecc9bb056e1f62485c2af13ea3fbc4f648db895a42221edc4550d7e0f6c1b982af1ee2271c1af89e08fa326d415b87d08a73279415b8804865f12b429c832f09c106c6256853b0361130e22184c2882710f4209401f873a007a1fbc3f7192d232625c8ef491870554822488981462222011c5d100450c46259831087eb173c92140478ba2011c024815085fb0fd417e48bf844a35e2454c46d25690a8e11082a28dbb0e6c36e4889814e3efa443c0ef10c921f693a865e90cb059c4f1485f9eae46ec39b485d90ba1e540b189b690bb0acc0b3879c90732f3c50346638a52133a2dfc447088229f22a0c08d00ae0e52283c0570651140e2d8834307b2113437b44af820e3b62044c0891a6d11961eb84ae864f10d425283328563116c7be413f868616c41ec86d712f1019e03391250a0e0e3c29582b1027e2194193850310fa168c23289328a07219400585030a1e21e42d188bf08cb03642238d41228e1192193c6ff063611bc91b83270cde00c2232c54110fa119449945418016140c2878879117e11962d184471f1d0ac6033800b0a0e449486184e30b720ac4295813f08ca22a463082ff0a8243d441c8a8113b515062dc800b224a0ac428390c30a5604fc2328ff918c20bfc271850f19ee16fc154888f1116220c4438541111116fe42e8a0710c2216442f854186be198a283c067233e143c48a446597860a6423242b1a24a019c0058541056214ac5768a6b18c212c486182ff0a0e23f46978a0a8a0f002c5ec91250a1e141c2df86e90d2e2324463483f907e43ea2a0c00b224a019c158852b15da138c8618c610a8223f487a902505fe20e68068b588a83449400585b905360ac428780c71ff2138c861854108b620e41dd8f749073216415788968563019c15848239bfe354240dc46b23b21cf2067c5d70b9e165406180ce8ff71d7448582ab13411d7615a8cce8853115421487568c5f172c53989be8b970a9c63f44af8cb203bc60a827302da08b40da862f0b9612bc1ea85da8a0f143c0338d110a0e111c4614731937e35f4563450788a244bc1a18731238d11962358ff905c6119467883ed15a21cf40a680c101cd119657b883d08730834565442981fe49d41ee8d52870b49cc16f4279889a10a209fc0670a0e21942838a070eba019c00585b914123fe42588b4b04f20ae4411850f10b6216441c90c30a562174630843905fe382442f869906be1864232813f070909e62cc845508ce1b948108279219a4a5a283c067056e1fec28385030a1e1dba3fdc2b70eba019c46d845508ce433440d87fb1fcd236e15b806710363f9c411850f0ee5208e033800b1dc2430c29591289037142494c47fb88aa166c37284b1204209e494b475d80ce1fec287875d1036208c43284e316b5208e815881b8ff6143c28191870eba206c27189aa8ebb1d7487f87fa8ebb019c46d82b70ff6142428780670016208c763875d218622a2763c0671fcd208e00587fb0a1e0adc15a87610b4616fc374869710361e3c2958c610ece)))) (q (q (ReplayFast.packedGroup 6 0x1584676432f865e23e237ecce303923382376c1110216391a1efcfc707be00c2372cdb11d0e3a12350cde102163b2a32fced7020e3a5a31ac1051b4918be86c832c8b9707440de8f328ac3307c0e488f28a3712c458885cf0999043e78f810f1d4d13a67bc8f6906fe38e225bcdeb02163b62232c465039a3b02232ce65020e3aba220c5191f4910a622e8a7087b737246f685191bc50f567d38f450a323e5a19bc8231f4a3d742aa8f9a85f30be45d1432f91660d7c46c42f985f22e22168cf6d1e4a13747c042bd85c60b7c5af82d085672c4c25b8dca84bf167c19b423d8ade0fba0a2cf59028906c603b8073043506962558bcb138e307200ac0150349031e0d880c7088e0af411e8abb05661fe211ec2bd047a031c22481b104be0cbc4ee82ff08ce24444b5882918ea0acc410432f9fba206212fc1b115b6244423389dd15d625ac17f825e857b06c4063844713b208f406384490362281c15780c7086a11bc1ec83ff05fe06c456d891112d62bac12fcc7515c908f6063844103622f1c56241b18362031c223823d04be287c15987ac84bf08f40638449088206c419783db04be0f5415e43db9442288c1eac46712d50cbe11e80c7089206c40338a2704be0af44ee82ff1222440c5e590f6857b0acc3d9425f88820acc3d7423d818e019c0d88441088e08f412f42a185fe034c6fe425f9442287c4a88d7322060bfc18d8bcb144906c685181b1018e111c4de825f018e11040d882a1057a14ac53542bd8b46019c2de86e90d7a0af44ee82ff18d6119215ec2af12d90a8612f80c7088206c4150846712d61f42150c25f018e11040d880670b461f4415087d684bf031c22487d50363031c0d8825f088e46ca12fc0c7088206c421a846f057a097c237896b065e0abc390432f86361b9435f80df0b1e3e640ce828884bf25ac12f42bd88de031c03381b1178611242d185bd0dd21af421a825f07b20ffc17f82af18d627ca12fc2af21f106c60638447240e031c224844108de06c45e182bc8363097c2d1806703620cba12fc25b04bd0cbe063844914d90af64b58abe85433d9c5e541b195d216f437484ab17961b8417f82a0818f031c50382af03610a6e15a8a0683632bc4063c0c7036208f6157899a8363031c4c582a9141d031e0d8877d018e0af419740c783621df419781b1018e019c2d185bb0dde186c11e85a30b761bbc30d86e90d2e1d8c35887d901ca16e414d90c31cfa1f4431a8898847b1d8c35884e30fb106c60d885b9053608f41ea83db04a61a8441f83db847a0f5415ec0c700ce168c2dd86ef0c3647ac35882af00ce168c2dd86e70cb2281486189eb057a26ba1eac4e9047b08f40d880670b720a6c1ea8253127e0f6c214890704723d42214c23d07aa215c1edc5a3056a24e4807893a87ab270c0d880c7047a019c2d185bb0dde186c1ea88ab0d620f6c8618aee87b7168c2dd86ef0c361ac41ed852b19e206241548ec514d10f6e55c8d7d15850f562d1899d157908f60d885b905360f541ed84290a3608f42b0825308aa3d3a2b0c0670b4616ec06383d50852146c15786ef0c361ac42718a048a370f54274c1b10b9510a68f583d487b70f5406380670b4616ec373869f0dde186c19790a323d61ac4157846f12d6138c485886487ab0cbc06380670b4616ec377861b11021ac4851852b07aa494c4dd43d5a14614ac03385a30b761bbc30d88810d62494c537432f836218ba063c7bf065e461403385a30b761ba419786cf055e031c85189e100ce168c4ef8e1513a1031e06380670b4616ec37486cf13c2428a063c0670b4616ec2dc829b018e0cbc37486bd18d60bfc4ee842907b50cbe06381b100ce168c2dd86ef0c360cbc57388a10d622b8c1ea85b9053624442148ac0865f019c06385a30b761ba435e8c6b05fe30740c484ab08d61b3c2dc829b09d2217c1978193136242a44d990ed085226d2197c5a30b761ba435e8c6b05fe12ac42b872b115a0a861e486be818f019c0d880c724fa168c2dd86e90d7a1f5c3b184ab0fba058c32f40c7818e0a842dc81b100ce168c14d82af21460cbc28d8b8113fe16ec37486cf13c215841dd89d08a37019c2d185bb0dd21b3c47e8bff1c2a27844e6432f855e11bc4f6887d110e3afa063c2a102ce031a150c0670362146c03385a30b761ba435e84e90d9e0cbc1ea89e105410f5653e8ab6865f019c0d8832f0b4616ec37486bd0e620f543ed87568a37168c2dd86e90d7a0cbc2dc829b0a35197e56e8ad70fb626da28dc46f1efa113443e8ebf01de42c456087db13690cbe2d185bb0dd21af427486ef0bd61b3c37388a70e12228442b84ab183a31ac4f081970542225c28d832e8363197c0d885230b720a6c0338f7d0e3629ac2b3845101ca39f437e86ed208240d408092d503711bb67bc85230ace1244695859903ea1e541068c850dda2f4471c802d1abe0dcc7b9471b8cbe019c0d8877d0b720a6c6938f7d0f2a1e4c93e871a8f274954861845a8e3716e414d8d610e361f6232fc1b10b720a6c033865f214616646958d3a8cdf037c06e880c8cbf428c03381b10b720a6c349866f0cbe1e541578cfb0b723df422d90c31ac21c6c81d465f8b7206c4349866f00ce0a6c3ca865f08e2019c0d885b9053632147be802d08b60dcc8618f731ac22a042d187930e3626ec8078ace8cbf) (ReplayFast.packedGroup 6 0xc1212fc58f0cde3af20c2c53500ce179423f818504661ddc12f85350bca11fc0c287770466019c2efc5c10dde17ac2ef4185830a17922efc5df0e0e0aa453d8cc915311c1e5038e171409177e55582a91415097e12f8b3d0bbe1fba370c58f0b12320230dcf810bbf111c3d945359fee14ac29a8cf1049608cc4d48bfd1c2e16ee41682ad154514d67fb81858a56061410b451f88de037c0a8451d80060b6c0f443e78f0a281a1e8ce5f1ce2074c6cc43cf8b32286c267418ba426000a0afc6ef0bd6062c48a41438bbe0aa40af4015802a266c1548a1c802b031c1e78143002a14ac1f380670b4616f437785eb0a9e33c41e843f191c20eec45843e788fe23fa1e8d1071045062e0c582a9056a24b473c893114e6249a0c5ca0704861c1c53989128287050c2cc846b03160f3e00a919e831714ac3a985d8802b050c00a853503160e0e3a98e1c860b11bc144866f1a1d062e15a82a9126d005600a878702861794295859903161d4c8e6806719e2168c60c86ef0bd61ba436787b30fde1564119885d042e20a40ef8afd0a3e2cca00ac4470029062e3c38015086a050c8de8b3c802b17943c782890962129c3c580670b4616ec377861b0dd21b3c2958787002a14743d981df20ca1fba00ac0670b4616ec374853504b617943c78289094e1b8425885990a56050c3a9878b239a0f343ce8015161a20a4585401587a20f3c2d1825b00ce16ec37886270dde17ac37486970cae19442dc83f1060a0f9c134818b199214441c1927900291e765bc882916ed0fc61f8826705323bda3c7c2ff0f161794295853500ce168c3c38cf1071e15140e0878f0f661fbc78481c71e751e3e2d185bb0dd21a5c672478b8bca14d43c380670b4616ec374825b0f160bfc14484a70dc22e241e68b528f17019c2d185bb0dd21a5c5c4913b16a51e1e82c878708fe031a3c3d11f0a6a019c3c3825b056a0aa473c892b209624a23c3c5350f0b0ad4899477f8636448a29ac5350bca14ac5038cf1141620a450247778a5616648e687538b123c42383c9090556267a368c435237914d6063853388fe179224fc5230b3247342c492268487090c48741438a66127c0a1911f23aa070406385b90a6a092c597873b056e23643b045358a661dec24fc49f0a67031c0a1896f223a1d4c59790c8893f050c24f80c70efe050c03385a30b761ba434b911d08fe0bfc3c2449f818e10d488f852312de3f0a0a1c14311821dfc0a1849f1fc2276a24fc1431416050c15b882f0f4a096c0338ee10a5620441e68cf519e220aa0a1c143093e0adc429898d140e0adc3c5899306be23f43688996893f1ee43c887ab0ec21dec3d8835f11fa1b443db414382860adc3bf853300ce168c24f453382860adc3bb81430b460adc299900f101d14ce0a180670b4616f415b86ef0c361ac44168143056a0adc2588f110f1d127e2de86ef0c361fe483a88fd0fed050e3d48a0700ce031c16985a30b7a23e424f85331052050c17f91231409050e7088143140e1e743c390c313c5050e374869702863ce2299ca070dde17ac383875f10c2216415c8511199214cc29a902c893f281c24f886b1052240c89187a092070ab489189a691fb14ac678449f91f2281c43588290f520bfc70882b9140a33c42eb852b121a1144897849f0a9123e63bf8a0710b61e64414852b19e2275a460ca031331229e15b87ac8f170ae448147858f320adc15a913b0f091dfe18d877f086a309a3bfc31b197e1dfa3c3c9f7105227d23bfc067114e0c6c82c8787154a448c2dc877f0532070c72547878ef6423c481477f8466168c2dd86ef0bd61e1c46082b50f1615741dd877e9183281c770882912252186460886091b30a6466148c1856e1daa456c2991b0d229e18d8455184d1e76453879c9157111c3ccc9f10f311e1e4538787056a1e72453c2b9056e243a24fc3b7093d228e5f68fb2914316d42ca842f04f6000a44cc1f30f3d14763d9851d147e2d1c8bd88c0912f20a4491423b829605440288094846f08dc11d489180ee01cc04f8c828053009c01484ba911f142c4194219824a0dc410c485788b6471a11bc23715e608dc42b472f9fae1cba446d2851d5d222e5cc85051741221e459850b1641220647c850b177d21964628b430a162d42179c5a905e510e6028843890bb2cec1dd8afe8fef1d9c3fb86b10f591b1e1af86c690af08e44a0483f90ea0eec437480191262aa42858a9a8fe720043f883d30fe51b1e62d86c70d6120a6796908d0d61208e448888b111e22345398882904349cc3e9481d8fb249aa400c3cd0796200240cc6950cb209ca179c2f31fdd1f8642782b90ee91f76752810b1b691f6e11c87ee8ddb0544376814a8fb3472c46a47d78d320d7c6d747d5968611145c847d19ab63942178c2f11a591bb6029809482c30584376816710391bb60b087de8c6b1bb431a8d98812b054404a80a1203d138625484e1152213123e3c0a30a951ece5a98edd169d1cc63988b9a8f3f4acc10b416182c6058456f448f891e128a3cac983057220ca3c9d13f16f91cae39582f88c671d1c319477d8a622eb23b1c36d069d1d5e6ee810b1d7d1cae395873109fa3fd2398cb8308ee2dba395cb9b09fa2e4a390cba5171611dc5ba471ba20616f2384c423051d07fe0ff8390895f3a642578dea88833e542208f428ac3)) (q (ReplayFast.packedGroup 6 0x383482f479f8f3e1f4229dc01b25350d9e29d8366878315441e048d7901a4ae2465c3b7094123060d18cb7117722ec478483d907a068245dc8bb11d2432c48b48bb91d623a44ba48b1a0e2355a197c3f7065d1f7e63087db868e24d2287c50f0fb51f2e2b88bf48cc7198c04a440b8816104476c428d833e0674018427f8b06164413f828c854f1f2c15387de914b474443448a386da0d4a44cc37924da0ba446b489182a20534060928284eb09d46dc89b9031e24f2447d0fd0855220e229881090c32eec630485d883a03fa420c955212e275241cc05900a6490a376c46f234a37f41ee86ec905f0abc0c988a49057056477748279baa376c22e8da68e431c840a587938f262daa411d19306a510f621e9048884b0d0c2d886d6884310942108fd6819b0dfc7e080cc903b01bc62748159e6e3f5a408c0ff020200640508fc88c0b3d6c3028eb908163ad2257d2110226045c65c41c79e063d6c0e38f3288cb10ec21f88ba84af028412b4253841e094a084cccd095e119408481151b3e073c6ce446588ca36fc0e78dcc895f12bc08481151b49203e43a80ef1195100e6b6840286430e940708faf1ff9005600a83211e4d1fe622a881c874f3c641d38f208eb301dc6ac87588fef3f240e2894905151fbe47381e28fd748745fc47e989a61ef435f47bf8f7e315a3e6c31b04be1332004c5990b1e162425985b51f5e002401847bf837e1e72269c52b096a067426947bd8b1e38bc7c8479d8b6a1e723d8cc7d015d034613180d08353166482c83d912fa113481087551fae06a23d5c52f225d1e968b5825e8d4b16cc35247a1911e1dd206dc95701b61e323cfc0011ab60804735479d84c648f23c7cc8706e51e2e22684c30f0f037c18e8ebc8f0b0b1c16f46e39b7a26b415b87ca8cf319e448b82ab135919e615a867883f71d1c71e8f4703f63d82368cbe90f3d1aae24c8efe8d4b421405f8ee684eb12f413a40d187c2034218cc08d063237d22d1c0ad0a99130e8ae8f98893f404c68082c88893052c063444194120ad41c14289888e444a0a5c06702960a2418a901902960b042f243e7824a3f3a182c337088244145ce4289a032052c1448ab1011e11c40a680c10a5a29d41ca42a18a4a3fb2144c2a107ce16e422482890dd20c147474289897a1af460e88450512110c42044498956424468142a1a03216e414c8f6482970fdc0c49019029610d4261849f237a11242b485bd0dd213c4150924a88933ee42d1844914b5127e0a586a515f20fdc0c486e30956127a352c14b0da24062261c6ab07ed052e0a584c30d491dde0178faa8d4b0fdc0c486a482971ddc25e83f7203211ac41e81a703121c7c2e086e909e2034c39e814b0426409c39485b920320fdc25e871f08d60a6457b820d05c51dde1fb81891a0e46545034753a2b634f40a5471f83460fda383c2b70f791b8e7dc8d030b46290a355c1891a0e20e2352cfb7140d19be33792428c5f0fdc3df43ef86060fba1aec815056e27ca121c90d05721e6a0f0c92d048504f647b9010808f3f2402381250096006c1fa80490ba2162c0268405185e1de40f88c93194600742e7839506e632a4603837d06ba31cc09e87eb03c21f02091c06d0245186e1ec8b2a85fb037417e45df814644e22b6c4751b1115ae1308c768a6b4aa454b427f84fe0a42225c14d2062054212ec25b04ba21b21fbc067089602541fb8a9d098747a40c982a922122a6425584498892340a24fcb9f09862d3a1fbc5df1786177c29a849f116a231c47d92af0d82188436883f6893f177c29a844b0bca064c24f856b16462c0c06c856c8ad711ac30d8b4f16a612ac60e856d1f721aec069856b0d4a052c7da8b348c370c0c36889a48bbf1f3422545358896025454e45278552220a0a2c6bd028914368708bf88897179404a89ff10d627442869017089627e426189df0892170437486f10d7a189c2938a0b1b02281c63582ff1ae637ea293c24b16c62cbc3fe9151024a149a225d017012a27fc435850d13a217942358a07093e282c78389df0a6a16844f5844b237914d62868bcb18320bfc37489dd0d4e27ac3f484750e3d149e3178360893f11ac5fd85270fa6128479486e30f910fde18191f71c290e0e1c1850923910e0e423850f12e505161818144860b16f415a8d0685630c0c2644289908a06440c988dc844f209c15b89fe830b281c0c988ee812b005447e8706802b14d438383830562025400a80670b72151414e861a802b0ac4383852b030a019c00a8289096a177c1198784802b1c1c04a85b9030a0ac403380150b320c7c4488f11044e2032158c707030a025400a85990b72489c3558c850b060ac41fb83328563061438386ab190a489c04a801500ce16642dc82278b060c1414e80f70561002607b8008830b14d45e1849f012a00542cc85b90e0e14ac3bb82890b22160c25a88a3053a0c140c282270ea63b9a3c2c1f3042d1dde29a8707012a16e424f846b002a0c7c6208f11101a3c442c1852b0b320a7418288a3044e1d4e07982cc893f127c29a4707812a428a370cb031eaa2c1a337c04f113114d604a87be87ef03dc182c29d0dc106160df85b50dc247d41134095802a14d40c284b122460fb46788f110bae173c187831b0b6612c42cc8c411b963ebc1fb80cf012a052a0c2c535030a0c6c2f2852b0362) (q (ReplayFast.packedGroup 6 0x42841118f0d040a07c2008cf191e161c5c8b880111a7100fe0a98edb00da056478a804f00e63c8405f826b04c23ebc07c80e105ca04d400f8f0b18c60a9401e8a8508ba3c6c17a8f19074e17a201ec2a500da049c094401f9e2a07c40fa820504123c3416e8cc305ae059444e84771135003602780730b22161c03d86a9198a331c4818d47050a09843418409083a3c541728f19074e0cc484c917103e63c2a003c09f0142001c2c3800d1c4a02c46dd801f026a04444818e63009e0c8200fc00d1c4a02cc786801f1e423c7424b839d007a24c4311403d801a389402180b31e1a02c400f8f211e3a001c050816905ae3c541428902801b007c7908f1d092e0e74035800d077e1a2c344868f217a178c01e8169010200fc01a87031dca36ec1b88f0d046a021201ec03d1cc60284489403d9e3a007c7908497073a00f40a0804d1e2e02dc8cc8080816f3c74051837706f6324478d408ba28a13aa026c37f23321b4a021c0b10d51007e8d48043003e3c6420c84271e3e0434753401f803e3c5c0588e2500823c741bf8409170a19cc85e80b68087007c78b8f1d1b76010c78c86a908363c7c46980cd1c49010e20c8427021d007e78e801f07363c641a384270692043c6dd401f803e3c7c1a6808b1b75007e021801f086a001c2c38593009a0d24217404d800e161c2c982850192109c37b40439e2a010c6dd804d01d20d3478f40e9808636ec05a8f0d04460334712806b0812001c050809f022604347318ea7084e06ac78c8faf05ca17a2066c0b11b76010e0458042803f045c6dd400d801a3c741bb82be800f001c6dd801f0087045c78f4007814202c47128007026a050409c80e91cc5001e0588e251e3a001c78b837f003e3c7c24c80b51e1a1b4c301860b070e0f1a003c00706923c62003c0b11c4a007c78f800d1e3a010c78b80f11e3a0e6c0588e25003e3c7c05086dd0d1a1a2c84c90bd06d2398c05b800706621024207890e816f02c40668e24808702c47128f1d06fe010436e868d0d16426433590bd24ba0c1c02180811d4e0f9473181351a89007e78e801f1e3202dc71282eb016a3c341b28f1706fe010479185570cee1a2c85e80cc86cb0d34175c07b00190afe1bd8f1b06fe49ec78b40f186ee0dec93d8f1a819b02841b4892b010102de00680b100f5022e20d810b1d4d01ee4858dba803f003478e834708323c5c791801f1c4a02c40598dbb1b6e3c3415f85570bee03c43038f1b2502135c0338512803f028c0068f23068e3c5c20c8f1d06fe007c78680b51b7601ec05b8f2501164a0478d92e724d902de1cf83c081173c5c78e837f001a331466384e516123c6c1cc83bf092243ca03dc68b217a24d4482401f80f608cc1a580b6801b3c7479084971e420d9478c800d1c4a01ac78e839d003e4684850808b1b7602d41c38f0c803f007c78e839d06ce36ec05a8f0d043e3c2c499868d0d16426460b90bd019a3c6c175837b221a15942088edb205e3a9a066cf1d019a30cc8288ee4819b0ddc1bf80cc86cf007c78e839d01161a341df837706f60dfc78d80cd9a323c5a045c0631e3a028484c81170d52044478f8e63017e3bbc2048b8500e3383c78b401f9e3a0e7479280711e1a02d46dd801f1e360bac1bd83bf17be1a3434583a9182e0d9a00fcf2500e23c3405a8dbb1e3a028404580cd0cea1a24356801f0d5204442048906819b01c478680b51b763c741ce80a30a6e033478b83a90d1a0efc1bb8c908753028484c83a925b210247538111120d022e792806b1e3a46842a88f2280e301ac1e28f1c801b0d9478c8f211e3a02cc786800d1e3601c40458f25078b08942aa91a081173c8478d807101663c3478e808b1e16087c8d083878aae3c8a045cf1b016602c404591551b76330c8d38ee481173c741ce80a30bde17e4826860b240248841e2400d81663c3478e839d001a17bc2fc904d0c16022c1df8de705ca0ddc6d58f24801b02cc7868f1d073a0034496408b9e3a02cc7868de71e4a0e741e2854f0916135c3e3400d81623c741ce868d0d12426404587031b5200343548edb0662102490e408b81663c3478e80a3044a3c94045836f05ca463c245408b81663c3410f8f0b016236ec04583871fd23c5c66190d686cb3c844938365162e3c6a49ac063014224e21b2cf1d073a028449a868d0d16435460b90bd06ca3c3405980b51c4a36ec1bd83691cc624e608b86a91e3e107477743659e3a088c10f8f15127238941b28f1712760d246dd436586ca1b4c22e813511863b6a49dcb9716ad24e678580b11b763c8c50b91551dc924d678e83bf06f63894059892d1e19249e78e8f21073a249c71280b101663c344998dbb1e3a0e743448da9022e1aa476d80fb1e3d24ce4968f1c9263182c496d09f1e45249e790806b1e3a0e748498689077e0ddc1bd89269257244c731492786da3c6a489c135027203a60748eda921f3bbc753490b8d52044420d8fad1cc5241e7778e62920b0da473149039b761aa408881ab1cc523ee6268c4b0bb1216e2cc90e689f713ec27947678ece035442d48f99cbe36640e48e688d073ebc34148f78b1214ac18b84cc847b131c310823c91e3239c7c048e98fea112403048dd9ff2402a274ce391ef237747bf84e9006a0e7404148d99ef22f447b98d5f1c7118f6174837d0aca18f404047d18b3e) (ReplayFast.packedGroup 6 0x136c13584bd0a2a01c42a785451e81004e2da81790e123f5a004c07b00da001c13580251bba00240098e3900e23cfa03dc02503d201b401f86ff0f3a16d42cc8051101a2a344bf81a11f5e3f5c040828e802700240128ddd00da0ebc01f86ff000e09ac25e817722aa1efc71c8f69006a2d5c8a78ce90bde17c47a88f7320ba178411081b300260c241bb88a2801301b40128ddd007e1bfc3ce85b5001232140d48b7b022239f2004c07b004a07a42da803f0b3200240bd81791fae02068f9842306a9002637f806d0f3a0ebc01f8081033e0024546408180da0ebc37f87bf1ed201ec00380251b6e00fc0d090f100aa152c4be8e7d1f021ecc1f48f7d083a02048a9407b80da00fc37f879d0b6a495c1478a8d04c215ac0d085d700aa20f44b58c8b1cf901c635b8b5680db1bfc2cc806d096200fc0ba90b3004a07a48f783431c4101b636d803f807e009488f8fff00da489c25a8071038222b2038c03f223a0c7c913860f012a3ffc3ad880d164a2f0488f8bbd096a160c2c780f700f60cfc0df843324f60edc038407b807e447c343406d8c1e02547ff806d109e00fc23f91e680db183c04a8fff056a21a2021cdcb191900fe30780951ffe19e47ff860f004a0e3c78884b1037e025448087470a8a13b2012c6ff00da01ec18f834d0692010c7ff859903ee02d414c829d004a00fc2eb84a505c22edc447407b808613542eb896b0c1e32fc7c48fff012a134403d869b02a222c203dc4b50966025405180b503e20dbc7c4889101ca0184372879f129901b6021807b00da134489184b5037d01b603d812500da010c30780951ffe0c7c1a681f7016a47fc69f80a50bae0b8c25282371e9a3bc479e81ff1c5502962678cf112a600240e0407b824a01b4021860f012a3ffc1d7807b1f9207dc26884d5197e175c4b5804904aa392c462884f10d203640f6879e80f72ef405180b50a8e392c05888b306920db4718406d8086447418f807b1f91010e0258df30086012c036896f1f9102162b683c3220901b6021806d00f702d4528406d808601b4025880d151a0944528404d8b3e019c0af85bc808701b40258fc9013e203406284cd0bae25ac2e78a8d1fd2235c0e283af0146151c1b881251ffe16640668085069e129419d836d00621084448804300ce22ac02640438e8e01ec0218fa0810b0334036804b1f92027c40680c5099a175c4b58a8d1fd2235c0e283af0146151c1b881251ffe0d2c2288b7b02a202943a3807b010a3e8203dc39103f601ec0b180b6814b102403380a501c6019c26685d702a2322c74684df1cd1038e7c28f931c7a3d847a381f90e9d0336036804b1f92027c4068a8d038a0ebc8a940c580da012c7e4809f101a2a3418d8a751f920284092901f02923fda05bc8330a0a1dd2012c02500561972058c081000d02967978fa109be3e2a042cf3109ba3e32040d25f05a101ee44588e280f32ef40038e31116606bc51a40719c3e2e2a036c12506e200ac0f992bf0ea9013625183048087019c5de87e10a0a1e5201fc4d5099e0c7c0fb809f101900f63cb82a90f8100361cd837f001900be07280e1018a0ffa00fc0bf1c1d004659e8c6e801b39840404007800e00346dd80111d4e041434d8e6280233c8c008800d1b7600bc00f8f1c805f00346dd80071e3e044c3308e62803f4874204815301f60d343258f191e2e3c841d38b85092e4264346909f0cea0efc786855106f23c9403c8f1a802300346dd80070022398c0898f1f0dea0d3478b8edb1cc604dc8b18f2106963c741d38497009a04947124011801a36ec0038660801b018c08881170d52398c78f80bf00f63c840068011083a217407e921d0d4a02b476d86c525023c5c78d845d14e23c72008c00d00c6045c78f807b0222398c35480bf1e32010c76d803f002203941f283fb1e2e0b9c070804f1c4a04e4338837f1e3900460ac8135015a3b6c79080bf1c1e3c5c01d806d01fe09ac14585af0022406c8b6845b1c4a2fe47e2863d06de3c6a008cedb074e3c841fc814d07ca04d40ac8f151e32018c008803d003e00ec0ac80ad00c605dc01785f100ca330c1028d32805f00bc78a85e1060e0ddc1b78bd51e363c3416e91a280230f9478c82e700763c5403186d900221154339867b003e37ec2f085f902ee0c2c03281931dc901b678a8edb074e33146638409082e107c9288010807f010c03181171e3e01ec0888e630d5202fc07e803f1c4a11348b6403f9db60e9c78c8139017e03f4204803e8087018c08b8f1f00f60e9c0888e630d52054c0958e25008604d439c40439e32487420480bf007f383c78b86d90ce642f43698f1c801b018c08b8f1f00f63c840888e630d5202fc2c98587001a389401a804304d60a141308f151c1e3c5c0368f19074e00fc8178eda807f04e408d8f151e4200fc0f9803d9e16318c01e406d817e3314663841d01fa48740528edb027218f478d82f515c23b940f9867d1e15010e0068e2500c6045c78f807b0222398c35480bf229202ac93a885d1db6102478c83a7027200fe0388edb1e2a00d40358f210c7a1b6478d909922e24284785823123f23c92006c5910b0e018c08b8f1f00f6044473186a9017e3314663804f001a05640a98edb007e49d442e8043089a038a021c3a71e3210240368f15009e01cc09a8011030600c417283312132))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5493a8c710ac21e6c3d78807100a1fcc66e435187ca0d445f9872c87cb3ffc198c013066102467ff8013201204941f281c301210f967fd85831c0e315478885ed20cd02460928fff0026402404883c78cce0f166b1838981fe12ba048c1251ffe004c1e2809106a20b24027849e86a3004c07284ae8123173409290090b2e3d7c07f8101003200b405080ad01220474905852d07120d421e2c12500260f1402992b109f10f1609283568787363c08b8e64819b03343d680d90f210f061258ff6877f396c0868e3e876f044c6df43af932203543d743a986ce26421a7c9e700260d3a1d3c34f13cd0e662c08ffa847b064c18182690ca6195430a823c802742040098ffb0b562dba1c8c2a9150d0c860c983208027004c1c88fff12c509ce15a8961123e257428281da83ff43c446a4109a0360d5c2838a751f52133a04fce99021a391a009c01309ae4024084812503863ffc7fd858503fe1cf48d2809e83ff3fec2c0900909ae04940e180130d3644ac05182e10f8e46f4879827303fe1ca404f41ff8026135c2958777023a334c39581ff05f109ce286821c83ff4024527839116d6076e0d7825b0b4e12a40c98bf50d761b0c32c862b0c6209cc0ed810720650426009839120123ffc084852b16e6293c5b58b7109522fd454886b082133fec2c08fff0026135c804872923be3f4c0e18109149a0be45968b61035e111479941098a0a021452381af1b86045c79a409f96e6293c5988b650a0a06bc2228f348027135c8048fff013e175c0e183390026092c410839903fe051c08441ff8496402426b85d703860e6427c81ff18450e6609286af0439004e26b8339013e175c7ff82fb00250ce6051824f1e1d0bee26b8fc9003a066a009c09f0bae3fec2c090d30ace093c0098beb06ad004e26b809f0bae11bc2b3824f1ffe3fec80481c308d6160c1c882fb244e0ce46cd83990326004a19cd2751a3d0bee26b8fff05f5027e26b9009013e471c060cffb0b024adc12290d31ffe402404f80c1003a0ce41cecfc911a9030608e80ad0a86407c00c80c114950e661268d9b1b7e06bc4ca4391a10227aa1c3c21d00962bd21bdcd6316f50da615b876886cf0adc3d74365860645dc1f7434f856e201a19dc1250096193a198c243056a35fa190c18f12b90c2e81f87cf0e150c1e40f880b060b11dc40942f3a1ca050422f82f285ef368c757834909ba3b32055ce65020a04447578dbf01561c62175c3d90dad0b9e21f86b285bb281c0338c1c85af450c5ca42d192d23f22017c02f080d035e3b380d701b21d7a162c5831c0d0afe3109190854f0d7c0a042a590c233c2147c5a108790a1618d87e881932cfc3bb406f819201ba13bc4b913f504e605485d1204e20f4106913702aa44d40d381392455093603186fc846b277430d4203966e1f5209fc44d027d027e04f8942801b010400641fb83f627e20ffc2030acd07ee1548a98814b3ffc052860e83f30c3c63041f187b21e2a0f6c2c511fd06ce2858193099230c413441a98902148c3ed90b8830703646058ce4814b0c5c7fc80a482f70e147214179835e05960e1800682bf46042ad415796aa36ca0a0d0df1fdd04ae4a58094812f148c3e64093a4e60b82041d14d053101be13b80fe80d70adc4e740258a9e05040128a5100d6319c24887cf09461164041809700de038c2a78141004a29440358c6709221f3c25184590106057c037c09500ce453c1b88f791e7e3dfc33a806f073a1a24849881d0452001c7b18ebb0ead020e2a781f5049a0394041809500ce10e41b888d921c613a2041c0e503ea153c0308e7b1cee0e7437f8c85003200b40498fc906e6038c6c98e75006a0dec041406b804a128c22c806b08fe0a72035c025094611646338a510f9e050404b854f01ca0a7416d812b000201ac0ab88b082bf20dc4c3807d1649055e04a8067229e3a7474a8e6d1d0608a48d0412b9bf21de2012c12b004a148c0af817902ca04ac012814122ca148c2cc80ad02ae05740ad87d3000634ec528855f2492447c85c843902f617642d9849d177615ac608835482f7031c14b8a6717e20a9a0bcc12b004a148c0af91ab0b4642d20b2c16508d63fda0b2c141025600948b2852302be05740018c3c82bf46a47ce412b8906009434384850a463e742b380b51671009695d85230abe009459c812a82830c5c7fc8469014a183a09cc8f7142904ae053854c825316643754127932a214c41d819510ed043e84888ed12ee063c4ff40fb91763262078c3430b62140c226918281d328dc1dd8a6481c701847e640cd81ae03544c740c5940e019c5e540b7835e001a052ca5106e2148c675917905ee208a040ce5d1cce07246cb407b94ca29842988a6280e301c403d81a3053a3be203dd0910a7901c622090a480db1e84412403f9d42042c6d64013965211145ae400980da0ebc01f80251ffe16643ce81e9000e1bfc03d800900162cfc5de84dd0102029443480711c66004c018805512fa000406c88c4814b002403680071ffe0ebc0058bbd09ba136c37f802503d216d401f859903a2374c6ef833f00261efc2a5864120c60d5a040c06d0f3a00fc37f8b3f051a3fa2038c06d004a0ebc004800b1ffe001c5de84dd09b609ac25e80711ba6371c6ef833f19aa18dc30686cd0a9501c6004806d000e3ffc1d7800b177a) (ReplayFast.packedGroup 6 0xb140d14023890201dc03f80230126004c204819902e207742929069049e471c0cd83b5003a0e720eed0090b9a070c16d801307ae10245af8101028e396c77d8ee91d4609b4066417180ee01fc01180930e96004c0a38170833314a450c4171800a05c40c787791cde075474c41719cb63bcc3bc8239074101be8b4806f0b29050e6ca8da3028303bc0664077804614b40a0814300ee004c20490091ff6160c70383c480ef004c2049009024a0dc41c380771ff5050e29680130286049410e80b503ee10247fd85ab113e04941c641438a5a01fc0118093002610242438a19000a004c8048ffb0b5605c43fa81430a0218020b8c5ab000a004c204900902e2064c0e18793010105c60098e5b028f10ec21f8b40828710243fa80cd2232064c2d4825b0956307415b86bb0fe6176a0a0c52d151501fe0118ab1000a024c31290090026008c238840910fa01fc06c8b41087e077203fc1a3081201fc72d8e3f081a121c72e4041876619a2011c09301ca008c0098041087e0782011c5972586023c01182c08083024c07284710232189400283990082310c03f411981ca042609288908083165c02080e516f61d546b188f72585024e6b6901280ff064c85f404f824a443c918814c8083004c204900924ea338a010c0ef049a368a002c86b0ee6004c0028021237a1192010c013000a11bc21f84a511c90016002813d10d6231c0099009000a1204020825d004101062d285a910f1008606c8d770d3a18c4134862105520f2c25e857502e20084077886c80430ad406c8d770d3a18c4134861700420462002c1f3000a149c42c400585f607cc00984092012001401a8c690082013c3fe80df0dd9013e020800500fe07cc17d90090026102401a84811ff6160c19c809300aa4a0c0278108812712bc09281f71c363b241be87631da10106002807f2012004c20481f3006a1204020809314ea12bc19c81f681270bec8048013081207cc01a8c690902070c34987fd03463fec2c385832072130a020c00500fe4024009840903e600d402080879ada327a020c48101ce0104257407f83e61204349802b003200b47dd812f06ae010619c8fc8806b03fc4108330800b07cc0098409201223fc002916915aa49d407f810110fa4a444088093234a052401680ad08d604bc098836f0a9200d46f283db07e100d60888e4d1d2e3a2474884291d25001617d81350b9a4024169807f05b63adc0a080051d4606640928da3028e082c0a18eb2800b0b4c80485cd05f60b6c75b800503ea04d44b286af1d5e368c0a382210426090a002c1f51d6e04d40438e1b03323a8c4b28eaf044219fc11f8005008200d43248ec921b606d417b8ed88333386c75b81890d0a223410a414185f6050447f407f91fe0bec03f814183463a8c8de8ed30776211203fc2e105f631a409a81f504920d3c1a88ea30282218c0cc81470422081c70d8eb300fe05bc69a419983ee1a6c6fe8e4501b222f20a0c2e1049209cc17d8013033204940fb869b1c3637f4764873d06060df445c81411681066617d8c6905c20d447518249069e07d47618135028e08441038e1b1d6601fc114816f0bfe17ec314863f0331051e25782fb18d207cc39486cb2036141c0a38ec91c360df42f38ed086a309246b186af041e12bc3948b7a869f00cc7e48da3007200d4751820d1c350cc600c89be85f7004c0778273a01221fa121ce491c3507ce2cb83992586467a0eec0d3241a049469b41db8346391472d80d581de049a009c0132102234204fc2b510850246218856f07dd004e240801280fb0ad43bc4013813e40240098fff00fa02441e3818900c60ea40d782410a71027e7ff834e81233ffc00983a71ffe004c80481dd06ce0774804801301aa14ec03e80911ffe027c34d912b01463c3c13981f30429027e0d790090026035429d81c11ffe024404f81db1b7e04346ce41dd9ffe27aa0edc1170499035680480131ffe024403e809f03b6201c4f38b6701aa064c1df41db9ffe004c0ed879b012240244c881af00fa027c257806307d2070c4798b2f13d22794280824303ba08cc46182e0848740244c886390c221ac450342418a0218ea0edd00900263ffc048807d013e12bc0318241075e03540d788051aca14043c181db165e2022120c3bf0326070c52481af1cca0434720409f95aa49d407f8811005607042b0880a80fb3fec2c1807d1ffe3c44198407d802604f407282fb01223ffc80483510eaa03fc120824300fa201c15c895e80fb434406a807d013e1414582407d81aa000404f807d0a0a2582120cfff20120d443aa80ff002604f40728523048212ba1a8cffb0b02004c09e82fb142a0d44012847286a33fec2c1852b099a0c3c09e82fb2012358400980e51ffe01dc2578101015a04742a58df119160f0c1a8839113cd0d465d581af148901de2958583102208641b8807705c22a34870923a85f70bec162c2c51ff50bee7ff801320120bec33381a31ac614b407f84af0096374410c42fb80260d4417d832181ca012424f42fb9ffe0f94804835100c60fa4190881100260b241fc82730a4a1d2c05a82fa87f318041df43e99322279c486917f13c90f968048fff06a202440098b2f0a5a08748958d6905920f9415b816313f10f963cd88030f5e1fc4404918910090d468048fff0122070c009835122d2)) (q (ReplayFast.packedGroup 6 0x382046c4bb0e5e021e00d86d0810b113c2da8ffa80af021402b826304c2113483f8d7301560382042c05704c60984042846d0a5a48fc0468d0b0062038417a8736810b015c131826107b2023468580e1010e38da02bc05704c2098c81e831b04c2098c02b869301c2024c4ac405784c2023402b805900a620e405585d7089e0544042408d87b214b4046832300aa490a055c3d91f0e175c237883912f2171c33740938bae069c0d8408784c60b648f0901e810b18bc3714081861a41fa03fc07701a216d41f080f7199610b203bc019005601dc6e280e480ef32ec07283150c5e4204371404f84d203643fd4041863e0c3c7d78599068612c413b83de804744441714021987230ec2ec400589020012009c1751b8100160408013009e00bc0a39009081201dc4088021000a030405a8cb1225601fc01180ab090e050c0438731010a06bc5294023a01217340098005009e00bc03b8063024a102440881470102030416d8371196244ac05a81f700fe3f2400e802300660104940811d22ea43c40fa8c8b00023a4c6c58d5e808301dc06080b52389008e23a80410daa008c0498e9b03ea00047498e891d163a0411881b6818301dc0608fc90202007402090528203402403b80c11f92006c0e0801d00260014027802f028e1abc0408409038e04549728100822b01dc06091c482030cdc17c40c1a012004c002804f005e051c040840921e61f1c0e1833705f23e8c79981cf1eb5020604080c100ee04940808b2f0026013c017814720121024408800506721a6c0ed81150bae050428081510c01050603b8081024a040459790be822b01dc19c8fc9003a004c204819a8183004c027802f028e40242048077102203040778ed8818301dc06081018676068a060c013009e00bc0a38077024a00148048b2f132a3c1203fc1f700fd02164fc8b41079602145c68b0f032603641b240858b4a021452a8d7704b603bc0d78818810b2a7c36086211aed01de010802f00ee04041aa835705da141c2574077a0120664009840900ee03040ff8005010a13e2060c38f0182040600984092012040405688d48183004c027802f028e01dc00284092012121c25b80870b9637a2043c2f90a0a1cc2042c02f00261024804875501fe2dec257407780ee02067fd858319d6148c0098409061e25bc0cd4077804200bc1ab8013081204bc53a9009071100be03b8087005d01de017846f20120fcc8d28f8700ee44ac16882e080ef00bc1f991a501ba11bc7c3830d005e11bc7fd82450b56160c2c38077000a004c204900911aa0d540518fd90332061c27c82070182095203bc02f08de01dc6b683ff09962a2a03bc02f010e1ddc01080590902069c0ba817702d600bc2378597034607d40c490090026102443e8135009e00147fd83f30b02167412291a50ffa1ae410780771b061f642a280d305fe10241b98081010a0f547a28def1e26079a042c40905f21cc42058dfb0f2606cc270825b00f502063958dce80ef00bc23781a300b212047fd85810ffa091410781a702ea4024009840910fa013c00286af069243cc03b872b0c0a073c758810d1e6501de027808503f500be03b8081024a012c1b8813d15ea199c01783f30801020603b8357002610248048ffb0b02020409e83c48103199c1fe84cb0d9501de03b840300ee004c204900924ea0e9429d8081024a1a6c8958049014600bc240813d037a04742eb821d03e5020609e80130812402493a8005028202046cd81150326013c3c98eed087e0d7208ac53b201206f2040c04f0026102480489f91bf610fc76b80ef02c61e4203bc04f004205040028013081240240ee80770332120409e831d256202046cd811513f237ec21f8eec822b064c113408188122b5493a856101020c1440f40819dda020421f8115250e0eda03bc0772012066203bc07703bb05040278005002610248048811069207dc240813d067202d40e181dd0416021439581d50c09082e027800513f2064c5c941dd800a050402781dd002507ce0a0804f000a004c0b881dd83ba07ec24a86aa82e305c442241dd838e3a8c2088efc8283004c204804f090d024e0668601035e03bc7578eab1d52384c4698eac809f12942eb81dd14324024009840901262044092806308ce11ac07291ab004200142518475235207dc7e4801d0e0a44f402780e503e6064c10586e50282139a105c797138a10544c641f381ca1fd43728a2f0fce105457d41dd8126004c20486af0142028c2474093a356004c20487d9094501de27c80048047013c4ca807700461e2203fc6af1c09013e63c80cd0c021fd40d78240804335a40104023882a4a9a010c0130812121c0498021024a34dc2388119009e404a010c07f0026008c4fc843f012618940d184712012102443e80051b36265401081998902070a049c013004627e403f84092012024c93a80e50a76199467783211b3605c60b187888127004c01189f9087e10248048093102237ec0a1ce97020a3b5a049c013004627e421f807f000a102480481430592024a0a1c0ff00561d546fd81bd1dd9024e072801313f210fc20490091bf6197c0a1407f812601fc238846d01ca004c011831313f210fc6458d8a81270c4c40b801280ff004c011831313f210fc2048c431bf6121c6b7407783261e244ca84151081008e6b480770046) (q (ReplayFast.packedGroup 6 0x2ee2588102813308dc1298f491e7a3d2c7a98e2b06fa146458e40738962010c6758cb480870c3c37f831f1f5e16cc2cc84b1008609dc01d8bbb03d22c4426584610196030c30940438682002437f85b30b3212c400583470b9200ec5dd81e9061e0c7c7d78b11059e315c46480bb051642140ac80af051a15244b790a480771bfc25885990b66489c8918cf107da0c3c2e78dcb00760d1c1a482cf18ae06ec27d403b80121bfc8918cf10b9e0c3c2cc84b107da3ebc788877f188e002c7fc85b304ee48cc62b8d3f0186033c3c7809900e600ec71d878c8077018472a818f114900267fc84b10b3216cc695803b018209dc9198009188e448c67883ed0efe3c441878d3f0dfe315c7d780c3019e39f404c878f00e6335c06d40098962030491981c51ed6010c00483528183010c1a084b101820d1c675854881830304021831b1efa17241a183410a92009419940c18b9200ec0218ff906da3dcc7bc84ef06860cf469584b10b3216cc8918f6906ae0de402587491f5e2c9a021c03b0b6635344648f79067a12c42798ff906da03041a38349008503067b98ff909624a247b48d3f06f235646238b1c808712c42798d2b0b3217241ab831f0eb2010c1678c56807700ec89780c0807700ec258866324663dac0818009838a37742658f7900123dcc1d888dc80130e6c00484d7252a42640638bdb05063cfc8b88f62818f0c6c69584b10b3216cc58882f11a56032c0618ebf020e39f201dc009018214bc7fc8341067a13bc0038f79061612f41358f7d068e0d2c7b48ddd06de00ec7b9889905d20de42e083090dde19b430485eb206e17e4151855a818312c43318ff9097a16cc7c084f31a9a07141a0833d1bba3de41cf830b1efa0d1c9448f691a7e0dbc01d8d590d023dca058c303032608f42b88573098e40541f740ab8a5623dc0c5408d8a02138202dc3e30b32205402d408781b23502042d16f01c9004600884ff040613f45de408180c2002c4744057a55a049403f82e3049207dc7e4801d009202042eb852d02a20fdc09283731c62015a040c12504360b8c124862c80ff11fc2e28c47000a339c2c1807f05c6070c1248007010a220c1b88fc91e22012404081cb1d42041472a408599ce17142d6838500fe311c23f808511ea11fc6238ce70b8a16b403f8385010a070c00381d11b4215146ef80870aa2375a043cb6d01de297a042c1c3000e136c2a28714810323fc47684fd11e901fe67385c50b5a0e1475f82e3049201fc7e48049020a39f203fcce70b8a16b41c2875680f3023c39e40778a022a7a039ca07139e1e9c4f789ad1c52245a035c30b0b8100c606c8b40805300a43a0402f88b20012014c2a90e49009e00b802704f2244428180f101ea177c2464027802e00bc0188027029600a418d8fd504961d1c2a2829911e1009e018847f00520c6c22683d9004e469411340278a8a00c401780290636009c36f80170b360ff4035829911ce3e043a386f307ed01ae018802f002e3f52018c02f1382005c063402f889a005c0178294805300a400b829513ba35cc0184029889a4204014801705324ab41ab4031818e0582014c01700e60a5400b813f21da175c36f907f1ae601ac5a4821b08fa01cc22683a500620db489e836f0bce00a42154031969218bc018407380d641fc22682490d360d5a035d0ed0bae35cc36f907f002e113410e873b09b202840d590810532336a02bc06b0fd900c614b80788053028c3304027889a005c36f85d121da438c00182cb210243142c083d90b1a16248749021084a0bac2a683490f921fba00bc3d90b6a015c04980170dbe1134013830d005216248748373000616d4018842d085e0ecc0ae80d10ccd00c602c85b501ee030413d87f68053005c2cd80570126009c2da83d90e45009e876907f1ae6174402a8be30c3a11341ec906103c9005e04980570b6a0f642cd80170062009c039802907ea1652018c01700ee35cc18683d90f0e01fc06e80ab010a16d42cd803101022fb40bf829d0b9e42540f440818156021402b85b5237202ac042805701f216d416691da80ef01fc22683d901020ffc7c38076810301fc36f85b507b2166c2eb85d1010d01fe22686df0126015c2da83d90b362564040907f22ce46942eb85d1063a01fc0d88e35011902ae22686df0126015c2da83d90b36005c0558be30162256404091a50bae0232058c3d90b6a02ac00b809300ae2f8c014861d03e2060422680b1052210bc3c082c7067e03468de848c8163166c05585b50dbe015c3c783d9002e024c5f180290c3a07c45f48b63030211bc04280f9205e475c33080b1067e02ba058c6df07ee02c2055c44d0dbe015c2da83d90b9e16242e881b121d20ffc7c390e300ee000c06e8f29058e1ec48b986610181005e22686df00ae16d41ec859b03ca0d0c13c80f7002e162487491651142000c05589490cc1005e22683d903ca03dc36f80570b6a166c5898b1901a2005c0f882b31f0e175c0434017889a0f640f280f901ee09e400b80a701c246bc24640d192b241fc2eb831d036200c2058c545177a1d1c0588bab09da0cbc14e40c181560bbc88a4087810e19ba055c1e9176e000a049c05701262f8c1ec81290b6a166c4be831b1ae602ac37c823504fd02ae18d8d7312fa1b7c02b809317c612d4295866e812717444b5407780ee) (ReplayFast.packedGroup 6 0x358c3578b7b15ee03f402d80610179028601085d50b32165c2cd8cb7195e239c22d83411196426a014c01f0b2e00842ea85990b36068c12a901d1f3e0c9c70088cb08b632ba00fc597004217542cc859b0142028c05a80b3064e03c412782490052007c45d8bd300ba04447778c2c803f165c2ea85990ba60fdc1ca84410baa174c5fb8d710222042c47d801f18d903d6005829881e302d405080210b2e0a74716811100563bbc96440ed8b32165c54d89ad0326224a06fc2df02ba037c692406d8b32165c03640e18b32165c58a40df8b32165c39040298b3230047de81a28043008406780288173166402e8bcd17a61d44771405d8b32166c088810b184a0dec629402b80ba3172010c0b9004209f401580db98da017e2ea85d3021604145fb912b11f500ae05c802104fa16642cb800b00561f940d188bb18a6042c0828bd3225630b2015c597017216640058a0905522002010c029017200ac2ea85990af6165c2cd85d31a52002c06887e50492282443283432242036401080e520361e1402f822f0232190a068c5990b2e068c07d40bd82162f2205cc0d101722d7c2cb8299017a036a068c0290af60344658911a81a3034405685970532036e5f085d50ba60444085802103563172068c02b049230242cb829917c20b7c37d92cc814b17542cc85970b36174c07280a4819f15ec88d40b98b321f940d18597017234a464c8067117502e62cb8298805700ac06787e50ba600a42bd8a930172446a067c597052e16640d1810f193100ae0158081a0d6095a02dc5990b2e166c6368081184900ae01587e5206a487c96a8599034617542cb805a805700a42cc859700e22a4c6a581f509ae10242cb859b06860a7471692d71a3a345c1cd874f02160cd468a8c5d0ce603dc85e8a750e8a4b22014c0290b32165c473802b005201da053c5990b2e230203bc5970a8a1d1c6bd405d82162f82015c59b0052166403385451af61ecc015914f196e017403b844900d61ba435e86cf0d22029c503819303d9029e25481df0baa174c298852118d6282c591835905fe06541c98205130901de5d785311765017603385451af6166402e8077174d0176033914f196e077c2cd85451af61ecc2ea85d3089201ac37486bd0d9e061463592af0f8a0bfc58d835902620e4a015c0290b36019c2a28d7b0f6608cc679802b1772166402e80778efa2ea202ec59b0f66019c224806b0dd21bbc35e85eb255e2c6c03b805d02be282a03bc0670a2e112403586e90d7a13140c48c6b05fe1b3c42f897b056a280202ecf7b056e486a015c599005614c45d98a0b089201ac37486bd00ee23fa015c599175e2e1c1e68a070b3e019c22484a900d61b9c2ed82651f7100a637f80290056017496a8889014e34c202ec59b005202d433087e50baa16642cb81a300ba0d34092919d04a21c7c45d8151196e0204616405d805600a405a805c810722ec616402b805217542cc85970b36174c015910f024a008444880811a5100ae3f280cf208200ac2bb857f0b2e020a067c59701f20a6469940a591d20082014c0290149029e1da8e00814b165c3f285d50b32068c02dd01d1c5a0a7413a810b022e059c62e8d21108a106c25040298b2e16643f281a30056153c2bb857f00b602945de88bb17a6323c64c82db0522327408b822d195e106c20e8cb3194a00a426e8d66814b1f94015805b0b32068c0058cb70fca1664087405b8b2e16640d1829917c2326400388bb0392052c7d8402b80b61b6c2cd81c3037e006c01580e7014a2f8413e8ee317990296053800b0149029e3f285990b2e22ec0888c2c814b34a413e863480b71c9c0df405189ae05e2027c1af1cd100967ff8025090e148c5289023014a013c09e805100b62bdc1e7405180a2033c67381a90d0d01468118523019e339c0d481c3004a001402884d5069a029c24981e0814f408c8cf405ba0463fda028cfff019e339c0d4813d20461d54053897f216a0ed42e881c3000a016c2e1919f00a2001a067d0230a46033c4b8895318c2447c18f81a0819f148c0688c610962033a068ca512046485c85a40cf8b5612041a384f6819701ac38d40c78e0e266a061c47705cd01468a981af1235013e21c80b317d6135201ec59304b21c4420240098962198c004803d1fee013c2c982610f0e0682027d2530bae12c492c831b1ff2146c1ee823b01be219a01ec0090962198c01e82a90b7e01ac374865103121a5c0278573215e1fea004c03d00d61ba425882a90d2e138c94482ff0616002439a8f550e65002600585b30a560a940f184b103f2031c27180090b32372c5468fcb0502002c31a403d8186138c7fc803d121212c492c8a0b24a6175c185812b00d61bc431388672086032c22a89f8807b12c406192591416138c0958ff924a6175c185806b0de2189c433904300a211544fc80cb0572147c01e40cba2023602061c5e500d61ba434b852b13d636144ef8feb1ea901ae03580c3002e1792063c19f064a0252020c04118c1030e061800b0b82030400585c1086a46f422382ad0ffd01ae005806a8187002c14485c08183111c54140298052468205dc029117d026601480ec80e700a48394043805240b201dd2c71a41002601d84b100864a247f484cd188e33ac004800b1ff201cc0dd81c501760db4277871301320b7c143914b0c25)))) (q (q (ReplayFast.packedGroup 6 0xa40108c670067459428e4021a37a11ac0198211029a0ef408d873d1036083c125802f005210d422884550fd60fdc5da8e0f00f21a8401087dc80f321944408df7110d00860c483f7176a300c0c9802080ef114c0024071999a07640ea89671b1901be6c0851119920eac1128042801f003c037406d801e1e3a030c00f19f9017e00792c280bb003c2ca405b8b521b2202cd07914910156896846280a7179429688a9062a11b41f3813280970aa46fd403ba10e210201bc0d907723502019c00f0bb100ae15a891c8053003c235852d00f24b0c0478e370a82409c0d39242803f0f2c15f8d76803700747f240198a46183c7fc83170622212c2f940138a5600463ef8004801f003c2cc85d30022012c0d1874302ee0862008c011001e00642ea85990b2e174c009834d0ace049410e8395014e22ec60280e08027004c0898011001e00642cc85970ba632bc45d81250439004e00785d50b3604642e980190026087400885990b2e020a008c59b0022007c6454011802217542e9801f003623ec2cb80f4803f166c00785d50211004e092800e8023003c00c8cf9002634a4008834b211634742ab8d29003233e400785990af615dc2cb88e711fe13dc0ea81c5193100466908d29001e00642cc85970b3615f4199803b250602fc0f2908b0021004e694801919f234740098491001e16642cb855724b60d2c1a68d171a2a05f400381c5193213040338bb08037166c072400f801e004e00c908a801f004c00c801f09ae003c014801b17ba337c660864720ba17bc00c85990b36469c0328c95006600dc6b180e71869006e014800f003e135c00980190b32174c02d81a31ac607d4837801b02d600ac02a8cd104424a8c86d905d0c9217bc11f82d300a5015600c85d30b32068c837816b003607d46b188ff09ae17542cd855700aa0b4c02c8065006e039c47d40598bde17dc82e864d254608fc10f8cbc80ab165c2e980190b32068c837816b0036358c26b80530bde4174951829d000d014e2cd8065006e039c964402b8052017447f4029802600ac02a802880570064009802a801f004c00c800f00a600ae660802b1a19014e007801300a601560ec81cd19b1014e007801300532f5c0158bf6801f003c8aa81770e86016402a80330b32068c0fa801311fe00a402e805319a2306c110806502ae17dc3268d1a80a7155c6a190d70be242f42758c20805300646828bdd181a33fc04590d6801f007c26b8013003216642bd85770b2e166c2e9802911fe016c6828bdd192a330401c816d09ee003c68681f5043a033c50b809d067a17bc28484c120ba21944678cff036a014c1a3809b065234241bb84371935016e009802911fe016c02ecbef0aae2fda02dc013005223fc02d8cd10aae336202dc01f002600a447f805b0072135c35192a480b732ac2ab8cb6805300a402d8bd3039a323a02dc1d31dd500a600c8bdd192a0724660400f803e135c00980190af615dc27984f709f223fc014805b0aae2fbc6688cab001e4a9202dc5970b3223fc03880190baa174c64a88bb0e3e14247ef838b00b60d1c68440298b32017a00fc0130b32165c4738bf719b2165c2cc88e71ace006468681cd11fe15542a28d7a802700642cc85970ba606b400988e717da2fdc6868d67003e00a465b821703a622ec4268849108e15543e84029803216642e981750051007e2cc81f50346007a009c05d002601842cc81a300bf043c65b401380be01742cc84ef17ee359c6bd855511fe074c65b806d0026350c03b8c2080c301745fb805d00c2353a03bc37f0175018602f805d09ae00642e98d6706a601b410e8cb7254200e48e98d5d151e480202fc05d0032343202ec05d0b2e006414c91110539017600c8cf909ae017402f85530aae35ac2778d4906a60184036c0591c4501860ec80190b32165c2e98cab00721d346aa92a11836087410083831175017e02e81d911fd01765f78557003217542cc85d311fe07545e981751c46004c0d18059072a2f148378be7250a0dfc00580e080b716642cb859b11ce23ac45e8343119900ae00c81d1039e2f72014d06f0345008646283031165007e67981fd196d0066604801f0032019c69440198052007c2cb82990016036c01085d50ba603f4777801911f63f940888bf68053166c00f8597004217542e9808100520a64005802b01ca23ec06d815302b632246ba813709420c1a015c5970532002c2ea859b005645bc0a980da8057165c14c800b01e6036a014cd2905be002c0ae80a518ce037a00fc0290b2e17542cc859b003e1f940d180d1117600ac5e9835b023222440308c2c8057165c14c85d50b36044402e8c2d02a603cc042401f8052016c040801f04aa017c02b82df02b200aa02fc5990b2e166c50488e7010217542bf829905b6017c94e806d023202e415480ec80db16642cb859b10ca282406c80210baa30940868ee318920d6c7e481f71122116c0718319187e31141bf80e080bf165c14c85990b36219450480d90baa054c079916f100203940368c2902422a5202dc5970baa166c2e98d2900be0a64636815301e645bc072806111f500a62cb801f0b3200a445d87e5015e016c473807680b7007c01085d50b2e166c1a0909b1196215a014c597004217542cd832700521f942cb801f004217542cc85790b36174c05780a10a6a) (q (ReplayFast.packedGroup 6 0x17142e885cf00320394002858919ce0d3409284cd072a30ac001910b12d241543c480468007000c170801b06e500f62e88019021200242e88ce700ee21f41de800508b2121c00c82c3020a091c80d803d000640c4034403d8ba2470c1b980ad075a04ec89b40198032002201bc5a901de096c938865b057609c2019c7cb18c9002e623800980160aa4004402987a6030a013c0271edd007608e86c5005a007429f40279eee117476f401988ae001200bc8730a022922009cce7002500560d188f902e236340e88e4e80130024556400b941a002600b800b002a006400480930bc900560058017203229dc00a870f012d00561de80190016005c80c8015006601ac37481fb08de1a9c0338029029e17940ce9029004e104c1e9828f08ee0cac02a835900ea037426187a505f900a61de80190016005c019806b0dd207ec353811b2282014c013c1fb00860aa415a8a89012601344974019802e29dc019800b00ce22542dc831b00a602540c480190bca11fc01380490b6e032c374865100520adc418882d008a20d2014c02308de00f437f84d304be1ef402e40198016005c92a84e30b7229dc14c82bc802f00cc00b8b41001600642f2852b00ce00a418585c10dd21a5c0308feb07d500a600c800b0082430c2f240178052002c0198a77008200642f280170a5633c40c4847f006e46fc59e808716a500de295806721863fe4630830b05fe170437486570d2e1b841dd8381077900a60058033008200642f2806713f2277c22185c10dd21a5c29590c318c242dc4f5401780ce43742de86e90d2e2d3c00b83bc803300648a98019006e002c81485ba803300dc0208a770016225400c847f20522ff402289a88033440c00c804b130200a44c2404b8536440c01482ab1555006600c82a10e1900de020803314ee002c44a803708fe454c5bf8067130224dc4a784ad01961b9c32c86e90d9e0ef4607829f04de248a01bc06701961ba404a818900920aa454c91e3088600da024c06701961bbc2f589f91416281c0258049139501861e683bc809320a40748e0a808b20a406340298052225a020d0190066011453b800b0092179403586ef0dd2019c2959029004602540c481fb00c200240368a0b00e61c7402040738bd61eac288406d806e478a030c06b0dd207ec8f18037008701ac37785eb00ce282c503804300974604288404980660a22022c53314ed010e91489d08067179480c802114ed00a6298850e802f14ac8618c6106164562005c00b200d005604a87650029002e224800b00d61ba435e8033002e18bc0c48c1d1a260b7200bc44900d61ba435e800b008600a42378061002e0b7427880d30096084c0a84017802e164c0c4858b0b0a00cc036844900160ef402285b9009242b41af829d1ee5018600b858b0e52010a025c01700860f64237844900d61ba435386bd00160ef41e48c1d09920b7417f84f1055e034c628804915922b6c23b8054802f1124025806b0dd21af40058043006601cc3178017193e0bfc63590ac802f012c0308017032641ea00bc0430052005c01980730c5e01e406e8e0f00d61ba43538045140e1afc4fc8c37077901e60308043006601cc317804b00d61ba435e800b1d7a0bfc635882f140d01ce0c48061801601ac37486bd09920bfc0218c1d00960b742788fdb0f45012e03586e90d7a002c021803307ee062426482ff00963af416e80d309e1012e005806b0dd21af401983f7031230744d44045808a012c0a54045806642aa021c4490066478c030804323ca0112021c06b0dd21af400584310ad2010a030d1e300d61ba434b86bd0016012c048830308620ac42b482670189012e01983f70066002c03586e90d7a062460e8b1e809300cc1fb4045a3c6002c0198f071565010e03586e900160c0c0a280c4806700cc224806b0dd200a402182a900a61b3c35e800b1506030406c83b9034a2a9a021c033089201ac374800b008613c40c987728087014c6454033889201ac37486bd05ba06243678a07005212ac0058c6b05fe217c80b4029a146052c03586e90d7a002c0149091183900a60149133140d00a6851814b00d61ba415a86bd21220b72011c0230b9e00a410e81250046173c014821722a207d4169836103d20cb411090d905c2177408f80428053008c014824b004600840478125040a0d14092803305aa0114867902f048e0414161404588f205bc1de81ef00d2329c0968fdf06e60e5c1ba836308f60b9424b80450456048c54c40298ba2173c92190270299008e01183710ba20b84092844a804707a4169802303d6000c01485d1041a04e40a6402983ea0d841118029194e0dd41cb83b100e6155423d40298ba2014c047900118b1008e2e885cf004207d4169844b05b6259c3a9808f04120d8419690c1068a17742fe84790046153c2b1807307460daa011c1730b1615247f18397076a28440258be480430084814846b142a11fc295802f004633c404a86330155008e0108bfb050a11ac50a8af7024a083403c402188d60084092881b0e7a12940248644804300841708c6708d600bc03c80611e560b8c5fd89250052020401782e3068213d40118298805346bc633802105c200a423587f901060ecc1a9812f2411020e010892505c22fec7f98021005e3f52040cff3053101e617182e106c217742fe8c668043) (ReplayFast.packedGroup 6 0x2c00c80070526011c4538009008e096c0098019001e002c00b8b41006e1f8c1de80771c0e1fc425382f28027002c00c879906ee005c00c8003001e11cc50a400f80120114007800b0032005c5a080070526011c00f802100260adc3d6825b077a0bcc2558e188043002c00c80230ff5007e00580191689003e0058019160600240078077001600645984013801600649558046801f002c00c8b450016006400b8b410776003c2858047032610240098f0100320dec0828e9480270024007850b008e064c00382931e02358c07f8ed4801f002c00c88c68017011c06c8009008e001421a82b70016003c295801f004e008c1de83cd0042400c34c86950d3a1a5c30f85eb0c621ad400980110066360423b803500ee2dba01ac0090a56153c00382930a0a007403d8510806714ac2a780330012001c149804714ae2e54819835f03123c4416b90ea806700240038293003a455c52c40138012001421a90030d3a18c434a83cd0a56001c1498033145a004c00e8b0e806700241e680470e021a5434e86970c621ad403b80090d3e14ac2a780070526001421a801100660074515847701d2126a019cb6f1fde28c2008c009000e0a4c0084027801214ac0038293000a009c03b87df0012001c14980470f6e2dbc12d802d1aed009e0048007003203941c7854f0526135c28281c1009e1ee429885451d3d007e0048047003e00cc0138035077a004c3b88701079a1dbc46d8694806b0024295804700460ef438083cd00261a5434e8035115d00ce004852b000a10d40198021077a0f3480180130d2a1a7446f80358c620072019c041000d009e00f83bb077a14ac0238701079a1a6434a869d0c3218c4819801d0312135447e82ff070223ba00fc009000e0a4c02387610042008c1de801310ea21bc43d87010fae21e2007c0090016011c0038293000a10d403090af001e00840118027006620fc0048023008e001421a90af11da01dc34e86312066007c1dd88b4803f0084023904f003e12ac47040338012002c00780210046011c002843500c242bc01386970d6a23b434c85eb056a00cc004807700c2001c149887f0012011c0028435215e1a743189033097e007c4684033801201dc0038293000a011c21a801905a63a542ac855d24ea406c1bd82251daa141c780880f1f06065c0c6806f24f20c0404c886e804f002434c8615000a011c21a8033004e00d403b8b6b005b002434e8631008e09a430b86950cb2001421a802c806b0024003829314b9009e00480070526011c12d8a5c801f00240238005086a018485786990c2a0adc0038293001e096c3b080330f69003e0048047000a10d403090af0d3a18c430b86950cb209a403b8009000e00640728047056e001400182930b86009c01a87610eda007c07784bf094e003c72340358012001c1498047000a10d463287b5005b03bc8c5805a804f002402382b7000a10d43b48c651009007602390332106422200bc02f0011002e00480770012011c15a80070526002c6bb86950d3a196430b8631124600240238005086a096c077805b2066462c428400b92c6011a003c00919ce002c00b8019000e180406b80510199001e00480350812005c00c80e50016011c01380390076001c37f807f1cfa461c26e84db1ce639fc97283b5005a032407f8e55003a0354721403999ce0022013c009004e339c01f40278012005c00c80e5007239cc002802f006a102407584111cf643cc0dc834d0d5e015c01381711ca900fe00b801901ca00d4204817a8077002c0e14039801200140058017003203941a58d9319ce39f40e88164806b002400c8039008a22dc67380348073011c06c8047056e0024005807716de00e400b801901ca00ec4048025100a140473e403b801201dc00b800b16de006401c80e50a0a39f201cc009002e011c03b8368806f0adc0234035801600645b78051147100ae1548046804f002470185c4802f002401b80350d26311c03b802f00560b7c1718017026a00641698b5f21e2095496a80b302920ef480d8043105612241b78665037e209c01380070e7e00fc0e4803900ca17d42f18168806f01fc004403580120b7c67390e080570b7c1718017004600ac0aa825518f60222015c2e300463fc400bc00900ee339c02485c5006a11fc2ce802b001211fc6238025008e070c0d1803716de005c05b809e802f016400b8ef8806f002462381c3000e11fc01281a3008e006401b81271df200ec06c8e552036141c77b82b50606248201dca3d10e228ec26e84db011900de0d18047003200dc077803b1d4100ae023802b00960ad44a3402b8056011a025c047003200dc4a240478096011c4e8404b80120134025802513fd012e0048a07009600bc4fc8005086a282c1dd90ef0779013600c89df0012012c01789f9000a10d482b86950d3e0134029cfef077901360048ce71335012e02289ea808f011c0118049122a011c0118919008e189401190bf0012012c0238625004611c402282ab0346215467381910a1621f44c480ef1d49012e0238023008a268c155890c8093002400190d28047008c02f4047801200bc4fc81630f51011603b8008808700648af4031806227e2020c009000a170c83b876a807b018c1e8807103ae394a00dc0191915000e00c803d01ca000c64582468007002401e80a90b02))) (q (ReplayFast.packedGroup 4 0xf02009c013002a005e001800b1fa2011a00ac009003200bc00180e5001e011c012824b00fa0052009c01900060394007801b1999004600183d7008d000e004802f00120044011800321a6002c48a40118012005c02380d90022003c058801308fe009485f40178032004c23f875d008d004e004800b000e0a4c53280130d3a18c434a8011001e002c023801904b6005c5a08031047a00745c740178012004c34e86310d2a1a7c0058019003e005c00ec00b008e036481982a90312245429588fd077a0f3400e8aa0803f002400780470026096c008800b0042036411e802d003d008600480130d2a1a7c0058019002f01dc0298b2c8027004c00b401f80ee2da200bc0090016001c14980470032290406c8c1300ee2932009c00900220ef403b80190016004c5a08b610062304a009c00b008e00643808b4d054e2cb2008c0090032002c02380111602036400b8c130025005e00480470016001c1498a3304b6006458080d9001e00b4009c0771609004623f90a7008d003e023800b11fe0aa423f91268017002400f80030026003c42d800b0032005c5a080470056221453c8a7f056a0eec494852b077a004403b80290d8e2dba00fc0090016006400b8b41000a001c0018013001e216c1498a29077610d41de8077147e43bc51c40138012) (q (ReplayFast.packedGroup 2 0x2c02382b70ef611fc3dd4001802a0024002800f0696001c1498883024a01dc00c800301ca002c6458017000200943a5847f021e068c71f8e591cae427400640138032000c3e18046801f00640018047002600543e1804701b20b840038019000603940078967007a0f440388d90802b000c0058bfd0006) (ReplayFast.packedGroup 1 0x14ee004c0048017000e011c0018001000a10d40c140078012009423f80108007002400382930006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36413 : (runProg 6 (evenMask 217) (s36413,get4 s36413 0) p36413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h16 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5021 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R (R Z5408 u90 90) u117 117),Z1088,Z1088⟩,⟨Z2185,Z6036,Z2185,Z2185⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z5102 u84 84) u93 93),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1377,(R Z5548 u93 93),Z1377,Z1377⟩,⟨(R (R Z2427 u15 15) u63 63),Z6268,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3665,Z7141,Z3665,Z3665⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1720,Z5714,Z1720,Z1720⟩,⟨Z2670,Z6508,Z2670,Z2670⟩,⟨Z4084,(R (R Z7559 u104 104) u116 116),Z4084,Z4084⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5829 u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6715,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4927,(R (R Z7768 u28 28) u116 116),Z4927,Z4927⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5043 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z5434,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,(R Z6094 u116 116),Z2226,Z2226⟩,⟨Z3472,Z6928,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z320 71),(R Z5121 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1450 30),(R Z5578 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6370,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3719,(R Z7205 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z609,Z5216,Z609,Z609⟩,⟨Z1755,Z5750,Z1755,Z1755⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6554 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4280 u90 90),(R Z7594 u28 28),(R Z4280 u90 90),(R Z4280 u90 90)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5330 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5850,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z6754 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4947 u90 90),(R (R Z7848 u104 104) u116 116),(R Z4947 u90 90),(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5063 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u8 8),Z5470,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u12 Z2252 12),Z6144,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3519,Z7040,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5153 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1577 u15 15) u63 63),Z5619,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2576,Z6406,Z2576,Z2576⟩,⟨Z3782,(R Z7256 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u16 Z663 16),Z5245,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u100 Z1797 100),(R (R Z5773 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2857,Z6620,Z2857,Z2857⟩,⟨(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7651 u28 28),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨(R Z967 u84 84),(R Z5350 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2053 u8 8) u36 36),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6815,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5081 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5502 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6200,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,Z7096,Z3610,Z3610⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5174 u84 84) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5637 u63 63) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2634,Z6452,Z2634,Z2634⟩,⟨Z3835,(R Z7358 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z5282,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1885,Z5799,Z1885,Z1885⟩,⟨(R (R Z2926 u116 116) u128 128),Z6672,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4906 u84 84),(R Z7732 u116 116),(R Z4906 u84 84),(R Z4906 u84 84)⟩⟩,⟨⟨Z1032,(R (R Z5382 u90 90) u109 109),Z1032,Z1032⟩,⟨(R u121 Z2125 121),(R Z5990 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,(R Z6861 u116 116),Z3320,Z3320⟩,(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5026,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R Z5415 u90 90),Z1108,Z1108⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3385,(R Z6896 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z288,(R (R (R Z5107 u84 84) u93 93) u109 109),Z288,Z288⟩,⟨Z1387,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1387,Z1387⟩,⟨(R Z2449 u109 109),(R Z6286 u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3689,Z7148,Z3689,Z3689⟩⟩,⟨⟨(R u12 Z550 12),(R Z5197 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1735 u36 36),(R Z5725 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2677,Z6518,Z2677,Z2677⟩,⟨(R Z4139 u84 84),(R Z7566 u116 116),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨Z864,(R (R Z5313 u90 90) u93 93),Z864,Z864⟩,⟨Z1968,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2958 121),Z6731,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4931,Z7822,Z4931,Z4931⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5047 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z5454,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z327 71),(R Z5125 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5584 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7219,Z3737,Z3737⟩⟩,⟨⟨(R Z623 u15 15),(R Z5225 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1763,Z5755,Z1763,Z1763⟩,⟨(R u126 Z2815 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4319,Z7615,Z4319,Z4319⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1996 7),Z5854,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6793,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5068 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1222,Z5475,Z1222,Z1222⟩,⟨(R u12 Z2261 12),Z6154,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3547,Z7054,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5157 u84 84) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5624 u63 63) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6416,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3789,Z7268,Z3789,Z3789⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5263,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1848 100),Z5780,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6634 u104 104),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4548,(R Z7689 u28 28),Z4548,Z4548⟩⟩,⟨⟨Z973,(R Z5366 u90 90),Z973,Z973⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z6825,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z5086 u84 84) u90 90),Z194,Z194⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5511 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2388 126),Z6220,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3633,(R Z7105 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5180 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R (R Z5642 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6468,Z2655,Z2655⟩,⟨Z3859,Z7497,Z3859,Z3859⟩⟩,⟨⟨(R u16 (R (R Z782 u8 8) u15 15) 16),(R Z5289 u109 109),(R u16 (R (R Z782 u8 8) u15 15) 16),(R u16 (R (R Z782 u8 8) u15 15) 16)⟩,⟨Z1895,Z5804,Z1895,Z1895⟩,⟨(R u57 Z2939 57),(R (R Z6684 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4912 u84 84),(R (R Z7746 u28 28) u116 116),(R Z4912 u84 84),(R Z4912 u84 84)⟩⟩,⟨⟨Z1047,(R Z5387 u90 90),Z1047,Z1047⟩,⟨Z2151,Z6000,Z2151,Z2151⟩,⟨Z3328,Z6878,Z3328,Z3328⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5033 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,(R Z5420 u93 93),Z1118,Z1118⟩,⟨Z2207,(R Z6062 u28 28),Z2207,Z2207⟩,⟨Z3425,Z6900,Z3425,Z3425⟩⟩,⟨⟨Z294,(R (R Z5112 u84 84) u93 93),Z294,Z294⟩,⟨Z1393,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1393,Z1393⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,⟨Z3694,Z7159,Z3694,Z3694⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z5202 u90 90),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1744,Z5738,Z1744,Z1744⟩,⟨(R Z2689 u36 36),Z6532,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨(R Z4200 u93 93),(R Z7586 u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z877,(R Z5318 u90 90),Z877,Z877⟩,⟨(R Z1974 u104 104),Z5841,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2962 121),Z6737,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4937 u90 90),Z7831,(R Z4937 u90 90),(R Z4937 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z5459,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨Z3501,(R Z6993 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5144 u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5601,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2535 121),Z6388,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z7224,Z3756,Z3756⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5231 u93 93) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5760 u63 63) u127 127),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2826,Z6576,Z2826,Z2826⟩,⟨(R Z4380 u93 93),(R Z7626 u104 104),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩,⟨⟨Z935,(R Z5341 u90 90),Z935,Z935⟩,⟨(R u71 Z2019 71),Z5860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z6802,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5483 u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u100 Z2273 100),Z6172,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3564,Z7083,Z3564,Z3564⟩⟩,⟨⟨Z436,(R (R (R Z5164 u63 63) u84 84) u127 127),Z436,Z436⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5628 u109 109) u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2610 u116 116),(R Z6430 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3805,Z7279,Z3805,Z3805⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5268,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5786,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2884,(R Z6648 u116 116),Z2884,Z2884⟩,⟨(R Z4640 u109 109),(R (R Z7695 u28 28) u116 116),(R Z4640 u109 109),(R Z4640 u109 109)⟩⟩,⟨⟨Z980,(R (R (R Z5372 u63 63) u90 90) u127 127),Z980,Z980⟩,⟨(R u57 Z2093 57),Z5968,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3198 126),(R Z6837 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4982⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5092 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5517 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2394 126),Z6232,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R Z7126 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5184 u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u65 Z1694 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6484,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3863,(R Z7512 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z821 1),Z5296,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6694 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4917 u84 84) u117 117),(R Z7755 u28 28),(R (R Z4917 u84 84) u117 117),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6012 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,(R Z6883 u116 116),Z3352,Z3352⟩,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5038 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),(R Z5426 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2220,Z6080,Z2220,Z2220⟩,⟨Z3441,(R Z6912 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z298,(R Z5117 u84 84),Z298,Z298⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u16 Z2472 16),(R Z6362 u28 28),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3712,(R Z7168 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u100 Z1751 100),Z5745,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2735,(R Z6544 u28 28),Z2735,Z2735⟩,⟨Z4248,(R Z7590 u28 28),Z4248,Z4248⟩⟩,⟨⟨Z885,(R Z5324 u90 90),Z885,Z885⟩,⟨(R u7 Z1981 7),Z5845,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6746 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4942 u90 90),(R Z7842 u116 116),(R Z4942 u90 90),(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5057 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1195,Z5464,Z1195,Z1195⟩,⟨Z2245,(R Z6130 u28 28),Z2245,Z2245⟩,⟨Z3508,(R (R Z6999 u28 28) u116 116),Z3508,Z3508⟩⟩,⟨⟨Z387,(R (R Z5149 u84 84) u109 109),Z387,Z387⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5612,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2548 121),(R Z6396 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,Z7245,Z3763,Z3763⟩⟩,⟨⟨(R u16 Z654 16),Z5237,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u100 Z1792 100),Z5769,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2837,Z6592,Z2837,Z2837⟩,⟨(R Z4396 u93 93),Z7631,(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨(R Z943 u3 3),(R Z5346 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z2024 u104 104),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3071,Z6807,Z3071,Z3071⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5077 u84 84) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z5490 u117 117),Z1235,Z1235⟩,⟨(R u100 Z2285 100),Z6188,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3572,(R Z7090 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5170 u84 84) u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u30 (R u16 Z1620 16) 30),Z5633,(R u30 (R u16 Z1620 16) 30),(R u30 (R u16 Z1620 16) 30)⟩,⟨Z2619,(R Z6442 u116 116),Z2619,Z2619⟩,⟨Z3824,(R Z7288 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z748 71),(R Z5277 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z5793 u109 109),Z1871,Z1871⟩,⟨(R (R Z2899 u54 54) u64 64),Z6660,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4716 u117 117),(R Z7723 u104 104),(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩,⟨⟨Z989,(R (R Z5378 u90 90) u117 117),Z989,Z989⟩,⟨(R u121 Z2112 121),Z5980,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6844 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4986⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5097 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R Z5532 u93 93),Z1372,Z1372⟩,⟨Z2412,Z6252,Z2412,Z2412⟩,⟨Z3649,(R Z7133 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z538,(R (R Z5188 u84 84) u117 117),Z538,Z538⟩,⟨(R u65 Z1703 65),Z5710,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z6494 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3881,(R (R Z7529 u28 28) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z845 65),(R Z5303 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R (R Z5819 u109 109) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z6708,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4921 u90 90),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4921 u90 90),(R Z4921 u90 90)⟩⟩,⟨⟨(R u30 Z1078 30),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2175,(R Z6024 u116 116),Z2175,Z2175⟩,⟨Z3359,Z6888,Z3359,Z3359⟩,(R Z5017 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5022,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z5409 u90 90),Z1103,Z1103⟩,⟨Z2186,Z6040,Z2186,Z2186⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z5104 u84 84) u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1378,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1378,Z1378⟩,⟨Z2432,Z6272,Z2432,Z2432⟩,⟨Z3666,(R Z7143 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z545,(R Z5193 u90 90),Z545,Z545⟩,⟨Z1729,(R (R Z5716 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2671,Z6512,Z2671,Z2671⟩,⟨(R Z4092 u109 109),Z7561,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u65 Z854 65),Z5310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6718,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4928,(R (R Z7810 u104 104) u116 116),Z4928,Z4928⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z5436,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2230,Z6100,Z2230,Z2230⟩,⟨Z3475,Z6960,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z322 71),(R Z5122 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1455 30),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6372,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3722,Z7211,Z3722,Z3722⟩⟩,⟨⟨Z618,(R (R Z5221 u63 63) u127 127),Z618,Z618⟩,⟨Z1756,(R (R Z5751 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u126 Z2809 126),(R Z6556 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7595 u28 28) u116 116),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5331 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6760,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4948 u90 90) u117 117),(R Z7849 u116 116),(R (R Z4948 u90 90) u117 117),(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5064 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1206 u8 8),(R (R Z5472 u63 63) u127 127),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2254,Z6148,Z2254,Z2254⟩,⟨Z3524,(R Z7043 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z421 65),(R Z5154 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1578 u15 15) u63 63),Z5620,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6408,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3783,Z7261,Z3783,Z3783⟩⟩,⟨⟨(R u30 (R u16 Z664 16) 30),(R (R Z5246 u63 63) u127 127),(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,⟨(R u100 Z1799 100),Z5777,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6622 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7683 u116 116),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2054 u8 8),(R (R Z5872 u63 63) u127 127),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z3107,(R Z6816 u116 116),Z3107,Z3107⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5082 u84 84) u90 90),Z141,Z141⟩,⟨(R u121 Z1277 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6208,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z488 u76 76),(R Z5176 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5638,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2635,(R Z6456 u28 28),Z2635,Z2635⟩,⟨Z3840,Z7490,Z3840,Z3840⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z5284 u63 63) u127 127),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1888,Z5800,Z1888,Z1888⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6676 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4908 u84 84),(R (R Z7739 u28 28) u116 116),(R Z4908 u84 84),(R Z4908 u84 84)⟩⟩,⟨⟨Z1038,(R Z5383 u90 90),Z1038,Z1038⟩,⟨(R Z2131 u109 109),(R Z5992 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3321,Z6870,Z3321,Z3321⟩,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5028 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1112,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1112,Z1112⟩,⟨Z2194,Z6056,Z2194,Z2194⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨Z289,(R (R Z5108 u84 84) u93 93),Z289,Z289⟩,⟨Z1389,(R (R Z5559 u93 93) u109 109),Z1389,Z1389⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6288 u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3690,Z7154,Z3690,Z3690⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z5198 u90 90),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R Z1736 u36 36),(R Z5727 u109 109),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2679,Z6524,Z2679,Z2679⟩,⟨(R Z4171 u84 84),(R Z7568 u28 28),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨Z866,(R Z5314 u90 90),Z866,Z866⟩,⟨(R Z1971 u104 104),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2959 121),Z6732,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4934,(R (R Z7825 u104 104) u116 116),Z4934,Z4934⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5048,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z5455,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2237,Z6108,Z2237,Z2237⟩,⟨Z3495,(R Z6982 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6382 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3738,Z7220,Z3738,Z3738⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5227 u93 93) u109 109),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4328,(R Z7621 u116 116),Z4328,Z4328⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5337 u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6795,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4955⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5069 u84 84) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1223,(R Z5477 u117 117),Z1223,Z1223⟩,⟨Z2269,(R Z6162 u116 116),Z2269,Z2269⟩,⟨Z3548,Z7055,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z428 65),(R Z5158 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5625 u109 109),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2605,Z6420,Z2605,Z2605⟩,⟨Z3799,(R Z7270 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5265,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1853 100),(R (R Z5782 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6636 u104 104),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4590 u109 109),(R Z7691 u28 28),(R Z4590 u109 109),(R Z4590 u109 109)⟩⟩,⟨⟨Z974,(R Z5368 u90 90),Z974,Z974⟩,⟨(R u57 Z2086 57),Z5960,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3121 u116 116),(R Z6829 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,(R (R Z5513 u93 93) u109 109),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z6224,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3635,Z7107,Z3635,Z3635⟩⟩,⟨⟨Z493,(R Z5181 u84 84),Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z5643 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z6472,Z2656,Z2656⟩,⟨Z3860,Z7498,Z3860,Z3860⟩⟩,⟨⟨Z811,(R Z5290 u109 109),Z811,Z811⟩,⟨Z1897,(R (R Z5806 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R Z6686 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4914 u84 84),(R (R Z7752 u28 28) u116 116),(R Z4914 u84 84),(R Z4914 u84 84)⟩⟩,⟨⟨Z1049,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1049,Z1049⟩,⟨(R (R Z2157 u46 46) u58 58),Z6004,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,(R Z6879 u116 116),Z3335,Z3335⟩,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z5422 u93 93),Z1121,Z1121⟩,⟨Z2210,(R Z6064 u28 28),Z2210,Z2210⟩,⟨Z3427,Z6904,Z3427,Z3427⟩⟩,⟨⟨Z295,(R (R Z5113 u84 84) u93 93),Z295,Z295⟩,⟨Z1427,(R (R Z5563 u93 93) u109 109),Z1427,Z1427⟩,⟨Z2459,Z6356,Z2459,Z2459⟩,⟨Z3696,(R Z7163 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z5203 u90 90),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1746,Z5740,Z1746,Z1746⟩,⟨(R Z2691 u36 36),(R Z6536 u28 28),(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨(R Z4224 u109 109),Z7587,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z879,(R (R Z5319 u90 90) u109 109),Z879,Z879⟩,⟨Z1975,(R (R Z5842 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2963 121),(R Z6738 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4938 u90 90) u93 93),(R Z7832 u116 116),(R (R Z4938 u90 90) u93 93),(R (R Z4938 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨Z35,Z5054,Z35,Z35⟩,⟨Z1182,Z5461,Z1182,Z1182⟩,⟨Z2241,Z6124,Z2241,Z2241⟩,⟨Z3503,(R Z6994 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z363 71),(R Z5146 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5607 u63 63) u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2541 121),Z6390,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z7234,Z3758,Z3758⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5232 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5763 u109 109),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2828,Z6580,Z2828,Z2828⟩,⟨(R Z4384 u93 93),Z7627,(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩,⟨⟨(R Z938 u3 3),(R Z5342 u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2021 71),(R (R Z5861 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z6803,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4959⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5073 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u100 Z2276 100),Z6178,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3568,Z7084,Z3568,Z3568⟩⟩,⟨⟨Z440,(R (R Z5165 u84 84) u109 109),Z440,Z440⟩,⟨Z1606,(R Z5629 u109 109),Z1606,Z1606⟩,⟨Z2611,(R Z6432 u104 104),Z2611,Z2611⟩,⟨Z3806,(R Z7283 u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z742 71),Z5270,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5787 u63 63) u127 127),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2885,Z6652,Z2885,Z2885⟩,⟨(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7696 u28 28),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨Z982,(R Z5375 u90 90),Z982,Z982⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z6841 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5093 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5518 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2396 u109 109),Z6240,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3644,(R Z7130 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z531,(R Z5185 u84 84),Z531,Z531⟩,⟨(R u65 Z1695 65),Z5650,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),(R Z6486 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3866,Z7518,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),Z5300,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5815 u63 63) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6700,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4918 u84 84),(R (R Z7757 u28 28) u116 116),(R Z4918 u84 84),(R Z4918 u84 84)⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5397 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2164,Z6016,Z2164,Z2164⟩,⟨Z3353,Z6884,Z3353,Z3353⟩,(R Z5013 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5039,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),(R (R Z5427 u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2222,(R Z6082 u104 104),Z2222,Z2222⟩,⟨Z3443,Z6913,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z316 7),(R Z5118 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5575 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6364 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3713,Z7169,Z3713,Z3713⟩⟩,⟨⟨Z599,(R Z5208 u93 93),Z599,Z599⟩,⟨(R u100 Z1752 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6548 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7591 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨Z887,(R (R (R Z5326 u63 63) u90 90) u127 127),Z887,Z887⟩,⟨(R u7 Z1984 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6750,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4943 u90 90),(R (R Z7844 u104 104) u116 116),(R Z4943 u90 90),(R Z4943 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5058 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z5467,Z1197,Z1197⟩,⟨(R u12 Z2246 12),(R Z6132 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3509,Z7012,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z392 1),(R Z5150 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5613 u117 117),Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6400,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3775,(R Z7253 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u30 (R u16 Z655 16) 30),(R Z5239 u109 109),(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,⟨(R u100 Z1793 100),(R Z5770 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2838,(R Z6596 u116 116),Z2838,Z2838⟩,⟨(R Z4402 u93 93),(R Z7632 u116 116),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩,⟨⟨Z958,(R Z5347 u90 90),Z958,Z958⟩,⟨Z2044,Z5866,Z2044,Z2044⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6808 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4963⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5078 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5493 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2291 u76 76),Z6192,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3574,Z7091,Z3574,Z3574⟩⟩,⟨⟨Z459,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z459,Z459⟩,⟨Z1637,(R Z5634 u117 117),Z1637,Z1637⟩,⟨Z2620,(R Z6444 u116 116),Z2620,Z2620⟩,⟨Z3829,(R Z7322 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u71 Z749 71),Z5278,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1876,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1876,Z1876⟩,⟨(R (R Z2900 u54 54) u64 64),Z6664,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4732 u63 63) u127 127),Z7727,(R (R Z4732 u63 63) u127 127),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨(R Z994 u28 28),(R Z5379 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2117 121),Z5984,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z6845 u28 28),Z3317,Z3317⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5098 u84 84) u117 117),Z247,Z247⟩,⟨Z1373,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1373,Z1373⟩,⟨(R Z2423 u15 15),(R Z6256 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3651,(R Z7134 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1704 65),Z5711,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z6496 u28 28),Z2665,Z2665⟩,⟨Z4056,Z7535,Z4056,Z4056⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5306 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2951 121),(R Z6710 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4922,(R Z7763 u28 28),Z4922,Z4922⟩⟩,⟨⟨Z1079,(R Z5405 u90 90),Z1079,Z1079⟩,⟨Z2177,Z6028,Z2177,Z2177⟩,⟨Z3372,Z6889,Z3372,Z3372⟩,Z5018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5023,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨Z2187,Z6046,Z2187,Z2187⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z5105 u84 84) u93 93),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1379,(R (R Z5551 u93 93) u109 109),Z1379,Z1379⟩,⟨Z2434,(R Z6276 u104 104),Z2434,Z2434⟩,⟨Z3672,Z7146,Z3672,Z3672⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z5194 u90 90) u93 93),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1730,Z5722,Z1730,Z1730⟩,⟨Z2673,(R Z6514 u104 104),Z2673,Z2673⟩,⟨(R Z4108 u117 117),(R Z7562 u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5311 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5832 u109 109) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6720,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4929 u109 109),(R Z7817 u116 116),(R Z4929 u109 109),(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5045,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z5437,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2232,Z6102,Z2232,Z2232⟩,⟨Z3488,(R Z6961 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5123 u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R (R Z5581 u93 93) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6374,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3733,(R Z7213 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z620 u15 15),(R Z5222 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1757,(R (R Z5752 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u126 Z2812 126),(R Z6558 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7596 u28 28),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5333 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R Z6762 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4949 u90 90),(R Z7851 u116 116),(R Z4949 u90 90),(R Z4949 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5066 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1207 u8 8),(R Z5473 u109 109),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u12 Z2255 12),(R Z6150 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3545,Z7049,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z422 65),(R Z5155 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z5621 u117 117),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6410 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3784,Z7266,Z3784,Z3784⟩⟩,⟨⟨Z683,Z5258,Z683,Z683⟩,⟨Z1817,(R (R Z5778 u63 63) u127 127),Z1817,Z1817⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6628,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4524 u109 109),(R Z7685 u116 116),(R Z4524 u109 109),(R Z4524 u109 109)⟩⟩,⟨⟨(R Z969 u87 87),(R Z5363 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5954,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6817,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R (R Z5083 u84 84) u90 90),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨(R u30 Z1293 30),(R (R Z5507 u63 63) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6212,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z7103,Z3613,Z3613⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1659,(R Z5639 u117 117),Z1659,Z1659⟩,⟨Z2651,Z6460,Z2651,Z2651⟩,⟨Z3854,(R Z7491 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u16 Z774 16),(R Z5287 u109 109),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1893,(R (R Z5801 u63 63) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6680 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4910 u84 84),(R Z7742 u28 28),(R Z4910 u84 84),(R Z4910 u84 84)⟩⟩,⟨⟨Z1044,(R Z5384 u90 90),Z1044,Z1044⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨Z3322,(R Z6874 u104 104),Z3322,Z3322⟩,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5031 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨Z292,(R (R Z5110 u84 84) u93 93),Z292,Z292⟩,⟨Z1390,(R (R Z5560 u93 93) u109 109),Z1390,Z1390⟩,⟨(R (R Z2451 u109 109) u127 127),Z6292,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3691,(R Z7156 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z5199 u90 90),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u100 Z1740 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2681,(R Z6526 u116 116),Z2681,Z2681⟩,⟨(R Z4179 u84 84),(R Z7578 u28 28),(R Z4179 u84 84),(R Z4179 u84 84)⟩⟩,⟨⟨Z873,(R Z5316 u90 90),Z873,Z873⟩,⟨(R Z1972 u104 104),Z5838,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2960 121),Z6734,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4935,(R Z7826 u104 104),Z4935,Z4935⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5050 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z5457,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨Z3498,(R Z6990 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z331 71),(R Z5142 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2518 57),(R Z6384 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3750,(R Z7222 u104 104),Z3750,Z3750⟩⟩,⟨⟨(R Z646 u93 93),(R Z5228 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1779,Z5758,Z1779,Z1779⟩,⟨(R u126 Z2818 126),(R Z6568 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4340 u109 109),Z7622,(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩,⟨⟨Z917,(R (R Z5338 u90 90) u93 93),Z917,Z917⟩,⟨(R u71 Z2016 71),(R (R Z5856 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),(R Z6796 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4956⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5070 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1224,Z5478,Z1224,Z1224⟩,⟨(R u100 Z2270 100),(R Z6164 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3550,Z7064,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z430 65),(R Z5159 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5626 u109 109),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2607 u116 116),Z6424,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3800,Z7274,Z3800,Z3800⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5266,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1859 100),(R Z5783 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6644,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4595,(R (R Z7692 u28 28) u104 104),Z4595,Z4595⟩⟩,⟨⟨Z976,(R Z5370 u90 90),Z976,Z976⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6835,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5088 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,(R Z5514 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2391 126),(R Z6226 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3639,(R Z7116 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1689 65),Z5644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z6476 u104 104),Z2657,Z2657⟩,⟨Z3861,(R Z7499 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u109 109),Z5808,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2941 57),(R Z6688 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4915 u84 84),(R Z7753 u28 28),(R Z4915 u84 84),(R Z4915 u84 84)⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z5392 u90 90) u109 109),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6008,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,Z6880,Z3337,Z3337⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5036,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1123 u94 94),(R (R Z5423 u93 93) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨Z3430,Z6909,Z3430,Z3430⟩⟩,⟨⟨Z296,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z296,Z296⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5564 u93 93) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u16 Z2461 16),Z6358,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3707,(R (R Z7165 u104 104) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u12 Z561 12),(R Z5205 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1749 100),Z5741,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2692 u36 36),(R Z6538 u28 28),(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z4236,(R Z7588 u28 28),Z4236,Z4236⟩⟩,⟨⟨Z882,(R Z5321 u90 90),Z882,Z882⟩,⟨(R Z1976 u104 104),(R Z5843 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2964 121),Z6744,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4939 u90 90),(R Z7838 u116 116),(R Z4939 u90 90),(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5055 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,Z5462,Z1184,Z1184⟩,⟨Z2242,Z6126,Z2242,Z2242⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5609 u109 109),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,Z7241,Z3759,Z3759⟩⟩,⟨⟨Z652,(R Z5233 u93 93),Z652,Z652⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2829,(R Z6584 u104 104),Z2829,Z2829⟩,⟨(R Z4388 u93 93),(R Z7628 u116 116),(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩,⟨⟨(R Z940 u3 3),(R Z5343 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2022 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),(R Z6804 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4960⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5488,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u100 Z2279 100),Z6180,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3569,(R Z7085 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u30 (R u16 Z1609 16) 30),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u30 (R u16 Z1609 16) 30),(R u30 (R u16 Z1609 16) 30)⟩,⟨(R Z2612 u116 116),Z6436,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3818,(R (R Z7285 u104 104) u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z745 71),Z5271,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5789 u109 109),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2888,(R Z6654 u104 104),Z2888,Z2888⟩,⟨(R (R (R Z4648 u63 63) u109 109) u127 127),Z7708,(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨Z983,(R Z5376 u90 90),Z983,Z983⟩,⟨(R u57 Z2097 57),Z5976,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),(R Z6842 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4984⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5095 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,(R Z5519 u93 93),Z1369,Z1369⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3645,(R Z7131 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z532,(R (R (R Z5186 u63 63) u84 84) u127 127),Z532,Z532⟩,⟨(R u65 Z1698 65),(R (R Z5651 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),(R Z6488 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3868,(R Z7520 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5816 u63 63) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6702 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4919 u84 84),(R (R Z7759 u28 28) u104 104),(R Z4919 u84 84),(R Z4919 u84 84)⟩⟩,⟨⟨Z1076,(R Z5398 u90 90),Z1076,Z1076⟩,⟨Z2166,Z6020,Z2166,Z2166⟩,⟨Z3355,Z6885,Z3355,Z3355⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5040,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2224,(R Z6084 u104 104),Z2224,Z2224⟩,⟨Z3446,Z6918,Z3446,Z3446⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R (R Z5119 u84 84) u109 109),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2481,Z6366,Z2481,Z2481⟩,⟨Z3715,(R Z7170 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z605,Z5211,Z605,Z605⟩,⟨(R u100 Z1753 100),(R Z5748 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6550 u28 28) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4272 u90 90),(R (R Z7592 u28 28) u104 104),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩,⟨⟨Z897,(R (R Z5327 u90 90) u93 93),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z5847 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6751,Z3018,Z3018⟩,⟨(R Z4945 u90 90),(R Z7845 u104 104),(R Z4945 u90 90),(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5059 u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,Z5468,Z1200,Z1200⟩,⟨Z2248,Z6136,Z2248,Z2248⟩,⟨Z3515,(R Z7036 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z398 1),(R Z5151 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,Z5614,Z1554,Z1554⟩,⟨Z2560,Z6402,Z2560,Z2560⟩,⟨Z3776,(R Z7254 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z657,Z5241,Z657,Z657⟩,⟨(R u100 Z1794 100),Z5771,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2849 u63 63),Z6600,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7633 u28 28),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5348 u90 90) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2051 u36 36),(R (R Z5868 u63 63) u127 127),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6813 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5079 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z6194 u28 28),Z2310,Z2310⟩,⟨Z3608,Z7092,Z3608,Z3608⟩⟩,⟨⟨Z473,(R Z5172 u84 84),Z473,Z473⟩,⟨(R (R Z1653 u80 80) u94 94),Z5635,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2623,Z6448,Z2623,Z2623⟩,⟨Z3830,(R Z7353 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z751 71),Z5279,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1877,Z5796,Z1877,Z1877⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6666 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4904 u84 84),(R Z7728 u116 116),(R Z4904 u84 84),(R Z4904 u84 84)⟩⟩,⟨⟨(R Z995 u28 28),(R Z5380 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u121 Z2119 121),Z5986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R (R Z6846 u28 28) u116 116),Z3318,Z3318⟩,Z4988⟩⟩,⟨⟨⟨Z267,(R Z5099 u84 84),Z267,Z267⟩,⟨Z1375,(R Z5542 u93 93),Z1375,Z1375⟩,⟨(R (R Z2425 u15 15) u63 63),Z6260,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3661,(R (R Z7135 u28 28) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z541 u76 76),(R Z5190 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1706,Z5712,Z1706,Z1706⟩,⟨Z2667,Z6500,Z2667,Z2667⟩,⟨(R Z4060 u90 90),Z7548,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5307 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6712 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4924,(R (R Z7764 u28 28) u116 116),Z4924,Z4924⟩⟩,⟨⟨(R u30 Z1081 30),(R Z5406 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨Z3373,Z6890,Z3373,Z3373⟩,Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5024,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1106,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1106,Z1106⟩,⟨Z2188,Z6048,Z2188,Z2188⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨Z287,(R (R Z5106 u84 84) u93 93),Z287,Z287⟩,⟨Z1384,(R Z5554 u93 93),Z1384,Z1384⟩,⟨(R (R Z2448 u109 109) u127 127),Z6284,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3675,(R Z7147 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u12 Z548 12),(R Z5195 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1734 u36 36),(R (R Z5724 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2675,(R Z6516 u104 104),Z2675,Z2675⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7564 u116 116),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨Z859,(R (R Z5312 u63 63) u127 127),Z859,Z859⟩,⟨Z1957,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z6729 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4930,(R Z7821 u116 116),Z4930,Z4930⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5046 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,Z6104,Z2233,Z2233⟩,⟨Z3489,(R Z6969 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z326 71),(R Z5124 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2507,Z6376,Z2507,Z2507⟩,⟨Z3735,(R Z7217 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z621 u15 15),(R Z5224 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨(R u126 Z2813 126),(R Z6560 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4316 u93 93),Z7612,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5335 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z5853 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z6769 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4950 u90 90),(R Z7852 u116 116),(R Z4950 u90 90),(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5067 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1208 u8 8),Z5474,(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨(R u12 Z2258 12),(R Z6152 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3546,(R Z7051 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1585,Z5622,Z1585,Z1585⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6412 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,(R Z7267 u104 104),Z3786,Z3786⟩⟩,⟨⟨Z696,Z5259,Z696,Z696⟩,⟨(R u100 Z1846 100),(R Z5779 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6632,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4528,(R Z7687 u116 116),Z4528,Z4528⟩⟩,⟨⟨Z971,(R Z5364 u90 90),Z971,Z971⟩,⟨(R (R Z2056 u8 8) u36 36),Z5956,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6819 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5085 u84 84) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u30 Z1305 30),(R (R Z5508 u63 63) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2386 126),(R Z6216 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z7104,Z3620,Z3620⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5178 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),Z5640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6464,Z2652,Z2652⟩,⟨Z3858,(R Z7496 u104 104),Z3858,Z3858⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5288 u109 109) u117 117),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1894,Z5802,Z1894,Z1894⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6682 u104 104) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R Z4911 u84 84),(R (R Z7743 u28 28) u104 104),(R Z4911 u84 84),(R Z4911 u84 84)⟩⟩,⟨⟨Z1046,(R Z5385 u90 90),Z1046,Z1046⟩,⟨Z2145,Z5998,Z2145,Z2145⟩,⟨Z3326,(R (R Z6876 u104 104) u116 116),Z3326,Z3326⟩,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5032 u109 109) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,(R Z5418 u93 93),Z1115,Z1115⟩,⟨Z2198,Z6060,Z2198,Z2198⟩,⟨Z3390,(R Z6899 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z293,(R (R (R Z5111 u84 84) u93 93) u117 117),Z293,Z293⟩,⟨Z1391,(R (R Z5561 u93 93) u109 109),Z1391,Z1391⟩,⟨(R (R Z2453 u109 109) u127 127),Z6350,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3692,(R Z7158 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u12 Z555 12),(R Z5201 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1741 100),Z5733,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2684,(R Z6528 u116 116),Z2684,Z2684⟩,⟨(R Z4192 u90 90),Z7585,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨Z875,(R Z5317 u90 90),Z875,Z875⟩,⟨(R Z1973 u104 104),Z5840,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2961 121),Z6735,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4936 u63 63) u127 127),(R Z7830 u116 116),(R (R Z4936 u63 63) u127 127),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5051 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z5458,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2239,Z6116,Z2239,Z2239⟩,⟨Z3500,(R Z6992 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5143 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5598,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2524 57),Z6386,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3754,Z7223,Z3754,Z3754⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5230 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1782,Z5759,Z1782,Z1782⟩,⟨Z2825,Z6572,Z2825,Z2825⟩,⟨(R Z4356 u117 117),(R (R Z7625 u104 104) u116 116),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩,⟨⟨Z926,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z926,Z926⟩,⟨(R u71 Z2018 71),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z6801 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4957⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5071 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1228,(R (R Z5480 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2271,Z6168,Z2271,Z2271⟩,⟨Z3551,Z7082,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z431 65),(R Z5163 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5627 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2608 u116 116),Z6428,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3803,(R Z7278 u104 104),Z3803,Z3803⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5267 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2878,(R Z6646 u116 116),Z2878,Z2878⟩,⟨(R Z4624 u109 109),(R Z7693 u28 28),(R Z4624 u109 109),(R Z4624 u109 109)⟩⟩,⟨⟨Z977,(R Z5371 u90 90),Z977,Z977⟩,⟨(R u57 Z2091 57),Z5964,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3197 126),Z6836,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5091 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5516 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6228 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3641,Z7124,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5183 u84 84) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1692 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6480,Z2658,Z2658⟩,⟨Z3862,Z7500,Z3862,Z3862⟩⟩,⟨⟨(R u1 Z817 1),Z5293,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R (R Z5810 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6692,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4916 u84 84),(R (R Z7754 u28 28) u104 104),(R Z4916 u84 84),(R Z4916 u84 84)⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5395 u90 90) u109 109),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6010 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R Z6881 u116 116),Z3351,Z3351⟩,(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5037,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),(R Z5424 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2219,Z6076,Z2219,Z2219⟩,⟨Z3439,Z6911,Z3439,Z3439⟩⟩,⟨⟨Z297,(R Z5116 u84 84),Z297,Z297⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u16 Z2463 16),Z6360,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3708,Z7167,Z3708,Z3708⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z5206 u90 90),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u100 Z1750 100),Z5744,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2732,(R Z6542 u28 28),Z2732,Z2732⟩,⟨Z4244,(R Z7589 u28 28),Z4244,Z4244⟩⟩,⟨⟨Z884,(R Z5322 u90 90),Z884,Z884⟩,⟨Z1977,Z5844,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6745,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4941 u90 90),(R Z7840 u116 116),(R Z4941 u90 90),(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5056 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R (R Z5463 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2243,Z6128,Z2243,Z2243⟩,⟨Z3506,(R (R Z6996 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5148 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5611,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2547 121),(R Z6394 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,Z7244,Z3762,Z3762⟩⟩,⟨⟨(R u16 Z653 16),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1791 u3 3),Z5768,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2832,Z6588,Z2832,Z2832⟩,⟨(R (R Z4392 u93 93) u109 109),(R Z7630 u116 116),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨(R Z942 u3 3),(R Z5345 u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2023 71),(R Z5863 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3069 u127 127),Z6805,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4961⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5075 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5489,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u100 Z2282 100),Z6184,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3570,Z7088,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5169 u84 84) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u16 Z1614 16),Z5632,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3823,Z7287,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z746 71),Z5275,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5792 u109 109) u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2897,(R Z6656 u104 104),Z2897,Z2897⟩,⟨(R (R Z4707 u63 63) u127 127),Z7715,(R (R Z4707 u63 63) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨Z986,(R Z5377 u90 90),Z986,Z986⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3207 126),(R (R Z6843 u28 28) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4985⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5096 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1370,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1370,Z1370⟩,⟨Z2402,Z6248,Z2402,Z2402⟩,⟨Z3647,(R (R Z7132 u28 28) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z535,(R (R Z5187 u84 84) u117 117),Z535,Z535⟩,⟨(R u65 Z1701 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z6492,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3875,(R Z7523 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5302 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5818 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z6704 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z7760 u28 28) u104 104),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨Z1077,(R Z5400 u90 90),Z1077,Z1077⟩,⟨Z2171,(R Z6022 u116 116),Z2171,Z2171⟩,⟨Z3357,Z6887,Z3357,Z3357⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5041 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z5433,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2225,Z6092,Z2225,Z2225⟩,⟨Z3469,Z6919,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z318 71),(R Z5120 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1449 30),(R (R Z5577 u93 93) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6368,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3716,(R Z7172 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z606,Z5213,Z606,Z606⟩,⟨(R u100 Z1754 100),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6552 u28 28) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4276 u90 90),(R Z7593 u28 28),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩,⟨⟨Z909,(R (R Z5329 u90 90) u93 93),Z909,Z909⟩,⟨(R u7 Z1987 7),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6753,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4946 u90 90),(R (R Z7846 u104 104) u116 116),(R Z4946 u90 90),(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5060 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1203 u8 8),(R Z5469 u117 117),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u12 Z2249 12),Z6138,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3517,Z7039,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),(R Z5152 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u15 15),Z5618,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2564,Z6404,Z2564,Z2564⟩,⟨Z3780,(R (R Z7255 u28 28) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u30 Z660 30),Z5244,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u100 Z1796 100),Z5772,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2850 u63 63),Z6604,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z7650 u28 28) u116 116),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5349 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5869 u117 117),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6814,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),Z5500,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R Z6196 u28 28),Z2313,Z2313⟩,⟨Z3609,(R Z7093 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z484,(R Z5173 u84 84),Z484,Z484⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5636,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2632,Z6450,Z2632,Z2632⟩,⟨Z3833,(R (R Z7357 u28 28) u104 104),Z3833,Z3833⟩⟩,⟨⟨(R Z754 u80 80),Z5280,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1879,Z5797,Z1879,Z1879⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6668 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4905 u84 84) u90 90),Z7729,(R (R Z4905 u84 84) u90 90),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨Z1023,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2123 121),Z5988,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R Z6847 u28 28),Z3319,Z3319⟩,Z4989⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1376,(R (R Z5547 u93 93) u117 117),Z1376,Z1376⟩,⟨(R (R Z2426 u15 15) u63 63),Z6264,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,⟨Z3663,(R Z7136 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1712,(R Z5713 u117 117),Z1712,Z1712⟩,⟨Z2668,Z6502,Z2668,Z2668⟩,⟨(R Z4068 u93 93),(R Z7558 u104 104),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5308 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R (R Z5828 u109 109) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6713,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4926,(R (R Z7766 u28 28) u116 116),Z4926,Z4926⟩⟩,⟨⟨Z1082,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1082,Z1082⟩,⟨Z2183,Z6032,Z2183,Z2183⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩,(R (R Z5020 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36413 ok36413)
