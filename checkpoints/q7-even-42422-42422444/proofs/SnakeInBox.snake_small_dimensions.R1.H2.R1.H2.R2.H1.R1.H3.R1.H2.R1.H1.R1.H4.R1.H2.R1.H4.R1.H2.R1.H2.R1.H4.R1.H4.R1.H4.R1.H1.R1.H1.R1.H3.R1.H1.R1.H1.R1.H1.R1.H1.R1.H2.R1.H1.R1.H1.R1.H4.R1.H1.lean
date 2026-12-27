import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995058183) (lf 101166478917674) (lf 57349)) (node (lf 55528894275619) (lf 9371900838335818137628) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 1035937872572366920) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856716849) (lf 909804095912099852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 221195) (lf 1144039659006836836) (lf 891817186132803646) (lf 221195)) (node (lf 11611234469) (lf 918833285130797108) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434569) (lf 9372063007504822370404) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195139) (lf 972858890352525332) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 868406) (lf 1812127763) (lf 1812127763)) (node (lf 3557064724) (lf 981886979388424246) (lf 3557064724) (lf 3557064724)) (node (lf 1794139) (lf 6125057697579801018376) (lf 1794139) (lf 1794139)) (node (lf 3326257) (lf 7453250302382673575962) (lf 3326257) (lf 3326257))) (node (node (lf 15944663597068) (lf 139653010145376) (lf 15944663597068) (lf 15944663597068)) (node (lf 1144019871287689374) (lf 8486403096093294919738) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029808136231) (lf 5682263784414951669772) (lf 61029808136231) (lf 61029808136231)) (node (lf 15301927012) (lf 7305676355290286866468) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1204359) (lf 900822189384204346) (lf 909820589526040618) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9150666010240467468316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 8855473095452583051340) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 693635711844433940) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 109961632350236) (lf 909835982688829510) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 8265006135112823734324) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 828739306377019400) (lf 5704933443) (lf 5704933443)) (node (lf 3244301) (lf 747680006884605974) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931262867980292) (lf 109964048269376) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261812) (lf 918844280247222326) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332690034767) (lf 747672310303211528) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342673) (lf 909811794104107034) (lf 3342673) (lf 3342673))) (node (node (lf 6375612447) (lf 6641602571436743295004) (lf 6375612447) (lf 6375612447)) (node (lf 12953526449) (lf 9371981919621785370682) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498697) (lf 7305586270103599759372) (lf 57731273498697) (lf 57731273498697)) (node (lf 810733698323546123) (lf 909817290051633188) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 2483200005) (lf 1144019867797536832) (lf 909823888732012592) (lf 2483200005)) (node (lf 101166882275492) (lf 1144008871808253996) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416455883) (lf 8486511200076538052698) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800631) (lf 7453232284685629177876) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 116559775957036) (lf 972888576495386698) (lf 1433745)) (node (lf 62126769446929) (lf 8265060178308352278580) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564368595) (lf 666607517010395144) (lf 14564368595) (lf 14564368595)) (node (lf 3293463) (lf 7305766419586253045782) (lf 3293463) (lf 3293463))) (node (node (lf 10134634630) (lf 126457259802696) (lf 10134634630) (lf 10134634630)) (node (lf 102816351084699) (lf 1080980466318344246) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332622901280) (lf 792708307516522504) (lf 53332622901280) (lf 53332622901280)) (node (lf 3252619) (lf 7305703374689027883040) (lf 3252619) (lf 3252619))) (node (node (lf 10625612834976808796176) (lf 9371756723147742019612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295834819) (lf 9371900858127027437632) (lf 14295834819) (lf 14295834819)) (node (lf 60480320782378) (lf 720652913172807692) (lf 60480320782378) (lf 60480320782378)) (node (lf 1144000075715018763) (lf 972878685722574886) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 1122439) (lf 1026940568519524363) (lf 111063023091786) (lf 1122439)) (node (lf 6862972516324592599178) (lf 8855392013067104190508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 9371972933313251541088) (lf 5436465227) (lf 5436465227)) (node (lf 16712122552) (lf 7305766418486741418004) (lf 16712122552) (lf 16712122552))) (node (node (lf 5435957261) (lf 123157382692916) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 1026919678201331764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288969) (lf 6125012661583527231496) (lf 6510288969) (lf 6510288969)) (node (lf 3162407) (lf 6051252716781923729434) (lf 3162407) (lf 3162407))) (node (node (lf 102815008776339) (lf 14227947604) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244511) (lf 1117019159478976566) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 7453376393276635529224) (lf 15504007363) (lf 15504007363)) (node (lf 12482723851) (lf 891800692518862880) (lf 12482723851) (lf 12482723851))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611940484) (lf 9372062987713613070400) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 140203907735783) (lf 792710507210866700) (lf 140203907735783) (lf 140203907735783)) (node (lf 864790088797028363) (lf 909818390502785062) (lf 864790088797028363) (lf 864790088797028363))))) (node (node (node (node (lf 548869) (lf 116557292929078) (lf 7305766430581369323562) (lf 548869)) (node (lf 12148056227) (lf 9371954881531346681884) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 1080973869248757832) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129789599792) (lf 76972794036236) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1269899) (lf 1144040758518464614) (lf 909831584642318398) (lf 1269899)) (node (lf 11611185293) (lf 1035926877187260468) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192781) (lf 9372063008604333998182) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 7453178242589612261398) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 102261695397942) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51683154083914) (lf 7305649318299359805448) (lf 51683154083914) (lf 51683154083914)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935))) (node (node (lf 10805813403) (lf 136354743648356) (lf 10805813403) (lf 10805813403)) (node (lf 1581121) (lf 8855392020763685584954) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 6272559594774731063308) (lf 127008828350631) (lf 127008828350631)) (node (lf 15435874315) (lf 7010555471708161441828) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1335435) (lf 102261695397899) (lf 909828291610361904) (lf 1335435)) (node (lf 15503581351) (lf 7379508371979579588652) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125705) (lf 9150566961834990714964) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023603) (lf 828750302298767380) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 125354795368476) (lf 108857960038470) (lf 253969)) (node (lf 16040468655) (lf 8855301945472603127860) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 630578719991365640) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 7453250300183650320406) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820293674) (lf 1026930672914726966) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510338079) (lf 828755799051681800) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 7305649331493499338784) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 7822320312737077985344) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 828747003226963980) (lf 66528037642341) (lf 66528037642341)) (node (lf 864776899690758172) (lf 90166933454884) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1122437) (lf 1117002668079775816) (lf 909831590682116158) (lf 1122437)) (node (lf 101166882259080) (lf 7822284272944942678060) (lf 101166882259080) (lf 101166882259080)) (node (lf 927853687049044106) (lf 9150612001129799385178) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114800375) (lf 7453250299084138692628) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 126455380754476) (lf 118754235842640) (lf 1695883)) (node (lf 11216124835161333661712) (lf 8412670159695316156468) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376071239) (lf 5682272789415183171592) (lf 6376071239) (lf 6376071239)) (node (lf 3277083) (lf 855766399552307222) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 139651399532616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532077) (lf 1080983764853276726) (lf 1532077) (lf 1532077)) (node (lf 1843360) (lf 909828288926007304) (lf 1843360) (lf 1843360)) (node (lf 136348770959367) (lf 8781442900588476366880) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 123705863954589) (lf 954848888547098652) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674947) (lf 8855446067257749012544) (lf 15369674947) (lf 15369674947)) (node (lf 69826572574827) (lf 738667311682322444) (lf 69826572574827) (lf 69826572574827)) (node (lf 864785695783780396) (lf 7305766428382346068006) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1122313) (lf 119856096428122) (lf 118759604551760) (lf 1122313)) (node (lf 837765199679471754) (lf 8412724198492798189612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1144037459111002208) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 855765300040679444) (lf 2089087) (lf 2089087))) (node (node (lf 3288604689) (lf 131953475846196) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1035926877456089140) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 7010456377123196321800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 7305631313796454940698) (lf 3309863) (lf 3309863))) (node (node (lf 6862900449933387776138) (lf 123159932829786) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956063) (lf 1144050653250650166) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731139264549) (lf 891787499989942280) (lf 57731139264549) (lf 57731139264549)) (node (lf 12886040640) (lf 909815091967901728) (lf 12886040640) (lf 12886040640))) (node (node (lf 11208532131) (lf 8265042150715703230492) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964864132) (lf 8412670170690432434248) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 140203907735727) (lf 101164465651724) (lf 140203907735727) (lf 140203907735727)) (node (lf 981883684142137396) (lf 91266445082662) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 286739) (lf 125353654517814) (lf 855777394668585002) (lf 286739)) (node (lf 15369347237) (lf 9371972895929856196636) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 9372026963314640552008) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175186096) (lf 675621313334919188) (lf 16175186096) (lf 16175186096))) (node (node (lf 42333143932933) (lf 1117024658312331376) (lf 104460584615998) (lf 42333143932933)) (node (lf 3288719399) (lf 1144013269854765108) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 5460866824533992112136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178761) (lf 7453205264187376533526) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 119859250413626) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161687) (lf 954868679756480566) (lf 65425170161687) (lf 65425170161687)) (node (lf 423388398255423514) (lf 738665112659066888) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3293511) (lf 7305766421785276301338) (lf 3293511) (lf 3293511))) (node (node (lf 10805813397) (lf 136354877866086) (lf 10805813397) (lf 10805813397)) (node (lf 35738289045536) (lf 9371927876426256826426) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805189808295) (lf 7305577262904345001996) (lf 135805189808295) (lf 135805189808295)) (node (lf 16107266160) (lf 792723701350400036) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1597603) (lf 1116994971498381370) (lf 7453340386469849055280) (lf 1597603)) (node (lf 11208532105) (lf 837764092583657516) (lf 11208532105) (lf 11208532105)) (node (lf 58829174317131) (lf 8855473099850629562452) (lf 58829174317131) (lf 58829174317131)) (node (lf 135255098540210) (lf 720657309608706068) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 647179) (lf 136349911810076) (lf 972886378143219782) (lf 647179)) (node (lf 12819226791) (lf 8043681235024925491252) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 5682263782215928414216) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293455) (lf 855785094336987158) (lf 3293455) (lf 3293455))) (node (node (lf 954862087519248530) (lf 131954281152576) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325107) (lf 1144024264971190326) (lf 12819325107) (lf 12819325107)) (node (lf 69825364451407) (lf 765686708812726280) (lf 69825364451407) (lf 69825364451407)) (node (lf 3228009) (lf 828753601639006240) (lf 3228009) (lf 3228009))) (node (node (lf 10805829783) (lf 7084360458003596869660) (lf 10805829783) (lf 10805829783)) (node (lf 1663171) (lf 9371846814931498893376) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 693631313797922828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 981870486713761803) (lf 7453250308979743342630) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 11074183301) (lf 1080976070084001868) (lf 104465953521726) (lf 11074183301)) (node (lf 58827831877675) (lf 7822320301741961707564) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1117012562409242714) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 7453277320681902964756) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 139649520484396) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 9150539922645040398388) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375923735) (lf 7010438362724686807048) (lf 6375923735) (lf 6375923735)) (node (lf 3211553) (lf 909809593470238742) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 13691076684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581213) (lf 1080987063388209206) (lf 1581213) (lf 1581213)) (node (lf 6913040483) (lf 101164197412872) (lf 6913040483) (lf 6913040483)) (node (lf 11543830572) (lf 101165807829024) (lf 11543830572) (lf 11543830572))) (node (node (lf 123708011454609) (lf 1080949679992520732) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369674953) (lf 1026926275271098432) (lf 15369674953) (lf 15369674953)) (node (lf 69826572574767) (lf 7305676342096147333132) (lf 69826572574767) (lf 69826572574767)) (node (lf 94567328989228) (lf 8781505954281794551846) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1188989884648439812) (lf 1144034160575987723) (lf 118759604682840) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 8855464070661142249516) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8855473108646722584676) (lf 7449731143) (lf 7449731143)) (node (lf 69826907979838) (lf 909808493958610964) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10805715085) (lf 12885426230) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1116991671688314932) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 693629115714191368) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 7453223280784909303834) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539877081226) (lf 131956025983066) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608856825886) (lf 8412580091001303466042) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6980149284) (lf 909801898499457032) (lf 6980149284) (lf 6980149284)) (node (lf 13691347020) (lf 1071944679627030560) (lf 13691347020) (lf 13691347020))) (node (node (lf 11476983971) (lf 9150485866255372320796) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 8486511190180933402696) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144046262788341934) (lf 7453340366678639755276) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 98965107064884) (lf 1071947978162028582) (lf 98965107064884) (lf 98965107064884))))) (node (node (node (node (lf 1138821) (lf 136348770959414) (lf 891806191687614506) (lf 1138821)) (node (lf 8412526040113556504708) (lf 9371981903129110954012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 9150593979034708475980) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 828747003763834900) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 98966515908636) (lf 104460584730686) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 7379562419573154644020) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461164236816) (lf 6051162634893771505672) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3293449) (lf 6494001593950499291158) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 12483117114) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 1035933474257109046) (lf 12953526453) (lf 12953526453)) (node (lf 14698496154) (lf 828753600028393480) (lf 14698496154) (lf 14698496154)) (node (lf 3211601) (lf 891797393983979546) (lf 3211601) (lf 3211601))) (node (node (lf 1302559) (lf 17046683754) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 8855464078357723643962) (lf 12953575585) (lf 12953575585)) (node (lf 1108012517094375590) (lf 666609716973174796) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 17046757502) (lf 7453376408669798318116) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 1409359877) (lf 1035933476740448320) (lf 891809489551409200) (lf 1409359877)) (node (lf 12416589989) (lf 981879282806997036) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 1144030862041235540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991351) (lf 6493992585651732906004) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044590002182) (lf 102266124582956) (lf 1071965570348154950) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 900818888634728500) (lf 35737416622125) (lf 35737416622125)) (node (lf 48384216547348) (lf 828743704423596040) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227925) (lf 972878684648833046) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (node (lf 12550758555) (lf 1008922871206674486) (lf 12550758555) (lf 12550758555)) (node (lf 53332690018337) (lf 7010555456314998652936) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244399) (lf 747685505382268960) (lf 3244399) (lf 3244399))) (node (node (lf 12819095703) (lf 8412526031313100505116) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 8265096213702441074752) (lf 14161600707) (lf 14161600707)) (node (lf 13282196226605860028488) (lf 7010483400919983849484) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1035913685531148316) (lf 855785095410728998) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 73735) (lf 116557293109332) (lf 972886383511928902) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8486403088396713525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5369339916) (lf 8486529217773582450784) (lf 5369339916) (lf 5369339916)) (node (lf 8121139288) (lf 909828289731313684) (lf 8121139288) (lf 8121139288))) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 1008905279691817012) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 675614717204676616) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 82470352060438) (lf 3195173) (lf 3195173))) (node (node (lf 87421711769747) (lf 119860995244116) (lf 87421711769747) (lf 87421711769747)) (node (lf 864793395117523100) (lf 125351439925302) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6913024067) (lf 7969849198544423469064) (lf 6913024067) (lf 6913024067)) (node (lf 12080734260) (lf 7969849211738563002400) (lf 12080734260) (lf 12080734260))) (node (node (lf 8265006124671624773776) (lf 7379535384781250838556) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295867525) (lf 1080969471202246720) (lf 14295867525) (lf 14295867525)) (node (lf 110620845065368920025317422) (lf 7010555458514021908492) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1144008872681259052) (lf 891803991993270310) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 13490069641) (lf 125353654567012) (lf 130854232637544) (lf 13490069641)) (node (lf 24741830492172) (lf 1116987273641803820) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714439) (lf 1117018059967381604) (lf 16040714439) (lf 16040714439)) (node (lf 17114710206) (lf 972858889278717972) (lf 17114710206) (lf 17114710206))) (node (node (lf 11879587985) (lf 14630469686) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 9372062981116543303732) (lf 1482805) (lf 1482805)) (node (lf 123159866671304) (lf 7305631303900850290696) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178801) (lf 7453232287984164061210) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 126458870415456) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 7822320309438543102010) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616135) (lf 972852292611670024) (lf 61029942616135) (lf 61029942616135)) (node (lf 14630871130) (lf 7305658340891777351716) (lf 14630871130) (lf 14630871130))) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 6912860231) (lf 1026930673317609544) (lf 6912860231) (lf 6912860231)) (node (lf 1144045712428351662) (lf 891789697402585100) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 1116991672963498036) (lf 792726999885283370) (lf 1116991672963498036) (lf 1116991672963498036)))))) (node (node (node (node (node (lf 90117) (lf 109960223064118) (lf 972878685991010346) (lf 90117)) (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 927851487757353094) (lf 8855473093253559795784) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454063665) (lf 7969903243938975268876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 352267) (lf 126453166194790) (lf 891817186803892286) (lf 352267)) (node (lf 11611234445) (lf 981883680853508148) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192783) (lf 1080990361923174502) (lf 62128917192783) (lf 62128917192783)) (node (lf 3219847) (lf 81370840547348) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 16107044918) (lf 5570256915) (lf 5570256915)) (node (lf 12148170917) (lf 1008908577555300406) (lf 12148170917) (lf 12148170917)) (node (lf 52232909905947) (lf 6272631650169745866760) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162431) (lf 7453277323980437848090) (lf 3162431) (lf 3162431))) (node (node (lf 17594132365324) (lf 126459138850916) (lf 17594132365324) (lf 17594132365324)) (node (lf 9371810785588751483038) (lf 9150485882748046737466) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 4353927054535982596166) (lf 5903624713299868942348) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 15301640203) (lf 7453250307880231714852) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1335431) (lf 981886982677020730) (lf 909820590197129258) (lf 1335431)) (node (lf 10847144912193109417990) (lf 9372062967922403770396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 468422745127460934) (lf 9150621000632472748108) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 64877763379250) (lf 8781343814799604269076) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7527046280383705464964) (lf 116558702215196) (lf 909835983359918150) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 8412580087702768582708) (lf 11879702699) (lf 11879702699)) (node (lf 745555) (lf 7010393326728413020168) (lf 745555) (lf 745555)) (node (lf 3260685) (lf 8781397859094644441110) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046450943836164) (lf 112163071557696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 954873077803057206) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 747672311242735624) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162463) (lf 84669375315994) (lf 3162463) (lf 3162463))) (node (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 12953526433) (lf 1116994970223198266) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642343) (lf 7453160222693544607756) (lf 66528037642343) (lf 66528037642343)) (node (lf 810733704162213916) (lf 7969903257133114802212) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 9463472261) (lf 954873081225707592) (lf 8781560002974881234992) (lf 9463472261)) (node (lf 96768164659336) (lf 7084387488397454164012) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410282221763) (lf 8855446081551400173658) (lf 120410282221763) (lf 120410282221763)) (node (lf 974951) (lf 747678907372978196) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 119858310889516) (lf 972888577166475338) (lf 1695889)) (node (lf 11215908654132681342992) (lf 8412634130898297126964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 666607517949919240) (lf 14295916693) (lf 14295916693)) (node (lf 3162395) (lf 7453340372176197894166) (lf 3162395) (lf 3162395))) (node (node (lf 10604437638) (lf 13422641224) (lf 10604437638) (lf 10604437638)) (node (lf 855786745484361882) (lf 1117009263874179126) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332220182560) (lf 8781442887394336833544) (lf 53332220182560) (lf 53332220182560)) (node (lf 3187075) (lf 7453277327278972731424) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884652048) (lf 837755296490635292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369576643) (lf 9150566950839874437184) (lf 15369576643) (lf 15369576643)) (node (lf 58830449360938) (lf 7010501415318493364236) (lf 58830449360938) (lf 58830449360938)) (node (lf 810742494416699403) (lf 101166210596902) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 1237127) (lf 1026940571136852058) (lf 972888582535184458) (lf 1237127)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 1035951066711900256) (lf 5436465223) (lf 5436465223)) (node (lf 136905708208312) (lf 7453340371076686266388) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214731785) (lf 125356405981236) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8855464075059188760628) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 6272586614173472079880) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 6272613645666841002010) (lf 3211559) (lf 3211559))) (node (node (lf 120407194820755) (lf 131955623329876) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956091) (lf 1144040757645852726) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 891787498379329544) (lf 15504007331) (lf 15504007331)) (node (lf 12483387450) (lf 891800694129475616) (lf 12483387450) (lf 12483387450))) (node (node (lf 2885984291) (lf 9371810766343270563868) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649868420) (lf 9150503904843137646664) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 132507192058063) (lf 855785093665898508) (lf 132507192058063) (lf 132507192058063)) (node (lf 864790093830291508) (lf 909818391173873702) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 155659) (lf 116557561364534) (lf 7453340383171314171946) (lf 155659)) (node (lf 15369281699) (lf 8486529180390187106332) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 1117002666804592712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129386946608) (lf 828744804740546580) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1400971) (lf 131950724382826) (lf 909831585313407038) (lf 1400971)) (node (lf 792728653582860428) (lf 98963160481844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 1117024657037197418) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 693636812295585814) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 109963645616186) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680279) (lf 1116994970222805046) (lf 34638307680279) (lf 34638307680279)) (node (lf 51683154083866) (lf 7453223270889304653832) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162439) (lf 101165405175834) (lf 3162439) (lf 3162439))) (node (node (lf 86322065875085) (lf 139653278580836) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 9150539925943575281722) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941383) (lf 6493920523659648335884) (lf 135805726941383) (lf 135805726941383)) (node (lf 15436177510) (lf 7305703376888051138596) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1597579) (lf 102263910383674) (lf 101166881570864) (lf 1597579)) (node (lf 1035923583015338118) (lf 8264952087519248678956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270217) (lf 9150593983432754987092) (lf 14564270217) (lf 14564270217)) (node (lf 1859795) (lf 7010483405318030360596) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 126454307012636) (lf 108858631127110) (lf 385041)) (node (lf 11745452199) (lf 9150449850652492824628) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 630578720930889736) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088820293658) (lf 1035937872303685686) (lf 34088820293658) (lf 34088820293658)) (node (lf 69825498701855) (lf 7010528434717234380808) (lf 69825498701855) (lf 69825498701855)) (node (lf 3342687) (lf 7453223284083444187168) (lf 3342687) (lf 3342687))) (node (node (lf 6375596055) (lf 9371720694350722990108) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8043681241621995257920) (lf 5033746499) (lf 5033746499)) (node (lf 62129454227529) (lf 7010456379322219577356) (lf 62129454227529) (lf 62129454227529)) (node (lf 900805696441352220) (lf 90166933569572) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 10000375941) (lf 981896878281670732) (lf 104465953325118) (lf 10000375941)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 9371972930014716657754) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130791) (lf 765693305882492948) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 11543593004) (lf 6980091984) (lf 1302663)) (node (lf 11879702701) (lf 8486457135990288580660) (lf 11879702701) (lf 11879702701)) (node (lf 6376071191) (lf 6124994647185017716744) (lf 6376071191) (lf 6376071191)) (node (lf 3293467) (lf 891795194960723990) (lf 3293467) (lf 3293467))) (node (node (lf 32437673615379) (lf 123158993305676) (lf 32437673615379) (lf 32437673615379)) (node (lf 1532061) (lf 1117012562409111606) (lf 1532061) (lf 1532061)) (node (lf 15101264032) (lf 101164197216264) (lf 15101264032) (lf 15101264032)) (node (lf 10470088732) (lf 855785095008075808) (lf 10470088732) (lf 10470088732))) (node (node (lf 123708011454623) (lf 1026906483658768412) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295867593) (lf 9150593972437638709312) (lf 14295867593) (lf 14295867593)) (node (lf 62129856929871) (lf 828753600296828940) (lf 62129856929871) (lf 62129856929871)) (node (lf 981879286095626284) (lf 7453340380972290916390) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1188959098322862084) (lf 1080983764853276683) (lf 12348801104) (lf 1188959098322862084)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9372026976508780085344) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 8781505944386189901844) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436088337) (lf 136351522422836) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 7305604282303086018568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 7453205266386399789082) (lf 3326247) (lf 3326247))) (node (node (lf 8043492070650799079562) (lf 125358956118106) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 7379562422871689527354) (lf 34638576148511) (lf 34638576148511)) (node (lf 6980149346) (lf 8781541966586139164680) (lf 6980149346) (lf 6980149346)) (node (lf 13422878792) (lf 909815092638990368) (lf 13422878792) (lf 13422878792))) (node (node (lf 11476967587) (lf 8412616103305648078876) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 140203773452495) (lf 972878683977744396) (lf 140203773452495) (lf 140203773452495)) (node (lf 1008905281637974068) (lf 1071947978161913894) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 548899) (lf 126453166161974) (lf 8781505956480817807402) (lf 548899)) (node (lf 12148056197) (lf 1035913683316555804) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 9372062992111659581512) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175186096) (lf 675621314945531924) (lf 16175186096) (lf 16175186096))) (node (node (lf 42334217805837) (lf 1144046256076603504) (lf 1071961172301447230) (lf 42334217805837)) (node (lf 4228259887) (lf 7379535397975390371892) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 5534653800828964536328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211529) (lf 720658410730946582) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (node (lf 531458844581576742) (lf 981890277923356726) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 120410684874907) (lf 8781388844198808289288) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 7453340374375221149722) (lf 3195211) (lf 3195211))) (node (node (lf 10805813389) (lf 139653412798566) (lf 10805813389) (lf 10805813389)) (node (lf 4362469408) (lf 1008908578226700346) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720846534) (lf 7453151215494289850380) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 16644104312) (lf 909828290805055524) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 7158066364012550996100) (lf 1144016569262653498) (lf 855780693203468336) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 864785690750533676) (lf 12416589991) (lf 12416589991)) (node (lf 58829040083011) (lf 9371981933915436531796) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023543) (lf 7969714097152671875092) (lf 2023543) (lf 2023543))) (node (node (lf 385031) (lf 139648446742556) (lf 8781623065464292442182) (lf 385031)) (node (lf 16040452263) (lf 8265042163909842763828) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 954862087049461892) (lf 136352327729216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325099) (lf 954875276826345526) (lf 12819325099) (lf 12819325099)) (node (lf 105785658228184424664121374) (lf 765686709752250376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309929) (lf 7305658338692754096160) (lf 3309929) (lf 3309929))) (node (node (lf 12819112095) (lf 7379508363183486566428) (lf 12819112095) (lf 12819112095)) (node (lf 1728707) (lf 8412634137495366893632) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 6051252709085342334988) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 981870490002604060) (lf 8781415882289246978086) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1220741) (lf 1117004865827602443) (lf 1071961177267748926) (lf 1220741)) (node (lf 58827026554915) (lf 8043681230626878980140) (lf 58827026554915) (lf 58827026554915)) (node (lf 44535388921869) (lf 9150666044325327929434) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528440295513) (lf 792714903646765076) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695903) (lf 12080037940) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 9371900851529957670964) (lf 12953460909) (lf 12953460909)) (node (lf 7986536471) (lf 7305586267904576503816) (lf 7986536471) (lf 7986536471)) (node (lf 3244321) (lf 909809594409762838) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 131955086458956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482925) (lf 1117015860944044086) (lf 1482925) (lf 1482925)) (node (lf 7181475939) (lf 7305766411889671651336) (lf 7181475939) (lf 7181475939)) (node (lf 11543085067) (lf 101165807943712) (lf 11543085067) (lf 11543085067))) (node (node (lf 864779649745649808) (lf 1116978477548355612) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14295834757) (lf 8855464081656258527296) (lf 14295834757) (lf 14295834757)) (node (lf 69826438324327) (lf 7453250294686092181516) (lf 69826438324327) (lf 69826438324327)) (node (lf 1080958477897957420) (lf 7453376409769309945894) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1188989885118226438) (lf 1026943869671735392) (lf 1071975470918910040) (lf 1188989885118226438)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 17114775790) (lf 909808494898135060) (lf 17114775790) (lf 17114775790))) (node (node (lf 11879456909) (lf 13422362678) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1144013269855191092) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 693629116385280008) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260715) (lf 738675008263716890) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 8486367067296275890234) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789605) (lf 972852292208951304) (lf 15369789605) (lf 15369789605)) (node (lf 14228185172) (lf 87967910314016) (lf 14228185172) (lf 14228185172))) (node (node (lf 12013854883) (lf 9371846795140289593372) (lf 12013854883) (lf 12013854883)) (node (lf 6912811079) (lf 1008916274808094792) (lf 6912811079) (lf 6912811079)) (node (lf 1080995317645164718) (lf 855760901323079692) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 98965375500340) (lf 7010555475006696325162) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 1204357) (lf 139647305891894) (lf 8781541985277836836906) (lf 1204357)) (node (lf 1368103) (lf 1080949679992946716) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 8486529206778466173004) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 7010456383720266088468) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098442) (lf 10469425180) (lf 1071961172301561918) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 7527136372163099492404) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 131953878499386) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184565) (lf 105560230330422) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410617757850) (lf 7010510420318724866056) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244369) (lf 891797395594592282) (lf 3244369) (lf 3244369))) (node (node (lf 2214846491) (lf 136355548954736) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 9150611983537613340730) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720617126) (lf 666609717644263436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 17046683659) (lf 891802891542118436) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 2483101701) (lf 105560230330379) (lf 891809490222497840) (lf 2483101701)) (node (lf 11879620745) (lf 1008900880973873196) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 9150666041026793046100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 105564659515436) (lf 972888576092667978) (lf 1187979)) (node (lf 62126769446959) (lf 9150485879449511854132) (lf 62126769446959) (lf 62126769446959)) (node (lf 48384216547348) (lf 7010429355525432049672) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162391) (lf 101165136855062) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856606773254) (lf 119860189937736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 1026937269984591926) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 7305703361494888349704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3285391) (lf 747685506053357600) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 8486313007608072929308) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8486457142587358347328) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 7305631306099873546252) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967531548) (lf 891813892429758502) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 188423) (lf 1080980466318344203) (lf 108863999950918) (lf 188423)) (node (lf 90068884478223274941366282) (lf 900814490588217388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980237) (lf 1026943867457142880) (lf 13758980237) (lf 13758980237)) (node (lf 8121024600) (lf 101165002522644) (lf 8121024600) (lf 8121024600))) (node (node (lf 1140957193) (lf 112162266251316) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 9150593965840568942644) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 675614717875765256) (lf 6510288981) (lf 6510288981)) (node (lf 3227941) (lf 972859989193064470) (lf 3227941) (lf 3227941))) (node (node (lf 120407194837147) (lf 123159530176596) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1080989262411497526) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 855758702299824136) (lf 15504023779) (lf 15504023779)) (node (lf 1105974) (lf 855771896439357472) (lf 1105974) (lf 1105974))) (node (node (lf 1008911880453079184) (lf 9371783744745506291740) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369609349) (lf 1116998268758081600) (lf 15369609349) (lf 15369609349)) (node (lf 110621361578709332567638062) (lf 7305703363693911605260) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 98959670804487) (lf 891803992664358950) (lf 98959670804487) (lf 98959670804487)))) (node (node (node (lf 900799099506311300) (lf 1080989264223535204) (lf 7453376422963449479230) (lf 900799099506311300)) (node (lf 26391299260428) (lf 9150666019036560490540) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750412365) (lf 1144039658134257764) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204243271870) (lf 81370169344020) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1204243) (lf 15033172022) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 864793387331960886) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354006204616) (lf 7453205256490795139080) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211569) (lf 747682205907861530) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 15033253984) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 8043681238323460374586) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029942616103) (lf 972852293282758664) (lf 61029942616103) (lf 61029942616103)) (node (lf 15033491552) (lf 7453232293481722200100) (lf 15033491552) (lf 15033491552))) (node (node (lf 8338730055520019054755) (lf 954848890023739420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8855464086054305038408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 891789698342109196) (lf 1974385) (lf 1974385)) (node (lf 1144013269854748683) (lf 855785095679164458) (lf 1144013269854748683) (lf 1144013269854748683)))))) (node (node (node (node (node (lf 155653) (lf 109955995058187) (lf 101166479114282) (lf 155653)) (node (lf 10773132750418740527108) (lf 8412724189696705167388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129789796432) (lf 909804097522712588) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 614411) (lf 1080990363735162982) (lf 8781541996272953114686) (lf 614411)) (node (lf 97318390243469) (lf 1008905279020384308) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1117019159479009382) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 1071938082557460500) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 16643981366) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1026922976333217846) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 6493992579054663139336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 8781442897289941483546) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397525) (lf 15301689444) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287591070) (lf 9371846811632964010042) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143526599) (lf 6051198665889813790732) (lf 131407143526599) (lf 131407143526599)) (node (lf 15301959780) (lf 765702101975515172) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 1597575) (lf 1026922976333217803) (lf 93465468338218) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 810742494550982700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 9150666036628746534988) (lf 14564270279) (lf 14564270279)) (node (lf 2023651) (lf 6051252713483388846100) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 119857237147676) (lf 8781560015069509140550) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 8486367063997741006900) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 7305541231908302716936) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 6494019608349008805910) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 981894675969933366) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338127) (lf 8781397851398063046664) (lf 6510338127) (lf 6510338127)) (node (lf 3244383) (lf 1071941381092147226) (lf 3244383) (lf 3244383))) (node (node (lf 4228112411) (lf 774704904928591900) (lf 4228112411) (lf 4228112411)) (node (lf 12953460897) (lf 9150666026733141884986) (lf 12953460897) (lf 12953460897)) (node (lf 62129454243913) (lf 6051225687487578062860) (lf 62129454243913) (lf 62129454243913)) (node (lf 837755296490422283) (lf 909817290991157284) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 10000343173) (lf 1080973871060746312) (lf 96764003336240) (lf 10000343173)) (node (lf 101166211170440) (lf 9371783753541599313964) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410416439491) (lf 9150593986731289870426) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798647) (lf 6494019607249497178132) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 123156845821996) (lf 1071967769371328586) (lf 1302667)) (node (lf 11216124826914795126800) (lf 8043735278220454035508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564368533) (lf 666607518621007880) (lf 14564368533) (lf 14564368533)) (node (lf 3195163) (lf 7969849206241004863510) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 131954818023496) (lf 1269787) (lf 1269787)) (node (lf 1581243) (lf 1144030862041055286) (lf 1581243) (lf 1581243)) (node (lf 1843416) (lf 855785093397463048) (lf 1843416) (lf 1843416)) (node (lf 3219847) (lf 792721500716531744) (lf 3219847) (lf 3219847))) (node (node (lf 87046201075363972919820304) (lf 864776894657511452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295867587) (lf 8486511185782886891584) (lf 14295867587) (lf 14295867587)) (node (lf 1957999) (lf 7305649320498383061004) (lf 1957999) (lf 1957999)) (node (lf 94567328563244) (lf 101166210678822) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 1368199) (lf 1035947770391609434) (lf 111063023206474) (lf 1368199)) (node (lf 837765199746654346) (lf 9371900847131911159852) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6376005711) (lf 9371981940512506298464) (lf 6376005711) (lf 6376005711)) (node (lf 136905708208312) (lf 855765298430066708) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3288473609) (lf 126455917625396) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 9150611980239078457396) (lf 3691421747) (lf 3691421747)) (node (lf 8120901705) (lf 6493947543058389352456) (lf 8120901705) (lf 8120901705)) (node (lf 3227943) (lf 828750302701420570) (lf 3227943) (lf 3227943))) (node (node (lf 120409073901723) (lf 136353669906516) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211759) (lf 136347495776310) (lf 35738356211759) (lf 35738356211759)) (node (lf 1035953273856082082) (lf 7969885227341442498568) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 12886007872) (lf 8781541979780278698016) (lf 12886007872) (lf 12886007872))) (node (node (lf 2886000675) (lf 7822320292945868685340) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696379524) (lf 8043735289215570313288) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 132507192058031) (lf 891813890684928012) (lf 132507192058031) (lf 132507192058031)) (node (lf 900818890580885556) (lf 8781559997477323096102) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 286731) (lf 125351036895239) (lf 855777393057972266) (lf 286731)) (node (lf 125905692565667) (lf 1026906484061798428) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1144024264971468872) (lf 1646665) (lf 1646665)) (node (lf 1974510) (lf 7010438369321756573716) (lf 1974510) (lf 1974510))) (node (node (lf 1663115) (lf 136348770959466) (lf 972881979022901310) (lf 1663115)) (node (lf 1433647) (lf 1080962874132054068) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 1144050653250650218) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326211) (lf 693636812966674454) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 112162668904506) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 900825483422728246) (lf 30239992635415) (lf 30239992635415)) (node (lf 51683154018330) (lf 738665111048454152) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211591) (lf 972878684917268506) (lf 3211591) (lf 3211591))) (node (node (lf 10537361549) (lf 15435907174) (lf 10537361549) (lf 10537361549)) (node (lf 4362584112) (lf 9371900854828492554298) (lf 4362584112) (lf 4362584112)) (node (lf 135805726941351) (lf 828743704692031500) (lf 135805726941351) (lf 135805726941351)) (node (lf 1138794) (lf 7453277329477995986980) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1335443) (lf 1080966172666970123) (lf 972878686393663536) (lf 1335443)) (node (lf 11879637157) (lf 8412526040109193527340) (lf 11879637157) (lf 11879637157)) (node (lf 118760746303624) (lf 8486529211176512684116) (lf 118760746303624) (lf 118760746303624)) (node (lf 1859763) (lf 7305631310497920057364) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 10469851164) (lf 1071965570347958342) (lf 647185)) (node (lf 12819226795) (lf 9371810779537410097204) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8781280757807751200776) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7453277321781414592534) (lf 3244303) (lf 3244303))) (node (node (lf 810733704834072708) (lf 126456722931776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34088820228122) (lf 109958276907062) (lf 34088820228122) (lf 34088820228122)) (node (lf 6376087631) (lf 7305676339897124077576) (lf 6376087631) (lf 6376087631)) (node (lf 3178857) (lf 738678305187987488) (lf 3178857) (lf 3178857))) (node (node (lf 6375858207) (lf 810733698457960476) (lf 6375858207) (lf 6375858207)) (node (lf 441397848425676867) (lf 8412616123096857378880) (lf 441397848425676867) (lf 441397848425676867)) (node (lf 66527500738633) (lf 7305604284502109274124) (lf 66527500738633) (lf 66527500738633)) (node (lf 954848891969896476) (lf 828755801064947750) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074117765) (lf 1026932874555457612) (lf 972881985465417790) (lf 11074117765)) (node (lf 32438747504683) (lf 9150449846254446313516) (lf 32438747504683) (lf 32438747504683)) (node (lf 981896882577490058) (lf 1035947768177016922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114783975) (lf 828759098391920660) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 131952938975276) (lf 130849266532432) (lf 1433735)) (node (lf 106114751783085) (lf 954862084163272756) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973270551) (lf 6272568599774962565128) (lf 5973270551) (lf 5973270551)) (node (lf 3326235) (lf 891795196571336726) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 125358016593996) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581237) (lf 1026943867054456886) (lf 1581237) (lf 1581237)) (node (lf 15101264032) (lf 972878683709308936) (lf 15101264032) (lf 15101264032)) (node (lf 10469212171) (lf 891813892027105312) (lf 10469212171) (lf 10469212171))) (node (node (lf 123705863938193) (lf 1035913683047727132) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609417) (lf 9371954901322555981888) (lf 15369609417) (lf 15369609417)) (node (lf 69826572574823) (lf 7453232280287582666764) (lf 69826572574823) (lf 69826572574823)) (node (lf 1008900883591462956) (lf 855775194974240806) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 9740205138888510980100) (lf 1080983766665396314) (lf 12348883024) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1008900881645305900) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9372063005305799114848) (lf 7449731147) (lf 7449731147)) (node (lf 69826908110942) (lf 891794095449096212) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 5436219409) (lf 139650057355316) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 9150620987438333214772) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 7453178234893030866952) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 720660608143589402) (lf 3162411) (lf 3162411))) (node (node (lf 8043618172539944263818) (lf 126458467762266) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216705591) (lf 7822284280641524072506) (lf 69823216705591) (lf 69823216705591)) (node (lf 57181383442468) (lf 909801896888844296) (lf 57181383442468) (lf 57181383442468)) (node (lf 13422911560) (lf 87967239110688) (lf 13422911560) (lf 13422911560))) (node (node (lf 12013838499) (lf 8486403079600620503068) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 8265123239698251857992) (lf 56629748359235) (lf 56629748359235)) (node (lf 140203773452463) (lf 101164465848332) (lf 140203773452463) (lf 140203773452463)) (node (lf 1026919677798285323) (lf 972868785286086694) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000502) (lf 7453376411968333201450) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 8855473069064303984668) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745223) (lf 9150539935839179931724) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974448) (lf 6051225691885624573972) (lf 1974448) (lf 1974448))) (node (node (lf 80999653353768227677749252) (lf 1144050654123114616) (lf 972881979425620030) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 8043618184630142189620) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 5682227753418909384712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227913) (lf 7305649325995941199894) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 125356808634426) (lf 14161240211) (lf 14161240211)) (node (lf 531458844581576726) (lf 1008911876090232886) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14698561738) (lf 6272640657369000624136) (lf 14698561738) (lf 14698561738)) (node (lf 3342667) (lf 855768597904474138) (lf 3342667) (lf 3342667))) (node (node (lf 10537312397) (lf 16107044970) (lf 10537312397) (lf 10537312397)) (node (lf 12953575609) (lf 9371954898024021098554) (lf 12953575609) (lf 12953575609)) (node (lf 1108016365720846502) (lf 666609716033650700) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 16643981323) (lf 7453340379872779288612) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 1089541) (lf 900825487919087680) (lf 7453376415266868084784) (lf 1089541)) (node (lf 11879637129) (lf 900814488306368556) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 1080980466318524500) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523817079) (lf 8781370836397368541204) (lf 8523817079) (lf 8523817079))) (node (node (lf 385055) (lf 98967589650476) (lf 108858631241798) (lf 385055)) (node (lf 16040583343) (lf 8412616116499787612212) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 6124985639985762959368) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178773) (lf 909828289865531414) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957683957892) (lf 139650862661696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325083) (lf 1026932871938015286) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 765686710423339016) (lf 1843297) (lf 1843297)) (node (lf 3342697) (lf 7453232291282698944544) (lf 3342697) (lf 3342697))) (node (node (lf 10671579287) (lf 8043591149838238384156) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 9150503900445091135552) (lf 1859779) (lf 1859779)) (node (lf 13282196222757368004680) (lf 6272613637970259607564) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1008892087498440732) (lf 828759099599880230) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1351813) (lf 1117004867103031372) (lf 909835988728627270) (lf 1351813)) (node (lf 58827831894059) (lf 8265042159511796252716) (lf 58827831894059) (lf 58827831894059)) (node (lf 5369339978) (lf 9372026973210245202010) (lf 5369339978) (lf 5369339978)) (node (lf 66528373178456) (lf 855785094202769428) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 8412724202890844700724) (lf 16174686381) (lf 16174686381)) (node (lf 531476438982475846) (lf 7453160220494521352200) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3277089) (lf 909809595080851478) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897477251082) (lf 136353133035596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482909) (lf 1144037459110920246) (lf 1482909) (lf 1482909)) (node (lf 6778806339) (lf 7453340364479616499720) (lf 6778806339) (lf 6778806339)) (node (lf 11543863340) (lf 7453340377673756033056) (lf 11543863340) (lf 11543863340))) (node (node (lf 1008894837821505680) (lf 1144000075715231772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369576581) (lf 9371972915721065496640) (lf 15369576581) (lf 15369576581)) (node (lf 69826438324303) (lf 765688909446594572) (lf 69826438324303) (lf 69826438324303)) (node (lf 1116987273641295883) (lf 891803991053746214) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 9731907717) (lf 1035951068926492768) (lf 12348883038) (lf 9731907717)) (node (lf 26391299309604) (lf 9371972904725949218860) (lf 26391299309604) (lf 26391299309604)) (node (lf 13893198023) (lf 9371981942711529554020) (lf 13893198023) (lf 13893198023)) (node (lf 140204243271870) (lf 909808495569223700) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805715081) (lf 13690830902) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 9150666023434607001652) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 6051252706886319079432) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309867) (lf 828753601236353050) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 139652607492186) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 9150449853951027707962) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369781412) (lf 74773099577352) (lf 15369781412) (lf 15369781412)) (node (lf 14228217940) (lf 1071944679627227168) (lf 14228217940) (lf 14228217940))) (node (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 5302181955) (lf 9150593976835685220424) (lf 5302181955) (lf 5302181955)) (node (lf 1144046262788145326) (lf 855760901994168332) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 1080962875944468532) (lf 7305703380186586021930) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 909820588586516522) (lf 1335429)) (node (lf 56628540203047) (lf 1116978477548781596) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 8855464088253328293964) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 102265050841116) (lf 1071961172301643838) (lf 112710479126669)) (node (lf 4228243495) (lf 7822284277342989189172) (lf 4228243495) (lf 4228243495)) (node (lf 696403) (lf 6272523563778688778248) (lf 696403) (lf 696403)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765))) (node (node (lf 29139004465157) (lf 136351925076026) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 1116998268757737526) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 7305658325498614562824) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260753) (lf 909811792493494298) (lf 3260753) (lf 3260753))) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 9371972912422530613306) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129454243941) (lf 8781316788803793485836) (lf 62129454243941) (lf 62129454243941)) (node (lf 17046790270) (lf 891802892481642532) (lf 17046790270) (lf 17046790270)))) (node (node (node (lf 1409392645) (lf 105562445267008) (lf 909823887121399856) (lf 1409392645)) (node (lf 12416491657) (lf 1026915279751790636) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 9372026969911710318676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800679) (lf 738671708118220820) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 109962706092076) (lf 111056983294026) (lf 1187975)) (node (lf 35737416605713) (lf 9371846808334429126708) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704925204) (lf 7305577260705321746440) (lf 5704925204) (lf 5704925204)) (node (lf 3227927) (lf 101165136936982) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 123158724870216) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 1035944469373550646) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 7453277314084833198088) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309935) (lf 7305676353091263610912) (lf 3309935) (lf 3309935))) (node (node (lf 53330676293661) (lf 810733701947621404) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 8855392024062220468288) (lf 14161633475) (lf 14161633475)) (node (lf 60480320979018) (lf 7453205258689818394636) (lf 60480320979018) (lf 60480320979018)) (node (lf 1116978477548142603) (lf 909828290939273254) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 319495) (lf 1117009263874179083) (lf 108864000032838) (lf 319495)) (node (lf 90068884532267570048622602) (lf 9150485875051465343020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758972044) (lf 8855464099248444571744) (lf 13758972044) (lf 13758972044)) (node (lf 136905775325369) (lf 101165002637332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 116560312827956) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 9371954894725486215220) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 5903651732698609958920) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 972859989864153110) (lf 3309861) (lf 3309861))) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 1117018059967332406) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 855758702970912776) (lf 15369789635) (lf 15369789635)) (node (lf 442379) (lf 855771897110446112) (lf 442379) (lf 442379))) (node (node (lf 1008911880453062800) (lf 7379562406379015110684) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369674885) (lf 1144019866924957760) (lf 15369674885) (lf 15369674885)) (node (lf 110621361578709332299202606) (lf 7453277316283856453644) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 98959670804491) (lf 909818389563260966) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 1138699) (lf 1117018059967332363) (lf 891817185193279550) (lf 1138699)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 9150666049822886068324) (lf 62127843434573) (lf 62127843434573)) (node (lf 3162371) (lf 81370840432660) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 15301640246) (lf 1543675923) (lf 1543675923)) (node (lf 3557179428) (lf 900822184887795766) (lf 3557179428) (lf 3557179428)) (node (lf 136354476007624) (lf 720650712538939400) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244337) (lf 6494019610548032061466) (lf 3244337) (lf 3244337))) (node (node (lf 17594132414484) (lf 131956428636256) (lf 17594132414484) (lf 17594132414484)) (node (lf 864796144299262110) (lf 8265042167208377647162) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 74773770780680) (lf 57731273252903) (lf 57731273252903)) (node (lf 15033171979) (lf 747687703466000420) (lf 15033171979) (lf 15033171979))) (node (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 9150611991234194735176) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856913489) (lf 891789699013197836) (lf 62129856913489) (lf 62129856913489)) (node (lf 102263909990454) (lf 891813892698193962) (lf 102263909990454) (lf 102263909990454)))))) (node (node (node (node (node (lf 286725) (lf 109960491499574) (lf 1071957877793341482) (lf 286725)) (node (lf 10773348923200854310916) (lf 9150593952646429409308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 9371981927318366765128) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129789796400) (lf 8781559983183671934988) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1155211) (lf 1117019160754192486) (lf 909831583702794302) (lf 1155211)) (node (lf 11879686285) (lf 1026919677798301748) (lf 11879686285) (lf 11879686285)) (node (lf 62127843418185) (lf 9150666050922397696102) (lf 62127843418185) (lf 62127843418185)) (node (lf 3252619) (lf 7010456384819777716246) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 17046683702) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 1035930175722176566) (lf 12148056213) (lf 12148056213)) (node (lf 50033349713947) (lf 7010501413119470108680) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277119) (lf 855785094605422618) (lf 3277119) (lf 3277119))) (node (node (lf 88521223397517) (lf 131956697071716) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196232862) (lf 8265096210403906191418) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (node (lf 15436144742) (lf 765702103586127908) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1204363) (lf 1035930178205564986) (lf 891813893100847152) (lf 1204363)) (node (lf 15503515811) (lf 7084360466799689891884) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 9372062994310682837068) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 6272613642368306118676) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 123155772080156) (lf 972886377069412422) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 864790091615698996) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 7453115184498247565320) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 7305676347593705472022) (lf 3326221) (lf 3326221))) (node (node (lf 117110136283283) (lf 119859653066816) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 1008916274136809526) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523620447) (lf 6494019600652427411464) (lf 8523620447) (lf 8523620447)) (node (lf 3277151) (lf 84669375430682) (lf 3277151) (lf 3277151))) (node (node (lf 6375596059) (lf 8855211860285916020764) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 9372062984415078187066) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755017) (lf 6272586616372495335436) (lf 66527500755017) (lf 66527500755017)) (node (lf 864776894657298443) (lf 909817291662245924) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 11074084997) (lf 1117002667811340360) (lf 891817192172601406) (lf 11074084997)) (node (lf 101166882275464) (lf 7379562415175108132908) (lf 101166882275464) (lf 101166882275464)) (node (lf 8043708269824413548682) (lf 8486529214475047567450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974903) (lf 828755799856988180) (lf 974903) (lf 974903))) (node (node (lf 1433739) (lf 125355869110316) (lf 1071967769371410506) (lf 1433739)) (node (lf 11216124835161333678096) (lf 8265096207105371308084) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118761551708308) (lf 8781316786604770230280) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244315) (lf 855766398881218582) (lf 3244315) (lf 3244315))) (node (node (lf 32437673631771) (lf 136352864600136) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532085) (lf 1008926169741606966) (lf 1532085) (lf 1532085)) (node (lf 15101264032) (lf 891813890416492552) (lf 15101264032) (lf 15101264032)) (node (lf 1105931) (lf 792721502327144480) (lf 1105931) (lf 1105931))) (node (node (lf 10625756967207516225552) (lf 900805692213346332) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369609411) (lf 1008911876761583680) (lf 15369609411) (lf 15369609411)) (node (lf 62129856929895) (lf 7453223273088327909388) (lf 62129856929895) (lf 62129856929895)) (node (lf 837764098019508268) (lf 1071957877524906022) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1630343) (lf 119853881704459) (lf 111063023288394) (lf 1630343)) (node (lf 837764100167843978) (lf 8486484153190006341676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 1117015860944126048) (lf 7449747535) (lf 7449747535)) (node (lf 16711876792) (lf 855765299369590804) (lf 16711876792) (lf 16711876792))) (node (node (lf 5435957257) (lf 12080463924) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 9371972909123995729972) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 828747002958528520) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 7010483408616565243930) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 139652204838996) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 1117024657037197366) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 891787499318853640) (lf 1876069) (lf 1876069)) (node (lf 12885426187) (lf 909815091028377632) (lf 12885426187) (lf 12885426187))) (node (node (lf 6644129827) (lf 8043681221830785957916) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276964814980) (lf 8265096218100487585864) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 140203907735759) (lf 909828289194442764) (lf 140203907735759) (lf 140203907735759)) (node (lf 918833289358835764) (lf 972868784883367974) (lf 918833289358835764) (lf 918833289358835764))))) (node (node (node (node (lf 548875) (lf 125351036895243) (lf 855777393997496362) (lf 548875)) (node (lf 12148121765) (lf 9150611967044938924060) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 9150666034429723279432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175186096) (lf 7453160227091591118868) (lf 16175186096) (lf 16175186096))) (node (node (lf 1155085) (lf 139647305891946) (lf 104459913527358) (lf 1155085)) (node (lf 3288719403) (lf 1116991671687888948) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487368) (lf 9372063014101892137072) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3350935) (lf 6125039690877872898070) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 116560715481146) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 918839882200645686) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033282596890) (lf 738665111987978248) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227975) (lf 101165405372442) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 131956831289446) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584096) (lf 8486484160886587736122) (lf 4362584096) (lf 4362584096)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191)) (node (lf 16107044875) (lf 792723700679311396) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 1597587) (lf 1116994970222805003) (lf 1071957878195994672) (lf 1597587)) (node (lf 12416508069) (lf 9150395803058917769260) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 1035944469642133588) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7453205263087864905748) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 131951865233436) (lf 972886377472131142) (lf 385035)) (node (lf 16040452267) (lf 7822320306140008218676) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 5534689829625983565832) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 8781442895090918227990) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 12885770304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32438948806682) (lf 1117002666804314166) (lf 32438948806682) (lf 32438948806682)) (node (lf 8523604059) (lf 7453250292487068925960) (lf 8523604059) (lf 8523604059)) (node (lf 3211625) (lf 738678306798600224) (lf 3211625) (lf 3211625))) (node (node (lf 10805829787) (lf 6862999529118679597084) (lf 10805829787) (lf 10805829787)) (node (lf 1630403) (lf 9150485886046581620800) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 7453178237092054122508) (lf 66528037642313) (lf 66528037642313)) (node (lf 954848892238331932) (lf 7305676356389798494246) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1155205) (lf 1035940073810214988) (lf 104465953439806) (lf 1155205)) (node (lf 58826892337187) (lf 9371810775139363586092) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982089117834) (lf 9371981937213971415130) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139654621749478) (lf 7010555462912068419604) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1695879) (lf 136350985551916) (lf 130849266532446) (lf 1695879)) (node (lf 16174686383) (lf 8855392017465150701620) (lf 16174686383) (lf 16174686383)) (node (lf 6376022039) (lf 6493929528659879837704) (lf 6376022039) (lf 6376022039)) (node (lf 3178785) (lf 8781541974282720559126) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 126457528238156) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581229) (lf 123152416636982) (lf 1581229) (lf 1581229)) (node (lf 1859683) (lf 101164197330952) (lf 1859683) (lf 1859683)) (node (lf 10470121500) (lf 909828290536620064) (lf 10470121500) (lf 10470121500))) (node (node (lf 123708011454621) (lf 85769020948508) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758963845) (lf 8486529200181396406336) (lf 13758963845) (lf 13758963845)) (node (lf 62129856897103) (lf 7010528436916257636364) (lf 62129856897103) (lf 62129856897103)) (node (lf 1035922481624170540) (lf 855775195645329446) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 118759604600920) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1035953265735155812) (lf 6375989319) (lf 6375989319)) (node (lf 69826908110910) (lf 891794097059708948) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 9731940489) (lf 12482723894) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 9371981916323250487348) (lf 12148170915) (lf 12148170915)) (node (lf 123709622493385) (lf 693629114774667272) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195179) (lf 720660609754202138) (lf 3195179) (lf 3195179))) (node (node (lf 8043618171440365453450) (lf 14630600794) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96111964126363120197550110) (lf 8265006138411358617658) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798116) (lf 909801897828368392) (lf 6778798116) (lf 6778798116)) (node (lf 13691314252) (lf 87967910199328) (lf 13691314252) (lf 13691314252))) (node (node (lf 15235063971) (lf 900805694495195164) (lf 15235063971) (lf 15235063971)) (node (lf 5302198343) (lf 9150566955237920948296) (lf 5302198343) (lf 5302198343)) (node (lf 1144046262788341966) (lf 1071957875780075532) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 1035926879670681652) (lf 91266445197350) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 1106053) (lf 131950724382774) (lf 891806190077001770) (lf 1106053)) (node (lf 15369281669) (lf 9150620974244193681436) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 8412724216084984234060) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 6272586620770541846548) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 94568469331996) (lf 8781623061066245931070) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 9371783757939645825076) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 5903588682303826657288) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260681) (lf 7453223278585886048278) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 531454995955236886) (lf 1026926274868150326) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14698561690) (lf 6494001586253917896712) (lf 14698561690) (lf 14698561690)) (node (lf 3178833) (lf 855768598575562778) (lf 3178833) (lf 3178833))) (node (node (lf 720662262378037388) (lf 16643981418) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575601) (lf 8486529196882861523002) (lf 12953575601) (lf 12953575601)) (node (lf 1071983720075411622) (lf 7969660049559096819724) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 16644137080) (lf 855774096133701668) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 872488965) (lf 981890277923356683) (lf 891809488611885104) (lf 872488965)) (node (lf 12416508041) (lf 954857684640120876) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 1117009263874359380) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 6272631656766815633428) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 11543167020) (lf 1071965570348073030) (lf 647215)) (node (lf 1450033) (lf 8486403092794760036404) (lf 1450033) (lf 1450033)) (node (lf 5906276434) (lf 6272559592575707807752) (lf 5906276434) (lf 5906276434)) (node (lf 3195157) (lf 101165136740374) (lf 3195157) (lf 3195157))) (node (node (lf 954862087519248516) (lf 112163608428616) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824091) (lf 981901273039798326) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018385) (lf 828759097586614280) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162479) (lf 747685504442744864) (lf 3162479) (lf 3162479))) (node (node (lf 12819095707) (lf 8264952078723155656732) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8043735284817523802176) (lf 13624729795) (lf 13624729795)) (node (lf 13282196226605860044872) (lf 828750301761896460) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1026906486276390940) (lf 7453277330577507614758) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1105927) (lf 1026937269984591883) (lf 108863999836230) (lf 1105927)) (node (lf 58827831861283) (lf 8412616112101741101100) (lf 58827831861283) (lf 58827831861283)) (node (lf 5167988748) (lf 9372063002007264231514) (lf 5167988748) (lf 5167988748)) (node (lf 8121139304) (lf 891813891221798932) (lf 8121139304) (lf 8121139304))) (node (node (lf 7600842271574581133446) (lf 105565196386356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 8486511179185817124916) (lf 106114751766673) (lf 106114751766673)) (node (lf 531476438982475798) (lf 675614716265152520) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 3326241) (lf 82469680971798) (lf 3326241) (lf 3326241))) (node (node (lf 85232590957989897410068490) (lf 139651667968076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1417373) (lf 1035953265466703926) (lf 1417373) (lf 1417373)) (node (lf 7181492323) (lf 855758701360300040) (lf 7181492323) (lf 7181492323)) (node (lf 12080701492) (lf 855771895499833376) (lf 12080701492) (lf 12080701492))) (node (node (lf 1008911880453079196) (lf 7084387479601361141788) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369674957) (lf 9371981922920320254016) (lf 15369674957) (lf 15369674957)) (node (lf 110621361578709332567834702) (lf 828759097855049740) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 1116987274916986924) (lf 7969885243834116915238) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13490004101) (lf 1080987065200279648) (lf 130854232637534) (lf 13490004101)) (node (lf 26391299309580) (lf 8855473077860397006892) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040714443) (lf 1080989262411546724) (lf 16040714443) (lf 16040714443)) (node (lf 17114775742) (lf 8781559987581718446100) (lf 17114775742) (lf 17114775742))) (node (node (lf 11879456905) (lf 14227767350) (lf 11879456905) (lf 11879456905)) (node (lf 837768498751226002) (lf 9372026952319524274228) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117015867454554312) (lf 6125039683181291503624) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326251) (lf 7010510430214329516058) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236557) (lf 125359358771296) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 9371810782835944980538) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892455) (lf 74773770665992) (lf 1892455) (lf 1892455)) (node (lf 14630838362) (lf 828753601907441700) (lf 14630838362) (lf 14630838362))) (node (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 56630151012419) (lf 8486529204579442917448) (lf 56630151012419) (lf 56630151012419)) (node (lf 9372026984762097385646) (lf 7453376395475658784780) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 1116991671687872523) (lf 7453277332776530870314) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 1597573) (lf 864793392365174842) (lf 7969903260431649685546) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1144000075715657756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 9150611993433217990732) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 7453178241490100633620) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 105563585773596) (lf 909835981749305414) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 8043645206227906461748) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 6493884492663606050824) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7453232285785140805654) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 139650460008506) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 1144019866924613686) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 7453232278088559411208) (lf 6510338139) (lf 6510338139)) (node (lf 3293521) (lf 909811793433018394) (lf 3293521) (lf 3293521))) (node (node (lf 4228128799) (lf 139654620758136) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8855473085556978401338) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 828744804203675660) (lf 66527500755045) (lf 66527500755045)) (node (lf 774704907143184412) (lf 891802893152731172) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 2483134469) (lf 1116998270033264704) (lf 909823888060923952) (lf 2483134469)) (node (lf 12416589961) (lf 94565113970732) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 8412724223781565628506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1040503) (lf 828753600833699860) (lf 1040503) (lf 1040503))) (node (node (lf 1302673) (lf 112161729380396) (lf 111057654382666) (lf 1302673)) (node (lf 62126769446957) (lf 7822338320538517733428) (lf 62126769446957) (lf 62126769446957)) (node (lf 5906276372) (lf 7453151213295266594824) (lf 5906276372) (lf 5906276372)) (node (lf 3277079) (lf 1071957876451164182) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 125357748158536) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 116555346772022) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332622901328) (lf 792708306576998408) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342703) (lf 7453250305681208459296) (lf 3342703) (lf 3342703))) (node (node (lf 53330676293649) (lf 9150395794262824747036) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 9150539929242110165056) (lf 15235375299) (lf 15235375299)) (node (lf 60480320978986) (lf 720652911562194956) (lf 60480320978986) (lf 60480320978986)) (node (lf 1116978478823964700) (lf 101166210482214) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 581639) (lf 1117009265149542484) (lf 1071965575314260038) (lf 581639)) (node (lf 90068884532267569981440010) (lf 9371846803936382615596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (node (lf 16712122584) (lf 101165002719252) (lf 16712122584) (lf 16712122584))) (node (node (lf 3288473613) (lf 119858847760436) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 8486529193584326639668) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 6051225685288554807304) (lf 8120901717) (lf 8120901717)) (node (lf 3326245) (lf 8781623039076013375510) (lf 3326245) (lf 3326245))) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 1144039658134208566) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 8781505937789120135176) (lf 15369789603) (lf 15369789603)) (node (lf 1138742) (lf 7453376406470775062560) (lf 1138742) (lf 1138742))) (node (node (lf 1335331) (lf 8412580074508629049372) (lf 1335331) (lf 1335331)) (node (lf 1026937276964864194) (lf 9150666030031676768320) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 110621361574202983892762670) (lf 792710505600253964) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 837768490630152203) (lf 7969903258232626429990) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 106507) (lf 1117018061242564708) (lf 7969885257028256448574) (lf 106507)) (node (lf 97318390292621) (lf 900818886352879668) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 9372026978707803340900) (lf 53331750412361) (lf 53331750412361)) (node (lf 3187075) (lf 1071938082557263892) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 15435874358) (lf 1812111379) (lf 1812111379)) (node (lf 3557179412) (lf 954865381221548086) (lf 3557179412) (lf 3557179412)) (node (lf 1117015867454554312) (lf 720650714149552136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309873) (lf 7010528444612839030810) (lf 3309873) (lf 3309873))) (node (node (lf 17594132414476) (lf 136354475212896) (lf 17594132414476) (lf 17594132414476)) (node (lf 1144019871287689390) (lf 8412616119798322495546) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029808365607) (lf 5534689831825006821388) (lf 61029808365607) (lf 61029808365607)) (node (lf 15033524320) (lf 7010528450110397169700) (lf 15033524320) (lf 15033524320))) (node (node (lf 29140078338083) (lf 9150539909450900865052) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486189767) (lf 9371972920119112007752) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856913457) (lf 8781541968785162420236) (lf 62129856913457) (lf 62129856913457)) (node (lf 105562444922934) (lf 909828291207708714) (lf 105562444922934) (lf 105562444922934)))))))
set_option maxRecDepth 524288 in
private def p33085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1436d86e50df6081c110925b8b3a0b1292cc0fd0275495e01783e6a4ab041c0195253836204f2928c1b101ad46262089188a35b46b412f50e38116438a927c6410c4544ee05c86012275141e2838622a49b09cc06f913ea497017411051cb8a6602e48e58726a49303b423280b88d5f1abc05c51f980ba47e2923c4a321c9463624e862293af463404c49c393860d9c4eb524583c2087a921c2cf01ad49061879140a47f1c2c348523d82e6074a91dc26b058548e6003806aa2e345c405c5237852e4502389c7450e2548d604582a301ad112e046844aa467016405c86a90e861a440378007228948c61d381d2889f0234227522f80ca0a9406b522d861e453a915c25f00220542914c6470c45487690e844ea44f00dc04c5225a3461bc2343c0e508d21a1a910c46100b20eac910522380b2488620983faa43f1c5c249521d804a035a90dc0f30c291ace35980b8887f16ec21f521986ba0702873c53b21cd485e8d1871a8d0f106402c8686a42b09b416152138d5202e2521ca43149e0db4519513ba2760b1a8a2d145044147ee18791faa42303948a7520f8a3e2d52906c3af098a0f82905c05121f9481602c920488070ebc201520981c6481e02c8072a40b00ec035520381c60a448a7520180b245928ffc38b058d47f629d8496a3f70a748a7c05922f21ca4374821f0022001c8a7517980b21a643609178a2e345c411147078e761c1a8fcc1010346020c192830f02a247948b986c6a2af005405c91570d0147de39486f4a3eb0aa42fc51f3820a46ca8f8c7290d9546368c680b8a3df1aac05c5159864a02e48ac8150a1cf02e424b90e70d5147b6154860ca3d746940e051e980b2036c04a806d23cf468c35051e5820204ea12cc32504b1478e251851f0a1547860db82a70705306e62384351835477e0418258a3bb0d8c1c651db817214840e251d98e761bca8ebc7210e121a9a8eac09523a71bd439486a4a3a3021c079828523311a2e3458720a39f239c8e6c961023e22b289cc0b9227201b28e5c73b0d5d47268b986f0a38f1ac405c510985ce0bfa376c6ed22120b0a8e2c1e5232b46548a051c38e821a5403551c18c7e46fe2938670a37b06dc1c351bb8b3e195a8dcc2eb06da0caa8b5c0f122d546de173832aa36b03bc8b65137817e031489b51b380c606e409e51b1873a03d40e951af84b646b605c91570ddd46ae3a186eca3530e2416351a78e821b928d2c6d323471d0434a519d80ba46728d0c2e705f945d637791750589467e0229102a33b00e4035469f8e8a1a7a89ed13d0589466e35486ed0172053412f5199809a027a8cbc08300ba07948c0919584b6464e37191918e8a1bba8b8d1710dc9463e02e9180a31b1aa43a1869ca317037c13982c4a2db021c021809e9347268c4dd820314151a3e2e48a188d1702e434786b28cff1b84374867f0d161a44388916c8e1f1ab405c468781721aa4356867f0d0e1a44387916da2da01ba8c4c0b907f61ab48c3c7410e1d46163709180a3071ba43948710a3030794110517f837245f60318142a2f7263c4ce85d3132945e60358005027545de34f91758e8a1bea8b7d16f017145ce3a086bca2e31d04356516f8d5e440409d46ff8d161bfa8b6c00907f545ae043818f226d45a63a186ba8d07016c341516780b600ec071916580d6458e05c9139a2721a428b0c73b0d91452e8a586e0a2bf068c09d515d8e861b828adc7450d891c2e3a1870aa2b31b148abc7450d55455636781c282db02240b64683820202e435486ab0cfe1a0c36786c50386147c0a95153820a04f28a8c6bf0e761b9a8a7c13b00d6453635d914b8e861a4235bc7450d6d450e0459142a2931a2c37451478aa616f28a2c6e901721a2c3585143855a09920b8c08902e145060f2821e82e304340b8513f858644f605c913b8df244e63a186a8a26f012c04f51358c7a19ba899c08902e10e0631a865686ff0e04068837e83eb178433a41f383e607d43184ecf9d9e3a742bd8ecca2631924897c31f0cc144b6279865ea25718dc2d38654a25318d43385127893a12e226ac64307e61352892c1ed0065448e3208670a24306f41c7511f8c9219d288ec115022618c216fc1cf0a990b4616f82d101ad446e016802f0ac944660fc82af04c5445e1568260a22b0aac13151138c4a4446278865ea21f19041b38312a21b1374612c49d096d308e00d802f07c10a060f5828104c1111e1db84469843023423a83b7089d307e082812c983b307460f859d0b52308a60fcc250b3e308260ecc1f183a168c60d4d73a21a35cc2088d64a21b441c6bb84151ac5442e16286e122131d0c37c47038e861c0a883c41b081e35a2882c0670805440e03080f500f5440639d86be83df0324067803283db07b40f78630a1ff019c23a8402a1fb0c1409650fb80ce197c325840aa1f303d487bc1b103a519963258664a1eb118424a50f381ea06c40ea50f181ea43be030842b00f51c8e3a1872283bb041409741d783ba02fc0eb50ed89ea199a875c6490cc543a607c82e0a1cf1d0c38b4447811a11d422350e5886a1422871c2af04c943860f88260a1bf10d428750dd8b1e434a86dc63b0cb1436625484ab0065435e32c861b05f9435615f860aa1370bac1ae83289f9b426c84085811f99434e0f882ab0455434628f84a30a113066243848b1831) (ReplayFast.packedGroup 6 0x3a41c581c50172148483251958dde1d1436886ab010601741498f6b04da08f47958fa501d20e2c8ed519381de05cc8b6826b1ed546167a781751cb143f6074838b05853dae37787450df63dac07680e91ecd3dae14982c3058a0e2c7b586031ecd1ba612d86ef0dea1d1439486fb0d4a0b0c04a838924791b9e137826d1b8d050e03181b102851afe04181a5064a47c40a8430b81ea0c2a356c2931f623be419286ad1e6a0e2c074832505261afc7de46c98a763f82362c0830daa1b4439d87450de61b1491546bf810608f47bd81e304da1bb412f46ad8106018c0d8813d020a39043568dcd01be09bc01e81790d7b475412e46ad81ea064c185d0f9069e45b2039c07306163f2c818900b0d5a3c4a35dc26d047a3e52356c0810d591ac67ca823d20911ab682486ad01da421a356c1e5052208f47ca908b04da096c3778745210e1bec30182c486170c2c7818fb71fee3ab40408325053a079412f86f10a071d0435e83ee86170a4c18585030d5a3c047548dd30102069418786b11f0608f47ff46b181be01740f08273007e087c37486e10e521d0c35886a50df202e404c82c508fa4072356c293010607943568e891b460c9412f86f10dde1d043a286db0dca1bec75a826f01be079402e823d1d2e00fc8c082c5040e167476a46ad861e0794041805d05261ab46d7826f23291ab618781e501060174149832524e1140e1498fb11df23a7c6e68083034a0c9402d826f04ba1bbc3a286ab1fc249247ee430b8616140c7808ea9061e0fbc35f873b0dce0a4c7ff805d047a49147c145038526140c744830f03ca020c02e91410dca1d04378825b04da3bc411e8f088a070794041805d05260c9412f86f10dde1bd43a087450e521b9437d86cb0a0603b49208ed08a070c940d2805d05264504933830f0a0608f47488e9707164852281d21101de45b41358ed5058a180c76843ef834a017418791e486173be4185831181da3f72185ce9f020206947d8832501060a4c185817302a21b2439d86f304be078c7bd823d1f790c2e077829322da466413586ef0e8a1bec1628fe3026b180c7ee4073a3260c2c7e590311e26402c6aa8ec320920c440d180e503ca0204148805d07de398c039813488170d3c0e9407387de398c072805d02e6063c7aa840300e6421c20f908a8807068c07286950e821b4c86881c287df040407281e501020a4402e8039233a1a443a1867d0dc2466c00a822108be0ea41fb907b00ce100a188c1a301ca0794040829100ba0c447aa83ef02e605d47318135826a096c37886ef0e821d1434a86ab0df649a4039413581ca0794148805d010e09ac1368f95009a027c05380bd01860c1484385030e821ab405c846320f604d4201c05d0806102c34885770e86461209ac031005e08641eb8134880701cc20684028a07017434a86e500e6088420684130aee102483d447fa492119429d86a90e861b3c38b81c7057e12521f7c1010346020402e81530d8e1b143a087450d2a1aac36880730172070c23f9086862304040d180e503ca0204148805d0622465c12d85770de21bbc37a87410e8a1ca434a86ab0d964674902806b00e602e40a98e631f2a00d420683ef08be05cc87e907b004200bc202431181e20394040808704d609b48b58f951cc601348ce809f0d2205cc3a186c302a50c2e8e18fb71f62347c77c8e9f0526020c192805901ca069408086bb06220c2c8e281571fc2020c281926304be079e0f38622a333020c043825f04ba078c13591991ef5498e37787450d5649b28e2c0e500b20c9404182930d8e1b243a0873b0d2a1bcc8e2523980b201aa35dc1a501ca0164192829323ca1aec3a1869100b2020c8bc87290dea471691c825ea387017414e91c3061e3a247568ea90102069419281e504be1bbc3a286ab238a3b4a908c08102e6063c0a880ff1c1d47169248ed0a3870a748e18ced1e063a240729262a3870a7402e808124e6069414e92111fed464e9359193238a470c7db8fb11a3e3be46e6829301060c940d2826f04ba1bbc3a286ab1fc2039402c829324d9470e18791c31d11471693591c524d602040d2926f1f6e3ec468f8e9f1b9a0a4c192805904de097437887410d7a4792937c1a50102017414e926f1a7a3fdc7568ddd064a079408080db006e097c37886ef0e821d1434286e50d56005411280b924ef0ea41fb857708be40d493ac067081549be14e805d010249bc939c32503ca49c612f86f10e821b948a0526f853a0694908d2111d5149b629680b8a41f14bc907526b9f9640c4789900b1aaa3b0c6f8805d052202040f280e5034600dc137825b0de21bbc3a087450d2a1aac37d806f24d302e41628481210d464e9359193238b3be47818daf1e02017414e807f04de47128c9d26b0102069493481a501020a748c98ff71d5a0c940f2810102ae47c68ec825ea3270a740d29193020247c4908d2111a5d47c614e805d034a020419291f0a3270a7402e80811d52368c192914104de464c12e526ba4d63be41878e88a4d702040d291c324d33edc7d88e9f1b9a0a4c192810104de055c12e91d9a3b21b228e1c08100ba0a741878ead19aa3aa46d180e5064a079401b825f23861bc28f8d14102ae47c437452679f7a49961878eb4a4c706a48a747158e121c52930c7430d85497e03f80df04e600fc04a525d8e82)) (q (ReplayFast.packedGroup 6 0x1bc48c891a30db61bec0368207058a16ac7f143119f7a0a3c11e8f7b1fc609b40f1813504b6464437d8311058945160bc9114a283458c8f85119890e115288bc40d09f901ce0258072a22b03fc35f42238446460c1fd447f81da11fa341c1a70d051a56147869493af01fc4eb510780ba451287fc05d22e11a1e04286868cff017c33f50f1833a459a35fc2990d7d09660418258a1c311948fe50dd852647fa21fc085087d434e03f91e8a113067492c4745833a480a3a1c46324451d0603f92268e7f0a5c8cb473d883a441a038c05900e101b602c806c82a302040a8421f80ba087a04cc07f0131096e041825a82a702040a941578102055a1fdc05f07f5025603f80948877021421d415581020552112c05d0449088e02e82228277016c09d4439810a10e221ec0850879025e03f8096813701fc04d473b8912115212fc08304bd0976041825c8d0b1d0434247318e821cc236dc7410db51ae63a086b88e6f1d0c909467d8e8619f239ac7430e6d1c26384873e8e671c2439a472b8e121caa390c7090e411ca6394873c8e4f1ca439946dd8e521b7236cc73b0e4d1b5639d86d48d031d14340468d8e8a1b6200ac68d00291a2634480148d0b1a1400a46818d02005233ec67d002901ae071805900d50dbe19281a505320dba818c05d246d39de080805b22bd173e0cd85ce979306cc8d847058c9644b237ac08b22311bbe04591148ddb022c88b428181160a02053c087014d028e04380a28dc3019486e4449811a1122226c08d089908ae032822a84d3022c134426181160982131c08b04c5099604582648d87022c87042678116099a202c067080901ee030807a8143021c050409f810e027a052c087014904fe031813e82d702240b54169811205a20b7c08902dd101e03384068813019c20446bd8c96197a35dc3b721fd1aae02490f0844301948694073831e4652037c07300de3f2c81881431eaa3c4c80582211aaa05041f68e628d2b1bb412d414181d2066c0f280810522017407f81750072467434887430cfa1b0c37080150282173a110d03102863d54789819b20160794040829100ba422411086ab0e8a1bbc12d86bb2091088692490868283054c8c091410ab2129419380b98c8a188a037c073044201bc05c8f031f6e3fdc6ee8081034a0a7419281e504be1bd439486cb17923dac34a40b98526050c05c8ef91b5e3c04775807f04de07948ea40b9834a1af40a080b91a5d01ae8f5806a82830a4c03181e5238a050235ec08105263ec468f8f351b9a0c940728177006e09bc35e46e5997e05e465346a9836204f6031915280df01cc0378f031f6e3fdc04081a5064a0a740f2825f0dea1ca4365813d0d2b3d0c2e783ed1ca1173e04080ff02ea054209ec063036204f400d80fb23c901be110807300de3c047d88d2f034a050c05ccf3f071602e472483ed820a0c2e0318140817303940ba91eb233901be110807322da018c908806f19da3bac05c92151c3d02e61c5819f01ca01740418293233a1a4434a87430e821aa436986fd0172071c8ff84831e3901be031806f242a0c2a037c29301060794192825f0dde1d1435586f10e821b9434a8685034a017407f86bf02ea33ec07280390172460400a806f08be15dc1d483ed081a10147af430b8526020c0f2832504be1bbc3a287050df61aac37887410dca069402e8063197e38bc072838b017246048ff837108be15dc2fd85cf0cd239dc2fb80c101a20c2c09e52118526018c68f8ef91e6a03940d28325071648447209215820a0502908c1750d8a07028f8c0e52339465607880872329479607880870d7e05cc8cac40b013d45b60a18072a03f03c40438289013d0c2e07d801b064a020c149808704be1afc37781730e8a027c37d923a844301cc1108f031f6e3fdc04081a5064a0a740f2825f0dea1ca4365830b1bba2f247b58f4301ba05dc8ca82711f1a08f48144f6b80c6494a5e4c08101f604140a881791ca10c2e7fb829d01020794192825f0dde1d1435581a506163d0c02e903d01d602e4356c465207d0c2e03181b1061604f40b980fb0d7d088603982930d5a3dac78081a502863cfc1c582211ffe374c780808100ba08f48108f83227e4932110cf3f07163c040d282931ffe010c0778f3f01d23c04040805d00c601ec11e8f8320460784110810520422f240b9913f01724514354857d0e8640543678429038a14e480f513f88ca40725e4c04301de45b41a9812c8443010c031823d1f060784077807b1e7e03a478080811c9203fc020822104d645b41a8902120463cfc80e86150a92180c29d8bc884430174161913f0dfa1d0434286e5002a08841fb91db884e40528c9c05d0de249743774f6b8526020c0f281431ed6464c6d78eeb04de475612d86ef0e8a1bec87e519383ca0a4c8c98de71e9e037c13781772329471607d81050d7e470e8e1817702ea364a8e1cdbd02f238ba8c9c1e5232609bc136919b847a371a8c9c29301060c9412f86ef0e8a1bec37887410db643f46de80df232a05e48c980451c5d4656041832504be1bd439486a50d7e001404a50fd852643f28c9c1731b7a05e47178105025a0be41828f2b007e08127b5d1931e1207940418293047a3bc41368f6b04b5464e0f2808300ba0a4c0d2832504be1bbc37a87450e521aac36886cb232605548ca82931e9e) (ReplayFast.packedGroup 6 0x1bcc36a90610907120c0e146e9862204d403786e92182030405f80ef1ada03a40cd81e500ba0a3c0418e2f238e1cdc8fb86cf04b6097c135826d0646342c1be8305071209740b981c50a7635ba941c387068a0e12860c06f026a0c4437490c10336079402e916d009603a41478083238e47dc12d922584d6065404f50c1a3e6012c9128173047a01ec0749285081a066c0f2805d21824a0a942c1e5051e00140808e971daa09b48c9825aa50703a41478083238e1cdc8fb86cf0e2e096c0e0826b04da0afc0518fa108a2124a860c1e5051e430412d826d1f4211947d250c181d2066c0f286f322c21b540a981c30a42430421490bd08c6120c7cc927f84da45d2912d2252369488e0cd86f32322458436a91ef02a6070c8fec5211add430685e853d218139ce73884651ce51ba60cd81e5051e1ba40778cbf1ada05d407f91d9064602fc06080e903360174147808306fa0e240e086cf1c5e1cda8d4c6ff235249ea8f2d22306f93e8e8bf8cd48dd3079414786e904b609b41358fa31a1601348cec09f06a2465e49782bf23f93e8e0dd804300f608f47d38fa10c0618542158fa30a9a14f44be46e9851e01740748083033646448f786e922db35b4717c4651add1ba60f2828f01d2066c02e8083008608f4374917504d609b40518fa108a211fc7d246e9851e01740748083033646448f786f30daa465c0ba81c309064792188c13503ca020c037835b06220394717916d1c5e0c4409a806f0dd2030407281e5051e49fc8ce5281a47200dc6f3527f83660394147839d24f61a4491c9207006e49f6700841f1c0949ee0f291ab24f3097c939c32306f946766f3826f006e4672938c41f1c0149be07281e5051e1cfc12d91750de216948b1526b8aee49d46fb46e9826a0794188806f03661ba4717926b1bcd1ba6072828f010609bc01b86e8a4d706cc1ce81d306960d541bf837d06420ad480fc6490ce538be80f83111c5e49ac7a7526d8aee49d2935d2591e56498e0ca9262a3b305448ec825ea4d30c8c0a85263860a0a2412e4e2fa03e0c4492c80e5026a079402e828f010638bc07f91f100721a4434991ab0d6e097c92481470e6e3d9c2328f68a03f0c4409a901f00dd49760f68218a4a7468c036520388f2102280fc1b324064974026925903ca0a3c039901f1cb205cc929525da4063e4c92cc0e5051e09b48d8524583ca0a3c922826d1c76494e07f91f100724936348869323561adc12f9249a3420482922c0e503ca0a3c8d8825b1c761bc48d191f0a3cb39c47d080ff23c9490670091831f41489e2318f5ea4470ad43395055a0ce15f482a46958a6a076a188c31101be1a546539223047a379a911c28b244d1a5618880ed1ece1a5490982428d2b01bc34a823d01da418234ac24103262f22188c13503ca020c037835b06221a548b6cdbd04de45b234ac1e500ba0a3c0419223194e09bc39f825b0aee47dc35286950d5233540d191c707f2117c6b0923b875e49d234acca70dca1a5465f522386b6488c913823d1bce09bc0f2808322d948de15a922b88f2035a913c6e71195488e0f2808306b609ac8b64695807a0252188c13500de0c4434a8cfb244e488c13688caa44f0654912c35301de012c050807b079604da34ac1e5010606cc078916b031e09ac34a838903a50c4609a8311244a33ea8bac28f22ea096a912ce2f01fe4794911cf2b047a3d3a8f2c1e5051e09b439f91e504b5485604183890d2a09ac1a891b4862301bc18892031a91484e02680f1051248460c9809ea4070e7407881b323ff064c0e951e583ca0a3c37886db23ee0174041804123264792188c31104d6064c8da51fd8c2a26528f5d03122a239da8f4c2b506f90c460378311026947568ea9066a3cb010434482070ab215aa8eac60320c1465e73a86031ce10c460f280830d2a079e1ad838e826b0c4479a80e900de04d468f81e71b9a09bc0bb80372301079e0f38fbca2c7468c9034fdf833605d401c806a83cf0d6c8cb8e4123e63a7c07481e704d609b47bd830504ba05cc20192071fba1bee20f8fe2880704040cd869124c2100c0a9425d809604dc09680a7005a0f5c10c41e780960164074819b051e020c12e81e7000e096c378919123461bec8f79207058a12047ee41e7851e066c0749163020248e434892612356054c0a8825b0c8e128c19381e684bb0a3c07491b11ef60c140b9813704ba481c2628fdf08423f8a12ec28f033603a48b18691235609743238327062546c60f1803b233b096c9129238a32f0164074819b051e020c0ba80ff007248e434886930d2e498439b86b70daa054c09181c3093e46562908508826b0c4409a5183807e078c8b8c09523a6096a09acf3501d23ef4147823d1ef63f8c13681e304b6464437d813505890c4603783111f7a0d6c6e691711ef6037c13781b3051e0e7411e8d1f006e460c0608fdd1fc60df4191841f04ba48940365183806e037c13781d302e6460604a91798d42468c91c517181be09bc0dd808303c645b61c78694876b0ed41d98630a2cf069c39b5163a2f239dc8fb910104b61a5c0039238a2a748e48a68e7686233ef41888d1f01ca01bc0d9915322c601cc7205163873a03c40d981d302e6458c8be8e9ea2c700e407f81a324721a4434991690d6e04ec090915f85ca0bf28a9c0e5051e00ec13681e304b6))) (q (q (ReplayFast.packedGroup 6 0x11f48ba406f80e601bc7844135a40e485c248406f80e6379c188809d00e601bc09a81411a91100e20e853d240e0c168d281c28283050483091a920cd05060a0804b0336020c148805d20c2467413580a308a211fc83241418282396209ac30500e6027409a8310860b03bc0398e2e826b03bc82a407380de01cc09a8fb71e063fdc6ee8081060a3d0c0cd80dd0dce34f401b84031ca247cc3748eac8e8b037434b86d5071a0702373cddd1f6e0a5c7818f4302ee0374247823d1f19123e1389182860b3fdc7818ddd060a34f406d8037080639448f98ead034640d2201c17901fe00dc06d81e5052e48e4348869323561adc12d825f04e24922182cff7052e377411e8bc91f1a05cc138918301c240f209ac07300de0274148813501d20c147808daf03ca09bc12d86f12346100c6768483806e48e2201c0e91e0207941488daf04de096c11e8ef1007e464c790430589060c146e9803702ee066c074835b00d648e4348869324c21adc2018e4923e63aa4080874521360542201c0ff0b9e04841738328860b0a440f28305006e123a182c1411b2647cc92c8dc7060a03a46d181411b2649646e3919d1c0a09ac3738173080649c490346e780a204b409b802d098a086470183d10842250a1fcc1e500ba48e4348915d0e6e19f48c7845f07520fe4935448381d2120c6e98d2f02ee08f4373803f1f051b9e148823d20463e0c0f08273012a1a8435286db234e1bfc103925b24951ab606080bf06f9120e0f2829100ba1b9c3568483194e335401e91f3197d120e074848323e6368c1378177230608f474b448381d206ec24146e783ca0a4402e86e7020202040748ca704de05dc911825a8dcf07940748291047a1b9c8ba8e3b02ee460c92086031f4d38ee7008dc704da45d43018e048907470c71d8483007a466a241c1bb2386066c04080e91b2639c4137825b22ea1bcc8c886d5090647ba71dc26d230601046c946ad83ca03a4148848f194e466c0f2829104da096c8c98e04891f03a40bb826f22e104d604e829100e601bc09a8f011b5e3bac0f2826f01be096c37891f723461a942478ced006e01b43a09175090e3c72247c23d17923bc40b99182826b0274039806f0622374c79f81351a5e06cc06f8291091e45f4754448f806e48e4348808100ba068c71d413581be0a4411e8bc91f0605cc0f08273007e025435086a50db6469c37f820724960b142ce9022813b3be409a8fb080e701bc247809d1f6e3c0c7fb8d3d00e63d0c356903ca06b0204374c101052e079402e92390d22457439b867d24ee463a356c0e3033602043568691240e107c82046ad852e01748ae8737231e117c2318577247640d2039cf031fee12640398ead1ca200e404081a3207a039c14b805d24721a443568736813b123c037809d1f6234bc02e829101ca1ba4724901d23e63aa478081a3010244fc39b8691240e107c8114073836601ca374c0e51e020204148805d0dd23cfc0cd91f121871a4471dd13f0e6d1ba60728f0101020a4402e913f09323aa40d19140893306cc8be409d9c761264247806f013a33b478e91a91e41027671d80f1232e1264037809d0dd1430693d869084bb0ebc882409da18247cc02580d924b246748ed91a904ba05cc04e8ed52186100c903840d08264834851425d84d6012c0cd805d051e020c053845108fe3e94182825ca3b7467413592591f420c140ca825ca21700c41f150c1a182442c8d4c0d9017e0304147841f0c06481c34891a90d31465e1888eeaa18703a48ed9197083e107486151db81d242fc85d84030842481a8cec19b01d2079402e828f0106096c39f919d0de246442bb91a323de481c22f83f1081a102484f50c1828239c271dc499091e01bc1ad8e3b19da430470f925924c63bc2860c1e5051e47c4348915d2356087c12f904385d60caa71dd04309321ba4860804b009a38ea8cec28f0106096c8ba86f12322468c8f78481240d38ee92c924502ea38ea860d0c1233a49649318fa6a33b489493751978806481a860d0c12217050473a50c1a4de09ac8ce504389320794147848f00de0c446768eeb03660e740e9807302e6387c8be80391d1203f492c924d23e140fe148857b0bfe442c9254499826a3be2247c06f09323edc81e80ef0d5a3c0c0408ff7052e0174021807b081a123c7a1819b01d6410c13580a308a21cdc38b84910a7640fa821c29703ca017412d91910d5a47ba247c0ef0086410403d840d1fee0a5c0f28f0300c2021c0d9839d1792076c0c781730a6a45f47288ead01fe068c8ec832321821cfc8c7826b0dd6028c3908451232e123c2fe91e92085465e22f846701ae0ad482150c18af615f482192372069126603790c11f62126480e51558e6e455224cc0ed1e020204148805d008603bc03d823d081a408c7c18603232e09ac04f80a308a2126479f819b23aa44fe89f9020a3ab1cdc90f449982e6078430180ed1e020a440d9839d03b645ac29a917d1c92126475480ff0e361c6438f81a3234e456c37f8151043e426c163519783c20a4416286fd234e492c2be91daa183430477c8f1d03ca03b411e8f211de2180c93f50c180d21ba282ac1e50086489407491d522e938be021807b062203a40cd813503ca0a3c0418e2f220e109c82a4e2f862239cc0ba813503ca03a490a819b232e03a4147825b22ea) (ReplayFast.packedGroup 6 0x117c01b840d07e215dc2048df69a1701bc0398103049a37748248ddd0272342c14b81e5240a0c9e348915d235640c48c7825f0c8a0c9c18a4e2f852e0794041805d01fe00e40ba92390d221a5c930867d0daa054c0e184a51c75377614b81e5010601741928e2f04be05cc378919123a2468c8d391ef240a481c8c7845f081a0fc42bb84091f310fde07f81790cfa054c2ac83f7094a0eb234ec1e51bce1aa41fad1451cb1093614b81e5049a3b0c1928e2f04be05cc37891a3240a48e474b80370d39093614b824d229e0c3c824810107ea342e11c8f9487eb0a5c8a7830f03ca020c02e803b240a1a448ae87370cfa463c22f83a907ea15dc93a907a8d3b47446d1448f84d60a148d88f94820701cc0378103091e055234ac4651e39123e14b81e5091e02fc07b80f301f2329c67d817703361a5466a8d4923e6390465f832301fe476234ac19b054e0a5c0f2810123b20c8c1be839b1a91123e34e8fa31a920a5c34a8ca7179233ec0bb848f0472342a5e4c39b03661bee91e86c48d2b0e6c14b80830df633ec34a8d6f0d0611946b6469587361bec0d1829703ca020c02e869504d6096c8c8916d23dd1bee0d182a7036645b4383469d8d3a1bec14b823f179205dc7a746fb852e0e7c11f86fb21f205cc5e4c48f04763e4a37dc1b3073e0a5c91e848f0d8a1bea34ec69d1bba2f22720c1b9054e0e6c1be4ddd8d3a3be46ee8e078336069c7b44ddd80c206e4153808701ae117c1cb870697933be411f8bc9052e020c02e8ddd1c823a447698e070d5e1b540e1853b20c1381e7038ed29c8308fc14b80831e9e419470386829bbb05cc23e4bc98336068c748469d8d3a3be41cf819321f11c1e14b81e5010601748e391f724f11a7634e81731c821b160d9839f054e0a5c0f281a302021ac693991d88d3b06cc1538bc91d6a0a5c0f2805d0346379c0308083010e46d406b826b08be46ba081c073052e0794041805d00de040c07b80f301f233b46aa8cfb194e1a946b6832502ee1b148ec825f1bba070c00291910d3a47bc23d8096820701bc081815599da08fc784410380e60a5c0f2808300ba01bc08186b10d4a1b6c0aa8297091e08ec11f8f928df708ec74b46db811e0a5c0f2817302ee470c67d8f55008a0c9412f86f122e61b6c1f78e91238a08ec0968f2b05f200fc13882048d6307941b786b11aaa45148fc8cbf0d523352358c297091e1ac414b81e5064a1afc12f80fb0de2469c7b586fa86df023c14b81e502e605e47568d550dca0c9412f86f10de645cc38383ef06de43dc66a4ead9d5a0a5c0f2832504be1bc437991a70e0e1bec87c83a706de396237dc23f24ce40c2081c073052e0794041805d02061bec3528f0302ab355467d83250d8a097c0e186f3232245848f791fd02a93c0e039806f1d5a079435f91f901f60c2c720c23f1d691bee0818073052e079403786fb1aaa329c19286bf23f2097c07f8cd50de632fc0d88707031e0dbc0e946fb820601cc0f286fb1be21afc8fc80fb1ed6368a37dc10300e601bc11f86fb031e1ba682481e50d7e03fc72c410380de01cc08186e91c823be611f8de69c831a940b9829703ca020c02e91b504d6096c8c88e4123dd3ab611f90489c8308fc8328e0788ca4182700c2d32369040e081817300e60a5c0f2808300ba1bec6aa8ca7064a0694043825f0de246448b991ef07de117c66a8dcd80c6494237dc073052e079403786fb1be20c9412f86f122e60fbc6d183a521f11bee14b81e5236a09ac12d86f122e60b4c87c823f20920fbc75a424d834a068c761410382e601cc037824d02061ba665382cd850e1a52081c2a9052e079402e82cd02063802166c17305991a960d2819b1ea91a560b991b5013e33ec0258175197d0936037824d08ff03440e942cd859646d2126c2cd074e379c8da8d488207020c6f88e07064a069423391ac80e701bc77c8fb100e6347c23f8dcd0d4a1ba434a8f351c82066c06d803724721a44349869724c21a7c36a8095038609340a8815502063f7429d85088d2b01bc77c80731a3e11fc6e686a50dd20a9c06d803701f20e7c0d98e41016e48e4349869b0d3e1c8404a826b05c217ec7ee86fb0d2a125a720c06f1f6201cc23f8dcd0d4a3be47208d1e9d3f15442b74e5181b6120a720c6e901b6123c7bd82391f791ba60b981771e6a03e437446c985361c3a352cef91f6201cc68f847f1b9a036c01b92391f96069414c80db00b2020434887371fba11947f0436f87120e9c1b786a924cd11fe03780731a3e3be423f8f350d4a1b2401d80391ef639040ca91d08d93038c0cd92390d2e1b540e186c91fb938ee02c91950e6d38be6ee86912472001400386be9bbb0c9414c92612356380c008825e8d4b03cc0b981751c82012c143809e88ff3ef46ee80731a3e01bc352818f1c8200e4717869108fd38be77c80ff074e3ec49308e031f960a9c0d984991d3e0df40d192689c070c940d281509bbb05cc352c06f01e63be47d880730d4a3f2c374c39f0dcf06cc0e946a59a3e47447bd803b01e60a6419291990de2468c23fd23901ce3f72039c0731f7911f614391b480e708fc037c07300de40a2188c05507c101be039806f1ffd05061da83e4813b00dc0bb806a80df01cc784809d03ca0a44037826f04b647dc35280df010601740398311033605dc8e3809b20c2)) (q (ReplayFast.packedGroup 6 0x3daa281c1b5021a05a2250c0c3018217d224cc5fd0af2176223ec38b033e01aa1fcc1a9061e04ea1fac107035e06140b443bb82d205b408a8514877309b40f19174859b06cc0ed424d807601b20a5c14b08ca11bc84f414ba17a118c85041478b0a162c318409d87760ee4318407381060a648ac406f813a01cc0378d2f01ce407209cc4190afa01c4081d14b249501be037810300e7027409c80e700e63c72054c30f01fa40c48a8813a80e7027409c80db01c602ac06c807300de02a46de8147029637c40d9839f23e61bec6d1414b83ca0c9412f86f122e60fbc3548da2828f364c07f81471be206cc1cf82a7007249ec348927d00e1051e0f283250d7e097c0b986f122e60fbc0a3814b049902a6054809d0272039c071806f1ece0a1c8b54155a4ce4122054c09d027201cc037815501ce038c7b380a9015603641cf81b309320b3491e82a7036603fc1cf81e50d610bee1da83e0859b06cc1cf86fb1c1d055604e813901ce038c7b3809d0272039c05580d900e601bc0f290871ce20c9407f825f0d7e1bc40b9917307de3b440a59060827301bc0aa809d01b201cc037813905f60b341fa8ca701ba33ec6a491f3179233521fac23f1bce038483042fb859a0bec3728ca701ba33ec3628fa285f708fc17d8de701ba3d3a17dc23f054e0e7c0d982fb21f20dbe1a5837c85f706cc1cf80d9247a1b1475a42cd859a036417d8cfb01d635b217dc1b3073e126437d8cd4859b0b3411f8f4f01d64182166c19308f904e6166813900e60274055806f06de0fb417d436f847e41240f280ab064a1afc12f80fb0de2469c818830b24c90b3609c811900e6027405580d900de0dbc36d82cd1df2329a166c06f00e6027406c80ab027204641b780d905990dbe0b98ead06de352209cc07300de027406c80ab02721ba403981e500de027406c80ab027208fc6aa9115197d0dbe0a5823f05f707946aa8cd5064a0fbc8e4825e82730bec8c282fb1a9205cc1b7813921f2380434e8df08273079409c8de7236a09ac12d86f12092140c75a42fb85f608fc65f817519f50bee0b9814b047e04e66aa8cd5061e47aa04ec07300de027409c83f505f63ffa186c5e70ce50bee1cd82a706b63c0415b82fb1c9247cc75481a302020c346e9803724721a4493083f902a20c8c3a2837d03663cfa1fcc39b02e605dc79f80f90dcd0c3672491f31d5204040d1839b054e03cc11c804b1f06078401d920522a61a443498697061a498434686d507f205440a9832306fa06cc8108f3f08f7147c0e143f982e6027c13582ff04090bee780803924721a4493082fb1ba605e42508ea922a60c3423d42fb807248e434986b70d22498478080ff04723e0c1fc812105f611ec75484a18932390479f83230b9d11ee01c92390d22498407f835b03460ca40a843f981e60e6c0b981750dce3cfa1fac09d1ffe0274039813900de402c780829d034a020402e82391f06430c90241958c4a198209cc09d00de34bc081c23f1ffd0276039806f020604e404e8f09054e0a5c1cd82391de248140ca8691033249ea0cac2970106017490286910e6e1a5478f409d813a069c0cd8f6907ea065404e8199054e0a5c1cf83f887eb065404e81a707ea381c9098fa487eb066c0cc82a7052e4814348927b073e3d3a0cac09d03320a9c14b839b24f61a4490283f5240d02760ca847b0139120e348832788ca1cda04ec32706b60adc6f38f4f071a027223dc195064e0a9c14b839f03660fe693d869125010c9e0f282971bba097c1918e4108f608e40f282971bba096c1fc808300ba120c34886970e6e1b547958327091e3e921fcc297010600ec1388da302020fe2241d205247200dc6e3447b87360a9c1b5c1b306f906561b5829709061a440f291ab04b609ac12f83230d2e1b5423d8f4f032a38bc72c4195854e03cc025809f02e607041c4819506f911ee2418691052e07948d5825b04d6097c191805d01061cdc93080f3054e0e6c1be81951ce612840b9847a894303fc0a98e2f0a5a3da20cac195226d123e29281c28907481491c920700720fd47c991d1032a39d420f8e7087eb08e47d3841f1f410dae1538297073e06cc860920506d6484c7c9436ba40a06cc1cf80f3010e0a9c383920708be035c03382391f3210647d34139820601cc03781391e260fd4247848306d61a42241c4831b5d123e081813900de01cc1fa8daf052e07946ee825b04e23bc411c8f0887eb3c4c1fa819f1dd60dac348920524723bc401c91d1031e387a1b5c29703ca45748d5903106d6097a1facf1307ea3bac784829703ca123c25086910d2e45748d586d52062486412f44a1a40a08e4778448f81e60a5c0b991d11de246c423dc26b07ef013c04f43f59e260a5c91681431d110eb603691e7012d0c9e6e381771e5509361fa8de6829706c491841479b4645147074139820601cc14b81e501060174037824d02720fdc0d286a5064e37c401b92390d221a4c8ae91ab0d6e463c12f814702961aa433e8e630ab2048c25083ad0afa422a193c1a50d4a0a5c0f2848f22d6398c01c832724710fde03780730206093414b81e5010601746858ddd04be0c946f8803724721a44349869722ba1cdc34f86d5231e0fdc73186a91eaa05dc04b81c308f6421a1fbd26107ed377614b808300ba1bc48c891a3234e47bc91c9207231e) (q (ReplayFast.packedGroup 6 0x3ff6210841720b93ba67fe826f204d36b66d68ee902f236ea6d6c17b02ea36b26bcd0af083e10746bc840d0e96019c27e90b0a22f18d433650af89c2019c6bc80611aca10343a584fc9daf07849334d798e9601842088413081e445c6bd4cdd992e32cc64881771961325e6bc8c9702f233726bcc17b02ea32523b7c2030ae11d9603380611a8e10446a8475b80ce0184662841119791a5600980070d291d5e033806300c2336c2088cd28e9735e48578ed7250a103493e84d90ef61d9427c84850ede0c743ab875b05ca15040de92770e954a1e17291aea50b35e426c87738ed613cc6128772a4fb0c7c857c6610c961e1c93e8065250a3f0a7f6c413082235f26bccfed1dae4a1c03380611af2104c85752879fb21daa93cd2050d22087439b4fed9db63f66033806108593b6e3bd84e10ed53b5e943831f24f2019476b8fed00c63b6c06680cb0eb60c3c94590949daf018c76b9287063e133493c8067019601947ec80cd0eb60c3c840928ba47a0e12943d279250d4a2631e85cd0cd94a1e031806720de416c2668ebaa50b15f483a52818042005c93fc12f06aa04ca7f8c31f03b53fbe93f8fef1fb215e47f8527fa4fe42d42bd90b6a4ff15f42c090cea4fb019c82d527b86ce448a93cc4d90a7e1dea93bc2fd07ae1e0410183570ea149ce93783e4a4e31e1c1f9876aa4df019c032926b8ab61662933c291220d19fe33f924aa4cb18ac31781faa4c7138c50252538922494c38d4f95808603bc03d46cb83de10120a8c4790809004606980c303b50016192826f0d96054400280111f291b2e365916123ee1a8c12c80070129496e28281569f2b0a3c7ca525980b606ac8e35257877e18c2112c297044949460f88262a49b11dc1df8448a49310bc2de524591c622a4920c11f12b948fe45b80931135142e0a4850aa47b192432f52378bc248c63268672a44b18dc32a44bba42a12ea911c5530ad5487e2d6856a8a13142430e85bca43318d432a52158c3a15ba906c5a10aa215aa768c57500aa3b428fec09308b114262918508a3e7171c8f5c5570b7947a61e183d50065476e00d9256a3b30d9c1c751d1809e029a8e4cfad1f7a16ec7e342d3a362021c04582d3041e0a2a081c10300d947162768658a3631d8c3aa83510e9e0c648d881490112021c6d48093226e1dc28dec6490ced46c67138778a35f19142ab862283eb19340fa51ad86b619d28d4c2eb06da41528cec35b20a9466e32285510c4546663248660a32f192c3305195891214fa8c2c2032341434621a90d0a3070b6c30a517589c619628b8c6390cb145b610a85749c3338a470c81771b194566274865886330c641a78754a2a316a43c2514f84220a2a8a5c2e505fd0c663b18351063145162ee8729238d0c661d1874f0632009c00c812d1c2e4506128878ca27f38940bb8d849f1337d41388f969bb309c41368dd89b87370c1378f88a26f0234043845ca22b154c2b64e27811a022428c4e178116385c88a817702f2389a88ace17010e022c6c481751b6943e621a85bc9dc702340448ee2a1ef1d3c3ac811f0ee9430e08c82fea183154c12884350b853b8e253851a9c2f021c04580891b4e3b8c0bd8e16a10f0db44204ee7806e1a76234869c9b73021c0448dab9b56421c71581791b7136ae6d58ee6a17b0d741c750a1804e031409f4e1b89d2436a6d8c17b02ea36c26d5ce1b02f636aa843c17502ee363a83dc04f014541962e99134a0ab0944194504183ee07e4318503d81060a3c8e3467d80ba078433e5035810a11ac39b5031853a06b4387502981f2408e0d980d6a0430a8c13e81eb04c140760d982a7073e0df2023c04700f5300e2d685a918053ffe2d185a70b3e2fea7fbc49f0a153f862a9856e9f9708841214fb780aa05027d8c2bf07193e9e0788d949f4709b48ef43b98b760ee27d0c03708a6025a7ccc50508713e561378f948def1c2437b4f95812a474c8ef4f93834604040a84f43807e3d0a7bdc2a706f93da690b84929d4708cc7514f5580aa00ca7a7c1e304e2477a12dc28f03c609b412d4f4388a609cc04c8f3fa2ee0b1279ac601058d3cae0da8f21821a04fa778c4751de13c7e0db833f055a0df22eac2510b92404a298c5310baa19b278ec5a507e642aa789c49d09b612e2784c5510ad93c0e18f8666826f041c0b44131826e006c0984f018b9219ba77cc4f11d693bc61db840487d3127426e84b887bf0f7c00f83e89da7013c22d8ed187620f82761c65f0c4a15d275ac4a7098d14462978510865b0d8c1964ead8c6a3802754c2e506ce0c5274bc20b00653a4626c85449d17137c25c4e898b921702743c55f00651436291850c9ceb18d432c46198972186432c4e738abe15740194e63894e1452724c6270a2939062f485e71c77383c2a44e2f8bd2035a707c1cd0392035a703c0f903a5380626c86589bef0afc13b4df1823e06026f3c4df0cb1377e31c85a90ca90cbe173832e9bbb07ac1314dbd810a020c5e44da38c661962685c08100fe32fe0de817e9793154c2e14745893e143a37dc2ad067e46f2374c05d0e22461c8a4870f001a492a36dc08701e2035a362c3af084a441235fc04f01411ac635f81a30d611afe35f8e8703563c5235fc1a9034a06b474546b1834e069476346a581ce036c0728dde8d3b0eac20c869587f648fc0364559821a) (ReplayFast.packedGroup 6 0x4ac608f82fe98b3169c62c52af823e229a956c11f06014aae1f9892c8fcb005c3f252a989ce13a46054843802e210a953c5ab24454a960de92a38916150a94dc1bd02f94a660f882ab04d14a5608f8f129c67047c0de8e32a523047c25f528b86ba46da942c2d50c294a0625c862105fd49f627384e9157549ce27488eaa4e306f42a1525381ce494a002c293000901ce0d280728807039c201476581ce1d926ecc59f082d370e6ec8dc29e6b03b479a503180ba40c292dc0e3038512662388498815306a40544e2b8c5a38aa923c03f2531359602e8d648a13172428450e1834e496a601c59f180540a615390288a23128c28842598532096286ec0eb21c111b607490dc887f11b421f50d3806e434a241c0f309051e1e01e8786a4231674784508980b642223a0c0db0e810636156818c8d870aac36151ff84c60abc1518612a3e30ec422451818b0219fa857c15f0a3140de0408083065d405e2ab85c29fff13bc2a24fdf82be1d2a76dc20304f13aae31386629d4f18fc3364e958c9644ba715c34306921bd26d0c0f124210eb606d83ac9af718b42cc4d79a29a01b26b9c26d21f91a5623b82af0be519fe34a867e844b07941124c7386ba06f47154b978b52168c5cb4c078b52168c6374c05a1ae27025fec52f248d275e2d585a50b5e31ca3e6c7cd180e171c60647cd8b9a172460047818f0235ca39ec7811aee1cf46bd4799956a2fa408f89ea8f0342bc93e477b8b3a16ac2d48c048eef2ff47ff8bf68bdf00dc2f74765883a14f424b475783c20a7410f474b894e145a3a3c631076a1bbe2b180328be307c437745ef81b646022cdc1b9070914b60f4822a89a717bc06a85f0890709fc1fb44178c6e195a011c2e50c45005e0318061002e008c3ab8cd68047008c00b80630826106476c4395893e12da19cc517089d005e20b840d002e14d427e80170a6a008c268874a802f105c3b28023081a009400b877b06721974278927324e10ce620684170f2613ec19c841709b2008c1eb84d30f0216b432a4339804610340338065004a005c1f1927109a2134c2cb926f0b8a1934336879885031b8c925418d86660a02066d1df23ee40f2011c39500ce008c94040cb9d6a0f82011c59b072a008c0c64057835604ea011c023019a032c05e806700ca015c19c80fd0e8e1f341ce81d302e6120c20f8fd5206e42a414880e523e206ac34892610e6e14b41be81530eee057c78c448380ce019402b8fdb215640ec85a829101ce47c40d584828f9b0ce403380650f9a3f6c855903b21060a4407392948f9b019c032841f1faa40dc83e829101ca4a5219cc06700c60ce23dac2bf07251d4611c857480471ed41d38067019a032c05e802303a60d2c1ab826104721f3420f8f9b1bf21d4480b47cd80ce3e7c80c8dfd0ea309c43a847b5874e032c05e91fe87df06a48fd418d872a06340338f6100ce107c7b143399d96107c766418d8a9206341ca859b01c600e406680cb00ce019403192390d2245a493087b51faa3b2c78c81751f263f7c1f7832307121f320c6c39500ce063419c8df9083e37f23dacd790ef50ce62cd817b031a1ed40ce839501c600e4065806700ca00841828d791faa275c0b48339066a405c83e82972459275e03280671faa067407180cd0196008c1a5835706a2098480b8297245a1f361be907c860b067407183048f6b166c03380631d663b2c6d08d790f69063606580bd0042005c0c689d7013d1ed6066806700c6008c0bd87b506960d5c13087cd1d4e09bc1388eab04723a526bcc53b1af11e1e0bd87869acb020c0f286808f0f037404b439580c2019c6b183950e7a3592368c1230d721b1a1cac06100ce358c76d853500ca34740318cd31a8e103406680cb017a015c012801700461d1c1ca8d6703561194368865d09e235a494283e508a20e8c93781d30f0e064c1a583570b4a329413080e11a5a0a5c34546d180ce01846a380cb017a0e8c94581d2872b01840338d631db614d46a3859b19f203ac030806700c6334c0ce80fd00ca347406680cb2522070c36986d122e6456c1fc8d53072a0df419183350b9e33aa948c06700c205ec65280cb017a019c0308021002e05cc0ba9291013d4a162068025002e0f827f8c627098d3b6e03080671a8e0184033840d019602f476d8d6509fa1d2c6b192851fe233e2182c30524714a6613980988d171a2c24a529784a2426a949c5cd06ce44d2945c35506411d9603092930eca4a2c6a54765a526104c3b2529380c2019c6a39281a502415a942c53b0ef53b762688edc882f019c03092850e7a105c94b8d62882f105420b8d76a50b4a1494d9296a50b019c03092848b374a4c94c859b215d4a860f29106a53f0a5c7a7529d84060c0294dc4190826432294cc59b252e4a4a8c7c297231d4a5e033927ca52b06a491652938b36019c0308d731ad2019c0308d731af6019c0308d73081e35da948cceb13af0d240b443f18522078413989d701320fc435091a724954a3e1be8d52a51b18e432a528b883241b2940c41f20b9166e2cd84c5250142be2098419215d4a166b98d7a8c37186c17f527da4fa107420f90b0a4fb429c21090aa8b37019c030859b0eb732f4736841f1cdd166e3ad84130b351d6e030875b198149de2ad8574a15f105c864459b883239f22cbc59b0c4a165a813c03722c9))))) (q (q (q (ReplayFast.packedGroup 6 0x18742ab84b909be2d824e5c11f24ae48f24d2d23713f6171421785bd0aae443455b47ad89760d2c94287ad139626f44d28a0d26ba273a4e5c9fb0b8a0d2c2179237228e47ac50547ad89764cdc94287ad085e0d144e58a3e9403136491e49cb93f6171491b89cb237a0cc419a8517093628048a38bcf250e2c5a500c11f228e4ddc9b349cba28e272a4fdc6790ce6189c19a85169397047c745914b16b91eb691b8441011a1eb457087f115d2272c8de837906f627de4f980d69397376457847ada46e10bc3d686510c9219cc2e289ca93e70b7430a49cba28e4d923d6c345246e10bc3d6854509b248dc21789cb26a22b924e5d0db26851eb63d68aab15422a8c55284e924491eb630a860d056e17141c99147037a2b5225dd337265e12ec4e589fb079a0d2c4f28a010f5a27fc5e589f71d5a15123d6c7ad0882110c04689f3180a183450485f90ab6192c1ed803303d21b142cc49fb939612ec217834b13f64d444fc4ac98b8a184a4e5cac90976023499b932f079a110c42189cb180b15d41ed8e86979718d48e24ac9897610bc0b98ac917964d448e6914b167d2f2e920914b16752b265648acc978f1cc43874a19a606184a3f5c5c50a8219ac99e861289774cdc25d834b079a0d145e387ea941347b430a47eba66e11043f592bb13e71af44f4c60d23ea18523f5d33709760d2c1e687eb13e6282473a84eb09d227a2504d10d13e127ce50489f31446139c50c927703fa30125e3c5450a92277c5e347eba66e1fac2a4854509760d140b989df079a2f1e27d92b70c2a145c313862b15af1d4433049df81f218523f5c345085e277c3f5811f15ae386c74b8bc717964d545e292570d793a5e94a87ea9c373c4c5e64ad78fd6047c99b84bb079a2b5c70d914b224e13745934e1b89b62b760de932a95af047c56b914b16a92b5e26d81bd023e05f49ac84b88fd74cdc25d83cd068a1fac8868a988fd74cdc4ef808d265e12ec1e68443085e2b7470d8adb15b21fac9aa8ad724ee1af432584d907b612dc019849b03d9386e26d8e1b25de470270dc42f1c352b7656e8af3157a139c70dc60d0b8a16f4545c61d096d277e745808d266e4cbc25d83cd0886386c99187eb156613ac90c85a715ae49dc10b8e9693970f6c74b44bb95164a144e5834b0a8a136421788a926a226f44d28203239a12ea4e5d2c115164a144e589df22b24d4c4efc34b068a277a4e5d2c115164a144e5937b22b30d2c4de89a5143a080c8ac537b869628324e5ca8b26a60d2c5028a1113964de61b391c0a503436c1a589ac9c372a4470d8adc95cf0b743094a8ba50a2a2c5738a3f823e4a0451f8203255928fe8a58a3ea503452c5ac4ae7951610bc5739351023e10bc8a58b5d16be4d549408b56a6ef047c18082ff0c3e170c125827104da37c41c6814506b60d0a573ce8b15172b9c5798a8b068a4dd45534ae7a6a610bc573834515452b9e9a88ae7150e4dd699d9300a6e713ac86d524385ba490a9b8c1bd11c14dbe55985ad244546ee32291ba9d3f080c74f44b5896a0bfa9b6d33b0b794dae324936989ea197a9b3d14b14794d9656f8ae50aae192433985c50b794d8e02680a695934d44564536185ca443a8acc56f0c3a154425b8a1309b21af250cca19141218dc8ac524f85ca493a9afc5c526014d76101915ea6b709c47f0525789b2449a1dec3bd24ad4d6624d81450a2d4d5e7488658a66f0ec499b53558aae174c2de5353885e4d4699d9146a69f051465f534d89b2199a9a5c2b70c294d2623b80d684f3024c13c53478126115a9a2c2e526614d0e5438a89244b167c9125341823e4cfe17f862109794cf615b8390a677171430652818d7a136494043bf877e159299cc38f0b8a0d6c33c533788924cd623b860ca6670d6c1c6533183fa0bf271ad2d30891388e7118e3502ee3672997c4af02ce145a996c49d09794bbe9778af2a657149c2a05329876e11d4224532788ee17e26f3c6351bcd4c962e29146a647136c73a42d985b218523f6cbc90fd94c860de8976a63f01ec121531d811a436426383b1024a00ca98dc1bd25d94c6631f852f0ce14c5e04683b100654c560698384a62706f44565255811a131c1d89254a6233764631530f89fa131a986c5a90b56302a985c1d30a914c262d684ed24310fc606f83f0a60f139432c530589da436a423c017108d4bee08c9108819f4bec5784025804a033a981c2b707254c0632092ff86ce19ba97ec63b0cad4bee5e48ae4a5f300bc00f8132a5ef13ac32c40cf819e113a97ac11f22114b0e23b82af25e907e60fc92c2a5eb09a4018844ea5cf2b149738acca5e7168c91252f1836a04340b552ef86ce2a2a976c51f0a814b9e9738ad2a5c7156c97152eb837a060a974c5510b3a15aa973cacf0a122b1a972c55101730b9405c52e1a5c230d2971c64b0b254b862e68c2ea5bf17242e98c30a5bb047c45952db8b92174c57552d98c920c323c0c2d50c251cf63c0873ca5af047c44f52d5837a1502745c49d1d154b4e23b8610a5a303440ed52cf8b8e30ca966c4e322e1160e1f985828b83174c2e052cb86c64702964c4db096d4b1e27a8544a58b13643314e8b823e3a2a961c1eb0ae94b0626f9170a57f047c25c52bd823e452a95dc4d918494ae627d8544a26b173489a52b78a9206bc0e952b5835e035a959c5a90701) (ReplayFast.packedGroup 6 0x2b9657284db09c62592572cae909be2b92574cc2b09ca2f9a572c4dd17e92b8623b901e95bb155c2e385be95b316642c982290be92b5627088d89587138c4704ac18a46174c21a90c49573139449e4aa7954e423c29e8f5a954f14e429b8f5695473d64846853b21290bce17982f500652a862af81fa950f122c86a4a798546098a53ac3d723e129be179855f0c61142621a850894db08bc3304a69891229a232dc5af0cb529a628f853e94ab1724526c5271d4d292e31c9306948f189c260865e945f17242978ea68b2b16642ca8a2d88f24412515c62b0b29286604992ea8f5b0afc3d649bd8b46105a4d1c2bf0c111eb60de83928def00cc17987468c23121c8fe44bb8c7a173425d44b9897216a42d78bf8897331dc2d68c0882cb012c04f40cf8f5a0d1425c80cf094e145c0b28fdf0ded033e99b86110972129c28b81451fbe033c1a28335237a268c55389bd15b2286457949a38c2212e47ef80cf07ae22b41a284a70a2e0cd48de8349028a268c4cc892f14334a6c5508adc9347316c536820322be2d3a308d3370972129c28b80cf0796268c91b8611069218cc1eb8a1915e24c1c55c4a19943245d45154a1998ce4c4462d49a3819e12e41e583d713460d2450c8af315c22bc49848ab89433286451684e309c2302a516ce75145731e453c935d16c928666468c7b181a16b4276865a93470f2c6348c6718b62fcc31a89a2942317e43094a0589e21512067c7ad019e12e42538517140a19243084a05a66e12e42538517019e0cdc2178a050c9618c42a7936c940b11044f449fb80f609224f5c0d501a64a0a067c0cf0f590096226802f003e00c40129316937f034c56040cf868a033a4dcceb50762014c1f149a98232452a4d1c5ad0cad1fae2af820b0ae9033e06784b907ae4cda308c3350ced08362af820d0ae9033e25c8fdf0692129c28b81650c22033c3f589a3137226a4101915f13a526e64dc89bf1499277e293853e937310bc7ef84a70a2e059437b8451028a0c8c4dc8a6f137f080c7f049b9a28e2f2414d8cbf2536046408e84c709b249c47f080e104063d3c8e98098934712e47ef86111162184449984b9094e3f7c28b816515861fac308842f12fe129c28b8145154606f499c91468fd718444c440cf828a10bc51780cf0def1bdc2a440cf937e2b945558adb019e06f49ad817e8f57024c65f46f793be074a308c3490972184437b89b909723f7c2538517079610bc3d587eb14322f246ec84d904960f647f0925503fa268c17982270ac607ea3f5c9eb0fd613642768545140926e61e589b91256488c7f085ad0406291a4dcc4a70a2e051421789b9228e17144fd8a1109b23ad408c92231fc24a6c0be85ad040606ec2a58a54942339d486b865b040616b452f49b9894e145c0a289b90a9215140dd84d902fe0e4c86b8273118d26e62538517028a284408c84c709b2196486d89b90c6e48dc5ab4a1183024a6c18082ff14d2187c13885c2937339d432c8a7518c2185c0de8cbf0b8609bc1c946f789723f7c1a48611094e145c0b2932f15861bdc5088a1909b226e250ccdd91cea435c10189a3246e26aa508d2630fd739d432c90d7142218dc91b89a28def0d24308842f0972129c28b8fdf265e059456186f70fd6451c2e289b909b228646d18672943313644ddce7512691fae5d9934714951bde25c932f1fbe10bc37b91470b8a1fac4dc84d921ae436c1018a3a93733ad442cc05302591fae0de8a188def10bc37b8c17268e29a237bc4a70a2e051489081bd197e4a6c1ad83930232131c8f884d908ee39d486b867904e629d2308c4b91fbe18444dc85530dee0f2c42c46f789723f7c21787eb1376451c2e285530dee216690f89b28fd746ec4d646f7a652165c309823510b24a02308c34909723f7c253851702ca0c8c37b88d7094e145c0b28fdf085e1fac47191470b8a28ac3088e070a9128ae1e5936e8fd7129c28b8145085e06f494d8119098e13641e590db150e451c91185c50fd616b44fd8abc8def05142fd842f158628ac56a81bd197e4a6c5168119228e2f2426391f10536136422f92250fd63f842ee86f71e9d2b5654d9347144d2b0e8f88ac181864c2a515ca2b268e2b02516cac3012628b23d5c01707961eaa550c4d915412a8e0de929b0232131c26c85410a4e267a550c1191d6928fe1b3838c942f18a42cc49f78c26165c11a842c93df18d48ba49cfa67619b24e5c6370cb1115e0bc8456934b080c88a485989b210b2421ca09264d2026314862d0b2512e625c87ad87624cd4227461d89a2366225dc5270cd912e699b844308824cbc25d89fb0bd212e430e87f10f5a0f34404808d10864d146024809811a20244fb47ada66e12ec3f884b913f617a4220808d0f5a21644fb47ad93f6171491b842f0f591fc60b2837b0f77145c31386768f5b451c8f58c2c8c3b12e425d89fb0b8a48dc2178acd23d62b2a25cc4bb266e0d2c9978443011a1eb41e684b90c3a1fc43dd89cf13de4dcc4d28a1c8fe3272c08f8e8b22962d9230ed23715721fc457484dd0c3a26968cc89cd180918768958af0897326944fd85c5069648dc21784b90c3a46f48cc83350a2e18ac506c575139b08e430a461d8c3a27348f58a16939b18ec2de855725ee27b230ec9d3139a271c31b92f6897327ec2e29237085e272c08f914b0b7a)) (q (ReplayFast.packedGroup 6 0x139c8c183db0fd601cc2ad85730642056406082cf13f50566190822b1dce0b74120407380e6139c3f583db23060f1c985880280e715d40fe834b09da0d2c3f5826702b215d427383db23060f1c40180fb09fe05cc319857706420dfc786900320de413470186c7234e463c7e0822d04624b4c8168d4d20c6016407280728c671fac27383db23060f1c401863309ce0f1c203918309fe0c8494a46338222043c99c41598aea07f41a5815909db2b6c57891a116f905661a587eb09ce0f6c8c183c710060454089810d02b2009c0a284ff108e13b43198630908f1fac13393390aee0c841bf9003209a3ae4837907301060a640d48631145a17942c685e320b23f0406b846f03ca0364883480380662f84365c089010e02ec062932689ef0b3c2f2861280e711ac03944ed8cb229f2273c3570c2a139c1a582dd09ee49dc2ad83c907ba41ec0fe820b047608b411c86cb09da165431384c703221532276d38b0b2a189c26384ed024a4d4498e81ef220a1cf44018ab910911b2e27b9277047208b410582dd20f6139c1ee83c90ab60b3c16d834b09b2130426284fd0b2a18a4319837f170e07240c4917d022e18349c181ef23a61b2c32c8c268d9739d442344f7a0e2139c1a5820b0ae61b2c09284c309ed1b2e36584d909ce0f24838821704160b3c26384ab2725211e42387971c1d1b2e838857309ce0f2411d823927220b7410b80a3045a082c0fe834b27160b3c16d91f9024a13140f786cb23e2200a8fcc0a306fe05cc5c3864f039206248be91f9098218c4306938305c6474c99a8e7505fa23aa9c9c1ef26854e4683881fd05b613b411c822d0476082c10b834b27160b3c16e84e707924e4426c935101924d0a9c8c4ed01464e4409284c50d964c5c401539181462e1c00893438bf2183299ad171184d41c616782dd05b6139c2ba83dd0abe08ac773c32100f60912768d15b0d2529f653e934289cf139c30a47e58b1a18c2273c2dd09ce0d2c3f282170ae608ec116823907c23b441d78e9120f64e2c27d8802970f065c0a293351cea247c4cc88d1170e23b26f5c36311dd200e8389059200637ac6a690631f8211a420c857d01b60a5c33f44e789ce185227bc2f72671139e611834b05ba41ec3f281fd042e15cc105823b0472139c1f08ed105ee0ebc1da864f0aee13dc6f5907120c641646a6906901c23b9a3f2c2db059e49dc2ba862d0c4a157c17d822b00921f92273cadb22be139a3f2c321048913b63f2801722be200a273c4ed09cd4e3e25384ab22654b4606092d097c3014c0994b6996d22f827c6c55f0ae909d612882749f0709b41c64dc79b8e3e341378f82a71b370c7f98dcf04e63dfa969c3b125a6113a518c36706c628c2985c15d26154e2e1518264a7130a8c130537383d6099a8fccf0d1f82400c82691f91d714d9e0db9132a66b24744cb88eb119e2e1e128832e96fb4cd45be84eb170d4cd627493729d5311ac0a54af38a5e149c62244ed95e613b499a4a7da6ce29f25d3c6411d512da65d3835d16d14e1e1b1838ea0e74134837866b20e54e1625793838a2a145c224815d03dd4e06251849d18514dfe0ad8516a4df18a493782f2a66b2c8c59384e9165d2c7699a8b1c984f2da46468c2718ae10d40aa537da1b62cc29bdc36315f94dde01c806c9573138c55c537389da2de29b7c1110c610e0e06080bf07054db61b19064a6cf32341288ba6a6cb42d47f690caa6b7104420f8d46a6b30bbc1788032a6ab030406185f8a6a7336c2688d68963b2dd41b68b1c8a7b412c29e8f4a83f307e41345307a60e24ca9a8d0d9006604942635343974e0cbc57c44e789ce2d0a99ec35d123d4cee293852f12d13a1e26d8e86a673193c318533796da0db4588533586ce0d8c585432986c60ca2084c109021618c2993c1db032d4c461b191348c17121c305530b895e145a984c52f153d4c1e26f8924809b01340515303895a112297bc4df1181139626f84e512714bbe4b284dd128d4bae2cf85a915d54b9e1c992b78376153294dc6010d154a5675c906f09a24162940c0c1017e0e1293ec3af080d474e23b91d2808f091c0238240a4e316846435263854e0e122b6c56d0ca9160e2e38582a4af4d7459152558c964da218dc31b0cc149062a980228c0f16742e38606a457436c73a8b5ea44b0b9486d84d92186131a377c5610ddd2ece2b18bb2a43f137c4ad521d8e421b5a30fc20305fa187c2b752198412084c0195115a3ae12422b6c6170ad9181e88a860704da4312066c28f019947d68af8b42a3db3ec446751eb89e648f28e9c08d243947361729228a38b147c4ba517589b6309230dc61b0ce145668e0898aa257457c47950c58aa616fa7acc06724553d5e01884b09d5b080c17e41e783ce46f2753c2e5094648a274bc31d23313a1e27089389c37137449e4e0782220c2a6d1c5c513452b3621a8954958b2afc5628acd086a4b9a4e7c63f0a4e273a60bd277182e198265fc35b2379316e27c923c985717249804c1780aa156c1f083af045e16625f9c6290cc12f9e15f8606979f17143394bcb8bce183225ac4b5235d2ece113859894f307ac53c4b53803a00c41f04b398092090a273cb5309ce2cba56dcb3915762b6c2738ad096732ce493e84ed155d2ce655984eb158d2bce59c84eb164d2bc64bf894709ce2592574c0170ed5) (q (ReplayFast.packedGroup 6 0x9c09f80bb010e00640448d41100e495438281db0266065c87b8caf196232cc6488cbb0346344a403c8451042201c41a860306ba355a6a0c02b003210342088d4122220f926a0c0c50176021c04481db1aae32a46778cfd034a344e0bb800499cf017c046807d011602246718d2f1a56349c23483ab034a0a4c387918707f61044698425983ea09648cc831d0eb1096643f888d0ff20d1c16988910b5615dc41f8089068e20c402f808d010e01f4045881921420d746518d5519d23344695846907560404128825707f61f5c386820f0d0200fc683424b849602346a4808919ce46647138d4f10dd092e0df824b04b20dcc18c4cdf810e337c64f80ed1951337e06f80e11a7d16f6043808b193a038469842598116096406280271a6604fc2688ccc84b309642cb85e1018e031405d801900520c741be834905c238ba12cc087011608bc119828b04b2327c68282710ea90966043875504de09b464c424b837e21fc4468553049617142f088910b5616f44468e2710de15dc043846907560fec38687110d3e452412c918f086a337c2828cab1a4608bc1198d0f16fa350266fc0870112338464a822f0466337c5be8ce484b30234045808919c634cc28291808497021c0458597045e08cc14587d7049609642dd8cad993a340c1398d2684b332b46a182731a25092e04680870116329c1258d2e837f06fc12c928ea53f0c946a9528f811233ac04692d2a303146443742598c9619840458d2d010e3a5418e8259046608bc69d828b1a1209b43aa42598aee0224675808b1a5a031c0628019005234740f2918f0dc646448c08d09043209ac1a48259251d46060458d2d03ca02246758087194a031c0628271253e0964191928e837f031c014878b276a4ecc3c285a1063e08ac68e808b1a5a0a5c0628027027e334c0448ceb010e32940468d6101761db43b4918103b61dfc67c8d67037e05dc2358682a76b02346b0888d011a021c22e802b003221541f384351dc621ba8c0c02b003244dc8c0842ca5a71464969886ea767466406480c7005217e41158d6b9ad615ec68e52e3811634b40468d611ad616ec44692e311054ec6778845ca75f00c401782f6a75b12b428a42e985d2046c17f53ab92fe12244aa51e7a3ce1d029d4c8d311ee047c44d52eba5d62b7c2d18ae2a74f43244bc53a583c24e8e148924aa7431194929539f88a6494a9cec9450b5224fa09cc03902714e6e475820313114e562ce8988a67717a430751c5a67647144c0513b81da44ea9c9cae123e143268648977246e25f49ca939312fd4e569ca923712fa43244bb831d11f623849cd85ab127a1c14323895b093a49044bd539b92f643249118976a72f0d741c65395a72a4e5a9ccc10900654e5e8cc897ea35b17148d65395a19225dc91b897d272716a49c9510b803a442a9c5c0e52409432686483d712b60f349c58c5b12fd4e2e26f90db11f543269c5897f272a43229c5d0c9247a1c1426c8c2512b5432691b897d1296156c49e84872722231486485af12fe407c74a85c5134624a2864c55b272223144a5923712fa24f424390c912fe3a5486a8928a193252c91b897d127a121c32884fd127a4e2c864539591f618ec32c84df07a2256a9c9d2fd11f54e461088574a717103455c5383864209022c1c5a50b0546061f384ef07c541be02c805b00be334a772c0e50c0641ba0e2c53b038936a602c80e5051e1aba5ebcbd71dca36a22aac27300260024371868d040e15542b5410b820e042c28b4bd782f636a25b9d0470afa3ee2374c57d0dd1088e2be829d04452c665eb8b7306da2c62863c4712301429606d806c9fcb19dc2694fe3855e09a2716ce1d1fc6428c2c090c69c3b38747e985791fc938762be857b214936de6c88e2d02ee38726d4cdb702ea36a2772c1791dc94d4643f87d704061fe299cc02b07c54cd6084812ca64f04040a9531da08209826a7c5051a9d4b4e6b385051ac14a5673e84131cdd384e7098e8309a239ba93cc50102d5491e2be867ea3f30a7439b51d3875611a41fd5193806e01b28b7c093119d45b60b49073803641ca89dc295227544e614b8280a0e700bc1f15071806200bc17b83b4a0df0a3c16350639f760c3c8234aa791c2149c4764aa3954e2a8a82cc045026540b607a81daa00745f418580bf003601ea7ecc475076e49d2374c6e907f6003c00991069acb24d44c081bd1165177e23985de862f016c02e8316850335941404195863a08540ca85748adb16a42b644e9918a13a44604f35890e18126e3c055262d092e12582711b8d3c362c0857b20b93b9e0d781689da30eac234805f010a068c35991ef0e2a464434f843923be052404d4eb980b244e23c9c03901fe05d407181531da201b23b9c0ff0336054a3b5c5390342496a00bc0170ed63f643c984d9002e1dca3c9c4d922e21e4a717c2190485380e072806c9a9b038c84480391af1309e26c917098470b9c311431385d60d741894b87852a3cd25bec0df248d2bc602e927887e3017c1f84ae98522464a56dc05b22dd1a0e040868294fb014c611812e93f7192433982b52379211e10892769007011403d46338c9a17b433a45738fd647a2276c05307c10dde0e8837687230afc1c844e78bce38ba1bbc37706ea035a133c55b22d90566291912280e70d541ab84e707ae4ae427383d715d2) (ReplayFast.packedGroup 6 0xafc0668ce31a5e33342d881a308d22f1a379c08d010e01f40458089193a329c6528c95193e326c64981e508d2068c9334437810e1bcc21b8749994a15f464d46f39a7615f468b4437a0de0324063808d00fa022c04480cd0af215f468a8d1f19c2332c692826f051e11a40d185f30bf644f2066d06f011a022c0448d611a5a33ac68e8cd3052e079413781a302021f448ef80cd0de610dc8b081568653031c062837d069e1fd212cc0c7005205541158091068e09641b987ff0fc60b94998824284b3096404841558122001406380c502aa164c18c87d325061fd41b9883f0f92466411783288b27031c062926b0c9a4a0a0aac0050ab602441ad80c7018a0e241c2864d0b2616642f0831902aa08dc8cc88911f621f5a0aac0050122031c0628389070a156c32685930bc20c641be83470a0e0552194c0870116095e6568257193209b464f425784de09c46824155810e022c40c87f911221f5c15f8d27193e09c48af4091800a0234043807d01160224140815506521d2440c888d107e205c3db90a110621f641ae8ce91a56328c6aa8d3919a20954128825701be11a41d581a302023b443579157086a458404881528f6f021c04583490f6e1f5c93b822f1a5232841378d36902f001441f8819018e022c0148089110e08ac4038831068e0d0c3fc862d102b4d142ba48078fb20d742be8d1a865300140aa82810192031c4038507107216f4194911e900f00144038507223e03240638328900f00140aa80c9018e141c2fc85bd0c1e1fba2dec0c7019217e4014822b0b7a35aa3f7c0c7019217e444288891026220c2e483671abd092e12585bd11051f6604580891a5a4a7c67545bd8afa16f2283c55b0c9616645369276865318542f94155865205540dfc807233105560df88172142023404580890fb20d8c410881505d619040ca8835047a08c49a2866102aa1fcc325832504a21fa43f78eff0aae141a41ac08701164e3240ac087011620541288dcf1fe609cc7bf823d1ff5208618c87548fb3206c41083190fb1208694b888e902f205c3b148078176006440341bf902e0a040df881e902f022c04483430c5218b43308811847a15d20dfc2810ffe0c6441e87c904a202ec00c81bf100f08f403d842b1d8506fe41e80c9018e022c8cc86611082192c1b681bf10710ca60638029065208ac3e9c23124ed0ca618c87d7050220fc44688190fa6221c2ad87b70b3220c432682eb04a20ca444a47d3907e022c04488070fa60d7441883430c5a15d2403c1fd042a457c3fc4319810e022c8a74005863200123e9c08701162dcc11e87d286330c643cb47f5818e03148d8837c8fa70a2c9c687d68f7318a46bd47b78b2e022c04483431c56285a18cc3190192031c3db91990cc2192c9a147b78632142611f8614863302ec00c831921de48f2192c08d0112189c28d4319818a14240638089011618a494183430176021c00c88070cce08fc11e8319063a0a2c03d92c7003202ec03d808d0c4e022428e808b018e031431492830686192c2698087004e0c9481683cb20b2065c87b87b7104e204c43a883918e61ee23dbc7b71102167444947b78f6e21ec40b87f526ba1f4a3dbc0870112065c2ce85cd1c461eda403c08d0c4e022428e864b0176006432e880721da01ea403d137064b134c19245098cbe02ec00c90ee864b0c94284884d0b3a2142284c08d0a12224c43b888b158221b2284c59d110221cc43c850910c50c964428875110622244328509109d06fe2fc85d3202500160028325037d1b9606380c90bf116f606380c90bf2031c014822b011a347c04585bd1a4a15e44414325864a15f43c54325804e0314063802904560c9409f8cca864b031c014822b09a2348a125d0a1018e00a411580c9011617e412583250b7a15f4409888906da209a2decd150b763492192cd2b0b76357a125c0c7005208ac0468d5519aa347c70e830f10250016002824b04b3031c0629282849715dc0df808d010e01f404580890f2e428412586b104b2324c6668cd919aa0a6423783ab19ae017c070918884b3465c850824b0aee021c013808b011213446558cf11a660c9414c82590e1a46448ad8f4f1f26343c0b981792416330a12cc08d1ade0eac23483fb082235d2125ccd109a2356a111c3671a8900162bb81bf049607d412c800510fe223444885ab04460a061a783452361088e43f82f9107e088c1a4883100be0234043807d0116022440c90a106ba328c6aa8ce919a234ac23483ab0202095c1fd870d0d0200fc7f04223907e224406380bb003200a417087d704324d4415f8d04800b466400281a5868a0c62002d19905f207d43268577018e031405d8087004e0064014813f04460d2c1a481d3025a0b8410c8cdf19ce00146e18db90f3d001666f8ce7011a022414c800519da33240d48280800b337c6738299011a021c0d28281194e34f437280048503337c673805f00fa11a41d5870f230e0fec2088d411a7d088e0628027027e0be42bb808d00fa022c0448807046608e43b1822319c634bc69585bd1a2a340c0d2846903c20a748834223811a021c0448223194635546748cd11a36341c1d58101052e079401f828084470234044832519c233b4664846907560c3c40888170b56088a403c5770112337c67388071a7233941928762900f15dc66f8ce7018a)))) (q (q (ReplayFast.packedGroup 6 0x125c2ee85290c7e0da4338423180260024300829501da1c04162826b0af210448d191a700da492c6488d870462361413685f11b111c062bc8411052a180407684630df21c0439a87210bba125c2938d988f8b362c14a80ed0826431c6c387c50f8f08bc6c647c59b16366c2bc84130c02118c0768d85007601b434c869b0e4e1c842db92cd092d1ede7958d808f5f0bac82a47a997ae38623c8c7910f3e1e8c6ec8b688f472c645d0835d16c51e7e5af8bd506ba2e723c8cb1d0f1637643c6c78d162e0db45b8478d86ce0d8c582478b96320d9c1b18b068f0b290c5188a4106ba29123b8c61b267a24d23b6c52d0491186e30d89068ed32c745b44755962a0db45b741c181c60702274c4e9119d164e2c989668e93230444b811f11691bce07e8ada88f7068c8b086d508f6054a30dcdeb11e116c620c84368b274b74476450786c60d9c58144bd822605a21b9c36726f50c965a28b8d06ba2f02140c0f70497012403d420f803a00c41f241a59aea10648544005800a0d540d24005800a06961408758800b06941258155068e083c19280050ec6055406380c506fa36e41ae875e800b092c77187af25820012192c20f0f52385c1a3881f06a60c94128883c864b0d343e4424ba26e0a040d2802700320c94096824a864b44dc1a987790e9e1d541a3832522821d8a192c3470ee20234043808b0112024c6e98da7086a0524415424b8fd21e8c3f387f3086a092a140c2f9034a0014013801905023b8c1928173025a092c1b983d707961e142d6876c86e71de43b884350f19092e04680870112470c1258eeb02f636ba192c1a5010e02243a7819702320d2c8848762863313bc2a64281834a0be400c80270266021c044819721ee0bfc31082e5097a202a125c08d010e02248e18e1e834b0a043c881a5000a16a42d78785079a1db20d2c2810376031405d81a503a60d5c3c887550f6a1da20d2c325039e0dcc0d2824b0502001487b83d10f2216bc3b641a58032009c1258325039e04b471381a5074a021c6c6808d1cb2022c7238e4d063209bc3e887cb086a22fa1b9c2810f2245440024325818a02ec0ed81d5069e0d2c8d842d389de131a140c2810376185415b83930ed1092e06280bb041e0d540e941559dc6009c00c927e800b1e5c00280c900561b1487d409184e209bc71c407d8292410a002c59302aa0d1c06380c5005208ac107837d000a20c440f8827063a4664419837316e500160aa820f0b2600140348091107e01f441c420f868e0b4a048c59302aa001403483890a0e1e5c03ec0c7018a0d1c1be802904560324046808b01120c748cc82450b62083c1258661064a17e4716807d1f9a141404887ca8a0f031c0628155068e0e241be8593005208ac0028069110e204c18e835d048a141c10787cf04a2220a2c9c1550b2616f618e91968b6316c484387fe8b630dcc1ae881a8a0f021c04585068b2715dc0aa8347000a021c045883110320d4c8d887d70fea20fc1ae888d04a2141e6e7803701b60234045900b0d3a402221bc0370b724294399869a82ab00140aa879686e70d8c1b387fc84973c442be8ef682ab0a0406380c5010e009c00c808902aa092c0cb834b023204cc1be8ee3237a141a125c281049646f41b9865f0c9610da283c7590ef21da43ce87630a5e0d8c30d443786961da43ce87630f164db43c643738056006406280bb03b613c427a8329a26e0f82125c0c7018a0dba0aac281018a02ec0e98019004e04b412590f7010e022419484f30e9e05543b6424b8032009c096824b065348f406380c5010e02243a7879d1e061d7c1c2876906ce36aa125c019004e04b404380890e9e033420c876d09e613d43ba8f130efd088e89f8e14837f36cc77081791c49055620c80cc8123208c128886880fb01f42bd85791f5d01f680d857d1f650016002807d0122055411d927682ab156c9c881bf068a055493b822d0b2506fe2ad81bf272246c20dfc55b018e03141be939102ab031c05d82e124ee07d411c8507103220fc1118894812301f400280c7010e022c014822b0122055414083290fea092c0df823906e61d2421b85b104e21f143e388070f9116c6684857d1a0110de696857d1a290dce3fa808b104e204c41c88830f9e09441ae8d2a8497055419487f5000a01f404880c9018e17e42de824b25c50ca6002807d0502024404580890652205c1a186290c5a2b5a194c0050176031c0aa807d05020d2c1a38091005208ac062802700320e140df8239025a074c3c58087011602243a483730afa34b4684832919790dce043808b011234546808cb5065309c464b879e837f001403e8091018e00a41159199110e34642be8d4682ab001403e80910192031c062834f27220b5431285f306920df433a85bd0fde20e2048c23b047e0adc14085750c5a18940488661018e03141be80290456206441f8831110e0d745b94091818e0314045808906860d6c1c29199071a20fa03ec005018e03140488155065201f40df8373250506fe1948347018e03141c281bf018e00a411588190ff24d149c142599dd23792066cdad1b6d01f600283190122055419482590646031c014822b018a023403e80270116022409f8cdf086e1f3c37980cd1a7634f46938ce51a2e333c234829703ca068c88340cda0de00142b3808d00fa022c04482b904de) (ReplayFast.packedGroup 6 0x84013821d01ae20d406c80f91b2a32446c1819d02762b6c88080030d2e01b420f8d9a8e1b21dc6c340b381663672384c30f043d1bb61328d9a8b130c8c87045298db23652199c57b1b350b5e10e917c858b16242c88630816700bc43140af815e02cc6ce829510f504466cc90e11b2502ce057828d005a08ac05984791b2211dc6c983ab1b32365405780b701f600bc00d8021004e15dc6cd841107f61c348ad82c506460bcc8708111022a3602162c0b30bd60a34016821d04d2362414c83871b1d02ce057828d0042009c016821d01ae02cc1348d89051e362c16b82c510710b5e16e85f28167009c1468021015e00bc00d802d05e602cc11581118b0e1f92059c0af051a00b40888d7f10d208aa057cd87053a0a5c6c78d890666361c1488d8b043a009c14680af053a363c01080d7052e362401686ed05ae0df2057cd87053a363c146821d015e0e1c14f8d9d08ee364c23c8d91075636646ca82971b120a746c780b701f60c8c19f8d8121c21b1c8c38821103d02be14f8d9d08ee364c23c8d91075636646ca82971b120a446c5829d1b1e02dc05a80b3015e0a3407d802d0cd2098c134827d06460cfc6c28d8103c2141487086c70d9a1a14395803b0a66324429d85288dd7068441f452b8af60a7c92586eb0e421c242954879805a087424c857710f2089c6c3487990ea1b640ef8029043a0a7c43c8083010a36246c982a303d611d46c288351922492c8ae8691240921e614f84670db2077c8834875835636623a1c5770b1e1d0c6c8484588ce0a8438747398eca360c23c84290e7215dc2044739852203a40f0924b229236642329259010a1ce230ec0e300d908764228c91043a103430e88751b21211610e8d950c3a3644069841d108908766ca882704391abe21486ba843b1abc6c781b91afe366410e84cb1b2d087610e8c910c3a3644214887581a602fc50b46af9b2a1b6410e8c91111221e46c188751b0e01740cc829d0d5e1b546cc853b1116071a50bd1051127007c03d488b8716201a444c61d1b22034c04280811b2636041db81b51afe366426591050852365a10ecd950db221d46c3821d0102000c0058d81036a06dc6bf8d8f1af20fe210ec8791b06365436c821d10ea361c0cc92331b320a74148853b240e1a5c36a838d038d2206390849090f3365436c821d10ea361c0cc8765035e06cc6488d811b1e020414e92328db3039c07588808a531d946c1421d8aee18746c8821d1922109c30e8d9101a6102210ec5770c3a3644069821d0a52102210ec8751b0e0a7410e8d8f111621e2294c6d91b2e366c44480030a511b6630e84251b21187643a8d870c3a35fc0dc8d8f053a36540d88d8301d6224c648841308c619fc2c08d9d1b2a18746bf81b11b0603ac23181b51b0202040cc88751b0e01740dc8d8f053a1cdc38b8d990a76224c64884130922114441f85fb0d5e1b6406980d10aee17dc33485330a0214142258d92912718746bf90031b3210ac2648d968eaf0c3c3ab488f88123642445d14d240d222643a8d871b32108490391a32062363c0dc84cb1afd14a643a8d8700ba06648b280811b0206d40db8528910b410413445298a52363a43fc41f10fd21d643a887a910703a407288819b061d94648487581a2363411b822f1922361444086990dfe220c6c788751afe06c46c18d7321fa36241359250910706e443a8d7e858f0a5416348819b3621ec06980e5240e108420c887290f306e40db88791afd21fe2328eb890f721dc6c548759b32034c43a48799cee360243bc2331b190b1e2ff82c690eb13442658873908a3642295c29f08be11d42ee8d991b2a364c20f80e70f9614ac24b486d81ce3ae2434c58f10cb18746c848638b1e214623c9274909b12240e383650719208e07c8dcc901711e42f947b7846e36323b2c6ab1b2e012407a807b084e202c6c8458d881a1022162c0830b1e364402f8d9b01b2030c05f80c101760b1464880f5106a36546c18d8b08c6180c147826d104644f2162c58f1b22366c06c803b083201b434886990b1a1bfc6c5828f04da0b143018d948b1b36542c6846308ce36442c78d9c8b1b03e46c180d9017e020c3b28d910f6e0a6c6ce85870b1a2134427c61d1afd213609f810f26dd1ede02c90f10e6e35fc0cd87b68ecb03e46c18d95018600ec6cd841f102615dc348869b22ba1c844208d870b1e36746cd85fd0eca21163628d969083078c14b924a907f1194873483da40e324241ccd8d045e361241ac06101ee035a419c19f05261cda415c08305321c3a413c4651b310ed61da8f54904706640ce819b1afe3c846c048218822366a40fc3fb103715f46cd48178076204e073806c901713246cc48079b1608fc6c647ff81da180c24b47fd8afa492a3f9c2311b351fbe1578477089200c4134834904c51fa613682c48fcf02ac24947e381064a823eccd891e3e36023e9c4671b2909962bd87d1010602040068d891b0240fc19f82ad04d609923e8c291220e3b5c0f28d850f9f06346c441038006003408147cb810a118491947c988c21ce635d8d928e0311449944529a45a35fa24cc13f1afd08c63808b870af2104414a860101da118c02f823107f61c448c387270e521c6c2d985b70932177424b8dbd0e1e0da429591288463003c300829501da15e4208846300be08c438d87390e1e)) (q (ReplayFast.packedGroup 6 0x363c0d480b11922002c006c035007636140f48063018202f405d80b119220084115857700664c5c1d78d931b221a1c6cd400b85ae35fc6c781a90162324402c806301b245946c782d71afe000c006800b1b0a003c348915d0e121f1c6c3400f80c6036405892391921002e15b80b103fa090c0318d8f027e360c7d380831b1208842bb80b11922003c00582d71afe06a403180d9240a040c34886990e161cd437f87431b3a366c2ff8111170d04fe0588c910102360400182d71afe06a403180d9004208741c5847d240a05cc348869702d21c0c36a83231b32071c2938370820704ec8a69204815f1074903406380c6019e16b88751afd018e1188d890116089409f8d9100ce018c0578d87052202c4648888300b208741d781f10e1e02146c9847501ae0abc6ce821f0aee040c12fc40d0d75087e0578d8706661e220f8c13f1b22087c882821f044a04fc6c88063015e361c44184751b260214203857703e21f446c742319b2a089409f8d9100c602bc6c38291016232444418059043a020c0f287e3207a1c3c2bb91f70e520ebc10f8ef102a210146c98d9d01aa16ec300913b04be176c1c483630e0e363a10fc0b11922018c206821e83e3089403180af1b0e0a444418021043a099487f413f9b2a018c0578d87052202c464888830826118c40d867e815f018c15b80b1192202bc1598d9d1b2a04fc3e28d90827f08c405782b31b3a018c6ca82b11b1e0aac6c4828d110602c46488d9b083e07c41148d851de204fa118c0af056636740318d950556362404182b11b1e0a340638065110602c4648840d03e236140f487f31b22366c6cc80b1192200840d6887f006a0ee20f8c08300b200ec13681e300da1a4434c91ab0dfe096c8ef852905860d842e58736827f07a40588c91015e0aac6c482b31b3a031c03280211b2616ec02a8033075e364420c857904523002057cd9500ca018c15b821d1b36001406b813f03e202ba09fc0b11922366c0318883004208741188d910b1e11d46ce8d991b26089c09f8499058d08c62bb845f0162324420f80630c06220c10e82311b3a11dc6cc8d9324421c448c386ff0e361ffc86e85351b06076c1c48ee505923624295c26b0be114a614787e8893306ac6bf40639b16018c6cd4401840e1b7434c40638e1a018c002821d0af615f46ce8d9107f30aa47ac406387f2019c6c88063109d0fe61fc8d9d000a08742008d870a5648d406b8d890a520a9c041918f1b1e469c3e990311b31100624c83f91b3a001410e922f015e117c010840107fe36546cc8585006a21e40f74585816232446ca841f0bfa1b6440986990d361c9c39085b7092e194429a853709fa365a24cc70d07f236740588c91043a0a7c29592351b1214a48c7915d0d2216146c88471093116162c680b1107914ae14f80b11922117c29484991b2211d46ca8d991b2617f420f87cb0a56069c0d681e51b02363c6c4833f204207846c24499883219fa1fcc0050162324410e82a91b2a035c36c845f08f211dc6c88d931b3248840428711230e452434e803b1b0a08b46c39031231e1f3c6c743b9875e00ca1c3c2950e1d02c640380b11b290996187849881630fe4010821d09320a444418d9b0eca360c0ce80b11b22118c20886e881630e1c3b28d83033a0a4402e8d9b0c06220c05883b91b2e10a43e491c70dfe11b46c78d8d04ca08f46ce87391b090ee605887651b060674148805d1b36180c441841b107e3662058c2911b360214058800d1b260edc23a83b91b2e106c3ff871b234e49b492543b9810a1abc6c943878eca360c29d8d9883e3362c301888308f211d46ce8d93045607a40f88d8507723622163c41f010a0a5422f8eb9006a0ebc0f7421f9106458a0c6c1a1206904568fd8d86816748c437d4021804202be6c882d7109d016e152822a80430b5c6bf805b015e02cc10f8577044a06346c3858f1b3a366c08a8d810102068c29491c70dfe1ca40108d8f10ee362c2ff82c702230d9c2ee402185ae35fc02d8225043e06346c381151b02068c05780810a5247bc8ad858f0452164407d802f00360084013821d070e0c8c17982c5095e308408843878ce60e1a08ac113022a0b120c6c2d71afe21d416b8d7f01660c3c6c780af043e15dc1128d8d0b0a362c1cd8d950db21f8c6c48f1f1b02020488381e1031a36122c2c5851922089410f8577015e00bc441858b08f2441420681032465162e441822505ae35fc059830f1b1e1bb46ce458581660b5c6bf86c107f2087c11282d71afe1d946c1819d1b2a1b642bb8d8d047e08f46c58d851b363b5c13280811b3a36042c5858522391b066c7830f07f31edc6c34225904e365210fc2d71afe366401784cb080e10946cb40b385ae35fc0178d990996365c0598425080d02ce0598d9905ae35fc22f81ab1b2a1b6405784751b26021402d86b30e42471c39484791b3a030c00d857707fe01ec6488d9b083e17f424b85270bb902ce0179105081a0fe48808697084e324410f8d870166362c4419206816708943e980b2843f109c64883f922021a5c3609149081a02bc395821f1b1602b4112421f881a02bc10f806c8e57380c10fc007043d0fe616b8d7f10ea0b5c6bf80fb0275089616b8d7f01f61cac15482a5054e0a8c6ce8d871b1e36246cd857b044a452436083f88e570b5c6bf80af01f6) (q (ReplayFast.packedGroup 6 0x31b4500893a98fb0d747d84c738b522512636c947127e31b44a24c71809e3682636c7071bbd053e2d48812829b05340a7915698cf00b47ab4a0194020e52630cabb25822aba62bc8d9040624fa176c2f505da04b262ac1bd1279310e26f8b788b07155c2c14c41a22213c47f84c3b8146065a609d09d1fa215f48424c0586ba3e0c84d4adb95b63b1a601c1a103852f5e7058e5709a239725eac4d11dbd2f1e56d8ec4976f18c41a0931c9763177484e4ba197f2415452b4793855a1e4a5ced17f23792e1e866920321552e1684e908b0b764042376c10909861bb23a0c4530e81088e111907496e3428c2688ed4844741742688ebc837f06fc1114b6996d205e40bb8e3096d3002c0ba8dbe96c72e942d58b82897312e463c930d19152c7604492b4837f06fc0bd81751b492c6658c8de901da375a58cc0df01c240aa583c42724f92c161d7842701864412579c0ed01d63d0256ec46108a612448eb809895b72b6c26884cb20fd2b6e84084cd21292b5e2518bb6958318c4536c4af095a00ca3f1c62b0fc529161d883cd0891290e2338601092d290607c839f05c1182624486091463171480f4a1798764a4457a49d787e603324e2c4c50261270e9a98d7c92f7137c4b1488f88ee1122445c08122cd12f60db833d0979201e0728059052a11c48b247d3900e1f4c4ed48898a5e3182441c0cf1cc521fe0d081ab1d2501860308045273121ee83c8f0d1f8921e626f8ad290ef22bc08f88e890eb23dc26f89048123024400548738072038c91c45eb9572251a2eec5eb0bb921a607180db1b75218e30a845d01e6218a432c4c909963b02431c3f708b9213e06180d303a5213623b844a89ab1384251851f09a920fe1ab88b0907b05243ec483996fa45dc8c5482786e62e12410c0192671207e0a491b8903706cc18a48179b721efa205c35701ea102a409c6390cad201e4e187d38fa6278c1b689c48fe7256408f88de8f9f1f3c46a47e9881a01b23f2c9651162047c47547e3822e1bba1f7c0e307dd1f661ae90428fa70d8c1ae89d48fa31f447a285ff1ee11f4630185fd1e911f3e44e811f121d1f2e0de90bc8f930a7414c8fac8dbb1b744bd47c792fa24c40de88ae8f8b4aa4633479f82ea4e1a3c6c78d0f3d1ede1b191b68f2718a431788848ef7043c8d9477786da47023b9caf318ad1dc60cd87928e130a74384444388864eb23b6c0831b511d9607292068e2b00b438a4743883e205a39cc03721491cd60ba8772855706141554171836a05c2395c0df1e851c5600d93848e1b039434e470789ca4bba381c6bb08b91bfe3b682468df703c435f46ed80a24492374c2910ff9025606f8f3f01291b860d6866b228908c6312862d04611b76989892e8db3122c5e786048d9b192c93b822f24d51b0691d842c8d5f13c426346a38c96156c93b8a6d0b291a1e2e686048d0313c4781417d823e05f233fc3df07ca013c22e461ba00e37bc137902e8bd717ac64385d3191517ae2e485cd190917766448c8f0b8e32322aac07f00b2036c813420583c20174139803f00fe1b8c2aa869f0d1a1a0492f82e90409176e049827a822b173408a45cb9d0e386c4ad459183220e8c0eb4405898a101229ec53d209916369d7809c8b170ac411541e583ca44e22c2c4f10ccd14a60cb834b271d12662d585a9182511fe0ce81c288fb19342f5867282df14540b7440580a64be41f243b9813a44121cdc01d005a04ba1c3c0c108fd0dc6016803116a630141f243619156257c08f88e4866703c40524141809e0502193c64d0ced0c568f2867685af0d741b68bb085930a7443642c788d63e620ecc0bb018a0762161c25115b905ae083816a8557041c0d7816a84cb012c0504231813a101a112c5ad2519087e5798c6c801f003c4eb821f0b5a169c638421f93ae31f42b389d724e10876244860483e30b3c99d41e985160d24961845c80cb023403282b32691018e0318de11b9209b46ea41c18a4e31020a9cc430a4e315209fc13f12fe136c4b2413f89c6487a08ac59d0c09044614b87e282070c542659122817b11940d6873681630ad481140af81d20e1a033c61b0ee20d9c1b689088013119407084530a0a054c36691610e2a1a8c21c8009012d018e0318ff904e23e42031c27304de3e1a010c0eb064d003e3bb8c030ef6303a006c4d11cf5002e0058d8710ee0032005cd8d00160a5c6c4829d1b1e018c6ca82911b160b5c6bf80b11922003c6c180b7016a03641cd80211b0a00ec90286970d361b543908d9b083e3c7c6cc8d810a7643748a9884d24a5008600582910472362a007c06301f200366c582d71afe2194005828f1b120a546ce82910dc2361a005c22500ce002c0108d87015e003c6c5806301b202c46488059001a4592057c083010236246c0833f2531008600582d71afe018c06c80b1192201640108389015e1a4434b80bd0daa360c0ce81c10e6e02040c040af80c603640588c912472019c00180ae817b0e746c6402180160b5c6bf802110ea02be03180d9018602c464880590e6e1c3c8b28691234e001c903924b081a0fcc2bb888e8043020c04087d8801f0b5c6bf806301f2360c0ce8d9501b2030c0588c9100b21cdc3489207015e104c439400b85ae35fc03180d9016232446c781a9022a21ec03180d90162324416b8d7f1b1e06a408a82d71afe) (ReplayFast.packedGroup 6 0x2d5a272c5a70b5a01cc5ab93051885093e1278a4b11b1093e272824f19924894315881489cb13942cf8a4b049e2fe459482e5235e13ae24d922489cb292c039894085af169c20d88ab129e47f4464424f89ca093c081c0730b4e040c275895e849f436c03989cb1655040e2d3807321b6309459e407380e6211c52580730692040a039ca4b00e6093c328826705ad093e1278cc9086318ec9ab424f999218ec32c8a4b1946194403982d70ab60f741e48ac1155e4892039c65724ee08545258ca30cae0f5c93b81fd0ca248dc0398a29049e2acc30685e51bba32aa127cb2d146a20044028b0d138e2cc453f8b210c6a47f49a382790bb603b421984310b76093c337830105d20da4415811d0d0928a632b92371496328c1eb927703fa0d14653915f11ce28a455e91a91525329e3288073194d2ace8af8ab2994f28d44e38b2117434d2c2ed46579966195c26c8ccb1496053c4798921194e2e82665ca4b068a040a664ca4b11e532fe93d83670a720e3a659cab90caf292c32b4aaf800a189c5574cb1897a19da657c48523f932b69ad8d4b0832415a625c51f189532ae00283c907ba48dc328807324ee18342f1835924de325c65580bf02c20d0c05885489957001464d4ca786ce209a652c1310015328e2729170994346a45cc4c9f81860b8264ec8510ce516562ad926b075e165264dca530c29326652b8514992f085c1058032992b18e49ab4c93874a1522648ce01098d322620c84111981321e3838658978b31cc5e24c85800a27625dcc4e309be2ee2639c8ab037a25e2636c0050aea31861ee89ec8213446c0844c3f8c1a30fc4314c5989be257a62bc60d1086218a621c5ad18b130fe2e292489837306c6374c118ce246fc444c889187d2fc68b6874a97db49141018748895b12b425784491dce1462591c12b16452fa61d78a2c8283050422e4be580a6131a59cc05516712ebe26f88dc9757137c4b34ba98f3215325d0c98b0b5a25225c0c5c50cdd2dfe271898096d7138c4be4b23824e00ca3ecc4df12b912662e4821c82b30db40ac4381928e040e479849902061f644858381103e24ea081c49911e62c8c62182eb06da18ec0814b23a1b623ca413d2b7071d195e73a814f26f912660a7894887030db482181450e950b5e9ce8381029e2cc497e814f17fe1264608417d82fa0b5c586437380760c1216bc17d05ae2daa0bec82706ba0dcc598414f8cae1924897814f0cae19240be91110696248449e89b31141053e0a78657127e242c74b8b2311b12dee8de81b70e95053e942814e96f310d425181490a1d195e32b894695674b345594657927e053c31c86570b3e48dc4a04ab184a243120a7c9451562053c49f8e9525d2250257ecfe50ce92ac6558923d029f251449f814f128d2ac6490817d156213c43ec89b312792ac626c893f15fa2ac23ecc7d911412cbe06082b3263d0dae1b58678964f213c2f94b258cee398c9b34b23a342080c45e47d986aa0d5c3ec88d8963b41c41f14afd98e6251a560c4e315652ac69468946955f0cac113859495330914536824085030914140824094db03dc03d4a5da75e0ee224fc49f11411bb607980a4802f005c3764a5b802e2c7252cc0171581295e00b8a6c8fc7005c3f14a53802e490a1b8c01706e1294600b8e3a8ddf005c37743b5802e0ed2500c0171b8d02c600b80b093db005c7394377802e0dda273c01709cd15ce00b857293cf005c98b49e5802e4d624eec01724310bce00b82f28def005c37b4747802e1d1a4ecc01723d120f600b90288db7005c36d4799802e383a2e1c0171c810b4600b82d081af005c06b4033802e00ca195c01721b105f649c817d0656228446c811f229623ca24fc11f11b10cae74b832a82fb0d2c0be432ba582251a0bec17d0c9244bc0be8b7b18b507d628b93030a3105f664292b902fa1e644858ae505b224fc195849f107a167c4ee85c313b20bac8ce81f493b345d45f845c3a2ea2c9a0bec799121605f491b89e506a627642e149e593ca242c63082e725624b044f849d9a46e27622e1cbf917ee295c2ab82510b7e170c2e2842f1c9219ca4f2c357121627949608a5c93b327644f2c9e525822eba4f2c9dd04a2426c9608b2e93bb4b0460549d994ba29648dd8a34936706f40f3483d94b628d42a9849d05d648a23cccc6d22621e6462d8c6c8f331e6463647d9917a315c89547cb84a216fa3ccc6490cee0d6c2a481bb071e248230bc3bb0a31127e32a86170ad50cae8ba8bf482fb2ac4324912f02fa2f945bc8be917520cac4f2883d16450cae1aa835714a22aba0beca011562294c5c08b7f13b248dc0be8bab13ce2fb43e58b2482fb05f454c89dd05ce052465f832a82fb127c3cc89b302921f640a48b2714fe06f40be49b3936627b45d089c68f332ad43cc914b165127664ec8a93023e452c57e4b8196f62ac25bfce9715612dee32491bd10361522529ca0106aa0d5c5bd8b7f14a6127c5c09185093e48dc52c8a3517430b9c8cd4b81a46e2adc53f82eb235e239a5bfcbad156a2ca4173835d17412dee5bf8b7b152648dc24f8b810aa202e457e4ab195623216383917117d50ab61348fe3055a19d2558c707072a45c45f74a53956246145294a0198da44c46368a0117ca2de45f48ba91d2e2abc64289e506ae294692b8a50990b05249458b229403)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa41b841c581d60712252c6290949148e1538a408a3b00bc38a44f7829e2ffa19dc33b0f250b2601d82c888f7040423d43f1807e0fc226fc1e115d112d620c924686e300741b844af81d220ca010c1a1004107160d081c48953190c2c144a58c5e32c428b449b81a62fc222cc62f095612a44ee830888af0f2c27e431986322d02219c3c507b227921e9c4d90a9a04fa1c9c54906d3206c33b42a387a60f04591832b05a507ee03988128207089c120824503f60a8c03c82e0814b2e7c2cf8b9880e701cc052810307a245c432888748207040c2d488fd014b18ec32c8103014a0e4c0398fff014a0da486d40a5814a0f4403940a5814a194409f90da85bf30e45c68bc1252e2992052c0730866029422b81030c760f4432c84d9108e194497b82df260e4adc3da445780e60f4408185a318b2436a219c07307a2085486d92770206168c62c4319986a30f453091a917110af623e92310bda2942081c073094a3ffc22c40a7805e1122052c073014a029c1e884ae814b029c05285a911c5029605380a511d1029e08182bd0b52168c0538073014a19441e88c0714162d5c1e5914b244a307424d84a7188e306c22b90de82070af42d480a7020601cc27783d30ca200141e888fd244a457c219832b03fa109c113824504860c841d3854c857b029403980a70c720f4415e84b4814f029c18c85a309be2cf41b0914a89bf168c47f92bd11550c660528963014a18e405384b5131e0c644ca44b5814a240a18cc2e5096a1962053c0a709b2151408140a78632211c03983cd07aa029c26f90db184a272226fc13109be436c275c11d0015137e08f84de894b02944bd9170863312942d49245063212942d487d88633186405290db0631040e275807307a2040a275c4eb07261162275c4590b52436c47e44e5a1b6240a271d0db11a5137e86d88f6895f4b0446e44a5814a129425792c1159d12be86d84af09be27f2257d2bd12c512965468b411d16274215ec2e5132a261c2a982bc88b345c40528b6a86d302941b4443f8b9231d2219c0050c4e2ecc19543ff931623f41b3892a872716a4271897686d31f642d4897a86332d042d48b3a8013412c824904f1e0e00246f143178c5618b43128117037219da052d28501490ba63c587a2814b0ba40398fff07a2029496689770b3e25e217ec3210dfd0ba664a810282c30bd41bd816106850b5e25781630a39070629781c084f34d5457341ff85b605fe12482470a5a0acc30740a5a46e01cc05281ff000a09e4277817e84f302941aa807303fe45c405283d105ae2dfc1a584d90ca62b0c13c91092342046475a84c70936308c2b4878d182109e648a827926ba22e216bc351014909e62718b0284ef0f4c1e089e4817b165c99480bc83ff02940818073000a45c426c817f89ee2ea42f183ff13ed040e328813f22e102f628a86271455029691b8103014a02f40bf89e31356275450f9297068e276a0bfc17f014a4dd444d417f8206227c052c0a5020602f40bf9171068e1364033882682ff029474881031375029605e83470149047691f88f4814b040c052817f023a0adc0ff8d6500ce0e3a0ffcac9260105fe052810300ce448447d411d947e0e341c9835d037a2e5208dc4730dc102960818073014a23c431d806709ca046a052c17f056e0b7408e863b0cb20f2c05281ff0466019c08d91230cde17142cb9329049f398c8e241ff86fe075c033811b2246378c7a5853902ee46e45b7417f82fe18ec5dc865882ff2c7c58a9323162104765198afb1636094413b809307962c3a08dcb77163e293c3d78bdc80a301440194103869a02f6039811b079a48dc93b81fd081a15dc2fd85670b661cb43978713023a239c05e8103138205fc4d890db23b232fc26c81bb0a8e26da0bfd237138226844738345235226ba081c07302360f441e6923724ee07f420685770bf6159c2d9872d0e5e1c4c08e88e7017a18ec8c18615056e19640818879147e289a05eca81135a1f743ed8a251522024c31a8459268e176c13c80ed086a10cc21f828f222e02f4337411d80e6046c93b81fd246e0f4408e915f1392379c4ea411d80e6046c93b81fd079a0f448af81fd0c2a0adc9568a370bb62cca08dc11b00e6093c08e863b0cb23ffc561411d9ffe4b34542411b823601cc1278fff259a229a08dd23700e6093c7ff817f05ca18ec16b85770bf6103417485b30cb21c9c17f84d90232046c08e831705fa3ad44c5831903fe231a18cc94d130a25dc3c1896b0a461a2425290e485d30b9431d82fd0ad20af6275862282ff48dc2d3824f05ae15dc2fd8073081a16ec2d98b5f166a28f45ac880f101a2c5c39787330c6a0ba4049915b06320e4c9c3838f02fe0ae415e836902ae14c43594319837606f418c8b4c8b77093c039861f259a3ffc51d45a780e6093c7ff82d70b4e4b345a645a7916e080c2d391a1068a2c222d3c20305b60c0486b811909b23ad447a8ac9228e10d447c44e5959219ba218d15f11ed0b5e03983cb049f460c91b92c111ee18ec32c84d90a8a093c5698a9d197e2b1a127d2c111ee457c96088f705ca2fb417f41038cb2137c5d08abe80e70014039824f0206195c3f582150aea18ac2ae89410c6e0b5c5918c9085af19446434103849e0d4c1aa810300e60b5c8b8410382060f5c27285a70b5a01cc08183d70862) (ReplayFast.packedGroup 6 0xd541a38025068e07ec1a98153061218bc28a81c10f2e10ca0a9c34706a6398c262875f0d121172012d27702a6023418484330049054e262854482570d341a3835306aa04ac0fe8307041208541098153226e08942de836d13fa10fc161934d149110fe1bf84d3139213dc829843f0ad218645e8436d8656131c26c806706d91116269880086db0dfc0eb8a290ade3f842a88c830dba0db44e8422586a604ac10a8347069a07f40fd8769043e32048e08c5e843f15c425c8fe105d5054e095821507be0d341a3835506a604ac0fe8215060e08241099363043e27f441083e3065611141bf8152843f0d1c1a681fb06fe0d542de876907be15b4195802507c641cc0b78445043d04ae2ee913702560c2432c812b06120b8c2ee9137086608942698629068e0d340fd837f0c0e1984505460782fa1da44f192c5103d08961a3834d03f60d4c2de92770702276c40b87690b561f6491187c50f1504de3c689e3064a13743c5412b844a134c1a681fb02560d1c1bf8355149604be0978876825708942ee834d068e0dfc1a9835507ae04ac09b80670c0e49f4262877e826f46d403d845d017e030c1e284c3026e0ce240fc78d0f160c922f5c769141508962de9277069a0d1c1c0837f09fa17ac112904c8bbb177440f849a90631f4c0be89d705d1207e2ee866706aa26ea24dcbf306110096012849b23e117761a6834706fe07ec3b485dd24ee207a2eec1fb09a61774849893d18322f7c647930116cd207e1ef834d068e13f44dc881e8d63389c52b851680131ac47588f07020200222eac5f50ba91e4e4b2839512e518d606a93148bab022c1bf888d0fae20c444a88910ed217522b5c5a10ad50c6684290930826357a16fca4125be4b82161c79305860c6416f8c2b0c69293e2bd85791f91292e0ca87690bba13fc5729096902f2e6c6408b5d102e29ca524d215096d290e5ca8bcd06ba2d5216fc2df1689290661e92cf187106960d2841f1fda359a27bcbf717f613dc59492931759288e6ae90910826420a505c00f17610bae0fd876905d51e4e3c98c34938f41544e34325864a4cdc1b1836715fd203e177805b8492016c12242eb97362d7463c82eb101d25ee3eb82511061205e8d48c78901f2e6c82a8a728fb3203c531421f843e3c547338df302f2288c98c8a02888b0f1428a844523e115b60ec881689cb07f410a8a0b09ca25ec3ec92b317551396272856d245528f64cb891d1336233c2ea899e946b019c1bf89d5146a23ba4eac06706fe075c8e289d51eb6403c12886dc946b075c8e28f5b22463592519c9132382247a515c13f209928a62a38f4a944f25fc0de893282b33b8c0ac48018f9a414a2d6c5ad1001289648188ff226a241a407cc3720aa2e2a3cec4d303f61da42ee90528b5b16bc2d68986844b1e3411287688eff203c3bcd08d1ab2104c83f475f83f607020acc75f0efe1e743b181590ef126e64dc8e6294430dfc0eb806713aa36ac45988ad113a46a444d4a0f83f6282e48e890505d607ec03388cf123a41544cb4153a0a2054c82749fd82fa1e3417489e31e110e4603381fb119e22c44cd897f126606f41c849f798aa24824f2c0d5193d278e17485a10f19207e1bf85eb09fa019c40f49dd81a202fc170488998e624b240fd1c5212907064cb8973123a26244aa90c1119d054e0e0815280fb2d9c5108c5300fa2e9221fc5c7087d1dce40f8c8083831dcc0e0859d0a4e312a0e0c1c10a3e313a3b9c7730b3a22223b9c1c118c9087e10f851f0ee5276e53d8c8b174a2d9c8d48c8e93ab22dc45c88c51186056446849d19802302489a8c0c887710ec03749cba4061cf24e4ca7116b631fc6508c76938f29cc2d58a7a93832d8c5cd481f941e31245cd881f16b921e643c8b649377131453e49b78a0a35c24d8cf6f08263d8a4d7c02f07c924f66078be309122fd249bc945126e122449e49ad8c9e0ed24d5c9ab12fa121c4a54879991a28745d1881f18a1204e43c8d18900320044cd46078c0e250a2f5c8130bd526ae242848b12a5204e55c8812934321b475c80db1bd125364a6857b0afa417a4a6cfbb0af23f1a43ccfbb08263efa43bc05307c9163e2c7920290eb413c75d830f1f8504be017801f025d075606080d103a920ce81282971fd109f613e8a78904f00e401b800a8c0f181c4a2481b81c6071a3dbccad0f6d204e270897e901f3ff46a5840f1a8d08160f0820527451f363e68944901b134482f47b79aa241b4209905c82a71edc0a94805a406407a400c5ab13111f768bf86768c0f250445e8607127d1f6e2d289828d1f171c347415398d614bc0a947b78a3e054a3d1c2a90be51e7e82f8fc70afa41e23c9cc2f226a30e21b6d2a3169e318c5c9836d18d11e2e545856a8e5f3ccc79c84d11d1d1c561c590891d3112ae2558b248953261c254898288af115c75a46e1a74e2602359c7b70f3e4422344d16b0a991a16159867486db0db489a465985e20bbc32bc3c707b600ca05cc4a30171194e24e8ad68c770f244f24637a5ae249231acb41167a2bfc9888b448c3331dc637929318f5179643b8962858729245de8bbb05862db22ddc3870db516ce8be8f2b07da02fc0d88c3a8b4f45f40d885488b474dc444c459f835e294a2c1c3f3203115a65ad8b5709522d622a3c8a9264224aa298ce27057914b60768a4286e3)) (q (ReplayFast.packedGroup 6 0x49d4002808b110e21242c1897b1119193e3e88f6f1eea18047a3463ba756266a0b1c163203d18ce5b48eed16d236c47104619979e2f9a305cfd91cc5181e2698dfe8bd7174c33645dd8fd6195a0d2c1a526c909c61388ff48bab28c45f345bf8fb624fa2dec9e708b90246005809104e639120a4c149236d167e57a859d15d9161696d88e68ae3034406985f88adb485c9034563a10616047e74093812610d4702414d8102053229ec2a9165d141e012925c82370a8408d44e981d61baa272c1730f9d12e614a929a877b4ebc1de44ab93ce326224dc0e115b9110e0b3874a854b091415290e88737173450f437587ba00ca1b6c62709550c7608980328613479c728430782fa0fcc17442ef98ce07ca13bc9ed14b100a6014802b0ac9087e5668972842b094482a91ad0b7d084e82082ac84130dd431941c18c5a1f8a0cac6470c862d82054d0051cbe3af47e280a920a100961a38024818f16ac3c54025804a16f4063416fa446265a063c34d03f60d4c1b64025804a0c748cc816e804b0d1c1aa816f06a60d3401281fb0736065430691370bce031c1c985490c4e18542cf8516818f031c431407d80fa090a0cac3071265058e4fd85f2824f02ec03d40a78f6e053a012c355068e13a40538024820711dc33940a79d2e040c1a680a703f604641a984e482073a5c08181fb014e049c0a9c13f0a79049e0fd84e91dc63ad40a9874b09fa07f41048215042612e41e080330c2a058c13b40a7814e040e27481032332049a0a9c3090c5e0bbc26382c309f9049e0fd8442820713a48cc81fb02060d4c0e0410386a6040c274815302320d340fd81950a0e4cb42b14103842a065427481fb06a6087c0a9857507ba0f44081812f024e27b4262873d1091087e10f834d03f606541e88127042a31b424d421f842a065427481fb06121e5c10f456994c6305404989fe8ac72d0c61b8a63252e2e2a25cc989097215c229ecc2512c9029e1a680a6886710cc4bf44e986a613a2256c22b0b161a12053c549109e12b40fa8515014e3b9a283c9e1176a2dd45e18b7917b513de066841919b9040e081807c89d30c740fd834d068e0db2272c933119e25544588a1912fd0c1e183899a8973266c9ca89908953171c10e449b9336233c4998955128e116615f860a888b438c8a18674888725fc21fc95512e610ce8688996873724cc4bf88b1054644821c8c37d15f90e060d9867686db2474467890512664a5c4cb4307854647b2181d1b30ced0bae0b681b70ced0a8e48e835d120909e64d5893684ef2f2c5294267812238da052cb97014908d646789050f5e265a112c1fb1239079652185070ea905fe94a8cc482df0d4c1a68025063a0d1c5074159932e266c2e4899e826f289c458412fa4061832095c57d03c90096012835306aa04ac097815318ae04da0a9c2150aea18b4184413782fe0d4c1aa91d1025e04ac1a6834702a6476c09b90ed0cce1984215862702b20824500851502de28820acc80f0611054e095817f02a604bc3278fff07820d1c0ac827708b20c2431882090ac905fe095802500fa05fc1ef8b53042a016a0bfc025025601f40bf835306aa4744097834d068e0dfc1128821221641cc22c805b2712280428a816f046a16140eb806713aa36ac44e4235804a04ac112882100fa442c02d9073060626b2112c21507ba099a097c12b069a0d1c1bf8307025e0bac11283d10fd607ec161805b0ed2040c515422586aa014c1a98025060e04bc4f9809f05d604ac1a6834706fe08941cd82c300b618542138103046a4e24033904d09d209e47c49010844b0d54012812f05d604ac1a6834706fe13147ff8791044a109c30a823520a209e60eb853d16e62f147a54225825604bc17584c3060e091402d864f03e504be0298307025600941aa8267025e1314333802502560c1c029822504cf1fac4f9807b00b508961aa812f00a604ac012822504f201ea112c4c5068e0e040298307025600941a9835513e6016c04f910b27621cf20a9c4f30ccd04ae1a683470b7a04aa03ec04913e601ea012c025069a0d1c1bf822521da1e741a68025044a040c8768353068e01f427290ed02a5040e215854480fb00948768353068e0d341e0807d04ee0a8c2b1820902050896012835306aa0d1c1a682670b7a1984313862900ce0bac184937304490bae33384f30b7a0d54183839b058710ac02d4267869a0d1c1a983550721040e1a6830902062c8a112ca25146a145c0a290431465054e0fd876906fe091412482290d86054c1704137869a0d1c095c353141d0096095834d068e05f4012837f088904ae012834d068e0d4c1aa822503fa0854109812b058649f41ef83e50762199c09b837f09b2099c8da845c84cf134c18c82df1492099a095c225042a0c1c012812b068e0d3416184f11d561aba161c4d303f60dfc2f54225844a126c0958225032a0d542c2812e84cf12a44c24225804a0d341a3837f0f39087e1ee863a804b0d1c2de802504ce0e02012c34d0b7a0d4c1a3802503fa085410f82ea82a7128451e40c7876226fc227407d83f6031c06485d4804b0d342de834703f61da41a9837f06aa49dc012815300fa0c2431782e30a2a21e43b99223138e270203ec3df06aa0d1c43b844310f21dcc91185ab00f9054e1d883e500921aec27d87070ef1009693b812b0b7a) (ReplayFast.packedGroup 6 0xdc7df8465107e494c061845123e1017e03f805f1f7e119441f80d9034205c4274870f0e6e346407b80b51f6905c624d8fbf08ca14b468c80f71f6a0a4c1478fb91f5a224c38c87130d3e07ac7de83ab08a60b1c21c84d11dea140474d833f02e107ae06c80c10a262df47bb81eb1bba3f8c135833f110e026a289c4510a2514b624d8fbf08ca20fc06c87370e36124422884531f7a144e1d8888e89373efc232883f01b23f1c24d8fb501ee34642898fbd08a6124439b871a8a273f1c24d8fb501ee346407c8f3100be20fc7df852d0ba2144c86e45d189363ed407c8f31034203dc68c8fbf08ca20fc06c80c30ba21cdc38d8725092214cc228850108951cde41f81468a5b3cc403f8fbf107e008434887cc893701fc02f8fbf08ca20fc06c82950a5a1c5c39b888b017706ac3e940b58c063f12028c0f301de091a001cfc30006126c7de83b700a2372c0798fb5052a3f1c22d888e80a33f0c7df8465107e014435086a723461c844498fb501ee1f32028cfc30006126c7de83b7017602d468c80f701ea3ed47988295051e3f1c7d6888f08a230845be87871eee38fc08581eb00a102d67df84650eca3ed407c80b48ecb20fc44985138e36051e8d18738816b126c7de80b51f7e119441f80d901863cc43b286910d2e1a6c39186d50e42124424b8451088e140429985d11fb21b147e381471f82144c3b5888782ee3bd23b2c83f0e71126e7df8465107e126c38d91a30eca3ed407980f70f9a372a3b2c83f0eca372c39c8b051a311d9641f80ef0eca346224dc83f1f7e036424884531b9603cc4438fb480073efc7e18465107e126c6e580ef01e603c47da88871a323cc47df883f01b2000a44acf2b1de9000e02c871b0e2e468c010800300d9224e41f88871f7d126e7e180c309363a6c26588238d8a3f0224dcfbf1f86119441f80d90186030405d849b1e6203d44118d191f6a00dc036869b0e42221e3ff8fc490ef346401b8fbf08ca20fc9cf449b80fe3efc7e18465107e030443b802100b2000468c80f71f6a221c7de849b04d609cc1378f771bba3eb2443c0591a3201e435d4877907e3efc06c86910e2e12442298fbd0d76109c8c98d18907f3efc061840d107e3f04207825d1f7520fe06186c51f7e3eec2088fc48fa73bd47958e9a8f9b1ce468c470792b606f4451468989a641e20edc78d03b514f632584fa85bf0d5c0128847250a08441e6820d27220f5c31283db069e0d2493e81310e0e198432f84d90a7a1a241bf82df128a17943e68e611cd2104473247cd984a0c9216fc37f004a04c416f87d30f9a0ba42d2817c8f9b39ac73085ff0f9a1064727823f19751f4e1b085a5093d0b7e1bf813105be160c033909c85bf0dfc742883f1cd2171c16f87d32522239a344c689095a0304165931e907f0dfc1748e688a7b134c29e86888e0f0d5c1eb813109f61c1c41f88871d0120fe0398991107e21dc2d28a169123499452b48878bca1f944de836090ef0d2441f8abb17d64bd45c1484983f62f6c5b2835d1745203683b880d1d7d207e0fd87e4893f127c49c47798472199a310c9d3023e2d0a2cfc779178d162e27992bb12c1161601288e6889b23ec47a848912050c664ab899d09122602189c62b0c5a045a10dc4c517c1045647188ed022a23a20b3c44d02ce00944324167903e212443b859f004a113418c8005045e086c0b3858515de2ab45488a970c8a0c4a2c2c0250b3e11342c2858b15124c04552458b8c7a0094226822f0b0a0c6443b881f1092167c002816700ce19ba0b3c7eb02ce0bd44ec41678b1600941e6822104360d0c2b98ec302ce136427a86211589212618c8025089a0f44432481f804a207c576887715f2167c47385d3004a18f4555866f06ce2a3a18cc233004a185418c888710910c66119859f10ee185411b80250fd6134c473822b0b160354204831911ca169446c4887910e2adc2ce8ab4910f16ac2d28ade90932b8c424894486332bdc5468aa915d625142e983670631188625b862111da234c88788d690ef167c0128321045e21dc3248f8d095921e67d888b486df1e341b781d690ef0094226886591c623942ce88e8909316ac2d08aea87cb13041f248438b46079a40fc0250ca20c842cfc1fb1085099e2cf881e812302441334843804a0c7c475481f804a238a2dbc1fb0b6d1b2604186c8902f205c40f8419082233f240fcf61083e33e21ccc3990a91203e83384531bd91f462648edc8e1b3eac7ce8d0f1f4a1c347c7444d84661852093c019024d02f61d8844d0c2a0ec440787d1045a112423b80bc80af03f402b4817936233fa3e8c7d110861832407c575249a1832400c06720a11f8e17983428fb7229c52688b28fb33f5c2658e9c8f3b11bc3ce47d18762112423b8678837319240dc91bc8f8b01541e887c48f9f0094190415182a218323e2c1eb004a08623d7ca5d220909464678251123906e60dc83148f3b039414884b48f2f10642da479198ce07b23c6c1b323791dfe4c088fb06ce24a204ec09d19391de64328ada8ee73b9c28b475f883e10446a94755803626ba375c64906d11b0e06080bf06fa46f2153c2a7223d1a26324868907211abe66e863308260332344c0d302c51a1620484070186224a33ac94907e6264a32cd39b119d195e016801b0431160e2f285930b9a0d82045c0c90056))) (q (q (ReplayFast.packedGroup 6 0x10e01b80991b960114021816908b6109c06540459f8610bc0228fbe81df03fc0ba86d10b9d011668c80e70089026601b8e3f0132044c7984099885e02640778fc281333f0404d8173013215148794135806e38fc089c17b013503be68c80db008b3f047de80451f7a11d407740459f823efc29b8d19083a119401b8e3f007201b434d8721092211442258501008a1aec07740459a323f047df841d006e38fc01c806d09963a6c089869b0e4214dc232842d008a3f12089c0371c7e06c40da81eb1e6102ee7038516812b09cc14a85ff0129026e01b8e3f026a3efc01b8e3f007a026c7e080bb076205940898d19075a1ce422886930d6e048c2598147048a015421683e0828f00dc71f803d1f7e026c7e080bb02ca044c68c87010759044e05d8113028d032e1d880cb088d051e7dd809b028d0596207825f1f7502ee04d8fc11f7e038401b8e3f007a3ef422980970d421ae40918177006e38fc01e8fbf1f823ef422980e1012e1a9c390846109b6124204dcfbf01c200dc71f803d00a2346404d8fbd22f23e8204dc0511a3203c47dd8813013602ec798409b9f7e026c7e1413581fa03fc3e94113884e1aea05dcfc309a202ea078c4250d75026e01b8e3f02f614ec08940538c2a08ec2ba4047809203c2022c0050002125c3ff85fd1f6a0fe47e34037806e3eec0238146806f014c000816b1f7e00dc6e5804508a2114c04d4045808e3f0420e87390d361c8406d80450a6a12442328fc2806f011c7e08fbf026a3464073841d0ada00da09ac053000203c204cc1a71d3500de01b8fbf000209940238fc1008a14d4073841d0169012e20684271a32039c04c4047808e04d402584c5075e1c0c2764135898a000401b816506a604c2023c001008a00dc0238d190a6a3eec0258fbf1026118c07384c5026a114424881f70e3504d60738037008a14d400086bf09da372c1d887391f7a1a6c22988808097011427780370005011e40184ef000500de01b8dcb031e3cc40c58ef5033605cc02285351f7e03ac0e186d32346012c0238d1910264822023c0371b96063c0228001008e152a025c0371b96012c000813502d703c468c4135806e372c0c78f3103163bd40cd80450a6a05cc7df80eb03861b4c8d18135241102d6228845b016a124209acfbf083e3f1201bc045006e1522089c0db0e721a5c7e186d5180500de0898173008a061477a82c71a3214d47df8fc5034600dc06d841f075a1ce422884530d221a6c7de92610e424c9c280844b109a117c7e385fd092d044e00080471f8204d4798919f084e3eec3548112826b01140008047256d03c6213807a81374ca47de4045808a3f0a04cc45108b63ef42308134808b02647e08fbf02d603c40b9809b1d36011468c82ed03ba3cc2176c09b058f1aa474d41dd8342100a04dc099013503c604c8fc100a605ac0ee80f0808b0414022927e83ef458c68c409983ee05ac02984251f7602640ee82aa81333eec1aa809905573a6c2688fc2852727dc45041f783ee05ac2e58fc083ef05ac27c41a789963f0a0bbc41b1f89051e0a38fc082d713147e08fbf02ee05ac0d381c58a6e3f0a0d3c1fb12fd05ae87586650c1605aa0bbc4c502d105c62648fc082d747147e141699f823eec0a3c4c91f85044e2668e9a81e3132c74d40ef89923eea05dc1431d35026e2658fc08133041410d405f9ed63a6a028c001008f10ac0248a990476011a001c025026100060288fc300063cc47df853b08ca20fc06c807f0132124438c87170e3a1a7c36a805f038a025c000803f006e00847bb8d1904763ed415c809a80bf03bc71f80031e6202ec05f817302ee017a077cfbf1f86000c798853b08ca20fc06c803d02f6026488a8096813302ec7df80c308a2114c2258fbc80073f0c00180c3017e030436d80f91b963ed40778e3f01e21b1c04c826b04de05c47d68ef5034e07dc130817901fe49a204cc0f10d4202fc06080c30db6372c07a8d19006e02ec7df80d90e8202647de8451089503c605f80c101861b6c6e580f50e6e3462077c0bb1f860aac77a81a7000602fc06080c30db6372c03f80f51a3200dc07c8fb51f7e3f0c232883f13420a4c1478fb906763eb205dc0030c5e140428b80bb02e63efc7e18465000602fc08984bd02d23ee41a081ad1f5a051c6e580ef01e603c468c8fb51e621db429d838b0daa206a0a3c003017605cc08980bf02d20d047d68083097a3ee43e48fc3035a051c68c80f51e6205ec1638e3e828f3efc7e18465107e00dc43640bb800620fc0b58dcb05da3cc407a8d1901760cfc74d8147264e10e477a4147828e1b1a21cc0f91f6a03d468c883f02e2434a19fc10f1ed502ee7e181a701750bb600182ed1f721dec74d8fc30186134426588231f750bb67e181a11f7e14ec06c81c31f8606847df853b08ca20fc36786d70e461c8429990dd0cd219ac2fd84a11f8d05ae7df8fc308ca000c06c80ef01e603c468c8fb51e6201640b5877b1f720e2c14981c50d9e222c44a416b9f7e3f0c0788f310a7603bc06c8e9b08fe1b4c8d1816a858f011417641eb8ee23bd20b8c0030c5a18a431780c104d609bc5db8fac82d7346441f9208816b11847de405f82d63bd2028c0511b95000e0018fbf1f8614ec79880f501f2091a001cfc300063eec0288dcb00be3cc407a80b510ee3ef205ac0f51a32) (ReplayFast.packedGroup 6 0x495446c910d04bd032e89880ca84cb156c32585750b2a08bc8cb416b83f623ac898816b03f623ac13284d909e21e2c46e426583f623ac46b92e7057e22d41a488d504ca23b498886bd11c909960fd923d11d5097e88888dc82d707ec47586490cbe23840fd88eb0c9205ac27986d911b105ae0b581fb11d6097c46c84f302e1097e470889911ae136495240cb84be239446b80cb203e1784474425fa41a23649b58dd911d50916122810d8b4a16ac0864245890e1a1c472884711c6488c4734231879a236a116c5af0b5223641e688e2843f127c1f98360842f10c446e4209943a280c21a89f483ef087c4cb41c980aa15d2004c0090a9105f68d0891c811707ec04540438c422a3a004c61503ee08b416d823902fa1834504800903f608241a581c90f32170c7bd84790bc6010a104c5450c2a07dc10b827d250a0b6c012817d01f21834504800906b2213c52d80b10fc60f0c1e484fa82fb18540fb91371c4e08e4002808d010e022483a906d20ce3c3c40785051095024e00287d70f7e223442a809310dd00262a282090d5613d430a80f9141218340fb8c9324261d448cc9197028615c44f48385025e074c23b87b702e60d2c0c4817d001108260fb8625139a19820fbd27703ee185464980f90412213c0e9878d13d108260fb85751d8613d4012861519264a140a1860d0b8a1aac93b82310a9e18ac26c9113069606440c486eb06fe0c4c28b86e50bba0824323824504be4bfc329924e84bf099c4cc825f04c9099e32984b7178109967538b9084bf0d743e5817914bd091632388e711da4bfc3298a9f15364c248724209984a2cfc5998b4517fa2cda0fbc61503ee0e9c3e741f7a4ee15d42af85450d56016a0f5c95522de22c20eec0d3017e034452d8338838f253443d41c5869606c20dac0550a0d06c61a48347034f033c431419f83a2072c104847d01ad066e31f8527093a136c995912713be19b4338819f01d6119c15086f309ad063e886895883171f94652417994461d7c83e84191aad05de0ba88e882cb059446941758c2a234c0fd88eb02ca0b6c91b88e511ce155c0b883cb07ae23642b588e282e3235c05dc0bb0696210a0b5c34b01750596306875902ca23b42f38c9b02d31e342a441658c8e185430685c525fe0b6c46b40fd89b203f20a3cbe7116904ee1b388d281970e2406588e7254e2362065c8d70e0a495406540bb91ae02ec46a41358d8a1b32089c1fb11d50436471884711c903f647080fd259a23aa07ec0cb11c223b45538a4d232a171430688e88197079c05d88d50696168a05dc8e111ba032c96588ed0176079a065d273016902ee2d18357116a239c94b88d2816b138c47540b38062007c10c40a1a5d6099a04dc64b182d01b62ab85d30f95014679580ba80971e64022c673056a19da021c9910ed2010a000c0450001011e7f5857d21590116786879e80872dcc828403780963cc401b84511f7e010c7de84531b96064c37d403780023464022840d006e38fc01c8fbf01ce01b434d872100863ef423080471f8207142484047808a1094028404580a20ebc8828a2d24fa012c798804502863f0c0008d191f7e039c7e3845f0aee00dc71f803900863ef40428e9b0356026c0238fb5052a480204dc1ab000234640738fc700b2010c7de8085006e38fc7d691c90d920a6c8d1925923de4ddc39487130bbe176429784870879011e7e18e9b0356000468c80e71f8e034c06a805900963cc40218fbd010a011c34891a324c221147dc839f01660df42c48ef4808f000468c80e7006e38fc01c923880030144000804680a3012c798814305563eea025c0011f8606847df813501d614ec6e5809b08a21afc0b981c30da6014409a8dcb0002026c228804f0146012c1d783e3108e49f204dc1351b96012c04d80590169026e7e18fbf0a7603ac0218fbd08d6068404280371c7e02848aa868b02e605d477a81351b960004027809f1f7e032c74d809b1f8e18041438fb48197000409a8dcb009e027c1a48502814304d46e5804b1f863efc29d80eb00863ef423581a101423a6c065805117d23f1c14a829b1f6a3eb407e84830bf605cc24a921d0385014602581351b963eec0288f95102501468d18fbf01d600dc71f805126ee3462065c1351b96013c0438fc31f7e14ec07581a100863ef401b8e3f00021b4c38d81c3038e43d40b981750576027c77a8fb504fe0a1408692f10956499428a40a181423ed406585fb01fa3f1c04dc04b01363f0a07ec28d026a372c00082a105363ee47d6827f072e0b82065c0371c7e03f402581351b963f0c7df853b01d6010c7de846b0342125438d871f0e3a45cc39486d50276132c26881c3038e3f047dd817307120d94362927d09063ee423c86350aee3f1c8e486690bad02860258fc31f7e14ec07580431f7a11ac0d0808509723f1c04dc4d117d23eea025c09b1f76103409a8dcb1f863efc29d81a1006e38fc00084271a32028402580ca81373f0c0b8840d026a372c7e18fbf0a7603ac0d08001085607dc369871b0136070a065c1730d7d02d67ca8d1880a33f0c26480511f81028601c861d234a496a04dc173016a1afa02fc46d095e1be2022c0371c7e03ec07e805e8087010c01b8e3f008a372c0788fbb013605ec0bc8f311dea1564155409988b647c2022c04f0002116c050835720f5)) (q (ReplayFast.packedGroup 6 0x14c40004003800211f43268327001e0e4c001833503e9000e0008545001e48dc9188a0509ea389c23e85ed02d2035c03285490c9a012c36d84a50772000c1c9802517664cbc1a485dd04c6053c7db80a5014f018c04892450b561792052c8c70143232c95388cc80cb03e42a4400180021522028c33506290006713800100a2061428b85190c4e040c0254051800200940858858808b07ec4a34003940a000a000ce270002011496c91bd107a1852022c00f000207ec0128991008a06cc032867300a2189c28a80cf1fb20df415883211e1a00da032c0450366009400780011c4e179c15a84e7107a03d417e4051804a003c33986270a2a145c7ec8f2b06422032022c00100a21852000c0450002028433b86270a2a3f640e886790cee189c28a847701520a340078517035e07ec0328f2b085e17148de80250a02074c0cf832102be029c8278875014a2122053c03700ba2c643348535014e3adc6cf8eb108ca01fc0d691ca814f13448318901014b451c5ae40a1800219dc31385171e5614547ec91bd004a011400781cd01ea0c840538fff103e2f5a000c1d10002030406180f502c605d2000c1b3001e389c00080b1056a11dc0e7837c800306cc02281d103960ac41bc800f203e00941908247203e009400783210ce6189c28b8f2b0a2a3f641208001044607f44c880a1234202920e5c6730c4e145c0078e270396035a0e8c00f01f2014480e81b30696074a0e7d0af03a5014607c86770cf2189c154851508ee02a2022c009001e014428c8515035e189c18a80450ce6057c593419f830e16ea028c051001e19cc3138517039629d40cf41cb81aa213c0af836a833f003c028901f004a0c842a286730c4e145c0fd8f2b1fb213ec0cf815f06d60354522419f8fca2f5a028c00908ee01442f94175804a003c17e40a99c4e296c05887ba80a311dc02286270a2e01441ab83491dce00bc16f844880a311dc02286270a2e18a415980090d2a47c4012800f03120d649978e2707b612ac1058aa0801f389c1a2834f02ea15240e781cb06ee067c0e880510c2e035c8de86770cf201942f482a9055e0094313851707ea3b9c016801b005e027c2248545001e0f2c1e68219103e02440fd88ce801f13ec1eb800f074602a20bac54908fa034c06a8345039e185c23b81030a8a19e43138773073a0e7c00d817522061bfa0bac42b0dfd05ae0b5928509e6309c4cb84f3184e00941e886591fc226220b5cc2709e60f2c4aa84ef12fe266c26c9195184e13cc4cd84ef12fe05ac28f89730a4e267c01280cb1fbe24744cb8e63085e1d2c0a291f3236e26441ad83d10c9a2624992867a82d7309c279899b09de25fc1e8898902d605d42938e63133e10bc4cb91470b8a05de2e39231132105d60b58c2709e60f4427784d902ea25fc29f863b08ae046401280cb0cb20c020bacc2709e6136427788b112fe4b540b8c34f126505ae61384f312e6309c27988b109de25fc251851f0a16247426c931b02cb0d144994147920a00948a580ca822b04541a5813b922e4a1c477411591564a1c44d4113804a032e05d80b503f644c447540c780e6114411880c711ba137446c40c78176031c74a8073079a236405a81770cb623aa063c8e5016a01cc0bb80c725e623aa063c0bb226202d205dc113016a01cc0bb8175018e02ec1e8870511c621940b540bb818e02d446b923d09ea02ea063c0cb00e602d446b8177022a031c1ab85d51169031e03988d9018e238c16f8358822b01cc05a864902ee0d2430c88b48197236406388e3016a01cc13e8176818f02d403981770b5605aa039c0b500e6238c0fd88eb2262032c46988d711ce154c4218357069615bc45a8c0511a901ce03980b5018e23a491b88e5022a105c4754073822a01cc4754115816a031c474800902e2239c46d88e121a2237c9c98e62818f02d42fd81fb11d6192406383d1222203f446c8279100a3c7447240fd87a20992063c8db03f623ac06380b523320c7c46b80fd2479031e05a923d0c9213c49b488dd221a236205ac8ed018e23640b288e9016a23842458ad513bd04363259110816b02d45028112818f044c05a816511d223b49638266816b059447680c711b602d447181fb11d6097c08a40b5816a13640868f030225043646b816511d223b4469836710f2235c47688d302ca23a4423929311c902d606388db11da059447480b5021a04ec46c8245116a051c4728e9508b2235a0a3c8ed02ca23a406388db11b2121c343413b816a04340b288e911da09fc92a84f526d2239478186250b9a235c9c88146821b02d4476816511d208b408688d9272218949b4813a845b02d40b288e9116a08b446c827d8b4a09f2116c16511d208b446b82bf11da28fc469422d91da0a1409d40c791da0594474863f018e23ac1168baf0ca9031e476816511d204ec96388d90536238c46e84dd018d0a6e476813b258e236413288e507e6059447485a511da173493e84d321710596476813b03f60594475428589ea3c0a0b8c17104ff04ec4764171a26205c209dc8e1139e04ea13ec26511c904ee0fd88eb11c223a409d8e950976239209dc8e111ae04ec8e0411591d2238424485670cd20454472827d1d2a04ec46b427d8c7e19a4553867084cf07ec4758669154e4a2438288e484bf4b1c12f88e511c6483446c425f8c96) (q (ReplayFast.packedGroup 6 0x281c242906083eb468406541ed8fca38a20f4c5ad0089042e703810b0c610276324809c83a3032c884804a80bb01748fc41cfa4fa1cf20e6c83d0ced072e1459299048506b61c0854883470aa4153419f8c920c520cac897117606f44624185830a118491341859ec211a47b341758e0e24920a4c14913de17ec293863f0cd219c433683630b92056474a892e829312ec293863f0cda17244c6413b89160112086c025159503b635280ed01be32a2057c28f03c63e8a054c1a108e602ba025c10d027602a44898031123e012c48c8025029104ee1eb83cd027602a427c413b844a04ec7818908827723bc054891300624de448f40a9844a4b1c48c810d01520d4448481950062247c004891b0b92012c5f340a9804a032c09d81750152243c022889d09ca0fa2054c2251df20f5c08c8915253a02a20bac911123200c448f804b244624540048a2f123502a611280a90142246a09dc045121a00c448f804b123204ec48a80091236172479a413b8096488a086c9150096488c48c4031821a0114018910d121d00c60188913140a0892086c03112264dac112403180622274112810d13662422086d131044900c648c810d0062245a086c2250276245480f92370b8a0d5c48d810d11710456022848b0c090436025821d021a04520b4c203019504360258225150e3a544844031830a00c40868910822b01141e6890c821b14d4112810d21a22432018c557044a19243b18643022a05a4018802f0276245413b82e3079246344874115822a061209dc3571172012c4d28355019504560b9853500960f74487813b121a0454254891a822b12742bb8175022a032a0bccae1089105a629a8169030a05e42af82250c92129c0f68574830b06140cac3571171061601289150096269406541698aee08943248763006614741ab88b9027624542b28a5902d20bc406541698096269209dc225021b0f341eb8c5a809708943b1813b004a043448a83d1008a05a448b85a5123600241ee87eb12260f2401984d512224a140c2891f2262012c0c7c51d06b1061609d810d122a0f440228169122e169448d88ef1232002448986450a4e17aa0b4c13b044a192c888891302d2246c91b89cf123d05a6112813b0c964444489810d122a0f5c48683d1008a12142ad8577004a032c3b093911d2a22e448488ef014a247c6d1901e821b0094065813b044a1d84086891b0b561674022891702d63a54477923d1212029448f410d827608940c280450b42245c0868e9511de244c3238169246e247c0338670830b089409d8025019605ac91e866711de247c18f8067263224444d48eb4827700940658919121e12741128c2509b2197c325813a82f345d448741758012244c1128649063624241aa89b3113905a62939237123d056e0b584fc829305240ad92231229056e0a48777244623f20a4c14903fa19a44e7815b0932293493b917a82b729544a941498196273c8d0891b09322432050c0a102b60d3c1a4837f069200041ab864906b601142d5923d222213640c7878b121e0524451415b8142056c8cc834f069201142d5880082b702841a7834908a201142d582f906ae056c8de80671aba0c246fa8283050e0a2480890331f2e4e2c34891ab04b605a408681311cd2164c31f8f0082d349f40bc415b86920d3c22880451f2a08f411f9003046e1c0c0ad8067000207a488f415b9f2e420c8198df51d923f3c1f88199033a102c7ae40a1808a0284054c045250a05a4464812f0b420fcc82e831f01522344324815b247902a645d88b70c860d9c0544169a50a192c35e815ba2221364032cc25118101164a1804502b605a44908175129201944a280090c1a48dc94285c5128222f42ab87cb12160d2c14981e680cb05d44a48045146223cc01280cb268a01140ad8175129219240328185117a211c10684ac830b056c0ca854f0ae90196022815b030a22f40ca855700ca25020cac025019601140ad8175129248f426c87cb121606541a583d711424a4449c419582ea2524479816912420094065819500023a9c49d41958bf609e44d14185830a05a449085fb008a05d44a4864902b6211c9998afc830b01140ad8175129219240b48921056e0afc12188bd1f2a08341458349055905d60b4892111e605d4615894482eb05d40ad88f302d2248498085c50ba6183c4a0823924ed05d60ad8025019623cc02286610c4a20520b4c045225e3a541a78649128222f44a485570ba61f2c1a2890a82b7056c1a7814f129224840b48945185623ca0b4c14f129224840ad878126be23ca0adc93f004a032c45e8203225502961b38a3f071e0b04052410f87660f92085c10f0615040e0d19326816318e40ca40a997021832052c2e5260249ec8af910f08e6068476b40658c961652028d1990d11012e324830d038a44c416f8c9b07b61fac1ac815b0d61003e10182bf04f60c040bd87b48007192c33086bd0d9a10941d786a28003003c000864d064e000c028874a800707ec001400d9cda0034708400380060d24000864d001e0e4a001c0a9014a114402580650006009400092310bda151423e8e270a6a02c43f880d70a921b6c07a87e509f6397465c8e5b081a209c9d040b18096009400783588153000c012800f06410296000847d03ea0c9c326800f00a306dc02840658216009410d85448097) (ReplayFast.packedGroup 6 0x1a4402b808f023a0a741198fe6823b01b4228805901ba0684900818d08de42ec85383b7111d023e0bd81a102a6046406e88730d2e1b540e1853b0d261a7c3c38691011e08cc08e4153834205ec06e88730d2e1b540e1869122d200f403590890a4a0d942aa411d80b20374750829d031a1152047c233011e3cac0368efb1e3211bc02e408f88f21b1202bc119034205ec06e88730d2e1b540e18691007a01ac8d1808f0a4a45a402c855510560d9477e80571e563a9208cc06d034205ec06e88730d2e1b540e1869124c200f403585cf0e6a0d7c2909200811f01b40bd88730d2e1b540d080dd03861a44047852500b9023e0d0817b01ba21cc34b86d5038614940d0817b10e61a4c34f878708a21a448b485ef04d600f403581bb023215541b2808f0a56054a047c08f032e04720a9cf2b0e2902a603681a102f621cc01e806b2346016423980a90aaa0a841c6413f80da06840bd80dd10e61a5c36a81c30d2249842f7803d00d604fc0a981598a4a48020a9c2b9071a0d941af8d4d0b9e3adc7958f0a827f05ec2f781a1007a01ac135840d02a60ae409f838c82a701b4439869100b2037401e81a12402063423790610d76415a09fc29d053200dc2f89000810304fc0ac8081085e398a040c08512fe02044aa81370e76266a09bc1531312265c01281370cb23f820acc08512fe020421f4153801e24cc1a8834f1162233c0408955027e02144bf83d1195e01120a3c5a1008904de00782d9126502160a388cf010204dc0fb808511624d1c4aa4147801e05c209fc085116200940658965257a241209bc025026e266c004813f250a196209fc137133600244c48fe1132d04de0078933069e0204042802503d604dc0a2854906661d2c0c54137810a02040f588cf12aa22c401280cb1be206044b28119094e0b4c3088044810b003c1a889328103003c4998351004a032c040914b120902060078933004a032c3f283d7131202040259185069e233a040c165001f02044b98997001e26242a980250196128c8e68904801f0214007899b004a032c1c4800912fe04dc4aa83571162075c1eb896502620f3427f8ae51c6504de0408973001e266c0048432810b0204467813712aa07dc0429347116102161a58081026e07dc4cb80250196012c12880852342405c4c481fd24ee264209bc997119e009406581370696012c17382a320a904de01280cb026e2624458934107ae259209bc997001e266c2a98085069630fa042c8cf004a032c041d1850095003e4cb80250196020c4c48137010a233c32c82bf001e09d40ad88b0826f020c4c485fb132e02040fb91470b8a05dc0ac4085932e020c4c485fb004a051c1ab87e5079607a49114083804a020c042813703a20d24041413786ae0f5c3f240858106265c04081f723e604da041c9970106012c128909b1209020e46782bf004a032c0428955027e0c043da827b02f6020a09fc99703fa49dc1e68991008a171c2d28be6810b233c4cb808112e610d43da81bb2232251c1e883d30f25020e1a588b08103020c4cf8081027e25940a98225004a032c1a5929111610206040808507ae26220adc34b0449054e041899f004a032c0a992fb0002056c75a413f800204fa0a9c083133e00040a94085810a0206041899f0002009404080ca810b020c4cf8001004a032c042815f00960b9c861845682bf07142b383cb03d205ba042c567004a032c042834b02fa0d5c32c4085804a020c4cf800107121f3c04240838106266c4cb8c2b120904de42389908107057c1128025071207144aa81cf001225fc94288cf069622c40f5813701061eac0c1835b028a1f9425380bd0a35073e0af8225039e0d2446741cf93120094065820322be24120afc363046a009406583570d6622c2042c13103ae04dc0f64083926604dc1c7408192fe02048ba896481030be44bf815b087e129c75a874b17ca0464083812d02be074203fcbe317de302c8688bf480e7073c022406d83f608b403680730ea501b60368081046101b603f806d010637dc3ae935d041901b6012806d01750206685877c80e70204012834900e600c2040c79b04321df43ca821d0102021404182471d121704122878900121af443584f10e8a216a123c081010a14444334245810202140418dbd0b8221843c487450c96444442b4219843a08640408085048a1f0428687b0848b08740408085048a21c4251850e848b342c10e806d010202142868836843b08741a4804a846308643a6421d8432087401290370f41087610e8231048a40dc1a987fa848b00043be42319a1608b60368766843b01b40408083069208741a4806d045a02040418231065a0d4c3f0423186a61f7a116c349010a020c81b822d17922092116c349045a40dc416806d103a08c40048d0b122508b604280831d1208b2118c21900da020404187a5065a1e9a116c06d06920204041821d90520cb441d4219804a032c1a590370ec108363c180090f1d01b610c820d068a01b2039d037019501b6012876100da021404190370fda239a036c06d0102020c197807280db0d3c3cd83cd0102020c1328789065e239c03687c2841b08341a887bc841b083401287f6841b020403f834f0faa37c4106885c8433009489887f7068a40dc417420d810a01fc0418edb10fa4d1c1eb885284131ea410489f113ea))))) (q (q (q (ReplayFast.packedGroup 6 0x42d46b384371bf501ee30a800305ba002405e84f907ba01ec051812f025101b630a8003017a0b7416d800900da00440ed89e8817b1de4761406d80da185416d80430146498c0db80c506fe0b3c2cd87eb017a0f741e4832b05e600cc2628116817b01b4021811881474a1400480f32479010e001861505b64a1400483d1079a028c021923c8147185416d863513d101b63f5861500060b7416d9285001217ec8de812504721d4411f8ec30c5615740aa83cd09e60f5405180bd0c1a27a40f78515237a1714206854f0ca2159c06e8e2b00d903761e6840d237a19442b38145020e05841a591c501ba0c940f28a4d1fee25d20b0d1bd02c247148de865101ba059400584371985059601285930152473c9d4836721f2249496b8a9a82c347143ed8e831ee605ec70441558c2a049411c8ec3047e46f41f5800909f20f5c05e81519cc604a602291c5034904961f587eb0012199c094812509f20c2c64282228253185433086250aea08ec0fe81c90cce46f400182dd05b60adc94286510012159c2fd84f307ae028c05e8e63025201148e280670cea4aac93d834b11ea226c2ed88b6825341446a285b11bc5049633086250c2a15d40fe81c90c52189c8de87eb059e000c11582dd004a4a140048125081a0f3405180bd0c1a171428a8129069604c40a88f2b0f521f6a0a8c117028a085c8e288751fee23e2094c6150cc218942ba823b237a0b6c32880090ace17ec03641258cce046600484f880db019c8e280dc80871364036804281e7014c27c40dd9be6356c21b909881730f24731874b017a4e4c8f08e34808f011c2bd85791fa902c67938eef0a763c8a045ccc7197619ac6614089a60249ec239836705ca0e341c7915f221e03a40d0816480ff293c2b1406d83e200945e591f1247a4664328807f09f204d44f98a0d0a9e032c3ba895f00da02e406e407fa47a01fc2c584f880ff009406581f1004a2f2c8f8923d09b201fc27c89f300da055436590f7097d01fe91e84d90c9202240fe85750a9e4a441ca88c301162292021c043233248f4029800909f228342a783cd004a032c48088b70c9201fc045c34b0232012a03fc025275204c48e884ea808707ec0128053132201fc5a18a8f16ca155c058849d224e308c021834b161501fe612807e811300948af80ca80ff014c01281fb0012256c0c58ad114c630dc5df857505ca155c8d7862b0c4a04649c08b8b0696033c0d8851b13fe15a49a7406d8ae60b5c06b40538c2a0f441eb83c917961124731806d00a60f5c004860d0bc2054403f84fd139603dc401407f83f601fa036c06d0c1a17841e48151069602240948125011627b400b85748113063c1eb80930112065a049c0f320f5022600483d702a22f2c1e4844900a60d2c1b6930e80a700948c183d702a20f240368bcb0892063c0448053094e146c0c68359066e0f74537827680a70f5c0048bcb02a20f242249105031e024c0fd808900fe0f5c1e4806d1796112400486ed03f6183450482090f6e0bac02988350abe1bd40b083748113021c77181fb0111063e004806d179618342f08151230607340ec834b0115024e8c181510f9d022604481970125054603691830012197c0a8818f0aea1314365860d18c2179c30a8a5302be0c5a0c7c9cd23310546004806d0cbe460c0eb9237225a20148cc83d7004a0d641ee8a47138a474453791ff139a15d430a823f05ba1834022815101121abc3a7415193da0584273406d8c9a18941e883d7079215d40a8818f0c9200240fd806d00fd063e31283c90aea0f5c8c180251dc6325c0c6c443031d062e0fe802523ea2b42036c615047608e43db405d80da0172052c06d0149017e036805e830701b40cd418180da201a08dc06d023505f603682c8804301b4010417780da48020b8c06d1d7105960368ed682b701b4578415380da19f2096c06d23a90056036801480d701b489e40278c9219a4035802502ca003c2068153246e198411f82cf05ba20148de901f02b60df4273834b011200640138087025a074c35787b2829f053c1ef416f847219820b2c6690c2a01aa0adc66900d648dc0ad802506f6407c2e281650aa2230c0b78a83230a2c020b7d35d11ce1f2c54a4165971e31345588a6682bf06dc8de415b8cd24a140354159910a319c13441538cd204fa0a7c30d226e18540d68a52827f44c44ba406b92e2003c2d5922312dd003e035800f12e104761018a48801f25d40fd811d029e04fc30a82db001d04fe324912d0cbe13646128958823b460c49d80dd8012037432483d1270231149648c2881bb0374007411985ce085206ec025019625bc896923712da256424e86430aae008c47c400f801e2f0a035c97500d6023e0fd808080d701ac324912f124e0094065923d09b20094047803111f244241ae80a91f620d5c461408f811e0d2c054c7f31149023e893895880d747ac022405784de09cc7c0403d82b201b402b80a9034205ec06e88730d2e1b540e1853b0bde00f403586910aaa0ae41c6811902a6017409f808f023a3a8a0acc873034205ec06e86970daa123a08ecf2b1e49023e7828f2b1d5d015e03681a102f6037443986970daa070c2f7803d00d6015c15c815880af06840bd80dd10e61a5c36a81c30a7604fc01e817b034201ac43986930d3e1e1c06e86970daa070c1c6853b0ed6) (ReplayFast.packedGroup 6 0x32d407580ff008200542494139875604e42be8cff1a6a33cc662804b01d60a5c0a680411a2104e68e98711230e452438d87e7249504ae6988d211ada33bc6608d0d1aee358c1d580ff008204aa09bc1371ada11a46b1413788c611846b041238bf606b4047800300ea003c05180210d86009491b864900fe197c26c84f90172407c084819f02be327400f83e708a202a40b9856503be0664049840d03b6111405980b11d52061406680dd88c2052a066d2070d2e1b5429f81c2816702ac07380e31c623dbc7b081391e6d02c605880b30ada124a059cfa91f0a3df47cd8297096902c601d824d02e21a6434d87270e42124c065883302ee080c25184b7118102a620681db07ee02a40668cdd037e18cc23180e71ed20932054c89f03ce0e54383407f8f2202cc32b82f70aca02a203ec08f0c92142433040218146023c32480210f1a0c52010c08f0c9219840478021237901be91e808e8043023c324865f011e19248968003246e00945238021163a442c839801f026d008604780a3037248dc324912d100a1ab4125906f148e073c1098003004a101402284b300ea003c0f88bcb06fa01fc0af807d05aa08e41ac8817034a03740b9804b019600845b885051de63a34058837319e500868d0804102de008478c841f19d5008607f8505024601bc84f90150d6a0954010416f882210646b6850519dd01f62288003004a10140228649035a01f408781fd04d60d5c144813302de13dc4568fe1115105be67f83091b8104ce2a38fe10db904263248003246e0094084821a81af00648d881330d9501d604780750c9244b40b7800301ae006401583e681af035c0478649061a326a06bc08f02de05e40af851880eb023c324865f011e1924942830d038a01d488f87f50c260b447bd4075a46e023c32481c9094e073c0b781c50bd20c34771800301ae4a140da802514a601d20e7c1f3095901d61218075163907260d684f8838b023c0d681c482f3192401283bd02f105be30a808f02de44dc324830d035a294c32f81c596f613e20b7d285038a023c324830d004a18548cc816f074244dc64d835904664dfc1e78890838b023c3249285088906f67c08dc504de3e2a0d8d197011d06b6000808e83431214022415d82ba003a0cdc0230195063e0fd8796831b07ec3fc418b83f620620bfc1fb0f7d05f60fd85b482ef07ec2dc416583f6217a0acc0bd0ced053e78b90990a0a422a0a4d30b001d04fe253800e826f0bdc31840c78a2a003a053c74b001d028660291a08003029c8cc923d0c9244bc001867709ea13c405080010a9206ec29183690d56031c09b822f24ee02e209bcb3906620bea063c003008a00941a583c702621a8c93e80dd0bca1d243da8637018d029e91e864909e213d40a7919913f6407c3248677247a13d402284f101420004012840507be44dc2a481ad0a461aac087822f0b1e02e41b880dd08fa0af413187490db6029a087cb390486043c28340a1a47a028414480a100021924278879109ea04dc02ac3df00aa1d542de41378422028691e80a1026e192433b854907320d5c427413789ea13c409b801900560ca209bc649039a1522050c0010c920284145854513f613c41a48158814348f427a80a109e23e541ef80010c92211c05c82428177192401287ae814348f4135928506920d5c16f80250196012c88480cb09e213d492280a10bc902a62588630810b0dfc2cf81e505d2147c7f7401f803a007c2b2403183ea012a007c031124e0d4400740318062044a040c5a5008900c6040808512ea23e44b788c3001e4a5c1a58030810b020446180850406457c47c408592de023c4b588f9000630ac4b8408186ae003a013c34b0095003e01280810176249c0fd800f010a009c4b5800312e2229447c80f312ea48f4278934112b1009e0408025017623e49ae802712e24a144614027804a020405d892711f207ec0078085004e03cc4ba400f801e04dc00180a9004e25aa054c8f912ea02a48e2927a8047008c044413783f604dc007c971001e02a60408926801f25a409f8025015226d454a81bd0292003c2458176815304fc4b488a502ca02a20bbc4e10a8505960de80f3270e2c0209fc969114a059409f8081124e44841ad8367237a25d20b2c8a501022c4c5a38b490f5a0d2451c413f810222940fd8b4b1786311462981bd23b202a600784e1254902060fd80811e0602a42788959093a3c0c26c8113257e2292054c13f12d202a429380451d2a0c7c4b683f324fa416a054cf0309e613d4206800f004a02a4098831f12d2149c72e416181c605da0aac40d0b6d04a61cd8a1a804718f42a88023174e0496267927a82333a5404740f3a526029206ec17f19121d6a05ec649011d0056390801481730bbc25640a3a262023a049c47700ff00941de844e80f713245ea406d80fe304a021c0111b99000e30a80bd059e0b6c3f592850ca200242b385fb000608ac036807b081a0f3404980b90aea1094215860d01464934754804313d215c431a801122fa037485590831ad23f6c43f817d1f3d010e03d8043237903762dc87310e36037467c90dd1ac503762dc87330d3610dc434824d1b8902e630a928500f60f34049840d00da02f432885670bf608e411d84251a8e417421b8de480f7185405e807b05b6009400484f911060f5c05c40a3834a)) (q (ReplayFast.packedGroup 6 0x51c4c74185815216fa0bfc02d0cae016a051c0a3011e3c0c35583510d02075474a83a50dfd04860478e950241028e0478f0309e60d4474a927d098a1a0426c80a3230609e40be817f015a05a44c78979232a253a0bfce6d1bf205ec7b0417d915622bc45984bb114d05de28f897c81bf037c6774171a4fa05c40aec0f502ba41720b8c0f51a8d05be45b820311f905b61a4834b032905a64bc81658a4e264a0b1c52f0a3e26020afcecd019a3b620aec0b920ad053e333808e829b1aec07d414b828a46da09fc0810d0d04e624e863f0c45042626d8108825302b40408044822f003c217873a821302a43c54107815a42aa07ac0f5016e03ac6a540f582123542058ccc11cf202c473e40e1998239f405b8e6c81bf35b42828d74812b3db47b385051dd901fe03f9060811b041c93c40858252284a004c009011d014607080df1ca500261a882850d023a5418f8025001204c4019ce5f24fa395c0758e5a801300cc1a880252752014400482d9248a032c9ae874880a30d440128033103e000474a8361063e02142c185e501020142042c02506a200cc142881e80c335f44db8cf2808f011c7b08f6f016e33f2023c047019a03ac67f404799f202e47b140338d02023a00bc3d10496030c11e8a75046e03041ee8a6d1f2a07e44089277002e0a2c31284090be60d440479111203e011c35680630f0a40447e78b8500da1cfa00bc3d10496030411e80c324ee17cc20488110c4a0f741e481270fd600cc1958a75046e009400b84c5183e041c046808f222244bc80f8084802f0f4412580c31022189409383dd0fd60cac53a80bf002e0254063401787a20f7400b824b024e27b4316862b017e45f408b4017802e204409c401787a2092c07a80bf024e3e541e483dd1022005c0cb85290c621fac18e401787a2049c1e483dd0986005c03081f3153104e61ee8025266a0f4412580c314ea03d405f8f95011e44bc331919902720974260838315b2031c1dd8831029d01fe83585051e15011e32f834b07a2092c07a80c301820f745368f95148e44bc07e927d07ae0f2400284c5032e0d5c3308145263a1fac3568237047a00cc0ae85f300fe09e402382e923c640346e18a6a8273291c8979391004a0f241ee80050c620bcc1ac413783ae06543c2864f1b56269a099c8cd0152231a010c257016e0082096cd5b016e4202095c54701521f1a091c0250335048618f81fe822323f40a388fe8213033483640ff89f614f433040fb827e031a076c40d02f90116211804481d7104402240e78902011206ec48d0089033620980448173107c02240b788320112059c415008902c62108044815b0fcc02240a98b56011204ac50102d9024e2809132801f1464007408d8a36003a043c441001d010e968804280ff004c57e407d807e025203dc00103b501d6009816280e30adc0764057a5a20dba015c013142100a62be818e804306f40108dd104da376a010c05704e1007e01d938b04da078c2004015803e008400a8ece804315e43e8401f80f63b3c26590b2802b1f64265857b2161004e0099285017a185400a823f003100560d6834b179618541a28021002a2f2c3069237003d00860ec81cc802b005400cc661011d00561a287cf0c2a00543168751004a06b41a2834b246e0084022927d00310086012834b138a005417a83030c2a0b742798425004a008400290f71c25006640b8547032a05a40994015802a48dc30a8071003200ac043808d011e00a432f863108ba13041f3407185ba008200ac34b0c2a0b7400a802080a705ac2164041819e1172010c6730cee0dec273401f8d82272c022401da0e60ed200ac0250006014c0c6818b02ca4af40bf4013a50a01f404786490cbe13640129237000601d4010807f088a02e40d680a30d86003c2fd84f90372076c206901f0126067c084819902be007c64e801d20de03ec8ed8451015205cc02081370256005400980eb19ee078467a4013800e004c09684930e361c6435c87310e2610ec1298d35196e340c0bb8201024101062fd81ad011e000c03a800f014600843618025246e192403f865f09b213e405c901f0212067c0af801f193a00748ed8451015205cc0cc8093081a076c0dc844500e2039c0204071816602dc009800700e21a4438580b1015a038c1fd8f6f0afa3cda058c0b11d5203340c240b39ec23c6484f80e30a0a033200fc08f0c920094838401d811e06b405180750c92008491b80b9004a000c03f901f033e057c0cc865f09f20424049840d0d86076c0dc84d9088a003c2fd8c9d0962007c31882f7003a077c1f38451015205cc00a80b30082481c34b80b71ec23c64765847b019902de00a80b3240e1a448ae80b1016e11a485f87fd1fb90106228808f0146192432f81b920de06b403a8021246e02e4012800300fe407c0cf819909f2024c20684d9088a003c2fd804108c602c2020c451081a17ec0208fdb1ef23f4c3a184611ed10106228840d0bf603740968493052e1c6c80c8f8123461d0a00ad06f0029007e04780a30c92197c0dc9237193a41bc01081ad09f201d405c8025000601fc80f819f02be06640848093081a1b0c0ed8445001e17ec00f856507ce077c2288123002b04dc095801519f234b468e80eb052e04b200ac0151ae234bc67d8d1f0afa03ac0884015875604e467b8ce11a02) (q (ReplayFast.packedGroup 6 0x23a0aacec3011d054e382808e827f13d4047411b8cbe023a085c65d011d040e325808e820300245e840ed80122492072c00906fd038e0048bd281c3002417040d980120df2058c00903a502ae00481d6813b00244914097801224aa03dc009113d017e004893080bb00244944059801224ba028c0091269010e0048bd8807700244964029801223c2005c0091175001e278808e800b3fa47b78ed907de4242000ce7d000e39b400084270015000604780071cda000400280b109f205341d78a2d1cf6407c0b14005811e00246608059000e39b400080051ca600a401d923d0d82117c23c80110c6a39fc7188e650bfe017a01dc007084a39b2014c0071cda109400fc6bd011d001e0028e5307d6007c00380e0803f002c21580291cf100060478001001613d473c801f1cda00a62648e7a803f023c000800b24aa2c1a005c07f046e390c11e8e3d03c2001472982911cfa3e54005805104e640fc73f800d274a1ba42bb92031cd9003601f82730dc6469c34686fd040e02a48c54001811e002400080051ca6330402c80e50a8a13d473e80e124fa0ebc12e8577145a39ec31a8e7f1cca17fc08d4005800a1514047807f000a310411f801f09ea038435d83af0cfd0016047807f0466390c11c8e3d00521a448ae800503c208fc006917d061645fc0cc802d1cf639948de805d053a04fc235924b0cba007c0858e710aee0efa006c009011e01fc01486911c2208cc72182391c7a07848ae87091cca010c32e823f198200ec73e8e7b00f6025c18a8323001a388478f833d1c9621042bb857d013a39b2006ce111cf606ac930810102a6055c006851f0752432464e4097804a01fc1198e43047238f40f0869122ba1c24732837b03a101ee00481ab00fe08cc72182391c7a0784014869122ba1c24732926106fe498c0b18323036e025c71040439cf2132c73d4029800a01fc11f8cc10472481471e40058012023c03f8e7d000a08cc72182391c7a08fc66080d901c638c402181d700224b4407a8a5b00f638440b98e651c4239ec18787570dc6456c9078102800f39f47368cc1000e390c3ce8e7a800f39f4736800701ca01fc1178e3d00761fa434891ab015600a42bb822702aa1a742ff8e7f01da392c7f183490be103b68a3825a805301fc11780291c7902ae03f822f1c7a39f407685770053059c1109109015e392a00fc08f00fe39f46608567000602ac72981751cda038400380ed005215dc721822f0442007a003c0e500fe1cb4399915d0d361fa4003803b0dd238f41178e4282eb02ac7298175011e01fc32e856724fa1654423822f0be2007e71e801f1c9505d601280cb09b20f448a5912711ed04fe0048e79028645fc7188e7b0a96399429c877e8157023c055864b027e1654119807e827f02ac03f808f0c9608cc423926b031e10941fe90fa8157159c73e807f027e05d466082330472390c71e803b03c2061c0c787a31cfe15ec05580ec831f00244f2418780fe08cc72182391c7a078401d826b0596081c36f873301da00a42bd8e6d101639fa0bac23f00fd04fe03f823f027d057608c89f8827b04644514043801203e402140f580120b3206dc0ad0b9a02045c340b3810242aa03fc08f00fe02cc82b90ed2332063c0a784f320d6036c0a4830b09a23ada06dc08f00120094065807f233243b40eb81311ea2396c0ba8d650a4e4aba059c08f00fe43b48cc818f0cc2189c3258fd9018d025e080815680ff01fc834809720ae02cc8364097a4fa023c332807f8012009407a8e5b027a065c03f884f01fe102410f905680ff065c09e80f51cb61aac6a580390d56352c0b9815d075e025c6f48ed3030e01fa04bc08f0012036c72885ef0d2609ac34f809708a20f7c1888003054a09220cbc54909f204f604781b1027a415c278919920d602b40b4418f82c641aa07ac08f01ea063c8cb813c831f023c01292f9232e101c07a413d811e1aec2788805049e41aa07ad057011e0024012919901ea200c26281310696019c356904a80ff01fc0074105811e041482c84f3027a02fc401418da3d6023a0c5cc41011d046608c818b001224944ad937911ed062e004808f0232259c49289b312b504660478001008a2d140128ad305ca164c17f40458012023c49280450006044c47b802312b9011601280cb12c623dc00480f312490026047831f031a00241a88113008a229c95e88fa808b063408c812f02261274022890713260b9406f4045811e063408c83511e061364012804503160d84893418b8976062a0c6c18b008a002408c812f12b6257c25d89668317460c022896300120d4401280450bca3c4c4be413fa4fa0382042c2590c3602142c0868f142904be8cc808e81bf46bc4cc406180c204bc07580de825f359c6b0850519d5048624e92e481fb023c8cb812f20b902ae396873322ba1a6c92580ab0fd10116047831f0089028e07e808e808b023c781804509e63e540514045869e0112051c08f1e0613cc8cb8170808b028c022808f1d2a3c0c27988cd00260b6c309812126aa092a022c08f01463c0c2798e950d0217ec022912f07ae192413c88c9027e2342022c08f0bf63c0c279868109b223244628133015a04ec02240a3a306023c05183d71e0613cc1a680cb1d2a1a0404781852332062c3b78977130612ec4c5418b8ede261a0c2c185130e) (ReplayFast.packedGroup 6 0x4a0a00ec131271a1d247358e671c9e00047068e6908e617f414a81ab00e201aa00dcfcf1bea3e5c1029032801f0d5c6388103001e06dc026819707be00940c4801b06961c0c22e80d5045241c42cc862b0671006e081800f036e01340cb820f035a007c1ef91370f3200943aa84d903760d2c17b8141010e0e5407681b9071d003e00f8011001e00e427c84c123e2006c0b980c7006e006400f801103f21aac362804d20e647c4410910b0286040c2bb80f50bea2b6440485970dde00741198035009e058c386805b0062433c4e19099208a42d40d4818080b7015c6fd903900fa42da02bc0eb016e35d200dc01f001e00e427c8011009a004c1a586ab23e241cc36284c1018e058c00d81af0125006e030801b219602dc8544039803e00441a5800f09f2009408190710982064c0c4833908b900860108062806f015c0ac400f86ae003c01c80370032007c0a181030c2a064c1e7845d226e16440c4823301e207042cc4037803e00940b5834b0022136408181bb006e150402d80d700d2109456c4069879e1bba02dc51f029100e61a5810300d1003e00f816b009a476c012801f02d6004426c81bb001e18ac2b0834b0892035c377805b00724bb4063405b8022040c0ab81cd0b0e2ce2007c01f020606ec1a58189001e016c034c1f10385003e00f84d90376004c01c80190206150430a82330b324ca428f800e8073079401c405b804a13642bb805b006f009401b405b814a150a026c019003e016c0c3804c80b7040c02d81b701360f1c0fb405b8032007c026c011026900e61c7805c806f0174065803712fa03cc4c0403796a21ed451d403182be336a017c13f02d6256a00cc14f006e04fc00c81b1002600bc0b4802f029e00dc018814322fe04fc00c81b10026413c7a981bf069607fa017c031061600b400c81b122fa034411580d3005e49d400985f9038d00de00c81b1000600c4012900322fa0c2c0bf80d105aa1bfa00dc061019a02e485190b50a0a3c6a00cc031061600bc00d802d22fa066406980bf01a2050c8bf83ed03be013400c8103045617dc93a803706920d2c04f805a806f00dc0e381bf20a6351472a90471e9611c414f803902c1016e018917d01a60c2c0178019020649d40ef80d10bee00b4115814307da3cac3d481c711550136018814f004a0414795805b025e400c8bf814322fa0c2c09f842900ee01e406280d101a607ac016802f0032040c11585f70482195c6ee83cd0fc616cc02681370f52021401b405b86ae06c40a78031200605ac012813f025e0c2c016917d01a60344214822b0bee071c08683611e2601a2022c0b518b900ce84c80b91ab500c6019807f00b601140d8814f02d607f4001812f004a00c4065817d0602047c08c403180b607f4012834b006101160a7803309f201fc00183d70089016e03f81b101ee1fac02d80e3050103de03f81b1029e1fac16140e384560304125407f806603f40d8807f01ee038c47d40f781ee03fc09189cf00b903de088812101ee03fa090c05f26f225f207bc0250196167407980f700b9044601280cb011200ea07ec0fd00fe06c401981210222240c47f84bb11f5048601d805f09760172088c0fd029e05ac0d8818500fe19a41b3927b20a214bc0728335014d03f603f803301fa23f407fc09726f225da07ec14f02d601fc33481b1006603f40888147007605a493d40fd829e05ac03f81b1006603dc4bc80ad01f903de293907480ff04bc01980ff130203dc056898b028e03f44ce813b00fd03fe01280cb029e05ac09780f712ce262c090890681ef04bc0d8899281c7060c47b40a581c6122418c809d0196029422640e381962674226808900bd02d60718b5b26f231fa034c02501961b8402e88fb01e625f2022c14f02d609e403f403381fe053c09f927d029e001c01280f7006606b42c98179027e14d403481bd016a087c6a390470072067c0fd8f4d060a047c02241bd806603dc0a78007027e009410f8eb280d3053c003802501ee00cc0bc813f043e053c09f81ad00d2411c0cf8208806700940a7800701ee04c409f803282f300940a7800701ee04c409f81ad006605c62c993a906ce079c06540f782e203dc0a7813f01fe1a140d6824b00fe067c82380eb20a103de0a7813f01fe1a147ca8007035a092c06080f706ae0d2c0de820104b205e413040ff829e001c09f80fe82e3053c003813f01fe05c2086c0ed167a30cc08680f3186108261258d4681eb067c07a401581ca0052103c1c301a601d200ac59f037e00547f74179841e082c1b8416d82062eca004c00902d904ae004812a811f05e40474137801204da05dc0bb011d068e0d1808e8403002418341ff80122222001c003011d07ee00486e683f3002496841f78d46023a0fad2c7011d06560048194826b04d4047409b8136023a02bc00900ae023a0f9c0090d5901d603a808e83e31e3404741ef80120e420f6c00907fd07ae00489dc83cb00240f241e9900a023a0f3c0090c6d078e004854683bf2e7404741db8012213a0ecc00921d1075e304808e83ab00243e341d38d9a023a0e8ca05011d071600483868387002418a41bf80120ba2033c00900cd06f600487848373002419241b7a222023a0d2c0091ac9067e0049280802300240084197a6d2023a0c3d255011d05d6570808e82cf291c0474157a03e)))) (q (q (ReplayFast.packedGroup 6 0x1419184b320e60f8c93c803500560254000812b01de058c793402b801a040c0db815304f100260028349001200760b3800d020601840da40098012028c0064009802a001c0068103036e054c007800520e6208400e804703c6044c095800904f2080c7d4401d801a040c0b380490e8e003402d87b8802f001c0068103036e054c0958062802b00340818015002e054c00981b70c2a183402785e304ba00668f88150802f00940208004802b001c002834924360fda008c00d0206131408d400d801e01c4008804f002200540268f95003210240038005001a07fc00e80ad1f3e37f481d8273002d00360088015009a3e5400c8409001e00ac0198f2d1e8a3d846df805b001900ce0088015009a3e5400c8409001e001419180eb1b763ca47a08af3007e09cc301805b1e66137c14881e1015e20e4395903f1e7a11447af87ef1ec900ae0088015009a3e5400c8409001e3d8c7a38f2f1b82016c79d80ad0409003679b829103c200343fe401d8102051c0ea800303c5006600a80110186092a00ac16b0022013c03783d1000e003c0028015003200cc1a4801d00d600aa019c347000900ae06580451d3e233200ec00702d6004400a801900de013c1e8800f03fe193c53b80cb0c3e011200cc16b00de134a00ac04f0c29004600c927d005600640078047003a00541eb8279002205dc00381ff015a02ca015c01d0032003c0c280250196011c0028349069606543b781e2803b006493e800f008e005400980050696000c00c81ff03c6058c05681472169006600a8167000a05ac26383c10d8210b4069885106960234306816b00de046c4f58629000a0d241a1818f0f8a3f2a00ac0fb1fb2014c00a80fb1fb2001c0078011008e01cc26281ff015a026400e8075003100760008d63007a37e200cc07301f63f640078047000e069426280110a4e229c0ff8043015a00942178005003a05ec00c80cf08b6181a00cc8a7000a252c9a380178692065200ac02501f63f64003800f000a021c0ba8047019e07540d281ff04f2036a007c005069600da003c34b000b006400381ad219200140518007035a005405580bd004a003c00283d10f5e004c0158017008d00ae0028007035a005401280bd001e0f443d7801303aa00ac0ff813b020d00ae0038013002a06b40ea800507a2020405181fe802b00141e88007002606b41eb802b04f20052015c02b000a001c009835707ae0f440d68669006609e4462897d0dc2020486a4033805600141ab83d7006623d402588bf252e2542019c02b000a001c009835702e6044c1e88033120600e602580a1119900ce0d0806f09b200c4025835d272e42f429f904301d20aec2928682806322dc15f81d68057001c0d68013000a0f5c03784d900ba027402f8a69011e03ea00ac005000e009400980bd0fba003c1e887af1d963b6405b801719ad001601280050195003e06a80d301b20562002c015000e02f4002824b017e070a002c007000a00540158013001e06b4864804b008e055c2e2803102560d5c0998033015204ec4d18096806746144c34031822a261c91189948057001c23e80ba8037370479d8f47040a3cba002c0150056001c00981ad0036077c01280bd20e2059c1f181cf167201240d1835703b203840f9818504f200146bb401b800e004c05e835702ce0f6400d8507039e090c0d181eb03dd00ae003806f03be136400a81e9002606b405e8167039e006c0558047030a078c0ff81d5006202b49088129033a35a47ed813b01ce03740ad88fa8037001c00980bd0496030405f81ee8033001c05e8206802b063400340118022015c85480b91acd00468658d7d019a42d2003c015003200540038535015600440a18067001e0394204859f0036147c0c480a680371aac01c4015802a001c072806702d62a8a00ac01b002a019c00380e50056013c02d85970496030406186150be900ae0158046802b005402a8025000e14d407286bb01f61ebc0618067049600cc0b1908e806714d40b180328037005402a802500361634203401b800e039400d804700ce00ae015853b007304b484c402ba0fa424405b8d568037001c072804f04963e54026805b0182030c01585f500ce01b400d8165211e03ac84040158236189c08184c724fa0fb4039804f00b6200c06080c3005617dc00a400780ce001a00cc16b0031001e03c8077000e062c034803880ef009403b80ca80f3044c0388077930201dc31f81630ce101de489814b014d01c6003854c80d7193c0ff92e903c5018e03181948087010c2e989008087010c2e98584808701c403585d30b9a17140218781001501ae9ae85d300e2040403885cd0ba601aa038c2e50c7a4d842bf8ba7024a188a035c0030085006600c84c70c4e046a034c019098e189c0cb4019832200da00bc017003101860e9801880b708dc00c405582160062027c23f0031013611e80188073003c8cf8072806f0744055401d803a03ac05c8cbc803b00e4662400f803e003c0e280ab035a00dc08181b7032e01341ef91370eaa1aac0ed825d02da169c02d861515b2007402786ee803b015400e405b8032040c00780ab036e01340cb81db04ba08cc07c8599016218ac2b081dd0cfd00760d680250c2a17d400e834903950076837813104c600740b880910002234404580b90073033473740378366) (ReplayFast.packedGroup 5 0x240200cc017001a009400c800101960d5c07993a88033003c108815506ae13648938008802f001c4ce800d004a032c4818367132a419404440118196241c00088d112ce028495e804b069622ca006c00f000e00441a480510052019c4238641001a00ea008c025000e014406580290002002c07692bd00f601648d48026801f00940658011012e003c005820322be00a2008c011001f0d5c00740118022003c0038025004e032c8d0816f01e6028446840158c8e127492089988023001c01280cb133a240c4c3802300bd003e012800f01964d04004400f915e001c459807b004a032c079889a801b010c337400780de13640038c250011001e000806f09b2001c61280ec800f000403780050696012c012800d019613640038357001e0d747d88064801f0b9c45b8ead079a23f2003c00d000e0d2c02581ad001e23d447d83570061003e1ae8fb106ae231445f9043028a045a006c001004a06b44b1897d1e26179402f8903004a032c1ab834b0071001e000806f09b2001c000806f09b200341ca80ec801b000403784d9001a0e5447b400d80020e5400483570696230463e804a8013000409e4007872a258a002c001039201ba000c00d02a60004069825d000200140078007069207aa003c0090002034c0068103036e054c0098019000e00940028349034d003e00283490012003c0068153020606dc0008047017e0344003816707ee00740ca80212082098a004c001017e00340a9824a800300340a98011024e0034081815302ce0004008824b01823e54027800907ae00141a481b507b20f1400a800f0dee00b41318017003600cc0158f2901d63cb2019c01b002a003400083d702ce040c0028349036a054c0088f95009e0f141ec86f7005a092c0608263002e00240078f4501d63d02015c015001a00041eb8167020600141a481b502a600447ca804f078a0f6437b802d04960304131801708a2003c191802b0d421bc45be80af1b6900ae0048015001a00041eb8167020600141a481b502a600447ca804f078a0f6437b802d049603041318017001e45f402d8577234e4e94397401b800a059c00083d9001a040c0a983c50dee00b4008801507ae0d240da8f95009e092c0608263002e016c2bb800f0035004600481670002003408183d7000a0d240da8015000e06dc0a9800f008e078c089812b032a080c7d48f9f019a3442004c1670002003408183d7000a0d241ec811b02a60f1400a825d0192030c0c782f304960b140874001801a054c0818167000a002412e83af019200042ca83dd05e60b12000c00d0206054c008800904ba001c23e83af029a1aec00a81b7001e)) (q (ReplayFast.packedGroup 4 0x1c009813f1302008c47d400b804a002a004c025001100160128003000a001c009800d00160d2c30a82b7131647740254005800e4a14005800f0022007c26c8005019604740658009011222da007c007001a0d2c00980cb01062342002c005001a000400380cb0016002400c92850696005c04482032342003a00bc0cb0012022400b40198016032c00480890031004601080050012004400d800b0196008c00e4021801200844c18013035a19a4004898f02121b82010c0091306002447f80210336002a010c009132500060008966803b000459e401b800230b200cc0011675005e0008a3680230004619400f80022bfa006c001019600349a08118801b001c009800d0016032c459802311350036454800102ba032c08f8009224e136400f89828017002c065800103ce0bfc17280288017025c1a583570196020c0054009801e1544065800d05ca002409c80070026032c942935d11a10026007800d01960004004915f04060d5c460400f801a001c00980031316025c0219300801b000c47e8007250a032c30f88b68007000c003c001004a001c007800d002e259c24e8011120e032c172884701be264a00bc001004a001c00680170032032c00d8009003a4ea499f401d80120b949588c2b1159006e1a5804b00ce0b9c07988b720aa) (q (ReplayFast.packedGroup 2 0x4001801f257600ba001c009000a07d44bc8001800e000c0058011002600240078001004a032c006801f1325004600180130021003e001800b004a032c00a800f0001005600a800311f900560019379001500060038013139e0002008c1ed22b100360038013001a003c00a8906801f008c0c1400d800a) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33085 : (runProg 6 (evenMask 217) (s33085,get4 s33085 0) p33085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h98 h104 h107 h110 h111 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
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
  have good : Claims4 f s33085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4321 u91 91),(R (R Z7647 u28 28) u104 104),(R u1 Z3 1)⟩,⟨Z873,Z5020,Z873,Z873⟩,⟨Z1803,(R Z5698 u117 117),Z1803,Z1803⟩,⟨Z2888,(R Z7022 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4692,(R Z7779 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1107 94),(R Z5316 u91 91),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2036,Z5862,Z2036,Z2036⟩,⟨Z3319,(R Z7168 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5423 u91 91),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,Z6793,Z2295,Z2295⟩,⟨Z3551,Z7337,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4888 u12 12) u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1602 u91 91),Z5527,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2632,Z6885,Z2632,Z2632⟩,⟨(R (R Z4026 u12 12) u76 76),Z7505,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4376,(R Z7675 u111 111),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5054,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,Z5744,Z1838,Z1838⟩,⟨(R u57 Z2947 57),(R Z7063 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R (R Z4739 u12 12) u76 76),(R Z7820 u111 111),Z295⟩,⟨(R u7 Z1149 7),Z5345,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z6721 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3375,(R Z7222 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4826 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5443 u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2403,(R Z6813 u104 104),Z2403,Z2403⟩,⟨Z3696,(R Z7386 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z714 7),Z4921,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1643 94),Z5580,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2669,Z6910,Z2669,Z2669⟩,⟨Z4059,(R Z7552 u104 104),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4468,(R Z7721 u116 116),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5221 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1899,Z5818,Z1899,Z1899⟩,⟨(R u57 Z3031 57),Z7101,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4774 u12 12) u76 76),(R Z7837 u111 111),(R u71 Z321 71)⟩,⟨Z1202,Z5366,Z1202,Z1202⟩,⟨(R u98 Z2164 98),(R Z6743 u104 104),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3428,Z7258,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4844 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1490,(R Z5470 u91 91),Z1490,Z1490⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6836 u111 111),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3854,Z7437,Z3854,Z3854⟩⟩,⟨⟨(R Z779 u12 12),Z4951,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 Z1740 98),Z5616,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6944 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4119,(R Z7593 u28 28),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4627,(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5274,Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z5842,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7138,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4792 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,(R Z5404 u117 117),Z1232,Z1232⟩,⟨(R u43 Z2247 43),Z6766,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3498,Z7293,Z3498,Z3498⟩⟩,⟨⟨Z637,(R (R (R Z4864 u12 12) u76 76) u117 117),Z637,Z637⟩,⟨Z1556,(R Z5501 u91 91),Z1556,Z1556⟩,⟨(R u121 Z2547 121),Z6863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z3995 u12 12) u76 76),(R Z7469 u104 104),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1760 98),Z5652,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2856,(R Z6990 u116 116),Z2856,Z2856⟩,⟨Z4263,(R Z7620 u111 111),Z4263,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4330 u91 91),Z7653,(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z5041,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),(R Z5702 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7034 u111 111) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4708,(R Z7784 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1119 94),(R Z5322 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,⟨Z3325,Z7182,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4813 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u122 122),(R (R Z5427 u91 91) u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6799,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3613,(R Z7356 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4892 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨Z2655,Z6889,Z2655,Z2655⟩,⟨(R (R Z4031 u12 12) u76 76),Z7513,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4407 u117 117),(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),Z5196,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1853,Z5766,Z1853,Z1853⟩,⟨(R u121 Z2957 121),(R Z7072 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4745 u12 12) u76 76),(R (R Z7824 u104 104) u111 111),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5349,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z6726 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7232,Z3382,Z3382⟩⟩,⟨⟨Z484,(R (R Z4831 u12 12) u76 76),Z484,Z484⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5448 u91 91),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2408 43),(R Z6819 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3756,Z7404,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5588,Z1659,Z1659⟩,⟨Z2677,(R Z6922 u28 28),Z2677,Z2677⟩,⟨Z4072,(R (R Z7559 u104 104) u116 116),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4508,(R Z7735 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5237,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1920 u117 117),Z5826,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3045 121),Z7112,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4779 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),(R u71 Z326 71)⟩,⟨(R Z1208 u20 20),Z5376,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2194 43),Z6748,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3446,(R Z7263 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z609,(R (R Z4848 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5485 u91 91),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128),(R Z6842 u28 28),(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128)⟩,⟨Z3966,Z7443,Z3966,Z3966⟩⟩,⟨⟨Z788,(R Z4956 u91 91),Z788,Z788⟩,⟨(R u98 Z1746 98),Z5635,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2827,(R Z6957 u116 116),Z2827,Z2827⟩,⟨Z4204,Z7598,Z4204,Z4204⟩⟩⟩,⟨⟨⟨Z141,(R Z4636 u117 117),(R (R Z7759 u28 28) u104 104),Z141⟩,⟨(R Z1075 u117 117),Z5292,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5849 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,(R Z7143 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4796 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5408 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,Z6770,Z2254,Z2254⟩,⟨Z3505,Z7300,Z3505,Z3505⟩⟩,⟨⟨Z646,(R (R Z4876 u12 12) u76 76),Z646,Z646⟩,⟨Z1563,(R Z5508 u91 91),Z1563,Z1563⟩,⟨Z2564,(R Z6867 u116 116),Z2564,Z2564⟩,⟨(R (R Z4000 u12 12) u76 76),(R Z7476 u111 111),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),Z4995,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1764 98),Z5666,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2860,(R (R Z6996 u28 28) u104 104),Z2860,Z2860⟩,⟨Z4284,(R (R Z7625 u104 104) u116 116),Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4348 u91 91),(R Z7658 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),Z5046,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1824,Z5706,Z1824,Z1824⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7048 u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z265,Z4724,(R (R Z7789 u104 104) u116 116),Z265⟩,⟨(R u7 Z1135 7),(R Z5326 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z6713,Z2052,Z2052⟩,⟨Z3351,Z7196,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4818 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1360,(R Z5433 u91 91),Z1360,Z1360⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6804 u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3649,Z7363,Z3649,Z3649⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4896 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5565,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2659,Z6894,Z2659,Z2659⟩,⟨(R (R Z4040 u12 12) u76 76),(R Z7520 u116 116),(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,Z7699,(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5208 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1874,Z5780,Z1874,Z1874⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7077 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4749 u12 12) u76 76),(R Z7828 u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),Z5355,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),Z6732,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3388,(R Z7248 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4835 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u94 Z1474 94),(R Z5453 u91 91),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2415,(R Z6824 u104 104),Z2415,Z2415⟩,⟨Z3795,(R Z7413 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z736 71),Z4939,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5597,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2688 u20 20),(R Z6927 u104 104),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4091,Z7572,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4544,(R (R Z7739 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1032,Z5248,Z1032,Z1032⟩,⟨Z1924,(R Z5833 u117 117),Z1924,Z1924⟩,⟨Z3071,Z7122,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4783 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,Z5380,Z1217,Z1217⟩,⟨(R u43 Z2207 43),Z6755,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3470,(R Z7278 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z620,(R (R (R Z4855 u12 12) u76 76) u117 117),Z620,Z620⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5491 u91 91),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u57 Z2509 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z3982 u12 12) u76 76),(R (R Z7448 u28 28) u104 104),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨Z804,(R Z4963 u91 91),Z804,Z804⟩,⟨(R u98 Z1752 98),(R Z5639 u117 117),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2834,Z6975,Z2834,Z2834⟩,⟨(R Z4240 u117 117),Z7604,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4647,(R (R Z7764 u28 28) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1082,Z5300,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5854,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7158 u104 104),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5413 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,(R Z6776 u111 111),Z2280,Z2280⟩,⟨Z3521,Z7314,Z3521,Z3521⟩⟩,⟨⟨Z651,(R (R Z4880 u12 12) u76 76),Z651,Z651⟩,⟨Z1577,Z5515,Z1577,Z1577⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z6872 u116 116),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7482 u104 104),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z5688,Z1771,Z1771⟩,⟨(R Z2873 u117 117),Z7003,(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨(R Z4298 u117 117),(R Z7631 u111 111),(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4364 u91 91),(R Z7671 u116 116),(R u65 Z20 65)⟩,⟨Z915,Z5050,Z915,Z915⟩,⟨Z1828,Z5736,Z1828,Z1828⟩,⟨(R u57 Z2940 57),(R Z7058 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R (R Z4735 u12 12) u76 76),(R (R Z7794 u111 111) u116 116),Z270⟩,⟨(R u7 Z1143 7),Z5340,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2056,Z6717,Z2056,Z2056⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩,⟨⟨Z440,(R (R (R Z4822 u12 12) u76 76) u117 117),Z440,Z440⟩,⟨(R u84 Z1431 84),(R Z5438 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6808 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3690,(R Z7378 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z705,(R (R (R Z4900 u12 12) u76 76) u117 117),Z705,Z705⟩,⟨(R u94 Z1635 94),Z5574,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2663 u116 116),(R Z6898 u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4046 u12 12) u76 76),Z7546,(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R Z7715 u111 111),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R Z5214 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,(R Z5785 u117 117),Z1893,Z1893⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7084,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4770 u12 12) u76 76),(R Z7832 u116 116),(R u7 Z317 7)⟩,⟨Z1184,(R Z5359 u117 117),Z1184,Z1184⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6738 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3415,(R Z7253 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z493,(R (R Z4839 u12 12) u76 76),Z493,Z493⟩,⟨(R u94 Z1481 94),(R Z5466 u91 91),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2461,Z6830,Z2461,Z2461⟩,⟨Z3821,(R Z7420 u111 111),Z3821,Z3821⟩⟩,⟨⟨(R u71 Z748 71),Z4946,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5610,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u20 20),Z6937,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4104,(R Z7588 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4574 u117 117),(R Z7750 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z5838,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7131 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z334,(R (R Z4787 u12 12) u76 76),Z334,Z334⟩,⟨Z1223,(R Z5399 u117 117),Z1223,Z1223⟩,⟨Z2242,(R Z6761 u111 111),Z2242,Z2242⟩,⟨Z3489,(R (R Z7285 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z626,(R (R Z4860 u12 12) u76 76),Z626,Z626⟩,⟨(R u94 Z1547 94),(R (R Z5495 u91 91) u117 117),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u57 Z2521 57),Z6852,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R (R Z3988 u12 12) u76 76),Z7457,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨Z808,Z4967,Z808,Z808⟩,⟨(R u98 Z1756 98),(R Z5647 u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2848,Z6983,Z2848,Z2848⟩,⟨Z4252,(R Z7615 u111 111),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4680 u117 117),(R (R Z7768 u28 28) u116 116),(R u84 Z186 84)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5308 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),(R Z5858 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7163 u104 104),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,Z5417,Z1288,Z1288⟩,⟨(R (R Z2290 u76 76) u107 107),Z6786,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3545,Z7326,Z3545,Z3545⟩⟩,⟨⟨Z657,(R (R Z4884 u12 12) u76 76),Z657,Z657⟩,⟨Z1594,Z5522,Z1594,Z1594⟩,⟨Z2619,(R Z6878 u111 111),Z2619,Z2619⟩,⟨(R (R Z4020 u12 12) u76 76),Z7494,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u43 Z1782 43),(R Z5694 u117 117),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2877 u117 117),(R Z7017 u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z4308,(R Z7641 u116 116),Z4308,Z4308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u91 91),(R Z7648 u28 28),(R u1 Z4 1)⟩,⟨Z882,Z5034,Z882,Z882⟩,⟨(R Z1813 u107 107),Z5699,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2897,Z7023,Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4696 u117 117),(R Z7780 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1110 94),(R Z5319 u91 91),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2038,(R Z5863 u117 117),Z2038,Z2038⟩,⟨Z3320,(R (R Z7170 u111 111) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u94 Z1319 94),(R Z5424 u91 91),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2308,Z6794,Z2308,Z2308⟩,⟨Z3606,Z7347,Z3606,Z3606⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4889 u12 12) u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1603,Z5530,Z1603,Z1603⟩,⟨(R Z2634 u179 179),Z6886,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R (R Z4027 u12 12) u76 76),Z7506,(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4392,(R Z7676 u116 116),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z5056,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1839 u34 34) u164 164),Z5745,(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7067,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z296,(R (R Z4741 u12 12) u76 76),(R Z7821 u116 116),Z296⟩,⟨(R u71 Z1158 71),Z5346,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6722,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3376,Z7226,Z3376,Z3376⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4827 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1447,(R Z5444 u91 91),Z1447,Z1447⟩,⟨Z2404,(R Z6815 u111 111),Z2404,Z2404⟩,⟨Z3750,(R (R Z7390 u104 104) u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1644 94),(R Z5582 u117 117),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2671,Z6911,Z2671,Z2671⟩,⟨Z4060,Z7553,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4474,Z7722,(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5222,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1902,Z5820,Z1902,Z1902⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7102 u104 104),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4776 u12 12) u76 76),(R Z7838 u116 116),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z5367,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u98 Z2171 98),(R Z6745 u111 111),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3441,Z7259,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4845 u12 12) u76 76) u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5471 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6838,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3866,Z7438,Z3866,Z3866⟩⟩,⟨⟨(R Z780 u12 12),(R Z4952 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1741 98),Z5630,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6950,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4191,(R (R Z7594 u28 28) u111 111),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4628,(R Z7755 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),Z5275,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5843 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7139,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4793 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨(R u43 Z2248 43),Z6767,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3500,Z7295,Z3500,Z3500⟩⟩,⟨⟨Z638,(R (R Z4865 u12 12) u76 76),Z638,Z638⟩,⟨Z1557,(R Z5502 u91 91),Z1557,Z1557⟩,⟨(R u121 Z2548 121),(R Z6864 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7472 u116 116),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z817 1),Z4990,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1761 98),Z5661,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2857,(R Z6992 u28 28),Z2857,Z2857⟩,⟨Z4264,(R Z7621 u116 116),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4332 u91 91),Z7654,(R u1 Z12 1)⟩,⟨(R u84 Z894 84),Z5042,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),(R Z5703 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7043 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4712 u117 117),(R Z7785 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5323 u91 91) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2047,(R Z5869 u117 117),Z2047,Z2047⟩,⟨Z3326,(R Z7185 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4814 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1353,(R Z5429 u91 91),Z1353,Z1353⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6800,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3642,(R (R Z7357 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z683,(R (R Z4893 u12 12) u76 76),Z683,Z683⟩,⟨Z1614,Z5549,Z1614,Z1614⟩,⟨Z2656,Z6890,Z2656,Z2656⟩,⟨(R (R Z4032 u12 12) u76 76),Z7515,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4408 u117 117),(R (R Z7692 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),Z5201,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u98 Z1859 98),Z5772,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2961 121),Z7073,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4746 u12 12) u76 76),(R (R Z7825 u104 104) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z5350,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z6728 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩,⟨⟨Z486,(R (R Z4832 u12 12) u76 76),Z486,Z486⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5449 u91 91),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2411,Z6820,Z2411,Z2411⟩,⟨Z3757,Z7405,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z723 7),Z4936,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5590,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2678,Z6923,Z2678,Z2678⟩,⟨Z4074,(R (R Z7564 u111 111) u116 116),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4524,(R (R Z7736 u28 28) u104 104),(R u65 Z66 65)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z5827,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3046 121),(R Z7113 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R (R Z7846 u104 104) u111 111) u116 116),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),Z5377,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2196 43),Z6751,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3447,(R Z7273 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z611,(R (R Z4852 u12 12) u76 76),Z611,Z611⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5486 u91 91),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z6843 u28 28) u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7444 u28 28),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨Z794,(R Z4960 u91 91),Z794,Z794⟩,⟨(R u98 Z1749 98),Z5636,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2828,(R Z6961 u28 28),Z2828,Z2828⟩,⟨Z4224,Z7599,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4639,(R (R (R Z7760 u28 28) u104 104) u111 111),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5851,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,Z7144,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4797 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z6772,Z2256,Z2256⟩,⟨Z3506,Z7301,Z3506,Z3506⟩⟩,⟨⟨Z647,(R (R Z4877 u12 12) u76 76),Z647,Z647⟩,⟨Z1565,Z5509,Z1565,Z1565⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z6868,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7477 u116 116),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z843 65),Z4996,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨Z2868,(R Z6997 u28 28),Z2868,Z2868⟩,⟨Z4286,(R Z7626 u104 104),Z4286,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4352 u91 91),Z7659,(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5047 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,Z5707,Z1825,Z1825⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7051 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z267,Z4728,(R Z7790 u104 104),Z267⟩,⟨(R u7 Z1137 7),Z5328,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,Z6714,Z2053,Z2053⟩,⟨Z3352,(R Z7200 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4819 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5435 u91 91),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2339,Z6805,Z2339,Z2339⟩,⟨Z3663,Z7364,Z3663,Z3663⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4897 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5568 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),Z6895,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7525 u28 28),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4420,(R Z7703 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R Z5209 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1877,Z5782,Z1877,Z1877⟩,⟨Z3018,Z7078,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4750 u12 12) u76 76),Z7829,(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),Z5356,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4836 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1475 94),(R Z5454 u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2425,(R Z6826 u111 111),Z2425,Z2425⟩,⟨Z3799,Z7416,Z3799,Z3799⟩⟩,⟨⟨(R u71 Z739 71),Z4940,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5602,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2689 u20 20),Z6932,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4092,Z7577,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4547,(R Z7740 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1036,Z5250,Z1036,Z1036⟩,⟨Z1928,Z5835,Z1928,Z1928⟩,⟨Z3079,(R Z7123 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),Z5381,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2209 43),Z6757,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3471,(R Z7280 u111 111),Z3471,Z3471⟩⟩,⟨⟨Z621,(R (R Z4856 u12 12) u76 76),Z621,Z621⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5492 u91 91),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2512 57),Z6849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z3983 u12 12) u76 76),(R (R Z7450 u28 28) u111 111),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4964 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u98 Z1753 98),Z5640,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2836,Z6976,Z2836,Z2836⟩,⟨Z4244,Z7612,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4652,(R Z7765 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7160 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5414 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,(R Z6777 u116 116),Z2282,Z2282⟩,⟨Z3522,(R Z7318 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z652,(R (R Z4881 u12 12) u76 76),Z652,Z652⟩,⟨Z1583,Z5516,Z1583,Z1583⟩,⟨(R u98 Z2596 98),(R Z6874 u104 104),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨(R (R Z4010 u12 12) u76 76),(R (R Z7486 u111 111) u116 116),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z851 65),Z5001,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u43 Z1773 43),(R Z5689 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2874 u117 117),(R Z7006 u111 111),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4300 u117 117),Z7634,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4368 u91 91),Z7672,(R u65 Z21 65)⟩,⟨Z917,(R Z5051 u117 117),Z917,Z917⟩,⟨Z1835,Z5738,Z1835,Z1835⟩,⟨(R u57 Z2941 57),Z7059,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z271,(R (R (R Z4736 u12 12) u76 76) u91 91),(R Z7795 u111 111),Z271⟩,⟨(R u7 Z1145 7),Z5341,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z446,(R (R Z4823 u12 12) u76 76),Z446,Z446⟩,⟨Z1433,(R (R Z5439 u91 91) u117 117),Z1433,Z1433⟩,⟨(R (R Z2346 u110 110) u125 125),Z6809,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3691,(R Z7381 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4901 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5575,Z1637,Z1637⟩,⟨(R Z2664 u116 116),(R Z6899 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R Z4047 u12 12) u76 76),(R Z7547 u104 104),(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4455 u117 117),(R Z7716 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R Z5215 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,Z5786,Z1894,Z1894⟩,⟨(R u57 Z3022 57),Z7089,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4771 u12 12) u76 76),(R Z7833 u104 104),(R u71 Z318 71)⟩,⟨Z1191,Z5361,Z1191,Z1191⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z6739,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,⟨Z3422,(R (R Z7254 u28 28) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4841 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1484,(R Z5467 u91 91),Z1484,Z1484⟩,⟨Z2463,Z6832,Z2463,Z2463⟩,⟨Z3823,(R Z7421 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z758,Z4947,Z758,Z758⟩,⟨(R u65 Z1701 65),Z5612,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6939,Z2735,Z2735⟩,⟨(R Z4106 u117 117),(R Z7590 u28 28),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4579,(R (R Z7751 u28 28) u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5254 u117 117),Z1046,Z1046⟩,⟨(R u98 Z1957 98),(R Z5839 u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7132 u28 28) u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4788 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),Z5401,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2243 43),(R Z6762 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3491,(R Z7287 u111 111),Z3491,Z3491⟩⟩,⟨⟨Z629,(R (R Z4861 u12 12) u76 76),Z629,Z629⟩,⟨Z1553,(R Z5496 u91 91),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6853 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7458 u111 111),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R Z809 u76 76),Z4978,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1757 98),(R Z5648 u117 117),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2849,Z6985,Z2849,Z2849⟩,⟨(R Z4253 u91 91),(R Z7616 u116 116),(R Z4253 u91 91),(R Z4253 u91 91)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4684,Z7776,(R Z189 u76 76)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5310,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2032,(R Z5859 u117 117),Z2032,Z2032⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7164 u104 104) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z387,(R (R (R Z4806 u12 12) u76 76) u91 91),Z387,Z387⟩,⟨Z1296,(R Z5418 u91 91),Z1296,Z1296⟩,⟨(R (R Z2292 u76 76) u107 107),Z6787,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3546,(R Z7327 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z663,(R (R (R Z4885 u12 12) u76 76) u117 117),Z663,Z663⟩,⟨Z1595,Z5524,Z1595,Z1595⟩,⟨Z2620,(R Z6879 u116 116),Z2620,Z2620⟩,⟨(R (R Z4022 u12 12) u76 76),Z7495,(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨Z859,(R Z5017 u117 117),Z859,Z859⟩,⟨Z1788,Z5695,Z1788,Z1788⟩,⟨Z2878,(R Z7019 u111 111),Z2878,Z2878⟩,⟨Z4311,(R Z7643 u28 28),Z4311,Z4311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4323 u91 91),(R (R Z7650 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z5036,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7025 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4700,Z7781,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5320 u91 91),Z1114,Z1114⟩,⟨Z2041,(R Z5864 u117 117),Z2041,Z2041⟩,⟨Z3321,(R Z7172 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5425 u91 91),Z1328,Z1328⟩,⟨Z2310,Z6795,Z2310,Z2310⟩,⟨Z3608,Z7352,Z3608,Z3608⟩⟩,⟨⟨Z679,(R (R (R Z4890 u12 12) u76 76) u117 117),Z679,Z679⟩,⟨(R Z1604 u91 91),Z5531,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2651,Z6887,Z2651,Z2651⟩,⟨(R (R Z4028 u12 12) u76 76),(R Z7507 u104 104),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4399,(R (R Z7680 u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z943,(R Z5193 u91 91),Z943,Z943⟩,⟨(R u98 Z1846 98),Z5750,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u121 Z2955 121),Z7068,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,(R (R Z4743 u12 12) u76 76),Z7822,Z297⟩,⟨(R u71 Z1161 71),Z5347,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z6724,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z7227,Z3378,Z3378⟩⟩,⟨⟨Z473,(R (R Z4828 u12 12) u76 76),Z473,Z473⟩,⟨Z1461,(R Z5446 u91 91),Z1461,Z1461⟩,⟨(R u43 Z2406 43),Z6817,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3753,(R Z7391 u104 104),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z719 7),(R Z4933 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1646 94),Z5584,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2672,Z6918,Z2672,Z2672⟩,⟨Z4067,(R Z7554 u111 111),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4504,(R (R Z7730 u111 111) u116 116),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5234,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1908,Z5821,Z1908,Z1908⟩,⟨(R u57 Z3033 57),Z7107,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4777 u12 12) u76 76),(R Z7841 u111 111),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z5374,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u98 Z2177 98),(R Z6746 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3443,Z7261,Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R Z4846 u12 12) u76 76),Z599,Z599⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5472 u91 91),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128),(R Z6839 u28 28),(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128)⟩,⟨Z3868,(R Z7439 u104 104),Z3868,Z3868⟩⟩,⟨⟨Z782,(R Z4953 u91 91),Z782,Z782⟩,⟨(R u98 Z1743 98),Z5633,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2825,Z6952,Z2825,Z2825⟩,⟨(R Z4196 u91 91),(R (R Z7595 u28 28) u116 116),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4632,(R (R Z7756 u28 28) u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),Z5276,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),Z5846,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7140 u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4794 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5406,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2250 43),Z6768,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3501,(R Z7297 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z641,(R (R Z4866 u12 12) u76 76),Z641,Z641⟩,⟨Z1558,(R (R Z5504 u91 91) u117 117),Z1558,Z1558⟩,⟨(R Z2556 u117 117),Z6865,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z3998 u12 12) u76 76),Z7473,(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z823 1),Z4992,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1762 98),Z5664,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2858,(R Z6994 u28 28),Z2858,Z2858⟩,⟨Z4266,Z7622,Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4345 u91 91),(R Z7655 u104 104),(R u1 Z13 1)⟩,⟨Z897,(R Z5043 u117 117),Z897,Z897⟩,⟨Z1818,(R Z5704 u117 117),Z1818,Z1818⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7044,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4716 u117 117),(R Z7787 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5324 u91 91),Z1129,Z1129⟩,⟨Z2049,(R Z5871 u117 117),Z2049,Z2049⟩,⟨Z3327,(R Z7186 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4815 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5431 u91 91),Z1355,Z1355⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6801 u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3644,(R Z7358 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u94 Z686 94),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5550,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,(R Z6891 u28 28),Z2657,Z2657⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),Z7516,(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4411,(R Z7693 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5202,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5774,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z7075,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7826 u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5351,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7242,Z3385,Z3385⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4833 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5450 u91 91) u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2412 43),Z6822,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3793,(R Z7406 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R u7 Z725 7),(R Z4937 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1680 u34 34) u161 161),Z5592,(R (R Z1680 u34 34) u161 161),(R (R Z1680 u34 34) u161 161)⟩,⟨Z2680,Z6925,Z2680,Z2680⟩,⟨Z4082,(R Z7568 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4532,(R Z7737 u28 28),(R u65 Z67 65)⟩,⟨Z1025,Z5245,Z1025,Z1025⟩,⟨(R Z1922 u117 117),(R Z5828 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3055 121),(R Z7118 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4781 u12 12) u76 76),(R (R Z7848 u104 104) u116 116),(R u71 Z328 71)⟩,⟨Z1210,(R Z5378 u117 117),Z1210,Z1210⟩,⟨(R u43 Z2198 43),Z6752,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3449,(R Z7276 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z615,(R (R Z4853 u12 12) u76 76),Z615,Z615⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5488 u91 91),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6844 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7446 u28 28),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨Z799,(R Z4961 u91 91),Z799,Z799⟩,⟨(R u98 Z1750 98),Z5637,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2830,Z6965,Z2830,Z2830⟩,⟨Z4226,(R Z7602 u111 111),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4640,(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z163 u12 12)⟩,⟨Z1077,(R Z5294 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7153 u104 104),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4798 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z6773,Z2259,Z2259⟩,⟨Z3517,(R Z7302 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z649,(R (R Z4878 u12 12) u76 76),Z649,Z649⟩,⟨Z1566,Z5511,Z1566,Z1566⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6869 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4004 u12 12) u76 76),(R (R Z7480 u104 104) u111 111),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z845 65),Z4997,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z5680,Z1768,Z1768⟩,⟨Z2869,(R (R Z6999 u28 28) u116 116),Z2869,Z2869⟩,⟨Z4291,(R Z7627 u111 111),Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4356 u91 91) u117 117),Z7667,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),Z5048,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1826,Z5715,Z1826,Z1826⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7054,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z268,Z4732,(R Z7791 u111 111),Z268⟩,⟨(R u7 Z1139 7),Z5332,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,Z6715,Z2054,Z2054⟩,⟨Z3353,Z7208,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4820 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5436 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6806,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3670,(R Z7367 u111 111),Z3670,Z3670⟩⟩,⟨⟨(R u94 Z695 94),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1633 94),Z5571,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R Z2661 u116 116),(R Z6896 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4043 u12 12) u76 76),Z7533,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4424,Z7712,Z35⟩,⟨(R u84 Z1002 84),(R Z5210 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,(R Z5783 u117 117),Z1879,Z1879⟩,⟨(R u57 Z3019 57),Z7081,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4768 u12 12) u76 76),(R (R Z7830 u111 111) u116 116),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5357,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,Z6735,Z2140,Z2140⟩,⟨Z3412,(R Z7251 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z491,(R (R Z4837 u12 12) u76 76),Z491,Z491⟩,⟨(R u94 Z1476 94),(R Z5458 u91 91),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2454,(R Z6827 u116 116),Z2454,Z2454⟩,⟨Z3800,Z7417,Z3800,Z3800⟩⟩,⟨⟨(R u71 Z742 71),Z4944,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5606,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2690 u20 20),Z6934,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4094,(R Z7578 u28 28),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4548,(R Z7748 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1038,Z5251,Z1038,Z1038⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z5836,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7128 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4785 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),Z5397,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6758,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3472,(R Z7281 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z623,(R (R Z4857 u12 12) u76 76),Z623,Z623⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5493 u91 91),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2515 57),Z6850,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7455,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4965 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u98 Z1754 98),Z5642,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2839,(R Z6980 u116 116),Z2839,Z2839⟩,⟨Z4247,(R Z7613 u104 104),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4656,(R (R (R Z7766 u28 28) u111 111) u116 116),(R u84 Z179 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5302,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z5856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7161 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z5415,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,Z6779,Z2285,Z2285⟩,⟨Z3524,(R Z7322 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z653,(R (R Z4882 u12 12) u76 76),Z653,Z653⟩,⟨Z1588,Z5519,Z1588,Z1588⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z6875 u104 104) u111 111),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7488 u116 116),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z1776 43),Z5691,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R Z2875 u117 117),(R Z7007 u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z4304,Z7636,Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,(R Z7673 u104 104),(R u65 Z22 65)⟩,⟨Z935,(R Z5052 u117 117),Z935,Z935⟩,⟨Z1836,Z5740,Z1836,Z1836⟩,⟨(R u57 Z2945 57),Z7061,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4737 u12 12) u76 76),(R Z7796 u116 116),Z288⟩,⟨(R u7 Z1146 7),Z5342,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6719,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩,⟨⟨Z457,(R (R Z4824 u12 12) u76 76),Z457,Z457⟩,⟨(R u84 Z1435 84),(R Z5441 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6811,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3692,(R Z7383 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4902 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5576,Z1638,Z1638⟩,⟨Z2667,Z6900,Z2667,Z2667⟩,⟨(R (R Z4048 u12 12) u76 76),(R Z7549 u111 111),(R (R Z4048 u12 12) u76 76),(R (R Z4048 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4456 u117 117),(R Z7718 u104 104),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z5216 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,Z5787,Z1895,Z1895⟩,⟨(R u57 Z3029 57),(R Z7090 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4772 u12 12) u76 76),(R (R Z7834 u104 104) u111 111),(R u71 Z319 71)⟩,⟨Z1196,Z5362,Z1196,Z1196⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6741,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3425,(R (R Z7255 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4842 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1485,(R Z5468 u91 91),Z1485,Z1485⟩,⟨Z2472,Z6833,Z2472,Z2472⟩,⟨Z3824,Z7427,Z3824,Z3824⟩⟩,⟨⟨Z774,(R Z4948 u117 117),Z774,Z774⟩,⟨(R u65 Z1703 65),Z5614,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6940,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4115,(R Z7591 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4583,(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z5256,Z1047,Z1047⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5840,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3107,(R (R Z7134 u28 28) u111 111),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4789 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),Z5402,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2244 43),Z6764,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3495,(R Z7288 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z632,(R (R Z4862 u12 12) u76 76),Z632,Z632⟩,⟨Z1554,(R Z5497 u91 91),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R Z6854 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R (R Z3991 u12 12) u76 76) u91 91),(R Z7459 u116 116),(R (R (R Z3991 u12 12) u76 76) u91 91),(R (R (R Z3991 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R Z810 u76 76),Z4979,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z1758 98),(R Z5649 u117 117),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2850,Z6986,Z2850,Z2850⟩,⟨(R Z4255 u91 91),(R Z7618 u104 104),(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨Z194,Z4687,(R Z7777 u104 104),Z194⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨Z2033,Z5860,Z2033,Z2033⟩,⟨Z3317,(R (R Z7165 u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5419 u91 91),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6788 u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3547,Z7332,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4886 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),Z5525,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2623,(R (R Z6881 u111 111) u116 116),Z2623,Z2623⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7496 u104 104),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨Z864,Z5018,Z864,Z864⟩,⟨Z1794,Z5696,Z1794,Z1794⟩,⟨Z2884,(R Z7020 u116 116),Z2884,Z2884⟩,⟨(R Z4316 u91 91),(R Z7645 u28 28),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4324 u91 91),(R Z7651 u28 28),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5040,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1815 u107 107),Z5701,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7026,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4704,(R Z7782 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1116 94),(R Z5321 u91 91),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2042,Z5866,Z2042,Z2042⟩,⟨Z3322,Z7179,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1331 94),(R Z5426 u91 91),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2313,Z6797,Z2313,Z2313⟩,⟨Z3610,(R Z7353 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z680,(R (R Z4891 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1605 u91 91),Z5544,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7510 u116 116),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4404,(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z947 84),Z5195,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u98 Z1848 98),Z5752,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2956 121),Z7070,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R (R Z4744 u12 12) u76 76),(R Z7823 u104 104),Z298⟩,⟨(R u71 Z1163 71),(R Z5348 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z6725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,Z7231,Z3380,Z3380⟩⟩,⟨⟨Z476,(R (R Z4830 u12 12) u76 76),Z476,Z476⟩,⟨Z1464,(R Z5447 u91 91),Z1464,Z1464⟩,⟨(R u43 Z2407 43),Z6818,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3754,(R (R Z7395 u111 111) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z720 7),Z4934,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,Z5586,Z1649,Z1649⟩,⟨Z2674,Z6920,Z2674,Z2674⟩,⟨Z4071,(R Z7555 u116 116),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4506,(R Z7734 u28 28),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5235,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7108 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4778 u12 12) u76 76),(R Z7842 u116 116),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),Z5375,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6747,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3445,(R Z7262 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z602,(R (R Z4847 u12 12) u76 76),Z602,Z602⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5481 u91 91),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z6841 u28 28),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7442 u116 116),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4954 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 Z1744 98),(R Z5634 u117 117),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2826,Z6953,Z2826,Z2826⟩,⟨Z4200,(R Z7596 u28 28),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4635 u117 117),(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),Z5287,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5848 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7142 u111 111),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5407,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R Z6769 u28 28),Z2253,Z2253⟩,⟨Z3503,Z7298,Z3503,Z3503⟩⟩,⟨⟨Z644,(R (R Z4867 u12 12) u76 76),Z644,Z644⟩,⟨Z1560,(R Z5506 u91 91),Z1560,Z1560⟩,⟨Z2560,(R Z6866 u111 111),Z2560,Z2560⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7474 u104 104),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z830 1),Z4994,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u98 Z1763 98),Z5665,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2859,(R Z6995 u28 28),Z2859,Z2859⟩,⟨Z4272,(R Z7623 u104 104),Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4347 u91 91),(R Z7657 u111 111),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),Z5045,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1823,Z5705,Z1823,Z1823⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7047,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z247,(R Z4720 u117 117),(R (R Z7788 u104 104) u111 111),Z247⟩,⟨(R u7 Z1132 7),(R Z5325 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2051,Z5872,Z2051,Z2051⟩,⟨Z3328,Z7189,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4816 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5432 u91 91),Z1358,Z1358⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6803 u111 111),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R (R Z7360 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z689,(R (R Z4895 u12 12) u76 76),Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5561,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6892,Z2658,Z2658⟩,⟨(R (R Z4039 u12 12) u76 76),(R Z7519 u111 111),(R (R Z4039 u12 12) u76 76),(R (R Z4039 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4415,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5206,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R Z5779 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z7076,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4748 u12 12) u76 76),(R Z7827 u111 111),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5353,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7247,Z3386,Z3386⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5452 u91 91),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2413 43),Z6823,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3794,(R Z7409 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u71 Z733 71),Z4938,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5596,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2683,Z6926,Z2683,Z2683⟩,⟨Z4084,Z7571,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4536,(R (R Z7738 u28 28) u111 111),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1030,Z5246,Z1030,Z1030⟩,⟨(R Z1923 u117 117),Z5831,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7119,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4782 u12 12) u76 76),(R (R Z7852 u111 111) u116 116),(R u71 Z329 71)⟩,⟨(R u84 Z1215 84),Z5379,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2202 43),Z6753,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3469,Z7277,Z3469,Z3469⟩⟩,⟨⟨Z618,(R (R Z4854 u12 12) u76 76),Z618,Z618⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z5490 u91 91) u117 117),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2507,(R (R Z6845 u28 28) u111 111),Z2507,Z2507⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7447 u28 28),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨Z800,(R (R Z4962 u91 91) u117 117),Z800,Z800⟩,⟨(R u98 Z1751 98),Z5638,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2831,Z6973,Z2831,Z2831⟩,⟨Z4236,(R Z7603 u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4644,(R (R Z7763 u28 28) u111 111),(R Z164 u20 20)⟩,⟨Z1079,Z5296,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5853 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7156 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z5411,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2279,(R Z6774 u104 104),Z2279,Z2279⟩,⟨Z3519,(R Z7305 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z650,(R (R (R Z4879 u12 12) u76 76) u117 117),Z650,Z650⟩,⟨Z1574,Z5514,Z1574,Z1574⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z6871 u111 111),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,⟨(R (R Z4006 u12 12) u76 76),(R (R Z7481 u104 104) u116 116),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4998 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z1770 43),Z5685,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2872 u117 117),(R Z7000 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z4296,(R (R Z7630 u111 111) u116 116),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4360 u91 91),(R Z7668 u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z5049,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,Z5732,Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z7056,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,(R (R Z4734 u12 12) u76 76),Z7793,Z269⟩,⟨(R u7 Z1141 7),Z5339,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z6716,Z2055,Z2055⟩,⟨Z3355,Z7209,Z3355,Z3355⟩⟩,⟨⟨Z436,(R (R Z4821 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5437 u91 91),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6807,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3689,(R Z7368 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1634 94),Z5572,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2662 u116 116),Z6897,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4044 u12 12) u76 76),(R Z7537 u116 116),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4439,(R Z7713 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R Z5212 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,(R Z5784 u117 117),Z1885,Z1885⟩,⟨(R u57 Z3020 57),Z7083,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4769 u12 12) u76 76) u91 91),(R Z7831 u111 111),(R u7 Z316 7)⟩,⟨Z1182,Z5358,Z1182,Z1182⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6736,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3413,(R (R Z7252 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4838 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1479 94),(R Z5465 u91 91),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2459,(R Z6829 u28 28),Z2459,Z2459⟩,⟨Z3818,(R Z7418 u104 104),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z745 71),Z4945,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5609,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u20 20),(R Z6936 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4100,Z7582,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z88,Z4567,(R (R Z7749 u28 28) u104 104),Z88⟩,⟨Z1041,Z5252,Z1041,Z1041⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z5837,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7130 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4786 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z5398,Z1222,Z1222⟩,⟨(R (R u43 Z2212 43) u171 171),(R Z6759 u104 104),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨Z3475,(R (R Z7284 u104 104) u111 111),Z3475,Z3475⟩⟩,⟨⟨Z625,(R (R Z4858 u12 12) u76 76),Z625,Z625⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5494 u91 91),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2518 57),(R Z6851 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7456 u104 104),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨(R Z807 u76 76),Z4966,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u98 Z1755 98),Z5646,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2846,(R Z6982 u28 28),Z2846,Z2846⟩,⟨Z4248,Z7614,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4664,(R (R Z7767 u28 28) u111 111),(R u84 Z183 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5304,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),(R Z5857 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7162,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1282 u91 91),Z5416,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2289 u107 107),Z6780,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3525,Z7323,Z3525,Z3525⟩⟩,⟨⟨Z654,(R (R Z4883 u12 12) u76 76),Z654,Z654⟩,⟨Z1589,Z5520,Z1589,Z1589⟩,⟨Z2613,(R (R Z6876 u104 104) u116 116),Z2613,Z2613⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7491 u28 28),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1777,Z5693,Z1777,Z1777⟩,⟨Z2876,Z7016,Z2876,Z2876⟩,⟨Z4307,Z7637,Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4372,Z7674,(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5053 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,Z5741,Z1837,Z1837⟩,⟨(R u57 Z2946 57),Z7062,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R (R Z4738 u12 12) u76 76),(R Z7818 u104 104),Z294⟩,⟨(R u7 Z1148 7),Z5344,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7221,Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4825 u12 12) u76 76),Z459,Z459⟩,⟨(R u84 Z1438 84),(R Z5442 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2402 43),Z6812,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3694,(R Z7385 u111 111),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4903 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5578,Z1640,Z1640⟩,⟨Z2668,(R Z6907 u28 28),Z2668,Z2668⟩,⟨Z4056,(R Z7550 u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4464,(R Z7720 u111 111),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R (R Z5218 u91 91) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,Z5817,Z1897,Z1897⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7097 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4773 u12 12) u76 76),(R (R Z7835 u104 104) u116 116),(R u71 Z320 71)⟩,⟨Z1197,Z5363,Z1197,Z1197⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z6742,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3427,(R Z7256 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4843 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,(R (R Z5469 u91 91) u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6834 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3825,Z7428,Z3825,Z3825⟩⟩,⟨⟨Z778,Z4950,Z778,Z778⟩,⟨(R u65 Z1704 65),Z5615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6941 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4116,(R (R Z7592 u28 28) u104 104),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4584,(R Z7753 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5257,Z1049,Z1049⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7135 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4791 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,Z5403,Z1228,Z1228⟩,⟨(R u43 Z2245 43),Z6765,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3496,Z7289,Z3496,Z3496⟩⟩,⟨⟨Z635,(R (R Z4863 u12 12) u76 76),Z635,Z635⟩,⟨Z1555,(R Z5498 u91 91),Z1555,Z1555⟩,⟨(R u121 Z2542 121),Z6855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),Z7468,(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨Z811,Z4985,Z811,Z811⟩,⟨(R u98 Z1759 98),Z5650,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2851,(R Z6987 u104 104),Z2851,Z2851⟩,⟨Z4259,Z7619,Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4688,Z7778,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5315 u91 91),Z1105,Z1105⟩,⟨Z2035,Z5861,Z2035,Z2035⟩,⟨Z3318,(R Z7166 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5421 u91 91),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2294 u76 76),(R Z6791 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3550,Z7334,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4887 u12 12) u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1601 u91 91),Z5526,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2626,Z6884,Z2626,Z2626⟩,⟨(R (R Z4024 u12 12) u76 76),Z7503,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨Z869,Z5019,Z869,Z869⟩,⟨Z1797,Z5697,Z1797,Z1797⟩,⟨Z2885,Z7021,Z2885,Z2885⟩,⟨(R Z4320 u91 91),(R Z7646 u28 28),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33085 ok33085)
