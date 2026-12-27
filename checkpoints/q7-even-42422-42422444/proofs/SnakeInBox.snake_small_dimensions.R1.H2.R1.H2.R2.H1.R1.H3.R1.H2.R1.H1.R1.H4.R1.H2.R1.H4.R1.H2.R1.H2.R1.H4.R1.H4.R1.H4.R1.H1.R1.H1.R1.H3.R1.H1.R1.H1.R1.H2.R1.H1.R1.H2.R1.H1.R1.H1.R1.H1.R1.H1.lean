import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060433992) (lf 1071961177267748926) (lf 155653)) (node (lf 87046201075363972919820304) (lf 8412670160794827784246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738289045536) (lf 9150666049822886068324) (lf 35738289045536) (lf 35738289045536)) (node (lf 66527500755045) (lf 666607518621007880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 954848888547246108) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 9150593969139103825978) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1130514566540247052) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 1071931485487415304) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 954857684640268332) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 126450683035720) (lf 62125695672337) (lf 62125695672337)) (node (lf 102157552558725185994768402) (lf 137999447556128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3293443) (lf 828753600833699860) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442067) (lf 12080185396) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841239) (lf 9150593983432754987092) (lf 105015642841239) (lf 105015642841239)) (node (lf 1835231) (lf 138002266783818) (lf 1835231) (lf 1835231)) (node (lf 3260741) (lf 101165808025632) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 131950455947350) (lf 130854232637544) (lf 1335431)) (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 1130484879457419272) (lf 5033730115) (lf 5033730115)) (node (lf 60480320978986) (lf 7231844327605877866504) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 32438747504683) (lf 1116998268757803072) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 134700107087892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 9150539918246993887276) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174817457) (lf 1080990361923141704) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406084) (lf 137999715991588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 999880488116797460) (lf 3162383) (lf 3162383))) (node (node (lf 102265185853586) (lf 1080962874132316212) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622839) (lf 125351037190230) (lf 16711622839) (lf 16711622839)) (node (lf 15101321377) (lf 1130514570298343492) (lf 15101321377) (lf 15101321377)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 126450951569419) (lf 909834883848290372) (lf 4630814725)) (node (lf 55528894341157) (lf 102260353335354) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021381) (lf 1130507969201946632) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192058031) (lf 74771488653320) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433759) (lf 8855473069064303984668) (lf 1433759) (lf 1433759)) (node (lf 26391299260428) (lf 1035933474525855808) (lf 26391299260428) (lf 26391299260428)) (node (lf 15906480331) (lf 137998776188950) (lf 15906480331) (lf 15906480331)) (node (lf 141303956054201) (lf 7231844329804901122060) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84023517546408279781031942) (lf 8486529189186280128556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 1080976068271849548) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 1103512761730449446) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 7969876227838769135638) (lf 3162395) (lf 3162395))) (node (node (lf 720662262378037388) (lf 131953475846196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32438948806682) (lf 15435874390) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789635) (lf 138002266128458) (lf 15369789635) (lf 15369789635)) (node (lf 126452897726475) (lf 909818391173873702) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 581639) (lf 819740898920677404) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 8412670162993851039802) (lf 125906229436549) (lf 125906229436549)) (node (lf 56629748359235) (lf 1130485979237498892) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175194289) (lf 7231979435594699227144) (lf 16175194289) (lf 16175194289))) (node (node (lf 1319057) (lf 8486322023603420708908) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 1008922871206674504) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1130514567479771162) (lf 7449862223) (lf 7449862223)) (node (lf 1153058959936815324) (lf 855760901994168332) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14563942549) (lf 819754095341912116) (lf 14563942549) (lf 14563942549)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 51683154083914) (lf 138001058758704) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162411) (lf 101165405372442) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 1008906378532159542) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 9150612004428334268512) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455)) (node (lf 100064618414134) (lf 6979895338) (lf 100064618414134) (lf 100064618414134))))) (node (node (node (node (lf 548871) (lf 1105992) (lf 111063023042630) (lf 548871)) (node (lf 123705863954589) (lf 116560447045686) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744825) (lf 1117019159479009382) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500755017) (lf 7231799291609604079624) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 1026906483658915868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 1035930175990972474) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745161) (lf 1130534357749841932) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056403) (lf 972852293282758664) (lf 2056403) (lf 2056403))) (node (node (lf 29139004465171) (lf 94565114118188) (lf 29139004465171) (lf 29139004465171)) (node (lf 91882494649641645491191824) (lf 1026943867054456904) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 137999715483684) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 101165002440724) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 9150503893848021368884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 9150611997831264501844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826974) (lf 16443179112) (lf 1826974) (lf 1826974)) (node (lf 3260743) (lf 87967910117408) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 125353386082394) (lf 972881979022819390) (lf 1597603)) (node (lf 2886000675) (lf 1116992771199942710) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1103469878763061256) (lf 15235326147) (lf 15235326147)) (node (lf 16175177933) (lf 720650714149552136) (lf 16175177933) (lf 16175177933))) (node (node (lf 647185) (lf 1116978477548617756) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 8265096213702441074752) (lf 58827831894059) (lf 58827831894059)) (node (lf 13691871426) (lf 1130534358286712852) (lf 13691871426) (lf 13691871426)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 94565114232876) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 136347495776328) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 134702523793446) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 720658410730946582) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 1116991671688183860) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515701) (lf 136347495645270) (lf 1515701) (lf 1515701)) (node (lf 17248821465) (lf 138001863475268) (lf 17248821465) (lf 17248821465)) (node (lf 3342697) (lf 972878685722574886) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 1117024658043895920) (lf 1071964470836527172) (lf 13221568645)) (node (lf 12148056227) (lf 1035930175722291258) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 137997836664840) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 792708305905909768) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214731789) (lf 131951865233436) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 1116998268758081600) (lf 96768634421388) (lf 96768634421388)) (node (lf 14832738501) (lf 137998776467478) (lf 14832738501) (lf 14832738501)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 819742003734659206) (lf 126455380754476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140480991253) (lf 13690945612) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 16845832234) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 82470351978518) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489035404) (lf 837769592020877366) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 137451705688218) (lf 16643981398) (lf 137451705688218) (lf 137451705688218)) (node (lf 1876069) (lf 1130534362850115672) (lf 1876069) (lf 1876069)) (node (lf 1026906486007955484) (lf 8781650069469870669862) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 116560715481146) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 1130493675819008012) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 855758702970912776) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 100067101294636) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1080980466318344264) (lf 11879702695) (lf 11879702695)) (node (lf 16175079569) (lf 1130493677161185312) (lf 16175079569) (lf 16175079569)) (node (lf 17248952545) (lf 909804095509413900) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416458889) (lf 7084387492795500675124) (lf 12416458889) (lf 12416458889)) (node (lf 34638307581975) (lf 1026937269984608340) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 138000521019440) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 738678304516898848) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1080963973643829302) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 126458870415456) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808136231) (lf 8190984947447971807240) (lf 61029808136231) (lf 61029808136231)) (node (lf 12214255627) (lf 101166881767472) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 548883) (lf 13691314252) (lf 130854232637510) (lf 548883)) (node (lf 10805813393) (lf 12214517814) (lf 10805813393) (lf 10805813393)) (node (lf 141300197695649) (lf 136354877866086) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642313) (lf 675614717875765256) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293049477) (lf 10469572636) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879620745) (lf 12483117114) (lf 11879620745) (lf 11879620745)) (node (lf 58829174317131) (lf 1103472078591655956) (lf 58829174317131) (lf 58829174317131)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 9150503889449974857772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460911) (lf 1117015860944044104) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547396) (lf 1130507971080994852) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293449) (lf 882786895523250196) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 8265096207105371308084) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719541) (lf 126458065109076) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332622901280) (lf 138001460543550) (lf 53332622901280) (lf 53332622901280)) (node (lf 3195211) (lf 101166076461092) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 1026943869403299936) (lf 8781623061066245931070) (lf 1409359877)) (node (lf 12013838499) (lf 136351656640566) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1103473177297993736) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 738665112659066888) (lf 15906480301) (lf 15906480301))) (node (node (lf 647199) (lf 10469720092) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 116561118134336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 675616916899020812) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 1008900880974168108) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 16643981384) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 134701315047462) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227925) (lf 8781397859094644441110) (lf 3227925) (lf 3227925))) (node (node (lf 15944663597068) (lf 123157382692916) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711688377) (lf 1080987063388209238) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191840) (lf 138003205521478) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342703) (lf 855775193363628070) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 8855211860285916020764) (lf 118754235842630) (lf 11074183301)) (node (lf 12148121765) (lf 12482838586) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 1103503963624030216) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584202856) (lf 855785093397463048) (lf 7584202856) (lf 7584202856))) (node (node (lf 3288604689) (lf 9150395803058917769260) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693858444) (lf 136352327729216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 1130494776270176282) (lf 15906480269) (lf 15906480269)) (node (lf 2056429) (lf 909804095509184524) (lf 2056429) (lf 2056429))) (node (node (lf 10805764233) (lf 131952938975276) (lf 10805764233) (lf 10805764233)) (node (lf 3557064724) (lf 9150611993433217990732) (lf 3557064724) (lf 3557064724)) (node (lf 136904298930389) (lf 16844898346) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 828750302701420570) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 9150422830154240180278) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 126450951569498) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531914428452) (lf 138004682096744) (lf 55531914428452) (lf 55531914428452)) (node (lf 11543085063) (lf 118759604551722) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1188989884648439812) (lf 8264979100320919928860) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 88859811120685952352403462) (lf 1116994970223034426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 1103478675124649996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811059) (lf 7969876220142187741192) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 8264979109117012951084) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 123151745466440) (lf 16040452263) (lf 16040452263)) (node (lf 131956429389968) (lf 134702523744288) (lf 131956429389968) (lf 131956429389968)) (node (lf 3162371) (lf 972854492306014220) (lf 3162371) (lf 3162371))) (node (node (lf 828750302433935496) (lf 954862082686779444) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 279253416822489110) (lf 1008922871206723668) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14832738461) (lf 1130525564072607792) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 747685506053357600) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 918834385313693750) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299262110) (lf 136354475212896) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941351) (lf 5903624711100845686792) (lf 135805726941351) (lf 135805726941351)) (node (lf 12483354682) (lf 96764003139632) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 1204357) (lf 1117009264881107028) (lf 118759604682840) (lf 1204357)) (node (lf 123708011454621) (lf 9150593966940080570422) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231053472) (lf 136355548954736) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61030076801067) (lf 6125039683181291503624) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 774704907479523460) (lf 954848888681562140) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768164659336) (lf 954868679756546112) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829174300739) (lf 1130500273425743892) (lf 58829174300739) (lf 58829174300739)) (node (lf 2007253) (lf 666609713483513868) (lf 2007253) (lf 2007253))) (node (node (lf 12147925139) (lf 8265096202707324796972) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 1080989262411497544) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 1130514568150859812) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 999880487445512212) (lf 3244301) (lf 3244301))) (node (node (lf 837756402579759250) (lf 9150539922645040398388) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526455) (lf 9150666041026793046100) (lf 12953526455) (lf 12953526455)) (node (lf 15101321437) (lf 138001460822078) (lf 15101321437) (lf 15101321437)) (node (lf 3178841) (lf 972867686445547556) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 1035953267681312868) (lf 909834881834991684) (lf 2483134469)) (node (lf 29140078338083) (lf 864793390150582330) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412161093) (lf 1103478674856214536) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856929871) (lf 7453232278088559411208) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 8486529180390187106332) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 9150593972437638709312) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336164282380) (lf 1130507970141470742) (lf 42336164282380) (lf 42336164282380)) (node (lf 66528373178456) (lf 693631313126834188) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 47832446984211) (lf 8486511174787770613804) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 9150539935839179931724) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1103503965637296166) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 972878684648833046) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682651) (lf 126455917625396) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576115739) (lf 1080989262411497558) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 134706147213382) (lf 7181492323) (lf 7181492323)) (node (lf 3219847) (lf 882796793409601574) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 7527082315773431414812) (lf 972888577166475338) (lf 1105927)) (node (lf 15369281669) (lf 8412634134196832010298) (lf 15369281669) (lf 15369281669)) (node (lf 1026932878448541828) (lf 1103512759717183496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194349) (lf 972878683709308936) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187981) (lf 7822239236948668891180) (lf 1187981) (lf 1187981)) (node (lf 4228259887) (lf 112157300195400) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1130507970409906202) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 972878683977744396) (lf 2105565) (lf 2105565))) (node (node (lf 14563860617) (lf 7822239241346715402292) (lf 14563860617) (lf 14563860617)) (node (lf 1098979476296319124) (lf 126457528238156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354476007636) (lf 138003608223786) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 918834384642572342) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893935505438) (lf 136347495776346) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099008066820260004) (lf 5903588682303826657288) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1080962875676033076) (lf 972881979022753834) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 106507) (lf 102265050841116) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 1116994970223067194) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 1130507969470382092) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056437) (lf 909801896486158344) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 131948912230472) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 134700912394272) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320429704) (lf 1026919677798449204) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 531458844581478422) (lf 1117009263874228308) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 52232909938767) (lf 138001461477438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277119) (lf 792721500045443104) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732817) (lf 8855355989767643299894) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356162593) (lf 126459138850916) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255434215590) (lf 666607516339306504) (lf 135255434215590) (lf 135255434215590)) (node (lf 112159246352456) (lf 104465953243198) (lf 112159246352456) (lf 112159246352456)))))) (node (node (node (node (node (lf 286725) (lf 123151745351687) (lf 107764488126532) (lf 286725)) (node (lf 10625756967207516225552) (lf 8486457137089800208438) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362469408) (lf 131956697071716) (lf 4362469408) (lf 4362469408)) (node (lf 57731273498697) (lf 5903633718300100444168) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 85767678918684) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637157) (lf 123157785346106) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745221) (lf 1130525561656688652) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023635) (lf 7969903241739952013320) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 94563771940908) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 7114276936) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916739) (lf 1130534359092019232) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 747678908983590932) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 7822338320538517733428) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034212510) (lf 134704671424600) (lf 15034212510) (lf 15034212510)) (node (lf 3162439) (lf 882793492593016864) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 136348502523990) (lf 882809985267433534) (lf 1597575)) (node (lf 1335331) (lf 1035927976967716918) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1103464381204840456) (lf 5033746499) (lf 5033746499)) (node (lf 60480320782378) (lf 720650711867850760) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 139275) (lf 1008892084881113116) (lf 139275) (lf 139275)) (node (lf 58827026571307) (lf 12885491776) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 1130514567077117972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 666609715362562060) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 116559775957036) (lf 12147990677) (lf 12147990677)) (node (lf 16174686353) (lf 1117019159478976584) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406036) (lf 1130534359360454692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 1071938082557460500) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1116991671688151092) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 126450683035734) (lf 16711622839) (lf 16711622839)) (node (lf 141302345490593) (lf 1103500669115629636) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342687) (lf 882806693175001126) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9463472261) (lf 1117019160485757030) (lf 8191327254005001420868) (lf 9463472261)) (node (lf 55528894275589) (lf 102260621770810) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926090784102505085681668) (lf 1103489669972656136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16108085478) (lf 909801896485928968) (lf 16108085478) (lf 16108085478))) (node (node (lf 95668115996806) (lf 126454307012636) (lf 95668115996806) (lf 95668115996806)) (node (lf 97318390243469) (lf 9150620994035402981440) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 1130514567211335702) (lf 13758980237) (lf 13758980237)) (node (lf 1153058410315284696) (lf 720652910891106316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10671546515) (lf 9150611975841031946284) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 13690912844) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1130534359494672422) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 882787997316579350) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489084564) (lf 136351522422836) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911276699) (lf 136347495776342) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (node (lf 819740903148535836) (lf 972868785957175334) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1122439) (lf 819740899860201500) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 8486457139288823463994) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1130488178260787212) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177905) (lf 855758700689211400) (lf 16175177905) (lf 16175177905))) (node (node (lf 1450129) (lf 819749697295401004) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 1026937269984591944) (lf 4228243495) (lf 4228243495)) (node (lf 16175079629) (lf 1130525562596212762) (lf 16175079629) (lf 16175079629)) (node (lf 17249018097) (lf 882782497476739084) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416360585) (lf 8855256909476329340980) (lf 12416360585) (lf 12416360585)) (node (lf 34638307680295) (lf 136353133035596) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154083866) (lf 1130507971886301232) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195179) (lf 8191210137324945391642) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 1026920777310076982) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 125359358771296) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616135) (lf 630578719320277000) (lf 61029942616135) (lf 61029942616135)) (node (lf 954863185621057590) (lf 130849266532394) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 286731) (lf 954875280248963148) (lf 118759604551750) (lf 286731)) (node (lf 12953329823) (lf 1008906378532274230) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 15435907174) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642341) (lf 675614715594063880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95118293082253) (lf 1035913683047874588) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637129) (lf 8855473085556978401338) (lf 11879637129) (lf 11879637129)) (node (lf 468422744657674308) (lf 1130485979774369812) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 2056371) (lf 999873891047030792) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 1080958476085690412) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333678096) (lf 1035951066443415624) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972369429) (lf 1103478676735262756) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 972878684514615316) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 112162266251316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 125358553464916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 16845832296) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 972865487422292000) (lf 3293511) (lf 3293511)))) (node (node (node (lf 873787397950718084) (lf 136348502523994) (lf 104460584534078) (lf 873787397950718084)) (node (lf 3422871587) (lf 12214681654) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 1130491476527284232) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 8781370829800298774536) (lf 16175177901) (lf 16175177901))) (node (node (lf 647179) (lf 10469687324) (lf 647179) (lf 647179)) (node (lf 90067113590792198824411146) (lf 8412670166292385923136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1671371) (lf 1130488178931875862) (lf 1671371) (lf 1671371)) (node (lf 13798705064517816729654) (lf 666609717644263436) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 14295670933) (lf 1080958476085805100) (lf 14295670933) (lf 14295670933)) (node (lf 3959857203) (lf 868424) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 138001058676774) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 12080332852) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 737366) (lf 16711622837) (lf 16711622837)) (node (lf 15101272225) (lf 1130534361507938372) (lf 15101272225) (lf 15101272225)) (node (lf 3244399) (lf 999900283486847014) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 16643981319) (lf 972888576092618822) (lf 10000375941)) (node (lf 15369281699) (lf 102261695512634) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 1130514566271811592) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040902830) (lf 7453277314084833198088) (lf 16040902830) (lf 16040902830))) (node (node (lf 3288473613) (lf 136349911810076) (lf 3288473613) (lf 3288473613)) (node (lf 129754184655012) (lf 12885770304) (lf 129754184655012) (lf 129754184655012)) (node (lf 15906480325) (lf 1130534358420930582) (lf 15906480325) (lf 15906480325)) (node (lf 1153058410180837560) (lf 7231871351402665394188) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10805764245) (lf 1116987273641803820) (lf 10805764245) (lf 10805764245)) (node (lf 3557179428) (lf 8486511192379956658252) (lf 3557179428) (lf 3557179428)) (node (lf 66526426865737) (lf 138001460477994) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 972859989864153110) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 837769592289312822) (lf 1302559) (lf 1302559)) (node (lf 137451504287898) (lf 15033172058) (lf 137451504287898) (lf 137451504287898)) (node (lf 57731139018789) (lf 138003608305758) (lf 57731139018789) (lf 57731139018789)) (node (lf 1035913685262712860) (lf 101166881308714) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1188959098322862084) (lf 837755297430192156) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 102260621885498) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 1130494775330652172) (lf 56630687948871) (lf 56630687948871)) (node (lf 974931) (lf 8781505937789120135176) (lf 974931) (lf 974931))) (node (node (lf 3422724115) (lf 7084387488397454164012) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 1117009263874179144) (lf 12819243183) (lf 12819243183)) (node (lf 16107962572) (lf 1130494776672829472) (lf 16107962572) (lf 16107962572)) (node (lf 17248952513) (lf 972854491232124940) (lf 17248952513) (lf 17248952513))) (node (node (lf 14563942537) (lf 9150449850652492824628) (lf 14563942537) (lf 14563942537)) (node (lf 65425170161703) (lf 116555346788436) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101304989) (lf 1130514568956166192) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 738678306798600224) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 1116992771199664182) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 15033253984) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 4058752127208773959718) (lf 630578721601978376) (lf 4058752127208773959718) (lf 4058752127208773959718)) (node (lf 864793387331960839) (lf 1071957878195994672) (lf 864793387331960839) (lf 864793387331960839))))) (node (node (node (node (lf 548899) (lf 116557292945492) (lf 972888582535184458) (lf 548899)) (node (lf 12953329821) (lf 1035927976699183158) (lf 12953329821) (lf 12953329821)) (node (lf 869299194036617376) (lf 1117024657037197418) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13282160193960349040712) (lf 5903651732698609958920) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 7822338307344378200092) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416491657) (lf 9150666026733141884986) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 1130493676355878932) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 5903624713299868942348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645083369476) (lf 112161729380396) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686383) (lf 15033172040) (lf 16174686383) (lf 16174686383)) (node (lf 48384216547348) (lf 1130511269615927332) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326217) (lf 7969876226739257507860) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 8486457135990288580660) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 1080980466318524500) (lf 12416639157) (lf 12416639157)) (node (lf 6510329888) (lf 1130514569895690302) (lf 6510329888) (lf 6510329888)) (node (lf 3260747) (lf 7231979450987862016036) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 1117015861950873696) (lf 999903577860980798) (lf 2483101701)) (node (lf 15235063971) (lf 864793387868880954) (lf 15235063971) (lf 15235063971)) (node (lf 42336097181763) (lf 1130494775062216712) (lf 42336097181763) (lf 42336097181763)) (node (lf 1080994217999302828) (lf 828753600028393480) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647215) (lf 8486511165991677591580) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 12885606464) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 137998775959574) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019617974) (lf 828747003226963980) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117110136283269) (lf 94565114265644) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 954875276960628812) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 137999849930790) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277077) (lf 792716001010860054) (lf 3277077) (lf 3277077))) (node (node (lf 17594132365324) (lf 8486529193584326639668) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711688377) (lf 1117015860944044118) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 138003608223814) (lf 1859683) (lf 1859683)) (node (lf 3162487) (lf 855775195645329446) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 122052770775110) (lf 13221666949)) (node (lf 15369347237) (lf 918836584336949306) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 1130525561388253192) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129789796400) (lf 882806691161735176) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 9731940489) (lf 98967589650476) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 112155958018120) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 137999044395034) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056413) (lf 792710504929165324) (lf 2056413) (lf 2056413))) (node (node (lf 12416458903) (lf 136350985551916) (lf 12416458903) (lf 12416458903)) (node (lf 99517816152213) (lf 125358016593996) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 138002265882666) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 7010483408616565243930) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 102266795671606) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244511) (lf 1080990361923141722) (lf 35738356244511) (lf 35738356244511)) (node (lf 57181383196708) (lf 5460866824533992112136) (lf 57181383196708) (lf 57181383196708)) (node (lf 11543830572) (lf 12348882986) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1188989885118226438) (lf 8412553052910864777244) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11745419427) (lf 12482953274) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 1130500272888872972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 8191237149027105013768) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 8412553061706957799468) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 125351037157448) (lf 16040583343) (lf 16040583343)) (node (lf 16107962512) (lf 138001058627616) (lf 16107962512) (lf 16107962512)) (node (lf 3187075) (lf 999876090070286348) (lf 3187075) (lf 3187075))) (node (node (lf 972865490509791368) (lf 98961818452020) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 531458844581576742) (lf 1035944469373599828) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1826911) (lf 134701986414640) (lf 1826911) (lf 1826911)) (node (lf 3162431) (lf 87965628186656) (lf 3162431) (lf 3162431))) (node (node (lf 14966841503) (lf 8265060179407863906358) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 1035953265735155812) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135255904018658) (lf 6124985639985762959368) (lf 135255904018658) (lf 135255904018658)) (node (lf 105562176667712) (lf 972874283515314224) (lf 105562176667712) (lf 105562176667712))))) (node (node (node (node (lf 1335429) (lf 9060434006) (lf 1071975470918910040) (lf 1335429)) (node (lf 12953329809) (lf 123157516910646) (lf 12953329809) (lf 12953329809)) (node (lf 1153027619828400288) (lf 1103458883646619656) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61030076604459) (lf 720650709988802568) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918820095555379332) (lf 8486457122796149047324) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166211170440) (lf 1008911876090298432) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979639883) (lf 134702523645972) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007221) (lf 6493920523659648335884) (lf 2007221) (lf 2007221))) (node (node (lf 14295408787) (lf 8412670155297269645356) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 1117018059967332424) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 1103500666968145956) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 81370840350740) (lf 3260685) (lf 3260685))) (node (node (lf 86871888846994) (lf 116560312827956) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526455) (lf 131955623329876) (lf 12953526455) (lf 12953526455)) (node (lf 15101321433) (lf 1130534361105285182) (lf 15101321433) (lf 15101321433)) (node (lf 3277145) (lf 101166210170918) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 1080989263955099748) (lf 972885277557702724) (lf 4630618117)) (node (lf 55528357404707) (lf 9150449853951027707962) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505183301) (lf 1130500272620437512) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856929839) (lf 7969741112153366380552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433745) (lf 9150611967044938924060) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 123158187999296) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167939596) (lf 1103489670912180246) (lf 5167939596) (lf 5167939596)) (node (lf 8121139304) (lf 6493974566855176880140) (lf 8121139304) (lf 8121139304))) (node (node (lf 10256632915856606773254) (lf 1008900881645305900) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 116561923440716) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1130525563401519142) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 999900282413105174) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 1116991671688314932) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 1117018059967332438) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459523) (lf 138004682096710) (lf 7181459523) (lf 7181459523)) (node (lf 112159246352395) (lf 972868784883286054) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 73735) (lf 9150395794262824747036) (lf 999917871512141912) (lf 73735)) (node (lf 99517413499013) (lf 918836585679126586) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 1130534357481406472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192107185) (lf 999900281473581064) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 819749695953223724) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 13690830920) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1130511268944838682) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 101164465848332) (lf 2007277) (lf 2007277))) (node (node (lf 14564139159) (lf 819754094268170292) (lf 14564139159) (lf 14564139159)) (node (lf 9002839869819446395028) (lf 1117004865827848268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909905995) (lf 16442523690) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 101165405093914) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 954863182198407222) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 868442) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1099004218327990436) (lf 6124949611188743929864) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116991671687872519) (lf 999903577189629994) (lf 1116991671687872519) (lf 1116991671687872519)))) (node (node (node (lf 221195) (lf 864776895194464284) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 12482986042) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 1130511268005314572) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 972852292208869384) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 864785691287486508) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 136347495612488) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933443) (lf 137999447277600) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 828750302298767380) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320413320) (lf 1035926877187407924) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091751) (lf 14227816532) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 134703329247300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 792721502327144480) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 9150503894947532996662) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738289045536) (lf 1080989262411546724) (lf 35738289045536) (lf 35738289045536)) (node (lf 135255904018598) (lf 7453151213295266594824) (lf 135255904018598) (lf 135255904018598)) (node (lf 116553870278663) (lf 909831590682116158) (lf 116553870278663) (lf 116553870278663)))))) (node (node (node (node (node (lf 548869) (lf 123154362794056) (lf 972885284000301124) (lf 548869)) (node (lf 10805829789) (lf 954863183674900534) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389105) (lf 136354743648356) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642343) (lf 6124994647185017716744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 85767947354140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 9150611983537613340730) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 134699570495500) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 909801898499457032) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 1008900880974020652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 131948912263240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 3326211) (lf 81370840121364) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 918833285802065972) (lf 50031738740763) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 8486529211176512684116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034212510) (lf 138003206307928) (lf 15034212510) (lf 15034212510)) (node (lf 3211591) (lf 882793494874718240) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 1106006) (lf 7969876249829001691198) (lf 1335443)) (node (lf 2617548835) (lf 8855473083357955145782) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1130485978969063432) (lf 13624713411) (lf 13624713411)) (node (lf 58830449360938) (lf 7453205256490795139080) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 253969) (lf 1026906483659030556) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 9150503900445091135552) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 1103500665894404116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295474325) (lf 1008900880974135340) (lf 14295474325) (lf 14295474325)) (node (lf 8855301943827497320592) (lf 15435874376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9002984002601856041108) (lf 137999849701414) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 828747003898052630) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 12080300084) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 7114276950) (lf 12953526453) (lf 12953526453)) (node (lf 15101305049) (lf 1130525565414785092) (lf 15101305049) (lf 15101305049)) (node (lf 3162467) (lf 101166210400294) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 15436144742) (lf 972885278631592004) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 1008908577555415098) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 1130511267736879112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957436235950) (lf 74773770354696) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187857) (lf 1116978477548781596) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 126456722931776) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1130522263792844822) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315284664) (lf 8191075021639542636556) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 125355869110316) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 112157300310092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882121) (lf 134701985955882) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 972859988790263830) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084556) (lf 7084387493895012302902) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 137451705688242) (lf 868438) (lf 137451705688242) (lf 137451705688242)) (node (lf 15504007363) (lf 1130525566756962392) (lf 15504007363) (lf 15504007363)) (node (lf 85770967367708) (lf 8781623047872106397734) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1237127) (lf 8486322014807327686684) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 954865382698156090) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1130491476795719692) (lf 56630151028807) (lf 56630151028807)) (node (lf 17248952497) (lf 7969849198544423469064) (lf 17248952497) (lf 17248952497))) (node (node (lf 1204243) (lf 8855256905078282829868) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1035944469373550664) (lf 7449468967) (lf 7449468967)) (node (lf 15101173905) (lf 137999044902938) (lf 15101173905) (lf 15101173905)) (node (lf 17249018081) (lf 8191237151226128269324) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563844233) (lf 9150404814656219037748) (lf 14563844233) (lf 14563844233)) (node (lf 34638307680279) (lf 116554273046612) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033282596890) (lf 1130511270421233712) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244331) (lf 882790194058133530) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 1035927976699035702) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 8855473106447699329120) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616103) (lf 7453115184498247565320) (lf 61029942616103) (lf 61029942616103)) (node (lf 100064618561590) (lf 101166881488944) (lf 100064618561590) (lf 100064618561590))))) (node (node (node (node (lf 548875) (lf 1026932874287022156) (lf 122058139484230) (lf 548875)) (node (lf 15100813471) (lf 1026920777310191670) (lf 15100813471) (lf 15100813471)) (node (lf 106115288670369) (lf 9150666050922397696102) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454227529) (lf 7969669054559328321544) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112710479126669) (lf 1080949679992668188) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508041) (lf 126456320278586) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1130488178797658132) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1071931485487693832) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1116987273641525292) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 123152416637000) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1130500274499485732) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 101165002719252) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 954862082821095476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651826838) (lf 1035944469642133588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 138004682702958) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 828753601907441700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 1106010) (lf 1071961172301365310) (lf 1089541)) (node (lf 6644097059) (lf 9150666024534118629430) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 15906676941) (lf 7231862342004387381256) (lf 15906676941) (lf 15906676941))) (node (node (lf 385031) (lf 1035913683048022044) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 8486457142587358347328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13691871426) (lf 1130491477466808342) (lf 13691871426) (lf 13691871426)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 1116987273641639980) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187619) (lf 1117024657037197384) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 747680006213517334) (lf 3178773) (lf 3178773))) (node (node (lf 17594132414484) (lf 1008905279691817012) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711622837) (lf 1026943867054456918) (lf 16711622837) (lf 16711622837)) (node (lf 141302345441441) (lf 138002265882694) (lf 141302345441441) (lf 141302345441441)) (node (lf 3285391) (lf 101166210678822) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 111057654333510) (lf 11074117765)) (node (lf 125905692565667) (lf 1080966172667084858) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 1103500665089097736) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974385) (lf 7969786148149640167432) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 810742495758942252) (lf 2214731785) (lf 2214731785)) (node (lf 129754184654988) (lf 9150666030031676768320) (lf 129754184654988) (lf 129754184654988)) (node (lf 13758931085) (lf 1130491477735243802) (lf 13758931085) (lf 13758931085)) (node (lf 2056379) (lf 747674508655378444) (lf 2056379) (lf 2056379))) (node (node (lf 10134659209) (lf 11543593004) (lf 10134659209) (lf 10134659209)) (node (lf 3557179412) (lf 123158993305676) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769417) (lf 138001863180330) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 999881587628425238) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 8486340043499488362550) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 1117018059967332442) (lf 1564735) (lf 1564735)) (node (lf 57181383442500) (lf 1130534363252768862) (lf 57181383442500) (lf 57181383442500)) (node (lf 837764092583575559) (lf 972874282441244714) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 9740205138888510980100) (lf 7527109337371195686940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 1026922976333447226) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 134699569987596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 882780298453483528) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 837764093523214380) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 14227767368) (lf 16040468655) (lf 16040468655)) (node (lf 15034056848) (lf 137999447048224) (lf 15034056848) (lf 15034056848)) (node (lf 17248821441) (lf 76972793839628) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139169) (lf 105565196386356) (lf 14564139169) (lf 14564139169)) (node (lf 65425170161687) (lf 1117009263874195540) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832804045) (lf 1103500667773452336) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 828753601639006240) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 12214403126) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327662) (lf 9150666047623862812768) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 4353927054535982366758) (lf 5534689829625983565832) (lf 4353927054535982366758) (lf 4353927054535982366758)) (node (lf 102263641669690) (lf 882802290967740464) (lf 102263641669690) (lf 102263641669690))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922873824018516) (lf 111063023288394) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 12214550582) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231119024) (lf 16107044970) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13282196226605860028488) (lf 693629114103578632) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112711552835717) (lf 9150503880653881835548) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589961) (lf 131953878499386) (lf 12416589961) (lf 12416589961)) (node (lf 58829040083011) (lf 1130494775867523092) (lf 58829040083011) (lf 58829040083011)) (node (lf 2040053) (lf 6051198665889813790732) (lf 2040053) (lf 2040053))) (node (node (lf 10182981059645553156100) (lf 954857684774584364) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953460909) (lf 1035953265466703944) (lf 12953460909) (lf 12953460909)) (node (lf 46734747664404) (lf 134701180829732) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178765) (lf 882786897804951572) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 954862084163272756) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 1117009263874359380) (lf 12416639157) (lf 12416639157)) (node (lf 53332622901280) (lf 1130522266477199422) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342667) (lf 972867685371658276) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 15033171975) (lf 8781650082664010203198) (lf 4630585349)) (node (lf 1017911383462019235) (lf 7527136375461634375738) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 46734412128323) (lf 134699301552136) (lf 46734412128323) (lf 46734412128323)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 9150593952646429409308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 105560230543424) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167988804) (lf 1130500273559961622) (lf 5167988804) (lf 5167988804)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 1116987273641672748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 8265096220299510841420) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130514568285077542) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 792716002487304214) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 125356405981236) (lf 88521223397525) (lf 88521223397525)) (node (lf 2039993) (lf 15033172054) (lf 2039993) (lf 2039993)) (node (lf 6913040483) (lf 16442523718) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 882796791127900198) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 1071978764487606342) (lf 13221798021)) (node (lf 12148056197) (lf 918836584605384762) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839618) (lf 134699302060040) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584202800) (lf 101164197134344) (lf 7584202800) (lf 7584202800))) (node (node (lf 10805715085) (lf 819749695013699628) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 1008918473160097864) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 1130500273828397082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105589) (lf 882806691430170636) (lf 2105589) (lf 2105589))) (node (node (lf 14563942551) (lf 819754093060210740) (lf 14563942551) (lf 14563942551)) (node (lf 101716973625493) (lf 1035940071595622476) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885013) (lf 134704670638122) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 7231844337501482516506) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 864791188845625398) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 15435874394) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909316706469) (lf 5534653800828964536328) (lf 125909316706469) (lf 125909316706469)) (node (lf 819754097288069172) (lf 130854232637482) (lf 819754097288069172) (lf 819754097288069172)))) (node (node (node (lf 1122437) (lf 837755299711893532) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 1026922976333479994) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 134702523580428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 64877763379250) (lf 882780300735184904) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10403094675) (lf 837764095804915756) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731410598) (lf 126450683002952) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 1130507970812559392) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 675621314945531924) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320429716) (lf 98962086887476) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 531458844581576726) (lf 116555346821204) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332690034775) (lf 138000521297968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211583) (lf 972865486348173344) (lf 3211583) (lf 3211583))) (node (node (lf 8191210140627843104918) (lf 8412634131997808754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 860289795624386718) (lf 8855473108646722584676) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1108016365720846502) (lf 828743704423596040) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080969471201902599) (lf 8781623053369664536624) (lf 1080969471201902599) (lf 1080969471201902599))))) (node (node (node (node (lf 1597573) (lf 123154362794070) (lf 122058139566174) (lf 1597573)) (node (lf 15101075617) (lf 8486529194683838267446) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 1130480481410842632) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 6493974564656153624584) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 918828891648401540) (lf 8855392004271011168284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275464) (lf 1035933474257174592) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979607107) (lf 138001058529300) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 828743704692031500) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 8486457131592242069548) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 15301640264) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 1130525563267301412) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 909808495569223700) (lf 3293453) (lf 3293453))) (node (node (lf 102265185861787) (lf 98962087002164) (lf 102265185861787) (lf 102265185861787)) (node (lf 136902151184567) (lf 136353669906516) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025179297) (lf 134703328313412) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211615) (lf 828759099599880230) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483200005) (lf 1117018060974129252) (lf 107759119417412) (lf 2483200005)) (node (lf 55528894275619) (lf 105565599039546) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 134702523547656) (lf 55531042054213) (lf 55531042054213)) (node (lf 110620845065368920025317422) (lf 747672311913824264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (node (lf 26391299309604) (lf 9150611986836148224064) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758980293) (lf 1130511268676403222) (lf 13758980293) (lf 13758980293)) (node (lf 8121139288) (lf 828750301761896460) (lf 8121139288) (lf 8121139288))) (node (node (lf 10256777031044682629126) (lf 9150593961442522431532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 1008918473160179788) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 134701315325990) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 101165136936982) (lf 3293463) (lf 3293463))) (node (node (lf 88521223348365) (lf 12080463924) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820293674) (lf 15301640278) (lf 34088820293674) (lf 34088820293674)) (node (lf 106993846205060452603936802) (lf 1130522267282505802) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 116557292929035) (lf 999890383050162214) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 188423) (lf 98966515908636) (lf 1071978764487688286) (lf 188423)) (node (lf 125906229502117) (lf 9150503897146556252218) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 1103463281961631756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17248952559) (lf 101164197412872) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187977) (lf 819749696221659180) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 116554004594760) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 134700509741082) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 7231979437793722482700) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 8264961099116549947444) (lf 10805747849) (lf 10805747849)) (node (lf 1098977826827436180) (lf 13691076684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905947) (lf 16845176874) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 909828290133966874) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 100061330079798) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 16107044954) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074083391570215076) (lf 6493884492663606050824) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1116991672695062580) (lf 1071961172301299754) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 352267) (lf 864776896402423836) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 8412724206189379584058) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 134699570216972) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007219) (lf 999873890375745544) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 9150449846254446313516) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 704584) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 1130514567882424352) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 7010483405318030360596) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1080962874132201524) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 8486511196778003169364) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913153249393488019486) (lf 16443179078) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195205) (lf 101165807747104) (lf 3195205) (lf 3195205))) (node (node (lf 10625612834976808796176) (lf 112162400469046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362584112) (lf 1117018059967381604) (lf 4362584112) (lf 4362584112)) (node (lf 1108016365720846502) (lf 7969660047360073564168) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 116557292929096) (lf 972881985465417790) (lf 116557292929096) (lf 116557292929096)))))) (node (node (node (node (node (lf 155655) (lf 125353386082376) (lf 107764488405060) (lf 155655)) (node (lf 106113677910173) (lf 9150539923744552026166) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 1080990361923174502) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129454243913) (lf 828744803935240200) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 1008892084880998428) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 125356808634426) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 137998105378828) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 8191327221019652587528) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 1035922479140896812) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 737352) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 116562394103954) (lf 134701180600356) (lf 116562394103954) (lf 116562394103954)) (node (lf 3350935) (lf 792714905257377812) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 8265060178308352278580) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 1026937270387376212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034212510) (lf 138003608961118) (lf 15034212510) (lf 15034212510)) (node (lf 3227975) (lf 972865486348402720) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 704523) (lf 882809987549134910) (lf 1597587)) (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1130488177992351752) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 8191075019440519381000) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 1080949679992782876) (lf 385041) (lf 385041)) (node (lf 32438747488291) (lf 112163071557696) (lf 32438747488291) (lf 32438747488291)) (node (lf 13691871426) (lf 1130525562193559572) (lf 13691871426) (lf 13691871426)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 1026915279752052780) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 131948912394312) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1130500274633703462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 720658408449245206) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 1008905279020679220) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 131948912263254) (lf 12953526453) (lf 12953526453)) (node (lf 15101304993) (lf 134703328591940) (lf 15101304993) (lf 15101304993)) (node (lf 3309929) (lf 909828290939273254) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 15435874315) (lf 999906876395864132) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 1026922976333332538) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 134699301781512) (lf 117111747289283) (lf 117111747289283)) (node (lf 16108085422) (lf 7231916385199915925512) (lf 16108085422) (lf 16108085422))) (node (node (lf 1140957193) (lf 10469851164) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 1080969471202246720) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1130525562327777302) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445854497302812229816) (lf 720652913172807692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282224791) (lf 8855473077860397006892) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 1117004865827717196) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 138000520839210) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 999881586957139990) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 837769591081353270) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998078618) (lf 16107044950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 134704670769240) (lf 15504007331) (lf 15504007331)) (node (lf 85770967400476) (lf 999890383721447462) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 1368199) (lf 9150404801462079504412) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 9150539925943575281722) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 1103472078054785036) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153054011731837104) (lf 8191210127429340741640) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 9150404810258172526636) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 116555346772040) (lf 7449600047) (lf 7449600047)) (node (lf 16174915729) (lf 1130534358689366042) (lf 16174915729) (lf 16174915729)) (node (lf 17249018049) (lf 882782499758440460) (lf 17249018049) (lf 17249018049))) (node (node (lf 14564139157) (lf 100067638165556) (lf 14564139157) (lf 14564139157)) (node (lf 30239992635415) (lf 1008922871206690900) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 134701986136112) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 972862187813519386) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 100062672257078) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309487) (lf 9150621011627589025888) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273252903) (lf 7969624018563054534664) (lf 57731273252903) (lf 57731273252903)) (node (lf 1035927978913873974) (lf 972878686393663536) (lf 1035927978913873974) (lf 1035927978913873974))))) (node (node (node (node (lf 286739) (lf 1080976069815566412) (lf 12348883014) (lf 286739)) (node (lf 123708011454623) (lf 1116992771199778870) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695665) (lf 131956831289446) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738633) (lf 8191029983444245594120) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552868493) (lf 1116978477548503068) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589989) (lf 1116994970223198266) (lf 12416589989) (lf 12416589989)) (node (lf 50033081294923) (lf 1130491477332590612) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763))) (node (node (lf 10182836931262867980292) (lf 11543314476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 1080987063388209224) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 138001058660388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 8191210134026410508308) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 954862083089530932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 8855473099850629562452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510329944) (lf 1130511271360757822) (lf 6510329944) (lf 6510329944)) (node (lf 3162443) (lf 972878685588357156) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 737291) (lf 7969903271426765963326) (lf 872488965)) (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (node (lf 1017928978064244931) (lf 1130493675550572552) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15906676909) (lf 738665110377365512) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 1116978477548650524) (lf 385055) (lf 385055)) (node (lf 90068884532267570048622602) (lf 9150539929242110165056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663170) (lf 1130493676490096662) (lf 1663170) (lf 1663170)) (node (lf 16712130743) (lf 675616914617319436) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 11543429164) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 16107044936) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1130511269750145062) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 747680008495218710) (lf 3195157) (lf 3195157))) (node (node (lf 17594132414476) (lf 9150593965840568942644) (lf 17594132414476) (lf 17594132414476)) (node (lf 1581241) (lf 123152416637014) (lf 1581241) (lf 1581241)) (node (lf 17248821409) (lf 134704670638150) (lf 17248821409) (lf 17248821409)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 774704902646890524) (lf 999917870841004102) (lf 13221601413)) (node (lf 125906229436579) (lf 1116994970222919738) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 1130522262853320712) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856913457) (lf 792708308187611144) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 810742496966901804) (lf 3288473609) (lf 3288473609)) (node (lf 129753983254668) (lf 131954281152576) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832738445) (lf 1130493676758532122) (lf 14832738445) (lf 14832738445)) (node (lf 2105595) (lf 747674510937079820) (lf 2105595) (lf 2105595))) (node (node (lf 14563860629) (lf 9150666019036560490540) (lf 14563860629) (lf 14563860629)) (node (lf 29140413874196) (lf 8486529206778466173004) (lf 29140413874196) (lf 29140413874196)) (node (lf 12691792317210438565960) (lf 16442245162) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244321) (lf 1071939182069088278) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 837769593363054646) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 15301640282) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383442468) (lf 134706147213416) (lf 57181383442468) (lf 57181383442468)) (node (lf 1116987274648551468) (lf 111063023042602) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 9740205138888510980100) (lf 837755298638151708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 102261695627322) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 137998104870924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 837764094731173932) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 6040502344) (lf 12819226791) (lf 12819226791)) (node (lf 16107798672) (lf 1130500274231050272) (lf 16107798672) (lf 16107798672)) (node (lf 1157561459784024256) (lf 1071933684510670860) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14564139145) (lf 918833285130944564) (lf 14564139145) (lf 14564139145)) (node (lf 65424633159703) (lf 14227783764) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 1130522265537675312) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 747685503771656224) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 7822338321638029361206) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327646) (lf 131956428636256) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143526567) (lf 5682263782215928414216) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116994971229945914) (lf 972874282441424944) (lf 1116994971229945914) (lf 1116994971229945914))))) (node (node (node (node (lf 1106053) (lf 1026937272333533268) (lf 999917876880851032) (lf 1106053)) (node (lf 106113677893777) (lf 1008906379203444790) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231119008) (lf 16643981418) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61030076801099) (lf 7969687068957837836296) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552966797) (lf 112160655638556) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 136351925076026) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 137998641741844) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269))) (node (node (lf 10537312403) (lf 954857685043019820) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 125351439925320) (lf 11879686289) (lf 11879686289)) (node (lf 48384216432660) (lf 137999715713060) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195149) (lf 972858889278636052) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 8855392017465150701620) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614297269) (lf 14227947604) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510280736) (lf 1130525565012131902) (lf 6510280736) (lf 6510280736)) (node (lf 3342675) (lf 90166933372964) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 15033491552) (lf 1071961172301643838) (lf 1409392645)) (node (lf 1351717) (lf 864793389076840506) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 137997836435464) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129856929895) (lf 747672309632122888) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 123155772080156) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 12885639232) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167988748) (lf 138001058545686) (lf 5167988748) (lf 5167988748)) (node (lf 66528440295513) (lf 7231817308207136849932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237015) (lf 11543461932) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8486457149184428113996) (lf 12148170915) (lf 12148170915)) (node (lf 4353854988144777773126) (lf 1130522264866586662) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3211543) (lf 8781442895090918227990) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 8855473082258443518004) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 1035953265466703958) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 16845176902) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 8191237165519779430438) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 810733699665920028) (lf 130849266532422) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 8265060181606887161914) (lf 15369412773) (lf 15369412773)) (node (lf 954875284410613892) (lf 137997836943368) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584153648) (lf 909828288926007304) (lf 7584153648) (lf 7584153648))) (node (node (lf 11879456909) (lf 7527091331768779194412) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 1035940071326974024) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 138001058578458) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 101164465569804) (lf 2105581) (lf 2105581))) (node (node (lf 12416376969) (lf 7527091336166825705524) (lf 12416376969) (lf 12416376969)) (node (lf 1098979476296319140) (lf 8855473095452583051340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950553) (lf 138003205521450) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 720660607472500762) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 105565330604086) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 131948912394330) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260036) (lf 5682227753418909384712) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 98965106786356) (lf 882809985133166634) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 1187977) (lf 9150422815860589019164) (lf 1187977) (lf 1187977)) (node (lf 15503515811) (lf 102261695660090) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 138001058463756) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 8781532959386884407304) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 9150422824656682041388) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 7114244168) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1130511269347491872) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 828747003763834900) (lf 3219847) (lf 3219847))) (node (node (lf 972878684649324680) (lf 1008905279020531764) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 531454995955236886) (lf 1080980466318393428) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332690001999) (lf 1130534360165761072) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244351) (lf 87967909888032) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 8486421108292781178934) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 130857387704486) (lf 7231790284410349322248) (lf 130857387704486) (lf 130857387704486)) (node (lf 12886007872) (lf 882809992917844030) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 1204359) (lf 126452897726550) (lf 1071978769453793374) (lf 1204359)) (node (lf 123708011454609) (lf 9150611981338590085174) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 1103463281693196296) (lf 4765294659) (lf 4765294659)) (node (lf 60480320979018) (lf 828750301493461000) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 918828892453732493) (lf 9150539909450900865052) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166882259080) (lf 1080969471201968192) (lf 101166882259080) (lf 101166882259080)) (node (lf 99739700883462732043010058) (lf 1130507970007253012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 954857686116761644) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 126450951569480) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 134701181108260) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 972858890352525332) (lf 3326221) (lf 3326221))) (node (node (lf 102265051635858) (lf 1008905279020646452) (lf 102265051635858) (lf 102265051635858)) (node (lf 1515703) (lf 123151745499222) (lf 1515703) (lf 1515703)) (node (lf 17248821471) (lf 138001863196740) (lf 17248821471) (lf 17248821471)) (node (lf 3277151) (lf 8781442903887011250214) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 1071964470836248644) (lf 4630683653)) (node (lf 29140078338053) (lf 954865381221662778) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 138001058430984) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503521126143398363182) (lf 792708304429465608) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433735) (lf 1035913683316555804) (lf 1433735) (lf 1433735)) (node (lf 26391299309580) (lf 125357211287616) (lf 26391299309580) (lf 26391299309580)) (node (lf 14832738507) (lf 134700241305622) (lf 14832738507) (lf 14832738507)) (node (lf 8121024600) (lf 7010483400919983849484) (lf 8121024600) (lf 8121024600))) (node (node (lf 10256777044239291965446) (lf 123156845821996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 1026932871938097228) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 137999850209318) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 882787995034877974) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 9150666023434607001652) (lf 121506840682637) (lf 121506840682637)) (node (lf 34088820293658) (lf 1080990361923141718) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (node (lf 9060401163) (lf 91266445000742) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 319495) (lf 6863008536317934354460) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 8265096210403906191418) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 1130484879725854732) (lf 47833655337027) (lf 47833655337027)) (node (lf 141303419363505) (lf 1071957875511640072) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879587985) (lf 8264961094718503436332) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 116554273030216) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 137999044624410) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 8191210129628363997196) (lf 1941725) (lf 1941725))) (node (node (lf 12416458901) (lf 8486322028001467220020) (lf 12416458901) (lf 12416458901)) (node (lf 1098979476296204436) (lf 9150666036628746534988) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909840411) (lf 138004682096682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 999900282681540634) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 100061598515254) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 16643981402) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099008066820014244) (lf 828739306377019400) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 864791193073483830) (lf 107759119401002) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 614411) (lf 9150449837458353291292) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 1008908578226700346) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 137998105100300) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056439) (lf 74773770584072) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 123151745499208) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 1130525562998865952) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 738671707447132180) (lf 3285391) (lf 3285391))) (node (node (lf 32437539397651) (lf 1116991671688036404) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107859607) (lf 1008922871877861460) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913148743045081579550) (lf 16845832262) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227973) (lf 972878685319921696) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884652048) (lf 8265096208204882935862) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362584096) (lf 15301689444) (lf 4362584096) (lf 4362584096)) (node (lf 62129454243941) (lf 8191020976244990836744) (lf 62129454243941) (lf 62129454243941)) (node (lf 9060401224) (lf 104465953521726) (lf 9060401224) (lf 9060401224)))))))
set_option maxRecDepth 524288 in
private def p36931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435c1f64465a27608041618d771abe0b5403e82b30d9e1b3423281a3225a339c6e482ef07ea0fc41bd838307ee106c665828700ba075462d80cf1951372623281a3225a339c6af8d8d21ba340c20390ff199605b40ea910d1b9214b487d50dda27608041618d772282316c0678d5f1a8608a402f8465034644b4673804d0636026c16a807d05661b3487c83ed07ee0c143b486f3099a130c37887611b56370c1558035084205fc00a47d38fa61d52654d0ef21ca4402232d13b08ca340c8a18ce722320d848a08c5b00b608041618d771abe0b5465486f30e6a1d5487e8d430706332c86e913d83aa04ea654d119227608041618d772282316c067805b08ca340c6af82d505661b34345867f0e121da4035913d060a00c41fb8ca907e2057c177838aa28706dc896511988ca340c366911907d944f602d814b224701ac0188ca888cb11948a08c5a88cb44ec1008d5f227a0bbc6a18229058635dc16a807d0d9a43e41f683f708c943e689d8201058635dc6af822905aa0d8489190f8a2830a4c6c6513f8f6e1d5289ec1f72276080416186cf0d9a0fd41f88399083544ee6448201226e102c68180c900f21b446af82cf227607cc0f781eb1b9a332c67381a700ba439487a9129016a0b741418d42a277080489b82eb0d9a44541f851398f721d0a89bc6d105990c6e10086d10d9a02e405d83f106360364166513583ca16223c9c7b70f051bfe3dc87228013062c3a187470dee1bfc3918793016a002424f440b83ca1b34175840b07e108061008d8ca267017403e86cd225202d415082a3152144c63a581fea25303bc02e9128a25f07f405a876f0e9544b6366819ca2370fd4175841aa1c71a2c33f806500ce0e2c87142019abe1b3488d91211a0608046bb840507da0d841be837b1996350c02e822905ba0a3c14a82691a46316c3aa8033019a449e379870900d5448636681e5080e0fc2100cd5f04020ad469182b71912013416a911b0d9a340c87a829318b6449c0d18099017243840ce836106fa0dec6738ccb1a8603bc1149120a24f016c06890f505aa01f489381f303de07ac6e68ccb19ce4394895c0ef016a44a639087230e4a1bcc37b86fb0e961d0c39c81ff031615d409e512785aa01f436683f507e20dec1fb8d4304521192892c1eb21b1446e1008d5f00fa1b3405d82d305de0bac6a18d7704520ad415b8d231912013404c81a322360fb41fb84071a0611941498c5a88cb034487a805f03fa1d2c3a786f30df61c843aa870d016a09ac03984651b75446e05d8d5f04020bac6bb82b51a460adc644804d01320bbc6a1822905a60d841be8ccb0526316c8918d03036e06f488d512380be09a43aa86f30e12033c87a9121000201aa890c05f0276447e134911d8e761eb43ad511b99ce03bc0ea805f19520a4c62d8031019e444609d806b21ef1cd43e9c7b70e111f463a683ef8f721cba100d0f71abe01f436687d111f22534154911107de0fdc3e980bb05d635dc1008d032233101c6c643ef8d9a0fb41f786cd22220fc417783ed0d1619fc88bc39f071544460f981ef1b9a332c8888dba8fa71f4c88ac4051b191f4e1fb8d5f0d9a23e44a682a90fa243dc03e8d770fa607cc0f28dcd1a06439406890ee8fa71b343e986cf07ea0e6420d911381c2030a888c535125d443e26184aaa21b443486ec0e501de4372886c05d0d9a0fb41f8836105a60bbc0a08d430e7a08a4134910b8e061d72884c5b70c3d441e3ae9105816a1c0c39451038d9a43ca880d0811b9943fe366837d080e0fb287ac1cb0d9a07340e790f4a1fb08a413450f7839643dc87dc5891b9943e61f78ccaa1ef1b340ee81d921eb332c67390f381f60682878c4cd0bad43be18290ed816a43ae3b4876f8f6e1c82100c6cd01a20c143b4876f0de61bfc3908751016a43946e685850b1608040d190e9033a339a874c1a3034a069c6548c8921cf012c04c50e589ba36ea871c6cd017a02fc1fa50e18d9a02e405d83f4a1bf106c1f850dda1b2339a86dc257214d436636681a0a1af0dec6c643ef86fa36321f6c3ef01820fb286ac2f30c95434e36886cf07c60c843258666a1a3041c0b950c78d36431a867c2f707f943362a186bca197038411050c989ee144a863c33306b1431634a86e30d891b0e34a86e30d85430e34a83a30d91430684c802aa17f048c34a8335075a0d6285dc211217542f60fb90bb824a070a85cc1fb07fd42de1d490b58d320cd40958358a167040434950b18d2a1b0a1e4c6cd079142be343867b20f542b629e90ab89ee1442854c019004e115a118c2310795429e34d83a506ad1b2e37286caa14b0c1c851c75521431edc3b443cb8d9a0f2a3b9c7b70ee5427e3c4909d8f5a1cea84dc33506ad426611882330d25425e0f38582a12b1b9c36550938d5a1b22848c0b7017a0882847c6950d9542362d084f2a1171b3454850898b5e169c37050878b3e166437050859896157c62950838d36095c2ef4a6f8d9a29ba83fc42520fd42060f385a10b0941fe25e84a6a0fb0984127802aa0f715c43705079892e158283bc5690dc141d624b8564a0e7040c0cd50718a7e2ec2837c6a30d7941b62818505005541ae35e90698cda0d2a31dc6390c7602d2833c2ff0cad419619883cf0779418e2ba84ff0ac1282e83089dd0a9a282a830c5430a8a278282fc2ff0579) (ReplayFast.packedGroup 6 0x43fc6c340a3845209aa020c0090402349c5eb9135014603140208d472276010c11481ef2206335417291730eae1bdc251917ca2e70b9402f9178a27730ec0668cef21fe0a72251d1730ec61e448878d6b0c36157c15684a3056612c404e4041a26a02945eb82010012349c172805f196a01046a3822922f630ec0668cef228644ec66a918584d2460e0779153a2a61d6a8bdc00904022f5c89a80c51ac2010c6938d470da21a1c33f8679052617d46ba8d0d0bb20b2c2f2917b013945fe1528a8aa2f713342618d651ad6172c30d8bf2808332d489a80c501462f5c10091730012349c17281f303d607946b88cd519de03bc0668c3b22ea0a4c6ba85e5008145d636786cd0d1619fc1c5841b07d90106021805f0da23434112826b0eae1d7437b87030dea1e2c8ba841d002a0b2c020809d099a35928bac4af1ad635a48b8c4230a6a11d289ac20122e6002469382e500be44d40e581eb19aa01ec8b8513597ae0024693820122f6351c8bf913522e945fe11482e500be45e48818cd522e60b9402f87590df61c9405a81d922f945ee03e8d46a2eb45cc172805f22e302d439286fb0eb2351c1149178a2771b341b0917107d944d68bf913b222f450c6774bd7840245cc0048d2705ca017c3668c7300f2351c5eb83ed22ea45ec88b80b522fe33bc89a8cb5227607748968d71230308642c2517f839a073c66a9103196945f62c48d70a2f708a4172805f0e4a1bec3ac917984d645de2f28d74a2eb2f5c36683ed18e603246779171880e35825ebc0091a4e351c1148c73040245cc172805f06c209a43ac86fb0e4a2f5c88bc0790396079405a80c919dd2f5e6938d4704520b9402f836104d21d6437d872518e601e48b9868b0cfe2f5c05a80c919de45c488b517389be35a28b8cc7300f242046b884e1016a031c0a88c3aa2db186c211855f09492f5e5eb9135a20633540ec81cd1ae242046774bd7996a073c0ee8cef226a35c2004c6cd05de00240e583f107ea0e64367841b0396019c889400984022f5c00482ef00ce45b40f29112a2db0bbc36786cd22da106c1f683f1070607cc6b082e100fa31dc15b80cb1b0e32dc270805d016a1c843798769060e193c6c5516d85c201f417786cd050a0dec14683ed07ea0fdc0f981ef22da45c48b78c6518c231a488a8c1ca2e333bc6868c3b222a32d28b7c07d056e032c8a3516d89c245ae26f8db297af0bbc10086cd1a920dec5eb83f4a2d31ce409d516789c242046ac516581ca03bc8928cd2a2c701ac000813aa2a3454405a51618c363602689c717185f1ee43b5400980120a1400482010d9e1b3461781cb03e607bc0f581e508360fb41b08287196e344c6b0515fa2b202d2689d1411a2545568aa80b4a2bb1ed439c515b8da21b3c33351598e72455e3da87249a2730fc02e82db019e335c68980ef22ab1c9c8a9d09d027530be1778c2f00ce030a8a8c7290612453e3818770a29b452c67181dd1955452e0ea81d9198d4526002846ea28f0b6c877805d228b0184660514180f601f4669400985de019c366800907ea0dec61780c2a27733540ea8cb4a267334c0ea8cb2a2334464687512b837a439a88cc2b51a91333e3db873480131b4416582010172072c0f981ef03d607945eb807d05c200246868caf199e33a468e80d109c244ac649c1a3034a02640258c92801308045eb82e100fa07940f781f3039600246778cb51ae2138488a9119187544ae02e912aa2330a346b0511580ba00cc06690df80d61dbe05a831b8ede1c22004c20105de00245eb822703ca07ac0f781f303961b4416580670d0e19fc15a831b06f617cc1404d218a6a0502689ccb71b0e017427080b4863732dc02e831b221e36025ebc1e503d607bc0f981cb1a8e334c6598d5919da0b6c03d805d09c2034405a87210de61da46a482db0d9a0dec1f683f7061624ce3278d5c8e8f1eb43a3431b85c201f426d861b12660ab43b186f70e4602d40688ccd0abe33fa004c025224a00a400d86d105de0b2c10086cf0d9a09d41f690e107ea0fdc04e8099039607cc0f781e50962068c257841b051a199c004831b196a32bc6558cc3198e0ad430d855f12650c6e02e831b0c36253430d84db1a260ad46678d1d1a42157c3278bd69a2733bc66a8c3b1ae203348994009801232ca617c6cf0d9a02e406a90de88cb344c617847b1a2d0c6e170807d1ad6346467e8dbf056a034427090ee801333b46a38cd31ab2354c06882db00f603bc270855f00110806368820108ca0b2c18d90f91b1944062f08474a1f31b3420290f586f60fb218dc46504021b4418d90f51a06102c16550dda1460c1218dcd4306361b3486e8d7705d643e488083f1080a443687180c2a203357c16e807d00be1b340f98dcd21ca02d439286fb0eb243f41b0910ca1f3080486e8d770816340c36680cd18b643e40f79101221b44541f651018d1619fc14a838aa1f30bac366831507e1437623282010da20bdc1654ca985ae017c36680b521de1c941fb86fb07da1d641b0826888cb44ec10082b30d9a0b0c6af8d7700fa0b5423281cb03e607bc0f28dcd1996340c872805d01a202d439286fb0eb232a46a190ef21af43f46e4c3f706c20fb2654c465039644ec1008d5f00fa0b0c6bb82d503e6373487281ef199601740f28d0301a202d439086f30ed20acc18286cd07ee)) (q (ReplayFast.packedGroup 6 0xb6c00486cd0d1619fc02f91b3071645d41f687ab095e009c20e8425224a21046608cbd1966137c2f480a30eba1c0c3c5846f08f611dc612816b198921061fb8d491afe335c26f81d522de443c63b47aba3661bcc6c046f787e20e641fa4367915a0804020800906ce460465843678012010433f82010d0e17f41b386d10d9e199c6c24367801219fc343820100821bcc366836707da0d8445687ab00ba17f403e82db045243f43ab86f70ec60ab436886cf0cce2b2c87082ff1b6e17a460347ab9966354c02e86cd07da0d8410082db0d0e19fc2fe84af1a4a354401384df0bd24494560884104de44cc3ac86fb0e4a1eac05a83030c790d9e1b391b31a910d9e004836704020104695867f0d0e17f416d8d7f0bd22f448ad436780fa22b4020800904021b4436786870cfe101c33385f51b0a46048708ca9039e03441b384df1b6d435e25584c318fd361669f864f1a66178c6034ac781a2033c61546f38082002410091b51b0a470c30d86f301a22b1c2038ca8958f1bcc8da91c30452080430d805f00fe010416d86d10d9e1b341f6836121fa1d5c37b8763055a0bf41808667158d1bce10091c30c3647046c291b509b601fc02082db00120d9c0e581cf03aa1bcc15b8ca9080e1b4436786870cfe199c2fa8acb05fe301c2f28c8722863392379c22900be1b3415687610ec61bcc37b87690eae435c18251b38d9a0ebc8d94ca98da21b3c343867f0cce17d48708d0086cf08a402f82db0d9a32a405a82b50e4a1bec3ac90fd06c20d9c1f683a5069626f28e1d1c11b0a46d402f820109b601fc02082db2386471467681cf016a1c9437d8759238e30dc1498d5d1a121794112826aa38f017c0e780b50e4a1bec3ac87210de61c2403580031aba179413551c59b0a1b3420391b2a38703440678ced02d230da8e0d1b5040222b402080091966186c8c051bd8ec630bc18351818da21b3c343867f0cce17d466490e18c9e17946034d85915a32dc00488ad22ea0794366867f0d160e2c1f68d8503aa077466b91811b0d361600488ad22ea1b3433f868b07160fb41fb81e521c246d410084db00fe010416d8d490c3645bc63b914319ae03bc8408d870abe46f40678c3f02d636148dfc52d174946f6114805f195202d415982b50e46343c37b804d0e8602640d1818aa3770ad463451b5801246d469551b9806201aa8dbc1d503ba334469d9181a30244b28dac201001201041e691b519d6101c36886cf0cce34fc32783ff159d46d61008009008222b4658805d09b601fc16d86cd01a2073c05a87210de61da469f864f06160fdc8d9c39f07d946be366868b0cfe0794890838b07e9469e69a85e91b5922b645691a7235d46c63dc8716a1db43b418351af8012080469991ad8bc634fa8d5c0cb2353443c63551a7915a08042f485e51b6d46961b090fca34733442f28ce4a33303448408ceaa327162469d518d81b2462e0268098a2f701fc8c5805f03de16246ac86cd03b245ec05a90ef0e4a0fdc37d83ed0eb20d84137518b81a2033c6768151186d45ee0f785891ab2157c0ec807f00be440c159917b016a031406780cb186e31bc8bed191232d45ee159807f00be1c8c39286f70df61d0c3c8875904de09ac1b0800f002643840c5849f034612c4041809f18dd456e03e805f0452028c156875722af1ee43b15137a2ae1d626abc219083522fe02f80a2915b0024343867f0bfa22b45e888be97af10ec2e94bd1a32a0a946054b558d9a45fc60348bf9aae22b403e800917ae07bc881820100820b6c45f8cd10452028c3ab86f70ec60ab430d910f19c122fe36888ad226e0b2c11b82531aae00245eb867f0d0e17f40f791030402010416d910f22b622fc5aa9193232245ea5aac64f1b8122fe366861b163e2a245e88c0717e6060c32785d3117e10ec04b8b54a2f734d462580a3019e429289bc0090cfe1a1c2fe89489aaf22b40048bd70cfe1a1c2fe81ef2206080402082db226e355c8bd918b00fa31ac6318c65014603440e69106a2f7137c8c58c7e9aaf0104100917b1aae138426f90811b6545ee06780cb02a230726abd137115a002433f86870bfa01041008bd703de440c16d9081231601f46358c63190645ec05148ad80122f5c33f86870bfa07bc881820100820b6c8cc8d251aa230dc26f80cf22fa31bc017918d08fe11ec6ab8d4d20fe354c0aa8c6f19a6450436981c519da069c8d088bf092e22b28d0c1cd034e02d4043919b8e421edc38a517da336466461b8d5122fa11ec6a6919f81b213348cec04f0139466e8cc8c371aa207bc88186d30da244dc165825322fa013423f847b1aae353406c84cd08ba026c28e84ed0b56070a8ccc0090cfe1a1c2fe81ef2206080402086d10d9e334c8c889330cce464a8cbc043013146563668a8ca3271b345e98a8b030623028c8c6d302a205340e1518f8da6010c02281c6a31b00bc8c3806f04d61c2400986f30f0611ba8c5c2b71291462626d84df1b591c1e3c680b50e0e1caa8c3c7550eba1bcc38187090f1645228bec00917ae080402082db1a4a354461b84df019e443c6a9842308de1e0c3c586f30e061c243ae806f000609aa8bdc75903b21bec8bcc725016945ce05a87210e4a1bcc37d87090f0e45268a4806ea27702d42378725226b1ed43c350ff8eba1e843c54bd780be018469944a399fe) (q (ReplayFast.packedGroup 6 0x330c30d923f1995493606080bd00b612bc6608029083a10941408cbd0bc2492623d846ea487440c0f68cc7248207ac65c863b196232cc16f81e1195a03340e5805b00fa02d439387ad0ef20f6c1fc8cb7051232d291fc0c100b6192c2f08cc1199212048a4463b83c207b40f591030396016c91f863b195a32e466380cd05c6490492180b50e4a1ed43ac90fd196518ee0f080690c764924925c0cd158e33ba924d23f0396492c8b1c2e30e79454e87e8cec8e7b016c39e87a10eba09a40078003222118ee91f81ed0396016c92582e322a618ec39e87a10eba43f46ac473d80b61c4439e9162a2a7492c171923f03c2072c02d80cd018e31948ea8c8f19da039c8a990fc8c77492c171923f0396030402d863b0f5a1c9c3ad826904de002c2f080b50c961fa627090e48c77492c171923f220607ac345867f04ca0e3c0be819d03c2072c060805b249a49243f4924f0632191c5178d030c6e18ec89bd13704dd493e36689d311d20a94676524da47e440c0f5868b0cfe09941c78a14a49748fc88181eb0d1619fc132838f03c207b402d91d719ea365c066806b0e1e1eb450a92498ea21cec0e5805b0d9a04ec09f80e50aea067c0d181fea48b02d41ed87270f5a1de291dc1cb00b61b3409d81fd01ca48ea91fd23f2489491e9008ccaa48b440c9228c61005e07b4663924103d632e417181e1195a03340e5805b2486437a893d1270e41491688181ed198e49040f58cb905c6078465680cd0396016c92180b50e421edc38491d52372322a921c07d1965490626e8cc0a47f07840f5805b06d2475c67a80cd00d61c2438587b70f721c8439a8717247248f616e8d4aa477068c0cf523983d607b46cb81cb00b648e464f80e7027a14d46c8523983d6078467a80cd03da365c0e5805b0d9a475407a8c79033e01e40d180b509b213746628d92a46f358c1b48cb4a3b31b3417591d8a46b03bc0ea807d07760da40c4921d246745743a25231a14228e237fc015016a1bfc37a47678e520aac3d08766a45f339c1dd8d5ea45b12bc6b5477f8f6a1dfa915c72b08e61e363bd878ca337466c05a52298e4602d28edc0cd018e33ac8ed8c6aa44f351c1dd8d62a1eb1b3487a52258346069c9068c76a44722b40fe522180b6031c042806d243f1eac38c521d81de04ea90dc4ff0aea158a90cc6cd03d60bac1f8521780fa0aaa90ad0d901ea0722909c6d30d9a0064028804d033e06840f081c8a423016c06681cf03fa04ec8ae874ea41f1e8438e520d81ae0b0c8c5520b88163352904c47b19b5481e3b38015240b1e84380431b816a0c6c03652038032010c0e4819ea403198432351ff8d9a10141f651fd8e5202d28fdccd9220632e28fcd10319ad47de195834ca3e747cc6cd51f5895e364a8f9c64f1b3147961428d78a1430fdc8f2908a8ec31d848508304a3df1b348f751f184f247b28f7d1e5147147b61cf8386a3d7017c87e8cd2a3d31d6413451e7880a335a8f2ca2b079e2b2a0cec19d2115478e6bc82850512344415a8d62a3c3435c6c951dd8d9a47448ecc1eb07e946de1d78414833b46dc0ce91d923b9477e243803500dd4776515839f19ad47660ce83cf15960ebc66b419d879a47641e78acb0d9e1b341d7819ca3b3440c1e691d8833b105c0f082130339476e0f09142a3b319e434586870cfe1b445158389071e0e84142827d182e1764605869f17fe474e30086baa36f19e4345867f077e0cc41958a2b137a0e4c1ac8357236e46a48818388a36f1a2c33f86cd19b247448e983f103de0e2c8db82830011440e0f49102a3ab1b348ea51d78d9a00bc0188c79193e475607a81bb033d474e66b8399074a25828e8c2f3239f0bac02051cd8dee106a895c0d52255472e266809c8e5f1cbc3dc870aa3930cac1df51c799a6186c67051c589f219d2842d085184d19168d982f70d9e1b3402082f30c8a0fb41fa81e5083519168d9864505ee0104179868b0cfe1b3c366838b03de0fc420d81510539470e343867f238317e4325516585aa0b5c69250d385ee0a72322c2f700820bcc36786cd236e106c0f283f504fa434c3224d2180ba35646a8916503ba34828dbc6cd07da09f486a51b580ba46ec16a90ed236a36cc62991b71b9546ee02e8c371aba35448dbc48100e546d626e84d9189236146d651ab89ba34ca1bec6cd03de0df41fa51a981ea4492873c0b921cd32368d48c8d18be06946314c8d8356069c64651a9991e33340d48c64a327034463246f78d9a1bda8c0c32b069544ce15680b50dfe1d8a870c7b70ec12b0656091bb18dd361686b802f00d5331625590d7096232a6017808697a31ed43ac4b55819e032c60e4ac185760adc68448ad8e9e1eae3da870c8e07017c8dc46fb80fa3492379c4df1a650d9e02e80b522b20502020c00904021b34343867f00820b6c45686f30e0634d465891ab00ba17f469984df1a4a01f41b383ed06c21eac67581e5095e009c8928cd103aa03bc05a87250df61ce40a088418a6a464a3d5c07d09be017416d86d10d9e073c3338d3f0c9e178c5aa90ec86cf1c0c00486f31a6a080402088ad0f56349403e8d3309be19fc34385fd235632c41b386d10d9e1b341fb840719d6073c8a386671a7e0a9432785e315151eae69984df19621b34345867f071645d41f681e507ee46dc692916f23511c0e45682010082) (ReplayFast.packedGroup 6 0x10643a787510f6a1eb46a5870d0e721c9c16e813d016a496c03684631b21496e019828f1a211bce1b4925a82731b341fb813906c20fb4379836922be496e92e8ca901563364077807b03ee04dc0fa80cd00b6497c03687090f6e1bc400a841d095e16046c9858b24b5497e05c802d005e00d463c92591b1d496e0558cd900f603340e5805b00da1c2438687b70f6a1bc43a7801503fe108492d8d8ea4bb08a46a54ca983ee04dc05581f51952363c2428d952497166c2c04ca981563364077807b03ee04dc0fa80cd039602e402d924b027a1cd43db87150e96496c0ff858b09da12c42668ca918f1496e05c81a5034e327c63c804b24b3133404d515f81561b341b083ed06d2336407781f7026e07d406681cb00b6068c8af81ff0e9e1ed439c813d249716042cd8d950a5e36428afc1f701561b341b083ed026e457c0fa524380b601ca91dc7430f721d348edc1ff22bf162c2c046f387ee1b3409c836107da03340fb80ab0396016c3698cd11a5a01ec07783cf1a561bcc0d181c3031204940b387450e8629a469b87b50f721ce43a6813d0a7607fa379c0ab19a202e43668879034a069c64a8c6b0096059c04d8d37099a34bc2428a508273033405581cb00b604e42388cd100f6487439a873b0f6e1eb438487270de602d48af8d0522d300cc035515f819a016c035802f18d648348b28d268de70304343867f0de647046a148fb819a0b5c39e463b8c9635da09cc13908e3016c0e58471243a1cd43db87090e761eb43ad80cd0396030402d873d00d60b74172800304da17843258d5e88e3033405581cb0e7a0b7466941398da607dc05581c50346033409b81cb00b6334403d80ef243a1cec39c87ad0f6a1c9c3a28189031604e48878d34827301ec0e5868b0cfe157c69d81f3071e34b485083d1093602d2055c1ed0c7602ac8ed8d3a815707840f580c10d9e1b4409c84710156136427084dd21ca35443238db719f636446d686610956435c88784bd08320b346b48d9f07f20adc24388fa88e301f403c807f18de0a8e8878d52815702ac92181e103d6072c02d82a31a9633b4066915f016a1c9423887b5000245a28afc0c105ce0b646af9111a402351a238c1e119da033488a42a388e202ac92181eb0396016c151800123ae04ec16f915e854711c405592430396016c36682a3033e0394888447183c201a40668ac7018e11c467742a383c201a4151924b03d60a8c89381cb236b016c86f512785be0b546b142a383d6072c060805b054611c488a80b505be0b849008d9aa22b016c893478398ca4754647447182fa06740f080c1019a319488791b519f90a8e0d1817d033a072c02d80c708e20a8c86f4471818e04e4055924303d6072c02d80850e321c5c3da87b90e721c8c09f80b50a6a0b7c6c841398156490c0f081ed03d6072c02d8d9719fe3564066807d05be04e405a87210e4a1edc3da874b0e7248ec1fc8d87051235c209cc1ed1ab201f406086cd247236fc2578db3004e109426f819f1b4a37340d1803508f6443c3238c830cc2488415b8d708157490c31d81e103da07ac0e580c1017a016c1b080ab1a76365c67f80cd1ab2361c03e82df050a34740198227222a01ac38487b70f061bc491c8dbf095e36cc014841d084a0a0400a8da50bc204e423d8470a473135c6d951df9b9a186c6df40ab8c7602ac8edcd250c76345c8d581eb1a5a476c0e5805b00fa0b7c86f4d17805e00c463591d51929119602d91de8157030436684650156136427084dd21ca35443238dad1b6e12ac25790d7097a1984013802f1b3e35a40cf8487056e068c910446583c207ac02d84650f061edc3848d17006648e492c8cf4a473345c01984650f061edc38481e100b648e46769259819a01aa92ac2e71abd48e623287870f6a1c940f081cb00b601a403e82df24b202d40668ac7051233ba8dac61b2402340a68bc4650f0e1ed439281e103d6072c02d8d17050a495c6888ce900fa0b7c92a4d1788ca1e1c3da872503c207ac0e58d491a2e01f492c8d109a2f07ac9218d4908ca1e243d6873b0f0e1ed439287830f6e1c2438a817d033a07840f681cb018201a411782831a2e360403f861b1a46191c326925919ea48e46b180cd054646d292cc05b05be33cc92ac0cd0169493e3268d511ad233ec6c882df019e484e1fc830a9a2f1b4433c921303c21b4c34386cd095612bc88784bd004e0b342eb819f04c6048c0e4446586c2490c06080bd00b6493c92a8465045e0a141408d810bc212bc6c58d7f083a1204237446580b601a468c84af1a2e1074212853508ca11b292bcd49050a342292ad24300b607ac1b0924f2202495c6a98d51095e14d46ae841d24a9440606080bd1b2612bc6c88029083a14d48808280a4af01f4927924303c2072c02d82df222a33f42578d0119f6107429a9255890211b2929c53514e5493e921817d033a07840f581cb00fe493c30d8d4b19da0b9c6a48285222a3422927c3612486016c92792510bc245c468b82851afd348e69182851b19494606080bd0502192c1178d22a49f01fc92181e103d6072c06092510c9601fc02d85e122e2364467d924f1aa149466cd8d031abe493e16f9114a48718ec0be819d03c207b40f591030396016c6588cad1972331c0669241196601f416f80b50e421c943db87b50e121e1c9218361249a)))) (q (q (ReplayFast.packedGroup 6 0x439405a87230f721d8c3a180b9077608a415582b321d206240c680010abe370c25584b1234245ae8878c88998b361409c81ef041202ac6628d3b1b2e338c6ac83bb22d6356411480ab19c601ec0e5805b016a1c8c39287b90f6a1d8c3c382b10c3636fc2578db3083a10942f492491b4944a61fc8ab69a5f157c6b54cc589c2361405581cb00b633140ce9141238e02d425787252346337c20e84250f6a336c3c39248998b33146a884e11b0a072c02d807b016a1c943da8787198a34bc39387ad0f3e1c8c3dc8791027207bc343867f0d9a17f48948d2d1a6a157c21184a514f615fc5ea85b90a630ee429985310ce944a62f48d530abe2f52697c05b095e10742128d4d1a4a462c6a84cc589c236140e5805b00f602d439387ad0ef21c943da87590f0e1c843db87150272078c0f79129095612bc258841d084a443c8f48d2f244a31fc0d38cc49a5f01ec6978c6b006a069c043522580b647ae2f480a2a3d3016c6758cfb19ee462e2f49248a253072c8948ab51b2544a636683bb14f60f74548855f0aba186469a836b86d60d8c33a43fb8d9a0fec67a51078c3629da6c2c13903c607bc10480ab0d9a03340638ccd19ea33fc6818c65221e33b41fdccfd0776186c2af8a76827304e41fd8cb288e3441c13543fb82720824663924119620fec0558cab00f6072c060805b05ba11c4665864b0c8e1784135875d0f421ca405a8c95819e198465a4471827232c416e8209198e49040558cab08e2330c55ac55f0df7186c5ed447187f602ac655807b0396016c2578cc1083a10942f48cbd006a11ec23787850f0e1ee43da86f50e4a005405a80e9019a322c656815f196d082609c81f1196207cc65c81e7195a1a2c33f838f018208241fc90a106aa32d492383fb015632ac03d82e3019a072c02d84710eba1e843948711016a126c26f8d85198511c6171847104d5082609c81f119620fec0f98cb905c6030402d820904d617843258ccb08e317a466043fb845232ca104c1f1027202ac6558cb103e632e417181cb0eb21ed43bb8cb307760f62103c3bb196504e6345867f026e04e4238820907f60f341b4838f156a44a48c580c7192a0f3409b80ab03ea0da4171805b0df60eec1ed8269044a351c6848c6f241a081c4eb43db83960f6a8c5c1cb22c70da48b1516f89be33ea894c13908e208241fd8369026e1a2c33f83cd071e2ad48b79129192b0da464a8ab4a30b0eec4e9516f80b60b8c1b480cf12d22ad403d80ab03961bec91784e1248925a6060864b0c8e1784326896904dd2ad617180ab039647ac1edc7590f6a1ddc1ed43fb81560fec66c813919ea11c409b80c1247a47a410491851af245bc55a8d9b0182470a55ac0ab19b2497402d82e5244a09ac3ae87a10f16497c6c9855f156a186c6a5516f8156336403d925d039602e402d8207081a48dc06782d7241e366c27090ef0566352c8b782b518f2462c688520f85ae030432586470bc219341358969a1460c2a1fdc0c1026e04e41048471015646bc6668969241e030402d8cf3080a33bc06783fb1a06192c32385e10c9a0c2c3b687b50eb2028c67643fb8c6a0102104c139026e02ac0608209247a0fec66c91af199948f60f381f319e90fee0608137027208248f483f708e225a491e925d00b6496c135875d0f421e2c92f8d9309b20fea92fc4af1b22107429a84dd08e9496e06085e10c96366c912c5e51b310fee03d81cb00b61ca405a80cf07f5461692e81cb00b648f48c2496988e204e409b80c10d9a46bc1f6836112d2483e16e8cec92d3016c0e58968a3d3365c8d78cfe841311c409c813701561a2c33f83cd071e08244348c9506d244a636689d31a6f0eec6ac4ca9810a483c3ae4c9586d20b8c0e5805b03ce25a690e873b0f5a1d6c8a9486999c6079c666420986d208240558a110a6a337a39ac7b523d108261e68137015615cc0fa8a150df6060c4348209143615d450846fb8d9a274a238c139026e02ac06086cd19a233ac8d781e71a5a34ec69985351a4a0eec53943558d9a28541e78a7a827304e41aa84710e6a1bec1b091ff1a551bee39a813906aa11c40f98d3b23561bec0558cd1019a072c060805b243a1cec3d68727016a349417092011a851cd61aa81f7026e46cc8ba44718d9e1b34238836107da07dc39a91b308351cd6238836103e6033405581cb00b647fc66b8d8701de25a468786f30e121edc39a813d0a6a35fa4b4c0ab19ae01ec06681cb00b648946a481fd22520b743a880b50f5a136426e871b198a3602379c05b22d10d5609c80cd0156072c02d83550de623ec4b48cd91ac603bc90e92110e6a068c0d387b7195231e4384806d241a00cc688496983960d5437980cd22c51bce1aa80ab0272072c02d8cd11a5a487439c87b50eee349416f83d787760f5a1aac1f7026e02ac0fa8139019a072c02d86f319a234b403d80ef06ca34ac92f8c6b24b6068c0d28c9521ce0acc69282df07760d549068d0502ce00cc1138d3705561d943b187b50f721c3439c874d00da04f42a0820286ab02ac6688d2d1a4a0eec64a8d2b0d9e1b44366841905960d541a68968a4c31eac3b6525b8156334406681cb24b5497e0558cd1019a072c0d3925ba2be48ee1dd8d24a2bf03bc03d923b03111bce0fb80ab019a072c02d86cf06d233646bc807b01de1bcc0d1915f03fa) (ReplayFast.packedGroup 6 0x43e46c3436da1f232da039c1390156072c060805b00e633541b68d6303de07cc0048cb51ae2192c07785e11aea35a424084dd0a6a04f484f847286db01cc6a380ab19aa1b4c36683bb06da35d46b4848109ba135c6b88d6b03ce443c67781c518e6069c435436d80e60db46b4463b8c362a421b6c0ab228201cc6a382df0396016c05a87250f6a1e1c6ba848106da11bc20e842324590db606085e10bc618ea039c0ab2282072c060805b00e60db432586470bc2193438382d9159e078c0f38869016a1c943da8787156a34046e58cc922e214d46e08475083a12ba680c48112652ad6055914105b2072c02d80b50e461ee43a18cdf1b66354466083bb01de063c876855f056e23b686b8dac90d31b4405586cd10d2337c6d98d511b6e13641dd8dad21ae443c83f82b7059a367c24388ec90d31b4405586cd09ba135c4348d591b9636fc1dd8481221e320c1668ab4959f1c1c16c80c106da1b4432585e100e602ac8a081cb0d9a33346768d0119f60eec240893309ae33f488782cd18ca2ad615b88ec9267016c8b9470786da030432585e100e602ac8a081cb00b648f43838ced19ea340467d8cff05aa07bc24084dd195a02d429a922a8e0f01cc91e836d0182192c2f080ab2282072c02d81e303ca32e492d8d991b22365c240853509ba1c1c239436d80e602ac09c914100b6002492d893306da04e4004925b00e602ac36786cd156a2b3c6918ccd19da10646d5c3bb1479348e05581392282002492d81cb00b602d439387ad0ef20db41ec87210f6e1c240f18073156a348c8b492569a4702ac8a081cb077606741529146956b02ac09c91410396016c6818d5f03ce373487280b50e421edc3b48d23056a0c121b6c1390012496c03980ab2282072c02d8ab506da339c681922f03c6079c6658dcd01de439405a87230e4a1ee43da87430f0e063c2af8dc3095e36ec20e84250a6a11b423d8daa86db016c055813900e6002492d8ab52282072c84591010c36186456780b50e4a1ed43c3836d199a21a467081e3095e32ac66f841d084a14d4904846c959f45bc2708ace86db0eec3668a7b00e602ac09c91410396016c05a87250e4e1ed43d687870ef20f741b0916703c60db41b284ff14e5459e36886cd19e60a1467482cb056a23e21b6c139249a330a1b2c36d06ca19d2880d14103961b346768cd322ce078c0f380b51966356439280ef0f6a1ce46a8853502820f3c539508ba282072c0ce90a106c2422c676916703c6079c6598d5901de0d9c29a8d50a1170eec8454acf89be079c6d94ab5a28224ce91e8cf519b2366c6a58d9703c632e40778ab510a3072c10480b50e4a1ed43c3910106c2364429a83668ed7352c055914100b600cc1138015055a107431cc61b23e901ce09c80c100e6191c004876b0c720fe48f9463980e604e4060864700121b3c0fb84190ed6214492d80ab2282072c02d86d10d9a24cc31c8ce71abe48bc4758a3714720b34877849b221e370a31cc0ab2282072c02d8638926702ac8a081cb00b6366c31cd0ef0c722b2a428c0c10c8e47cc17f8acb05fe1b3451e80c10c8e02ac91782a512651dae36781f7027203040398647001210643b58acf07f2478c6a5476b8272030403986470012496c36781f7083202ac36986d1159e0fe43b58cd90102069c0e282cd10a11dae1fc8d9b0ed6136c26f91e08ed702ac8a081cb00b643b2386d1891b76135c6e143099b2e07c465c4073a3ca02ac8a081cb00b60c24159876b05aa0adc38681f31b96320c039910f0e1236fc3db9239247f1c8405a470d86121dac15b82b30272193405591410396016c38680731b6e491c64384d7221e3702386c3090ed60adc16a864d03ee02ac8a081cb00b61c2438687b70f6a1c843b680b5249e484c26b8c792377443c6c940738172016c039846500d612046cf802d239631fa3b5d1e50c9a01a46ac81f303e2496c6a58cb3242649848dd43098da2479432680ab2282072c02d925d059a443c1848d591aa2354c0f984d724b643b2184c6d124ba0b3488791e50c9a02ac8a081cb00b60b543b581f3247e0c241fc8cdf19c2135c8a8476b815645040e5805b1b6636fc26b90ec86130b5436786d124ba0b34887864d03ee02ac8a081cb00b61b3420c923f07f20eec8a88309146e28e43b6876b09361ed43dc8dc11b5a1c343b184810556000c037525d8c9a07dc36786450832496c91f83f911fd48fe02d8d991b221204183877100e61e8438848eb87f20eec47551e583ee02ac36986d123ca136426e92251aa236b46db910f20fe435c0e282cd1b3e069c15b8487109d479632686cf0da2199c05581392282072c02d923f24b602d492487210f6e1da490991e4a4b7449c16c8d4aa49302d487687210f6e1da49098d4b056a344291fd1b3247d36166c280b4a47f07bc0fb86cf0d9a106c1f68361247e0b546a4523f815645040e5805b016a1c8439287b70f6a1c243c38739247e487466b52479aba0b5405a87210f6e1da4909830b1b320fdc87a8d8aa48b03049005241a282334c1148470a44b137466f51e9819e198467750eb845233b209cc0c1238604e2874c0b507f23616875830a841313746c84139827207bc1048cc5998a0b941738d2c998b350c1718d9a8413361409c81e303de08246628d431a06366c6e68d5f0156339c03d81cb00b6)) (q (ReplayFast.packedGroup 6 0xa0c674476b80b600cc113920705611cae03980cd018247a432346fb8df6364a0c0c18119f5185e2c584ec8aff3644298c6cd06130eec53d40f18e5602d2039c0f100e60c2409c44a587760ee6366863a86db331c2af8cc286130a246bf4181834e36ec26d88ec81e302ac8a081cb00b62ad456780f119ce334c1dc82e1016905fe30d8d9281e30db40bf86cd14f60db40bf830901e2072c0c084a503e648f48af8cb8894b0db41848acf156a02ac8a081cb00b607d410084a5016a0b8443c80ef196512960c0836d0ed506061b68309159e2ad40c084a503e621e4298436d861203c455a81f703ca21a46a58d9b0c2e32e429a8d930c36157c5d2417f82fe0c240788acf156a02ac8a081cb00b621441b680b518d207d42bf820086db0c240788073015604e48a081cb0e461ee43a1818b01de0db465c485182fe0c240788acf156a02ac8a081cb00b6061c42880b510f231a60f98d4b05c2366a43cc0ab0396016c0fa820105c232cc6ac85350abe088c6a9873b095e1eb420e84250f1211b423d8d4c90a303c40e587210f6e1d2c3b591db24791dae39287b50e721c843db874b061201cc09c80ab0396016c36681f521f233cc3b581fd1b9248723b5c309198e157c66184af1aea109465e430981e22b3c55a80ab2282072c02d813703de0c246a58d9b05c202d439187b90f22185c8b68d928c2f02ac8a08acf0396016c0788ab51b36352c17080b5095e35d42128d8e82ff03c455a80ab0272450402d818302fe185c0fb81e303ca21a465c8d4b1b3614d41708ba50c36214230bc4a503e62ad4252820103de14c42bfc2e10a6732cc6ac8535175514c625281ef00e604e487c8acf015645040e5805b016a1c943da8739196e088c29a8d86894b068c0788acf156a01cc05591410396016c6a58d9b19ea0b840d281a7016a327c63c8723241a439c3dc8d1105661bd43b1876a87732ad40559189095e35d42128cda855f12c4255422380b604f2078c0ab22822b3c0e5805b156a439405a87270f5a1e7c39287b50e721c8c3dc87910e861c843db874b0d9a31ec8c482231abe354c211910119da451c15791671ab2157c2528a7b031615fc30b83b901e214cc33a42af8e421edc384807300b6068c0d2920d192e3424025803322d2348c6a64223956a31ec8c480ab22822b3c0e5805b21ca02d439187b90ec60eec15782ab0566088a157cab5015604e48a08acf0396016c87280b50e421edc3848073000614c4240806e8447088c55a8c7b23120eec09c8073055e1204298c2891b150abe055813922822b3c0e5805b156a439405a87230f721d0c39087b70e1201cc05c828300de00040178033031233a46498c6884472ad463d9189077602ac8a08acf0396016c87280b50e461ee43c887630e8602e40f181e70446472c6d28cc71b9a36fc21080ef0c36062415784a103460acc2588083013e320a111c1e703c62ad463d9189077602ac8a08acf0396016c87280b50e461ee43a1822300a6013c8e58cc7194e320c07781a90311088e0f381e3156a31ec8c483bb0156450456781cb00b6439405a87230f721d8c29882230562477c1dd91ca8a63079c0f18ab518f646241dd91cb156a31ec8c483bb039602ac8a08acf00b6439405a87230f721d0c05e8531005603940c481a322d21e443b191e11b7e320c21191e28a632ad463d91890156450456781cb00b6439405a87230f721e443b187430d0e1b34344801d083a10bc29883bb10f2478466481e723c933261dd86cd199207c48f2c63b1b7d33261dd80ab079a1b340fa8cc90c76330a664c3bb015645040e5805b016a1c8c3dc87910ec61d0c0778189034645a46648c6519fa478e30d82af01061282664c0730272072c66451e1877601cc09c81cb1b9a079c0f88d03199633248af81a322d121e61dd887903c6472e3668a7b14e6157c29a8cc2a31302ac8b9c19d238e339a43cc3cd039602e443c81a322d245cc0d383fb1a0545ce6408c890abe45be30d84a4a2d302e492c487987761b4c3668189001e0aac159887923960712298c68718f61a24217801d0156450456781cb00b62ad487280b50e4e1eb43cf87250f6a1ce439087b70e9602e43668d5f19a6354c8808ced228e133404d81a322ce35642af8bdb0afe29ec30b8530a2cf02ac66981cb00b6459a8a3cced0156334c0e5805b0da631bc0e281a7228e35648b3c1f1196648748af83cf03f9451e2af88b0a203072c0f181e71966356429a855f0afd439616f925498f72b3c55a80ab2282072c02d84ab097a443c2588c7b1abe35341738d75016931ee56780ab2282072c02d82df016a43946ba8cdb18f60eec01791012342078c67b51018d9a494c65e4d758e421edc384805b1ae943960559141159e072c02d82df016a1c843db870921ca079c6ba8da4a1cb02ac8a08acf0396016c16f80b50e421edc38490e51aea33da872c2df159e02ac8a0805b21ca07c46718da52202320a872c2df079a2b3c055914100b607d48728cbd18c232ac880c03523414396055813922822b3c0e5805b05be02d439087b70e1201cc664908b99b635d601a8d2388f601b2664c3bb22be069c1448c76959f2ad405581cb09be13743868ce71abe08046e6910f1b36079c0f88c890776340c66581a722bd2ad6922807290d712bc6a94869a47a365c0f28cfe8e0f) (q (ReplayFast.packedGroup 6 0x1fc443487e900f6076430c82e100b602d439287b50eb247ac0208d2c90d301046c847f1830e1dde03985328e6b02ac0c3836b077615743668a910cfe1a1c2fe8a8d0c6e2a5403988508abb350c33f86870bfa15746dd453381c614cc257455d8d9a2a342f38dd086d702ac03986cd06d615746a88d4b05de0fd41f8800906c20e0c1fb840b196633b407785352422060c53946198402366a2aec0ab1abe34941728187095e1094476437da21e29fa1b5c18701561fa40ec807b00b60dac6a890e5016a41fc6ba8d4c86d7031c1514365805e02220c3c55f030e31a42af8d53030e0b4c0558dc30aba1fa40ec807b00b61b341dd8a910c320dac1748d6b019e02d439387ad0ef20f741ec83f919fa36041b2815306d90dae055855f1b86354c1dd818705a61fa40ec807b00b634d4114836b016a033467e837d06d231ec1b6437d80b60f7439a877686d7157c69a86cd07762a4430c855d03b21c9c3d6877906d60f720c3c0ab0abe370c2ae87e903b201ec039805b0d9a354c17081871b260fd41b087f1016a1c8c39287270f721ed43d687630e721d643bc886b06f91fc606680cf10d233f20c3cd530d9a0eec3f880c301c6061a63dc1531b010fee6e186870cfe1b341fd4c69a3a2364a1fdc5fd234e2a321bec2e100e61b3469a83fb1b260fd41b0837c87f734d411482e103b201ec1dd82b107ba18641b5437d80b643f2055c07b00e6016c05583fb06fa12bc6d98d59084a369401a847b221e320c0638b0305a60bb41788d711a760adc11482ab00de31863d58764960712bc011817f82fe191a1bec3fb00f6016c6df837d05a60bb417882f31ae234ec6cb8d59019e08a40eb8db309ae11c42f38dca86fb0fec6df807b00e601a436686470cc235c46e58d591606075c8a58d9706fa0fd41c1829c96070b5432585e11b662b3e06784d71a012ad618590a321f929be2028d8690d70e0c90e836c87f70fec2af81d9015601ec53784ab097a21ac55a8d9f090e36da55ac48108f636a253fc0cf018e31ca476c1d900f6016c1518d511a9a031c01784dd11d929be17882ed05a635ac69a8dc11b5a292e06784dd0bce3402476c47b06350fee2af81d900f601cc02d86cd07f6191c326866110a2364c6a98d6b07e2033c16a83f706161dc43d08729016a13746d6486b8d9a2942434c40b1ad50fee2af80730c8e2144153c0730c8e19840c380c300ce470a0c3cd6b1aa60f3436786d10d9a038406c8cfd083232041668185856e23aa0bfc17f095502ae0c18187054e02ac0c282f31a6e365a0c2ccc700e61b3469b8d9707ea0fc41b083f7242233fc8908d868157060c0c2807b00b602ac1fd82d305da0bcc43c8d4b0412358c063802f056e466c04243fb80e6191c1fd8851895612bc27385338046030a1fdc64b0bc2191c330855f030a01ec6b58dc1019e354c6d682d509ba3402055c55f077602ac011886a854f0a9c69b8d9705e60df46c342a780ca01cc05582a70a663642153c0650156157c0c38183030a01ec039805b09ba0fec29988791b26031c01784ab095e12c420e80870e321c5c3da87b90df21c8c00a82a7016914ce343867f0d9a0bcc1fa864b070617e21fdc06500e6354c6a584ab05e6191c0bfc4e7018502ae1dd80ab1aa104e62f0847081570eec2af8183030a01ec039805b09ba02ac0708d53054612ac063802f018612c404382d3233502ae26e855f00f6016c6a98ced054612ac066802f0962468416982d9222101ce06080ab00e6033c063813919aa318c8879201231104e603980c7019e030436683fb03ca079c09c90d702fe14cc42888691b2e36fc6e683bb220d21a60bf86cd14f621440608073019e04e4299817f018e435c1fd81e503c60eec65c8d9b1b26186c43491bf1b2921a61fd81e5018201cc06781390a6621441dd8d9b018e435c6c9861b18f205fc05c85ab160613b42668d8f090e3662428c1391aa114ce32386611ad105fe03980c70272435c1fd81e703ca078c3668d911aa221a41dd817f1b7e14cc6de852d14e514ce09c83fb00e6031c0f28d9121ae05fc6408d51077602e436685ab14a213b42668da1090e37020bfc13907f6079c0608073019e031c0bf8dbb1aa207946c883bb03c61a2c33f86cd0abe186c2998dc514de082c1068a3914fe42842a1838907462a3a299c07303ce031c64180b90d9a16ac52584ed099a36942438dca82ff1cac323413987f6079c0f281e300e6031c3668851027214cc184817e8ed7373429a8cca82ff365c65c8d9b18f214d4887817f174904e61fd81e703c6079403980c7019e0a8c4348879077623b43b5855f027235c2476c8ed14d7443c64148ed8d9a494a3b5d1cb1b7d04e609c8073018e0fec0f382a303ca21e41dd81e310d203bc42880a701564504211855f1b9a186c3b582831a3921e66cb8c790abe46ea434c36d221e3182151cd5918de157c151485187f6079c0f181e500e6033c06086cd0c8e32544288661244e35c429a8a6a90a301cc06780c10c8e0fec0f380c70e5719846398d71221e34ba1fdc073019e033409c8cef07f643e467943fb80e603340638c65221e33f4676872b1a06186c3668cf507f60eec2108a7719ee124c2668a5a87f701cc06680c718ca443c67e813919da1cac681861b019e33bc05380ab228233d41fd83bb19fe07c465680ef0ed6) (ReplayFast.packedGroup 6 0x33c6b44181992a06040208181030e325403986cd0c6a0bcc1f883f50c96191c1fb83610c9a0634581827d079a02cc54484910afe46ac69d457f80b62ad2248cd6b09b235c20c6c2f30c6a0f340398b031aa613645448d58830302ac366818d06120602153c3f9146d06060c382a70fd218646cb84df03010a9e0c6818700e615fc03382f116060a9c6c884d71b250a9e3238073160602ac36683bb054e29dc24880c309ce29522bfc18700e615fc1048cc88aff02ac64a86cf0afe46dc1c1457f8d1619fc8f643d9856e23ba1c1c355156d06360c38d4b1aa213741ec886b1ab1061e64a81870082061c03986cd05e60fd4325827d030e0bcc64a80730d9a363c0c682d50706191c32683f107ee18d41e6807b00b62a2469d81d91b090e0e6c7818d05aa01cc0c386cd055f0bcc1fa836107e20fdc02d90fd0eaa1edc3b4830b0c9a191a0c6c073030e1b3417983f506c2016c5818d5d031a0e0c2c48d51090234820c6cd8f00e632540c382f30c9617845818d530d9a0fd41b08635079a01ec0be805b1a4a2a248b28cfb22f645320c3c0ab031a061c2bf409f81b2027a0c3c18d030e29ac03d805b1b1e325492d80b50e461ee43c887210f6e1c540558c690c3235346c9910f055e31e2634cd23031b061c6c78c9501561b3c3688d5f0cce35743278bdc830f29ac03d805b1b1e32540c3925b016a1c8c3dc87630e860bc40c68c690c9617846c88d011b3131a61788067015601ec03983bb031e003c15582b71606192c06182a70bc203646438acf18fd0636178864b0bc235446808d5c830f29ac03d805b031a331405a87210e461edc3dc87090e86061c6348d9114d601ec05583bb031e34160008cb980b601aa634cd51030f02ac0c6867f0d0e17f465c818d14d6331433f86870bfa02ac548807b1b1e061c6e68a4b1ba10636535818d18d2348c6c84c6994d606346a84a6b83ae07344e78d2e831b29ac64a91271b1e02ac03d805b016a1c8c3dc87430ec631a469683bb031e063400781a305560acc15b82b518d646346824c698e4a1ed43ac87210f6e1da402d90fd01460d842f085e70c86193418583551b3129ae6c78a6b1a96075c63484811ab9363e64a8d8f0082363c64a807305e6192c36683f50d0e19fc2fc837b1ac136562fa8bd49b1f32546b4c0ab1ad1272e1dd8369139535d6384924298d301ec02d80b50e4a1ed43ac87230f721d0c39087b70ed21c240558d251a9631a403785e10002000c321818f04d219341e7830a9ad31b349138a7a9a4335646a98cb30846348429a873f0f1a11b26b2d16505ba349a64acc9505d2019c0398d089a9b108c8b74d378d9a29ea697c1d703b2365a691c0ab0a61325664a86cd05d601cc1f8840521c6342607180c299f744dc05a4cf785ba43f2664c5891b2d325664a80ab197a364454ac6191a5a2216343867f152906060398585015605f4369870d221e41fc840859b038a367c0c08db1090a221264ac0ab0d9a325491d8a7a992b32f405586870cfe17f463d8a91192932f617692009973350c8d68bd4992b02ac36683091abd324e3dc879098f71b3453d83bb1aa131a602d80b50e421edc384806f000611c254ac5fd152317a45ea4a898c320bcc03986cd07e21b3c84091cc94df02d48ac813c94d71a1c33f82d32381273e8408cf491db186c4e7477780ce1dda43cc6870cfe21e243dc3cd0d9e1b346b4908119f610641fc8a388273016c09c487985da4702435c4af084a01cc1e6817d0da61b3c6a88d4d09be11ec6af910f1606420463781c505da33b420c81a71a8e21a61fc887a8157061c05548518b361612383c3690e79128e6a883d989ae354a1bec2d905c6349a0c3c0730b1102ae055818706fa36cc434885107b2365c383914b039a128a383cdcd0e0e0b8426f807b00b608a42f4847087b3214403d81d707b121460638a6a87b337341708db309be016c05a87210f6e1c541ec8d71221e0abc64143d990a237346d984df05c2016c05a87210f6e1c2439287b50f0e0f646e68db309be016c69d85e9229121a60c38d5890a336cc23d907f1b491dde17480c28e6b178c544455d8bd22a221bec1871b7e0df42ae8d968e0f34ec38380088abb02ac0c3804100e61b341758a6f07e10df605581871b9a12946ac436b8d5219d20c3c0ab00e6061c1b5855d06fa1cd4063887905de14cc004473586d602ac0c3855d06fa186417087e903b201ec02d80b50e421edc38a87350012358c15788788e6b061c2ae83d980e60ba4299437d83b201ec1dd877705d20df43bb84af084a107417482df0fd2016c36886cd016a1cd439287270e521ed43d687a10f0e1de43d783d9221e0b3447c88690c7e214417f8d6890d31b343688a910d9e18dc3338a9490a3016c31f846f05fe11ec6b247778eee01cc03387f1818a030a3bbc2df0fd201cc02d86d10d9a02d439387ad0ef21ddc1ec910f20fe21441668a9511f20bfc6b28a5108f635a239ac7e905be016c05a87210f6e1c546bb916b055f0adc15783648abb0dac0c380ab0e6a15743f880c710f20bac1be47f18156061c1b587350aba12bc212841d05a61fa40ec807b00b602d439287b50f0e473c055861900b63644696918b1b1d15761e683bb05ea19fc34385fd0d9a15745468a910c6e0c4c54a4735830e01cc39a853306f91cd61b580ab0e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c33f838f00821b346198c25188242144e540ab815632f48b981391b26364454a855f199104e633f86870bfa0eec09c8d351b5a370c2f4919482ff0c4c06141398b120eec366863b1b9a0eec2af8d368157010461b82951a9101ce2af8d8680df0aac0078229031e34d42af8d3a8083010409c80ab00e601bc1778067225a1b341f886cf07ea0dec3c340ab80de04e40208073031901be09c86fb008301cc36680410f2201bc020c0ab061204e40bf8040855f1eb4399417f827201cc88186cd05e60fc41fa91af07ee0d842c486cd00e60684072912d0346440c0bf82af2422077467f42af995a074c66340ab861202ac6688cd5015605fc05280af027201cc3668ab5055e334a0bfc13900e60d9c386841d02fe002220ec70d0ed601cc09c841d0e1b0d9c03986cd0f220d9c037c3090156334466a82d700dd0d9e09c836700e61b3417783f506f60fc403386cf0e1a44b43b587878836085c061476b80e604e40c6c2ef03191c3609c83670df701cc20ec6cd05de0fd41bd80ab19ad0d9e09c868b0cfe0d9c20e91030e1a18e690c91d9080a0e2a20ec0cf019a04e4055920b19990d9e09c80730d1619fc366836705a60fc41fa83f706c21074881912d034246bc1c581a301ca10146b28a76883b1b3409c807305a60fc40558cd105ae479c66a4367861204e402086cd06ce01cc0d0801f225a04e48d482f30c710d9e1848139079a02ac6708cd106ce136426d8a8919c50d9e0558ce100fe04e4039805b0d9a02d43928ab519a61ed41798759234a0fd2184c139015601cc345867f0d9a0bac1f883f5080a47e41c54139815601cc366813919b2068401391f5015604e48fd8cd906ce1c348eb807f0922107418491b4883b135c6c8430983ba073c4e78d9682730d9c055807302720c24248817f0ed602ac03986cd0df601cc36688470f2202ac039805b19aa32ac8a08ce7019e137c05a87250f6a1e1c257841d084a336c23d846d0a6a162467148478156016c8818cd52282339c06784df016a1c843db8709095e1094845417f80ce0bc40bf430986ce0c2409c47918342009c257430986fa01be055807300b612bc013842521b2336c66a8cdf19a2334c01a847b019e01bc38487b70eaa0c2405141398156067409c8ab52206221409c8ab50d9a01cc0d080f506ce1c34872805b0f22328c6a9803100fa445405a87e9108316246df479182722ad43668073034203d41b3870d21ca016c03f8791016a136426d90fa8f2302ac0ce805b0e421edc38487910c3646e464b47918e421edc384805b2245156e1fc81fc8a6721ac66543639ad6351c30d8d76827302ac03986cd0a6604e403382f119be44b40d080c301ea0d8a09cc79100e616241b381390e1a0df402d855b1a4a345c69d807d2356437a2adc3670a6604e4881870d06fa156a31cc3630185156e3838cc086c71b4c420413986fa02ac0398ce119a216240558cd30452067430e807f19aa033c02d86cd0302338c9128471016a04e439286430f6a19343ac90ed21fa0a94353836314f6156c33a453380e61b4c3668533225a068400f80f50c720bc4061884181c203640e446398a66440c3c883670e1a0df431c8d350e0e330a3c8c0ab00e61dae2c481808e1b01cc06680cf222e29fa31cc42309ae01fc1be86cd00e60684072910300b602d439087230e4a1edc3dc87b50e121bd439c87590c721c34658884102791c363668073034203d4072910300b608a400a803119160da487e46398d9a01cc0d080f5192e1c0c692453386ce02ac66a8ce105b201fc29982f10c9617846728acf03a206048408ccc8a670d9c0558cd500e616240558cd100fe0b640c08ce314963392248d12724b6351a1b3c0ab033a01cc3668cbd06ce336430c81a1004e18e46a58367997a01cc1b382e9031a14ca1b3c0ab00e61b341b384910df712bc66f8027034112461b38cbd198a01cc345867f156a440c0c6838f0b121b3403981a101ca440c055819d00b6060424886fb1aa234d4661822906d2274c09d82a50e7623a43d6830f0eb628bc31b82708df71b3403981a101ca440c055819d00b601fc26d861b1a4a32cc1b4813b0e761eb439380b5019a031c676914318dd124605581810d9a01cc0d080e52206016c6af8dcd0f2201f43f4873b0f5a1c9c37d80b486cf01cc2c4867f197a1a1c2fe8cc5015601cc02d818106ce12bc013841d084a436466d8ce7234611ec26f846f108e1e1c3da8725016a031c8878c6286cf19fc65e86870bfa3314055819d0d161c3455a9103071e124403e83670c36469c6df8a6b19850d9e36680730342039488180ab0302332c3b58d4306d20d9c37dc0cd018e1bea0c6c6d30d9a063255ac0ab22e529de659921119d914ce055819d00e6339c29991c694d714d45e044918cfe1a1c2fe857f092129561b491548f23016c66587911a8522160ed8ccb198621ae30d8cb28f230da409d46fb9a06450c644457f9abe17a469244919a4a32cc1b48a268613179c672418da25a068400f80f50186035c06f81c8830f1e4c384418183b6077c663910319c502ae0398181018a033406780ab192a33bc02082f322424432055c18d015606040638187061231e430c910f0df50c2636680ab061206360c080cf1a8e01cc6a5818d00ce0ba4684418d9a4a061c6af80ab110a31ea0c3ccbd0302) (ReplayFast.packedGroup 6 0x13345198479188902ae0378041054601bc02080ab197a01bc145804118b6129461b42a385163102055c28b1895028e6c3855f0a623522037c0a300de0104613816919ad028e0378ce1015633641be8cd50d9e106466680a322e63364668819d0546126c89442a380fe0d5406881d100be43a2051c0ab00de3364668837d19aa33340688ce100fe074402f8ce3244a02d439087b70ed2484c32680a319ce193c67240a380be190c2f0924080df01bc0518d79008205a462040a380de02ac6c980a30c32358c69686870cfe1b3c36886670bea0d8c6cc40a39af2358c67a80d11a5a0b5c02f80411882028c1498d11044a0a8c32685890182192c2f0826b0eaa1edc3b48307056a352a1aac64d0547191c0608588814733d40e6807b1b2e13640208c411ac6034402f82d7016a1c943da87591a96028c149924881470b5c02f864d0c861784051406f8546420403742ab8d9a0eec20e406f80de02ac1558dc31ad634d4343867f0d9e1b441eb42ab854601bc05583d905560d5469d86870cfe1b3c36886670bea0db21aac6870cfe1b3c368835487b3010462d87331b990f5e33385f506c637021aac6670bea0d521b6cdcb06c7193c31d43558abe2f745ed82fd8c6e2f52155cd710abe35dc69386870cfe45dc6ca42a380de02ac1be868b0cfe1b3c20c82fd054634d46b58cfd00be0fe406882ab1b7e07c41c7836319850a8e17e80ab00de0a8c0f8868b0cfe0e3c367841906fa1b34184835519d633b46818cad06d21bea1aac38303ae01ec1fc80d123de126c299805d016a1c9c3d6877906aa186c692836386d2275a1aac1d71a86357c1b483d686131b341b1922724610bf636780ab083201bc1be87eb1a6a35ac67e805f07f2034442082ab99fa075c03d86cd0fd202d455b8a3d0e42060c3db874b03f906162c5864d09e504e602f826a80df02ac345867f00de04e469a8d53030a078c1c78309198506166a9822900be35ac67e83f901a2483a09cc06f0182191c32580ab0d1619fc366818503c6079c1c782ab077604e40b586c3041608341c1855f06da37144e8906113910aae0f381e30bc20df46928d591966017c2af836906aa0f6c137418580de0304323864d0c96178405c80ab06fa075c03d868b0cfe1b3c3668419054607c41c78383030a0bf41dd83d907f60aac675919919620fe4909805d14721dc424d910485570eec0eb807b00be08a4051875d0eb21e843da87290eca0ac4155849b056602d48cb80d1034648d465643fb86fa075c6938cb5246e017c8c180a287b301043668c33187630ac61283f906d2271217ec1f105f9061636780ab08321a2c33f806f0182192c15181f1071e0e0c2f0837d03ae01ec36986d10d9a0b340e282fd07760f641fd8ceb030a31aa1fdc05f014608a402f875d0eb21e843da87290eca0ac4155849b056e464c05a43d98d1619fc1c786cd1a4e33bc91b83fb18e50bf61be8d471a4a33b4659805f07f203441b48968854f1b441668041186e217c61d42a38d9e02ac20c82a7054634ec2af879080df02ac03782fd0082312c0b48d8085fb354c1dd8d6b0d9e106467e83f90d9a28f2037c0ab0fd6420439a887907b215fc386887907760384840837d03ae01ec36886cd0abe34ec02f806f0f721c8c3ba85fd016a1a2417e886b1b0d1a2684081d707ae05441b645fd82d642046e286d30cf21b34344849b091e296c266815d1b4a149c653850f14c901be03d87430ec61dac037457fa10202ac0208139210a054c2bf43d9877602ac1be81d700f61b4436682cd07b217f415b80cb11de1f3447a855f093634ec05a82290ecd0f6602086cd210a0f6460e4879a102010461d87331ae11cd684080410e6a30da3f5c0ab06fa075c03d86cf0d9a106443c8d251a4e33ac1dd83f901a21fac51c8a370936157c05a8d3b0e4216143db858b0e96080a43cc589054521ae47c82930595217e02086cd1856061460e48478e4e02d2151c05f0d9e02ac20c837d03ae01ec36682a70f0e0a8c1dd88470f22157c67f83f901a228e424d80b50e461ee43a1876300de0ad468e82931b0d1e4636784190d1619fc3c848478d1619fc6b8855f0f2315fc3c883828547020436784191a8e33b415191288f23055c1c747878da61b4436682cd038a1e1c1dd8791108e157c67f81851905211e3668a3711de0fe415b8c648f231b346778c731ae2069c2af886e8f0f351c6378ced1ab2069c1fc855f10f90a9e02086cd186e30ec615908507760a9a3b5c2b3232e44ac0d18ca701d2062239acd590e67157c386c1690afd17f636882cd0d9a31cc641855f11de2b04149857f8d1619fc3678387082a0e0a055c0ab197a45ca20ec61b24610fee0d3885e86130da43669184840f01048428531186d02ae0558041031902ae055887907f60eec6a940ab90f219fc34580ab071e107433f86870bfa1b3418482071a66349469f83bb0c361cd220ec67f0d0e17f43668d43199636ec1b48dd10bce48bc4e640ab8cfe02ac43c868b0d9e078c0f8857f052a0e1c20b80730705081e1b4820708390c2636683090df70eec476463b8bca303a2bfc67f0d0e17f40208c3318b631248428a908abb466c044436d8abe0db41b48d3a831b0634620441d8d9a0da46608ccb0a6615721b3cd2519660da4184c6870cfe35442fe857f144d063614a8d788273)) (q (ReplayFast.packedGroup 6 0x177a294c6970bb5149e34b85dc8a4b1a6429445218d321492252c6990a41128e34c852686b31a6c1ac435f8d360d7a1abc69b06ad126634a86c489231a54364441d8d2a1b1a1e2c6cd078901ce246807287f71ab436143d98d36426a1ebc04118a50ee60208c4e871f01046254383808231221bec04118750db60208c2486cf010461043558082315a17ec2f301850aae3b082ac854718b4370406ba44601aa135c07b01d206940c44209819e1c0a103c2d901a20fe41824201985e1d8a05ac1d700be0da490e40ab8b3a425a039c0390d1619fc03991030c7101ce05a8bdb016a067401c82eb0d9a02ac03940b5807202ac8ff8cd7007202ac17586cd07da1a1c33f82010642191c05a420180720bac366807387ea07cc8ff8072815700e433f868b01560e2c0f790e305d634220c0c77b0f2902d62fa820105fa2f72055d1b3007101163db8740807300e40228d80814743f415290dc808b011401c8d7880df0b5c06590fd056e32a2022c04500de078489681b5228601fc0be868b0cfe440c01c8389033a1b3c051841506da0e0c24d84970156124465b805d03b602d41438ac11a1e327463b803d0196157205ac0a300723582055c06f02fa1a2c33f910300720e240ce86cf014610541c1849b008a0db436681e103420394896914300fe19e4055820706fa42040b581810d8e085465b813b0e761eb439380b50412032c63b42099ae235bc2968a0b141d011601c8d7900de028c01c818d00fe05f4345867f22060e240ce86cf082a0e0c24d8045050e124410484911ac233cc0ed805d01a20fe488c90ee841301fc881914507710116037868b0cfe440c01c83890d9e028c20a818d06aa0114060868b0cfe01bc88180390712470c1554045a20605f40ce82a3008a1b4c33c868b0d0e1b44366912d0342009407a81c906b2025c87882628073028c0379103008208246258d931ad6330c146829306fa017469a8d1906d20894134875d0f421c7413581e1228644b464081a300f2032c15d8039010909ae03780a304120104625828d1a6a0a4c68c82251b260df48818cc300ba0da413487550f6e1da4345867f071e35ac0be819d0d9e1b3420c8cfd01a20fe44e28305054a354a104c367051a0a4c0b49103015601fc0be835523f634b467a8d631b3234440e782d701a2089413590d9018207b46cb820908e217842f2864b0c3109ae11282d700fe05f40ce80e501ea327c01e83d708e209ac24c83da87af179c6c843558d9e106488180ab0d1619fc1c7836700fe05f40ce837d0706126c24e84970772076c1ec80b907ae33bc6758ce906d243ac8a9875d0f421ca438080b501961e0c073835487af076c1be910301560fec8ea83d701a20fe405a90ef0e420acc3db91970e96068c0fe43fb87f610741fc8ac121dd10766398d0d1a8e0ae401c855c87b3440c055837d07721b340d080e501ea0f646758ce9191e0da4112803d04d20f6e00a92050eb90f6636681a101ea44b40d181db06fa440c05583d701a20fe489743d78156349c64c8d0d246e089488f83628773440c6568cb5195e074406883f921de0ad4659436780821b3c6208c3b06da0b6420c836686db01fc0f0912d036a068c8a19103008230ec6128b55183a308416c805d03b600dc1b680850e2e1ee439180b509b24204629436d80820adc61b436780fe440c0208c3b158e3094615805d03b60fe41b38c2101ce0db40f68c5309b202d439087250f6e1ed43a58739040604ec09e83610aea0e0a1b6c0412206309402e807f225a068c0fe87510f5a1c9c05a84d90b12314a1b3c041186e30ec36891d5183a0b3415b88fe86c7039c09d40a38082028c144828b187d0d5601e80148613009c00c845a840f081c65b418d808230fa051c04101460632151c2a30705028e03791030d1619fc1c780a3052a32f4155c17d033a440c1b382a7a2c23632022c0450da61b3490142a3892e32dc4fe820786d234aa055c05d00be32c2051c17d033a01046258cbd18b6186c61b406f808201bc0518c27051a335a051c06f008202ac051806f0da20a8c1538207051a0a1c1658d8121020eec3668d611b0e157c47782b51a1d081e0519081040d0a9e0378041186e0a346a442a380de0a2c0208289187d028e051806f008202ae620828d1af1028e36780ab08321b340518d6b19fa354c1fc8daa814701bc05586cf08320a8c153835506c6037436882870596465c14680a30d0e19fc2f9868b0d9a46441c4858906120aac9288d03056a23aa1b1c3bb050e0ee436882cd0d9a35dc6818ac111d50d560eb86cf083212448a086d11a8e357c67684db01a20fe414386671aba193c3fa9248854f01bc05586cf08320a8c0eb849122821b4417886470c961934153835507760d8c13e828d050e0e0c16583d907b60f5c1b683fb19de032c63243fb81a2032463943db89ae126c43d43d980c235fa1ebc0dd013a138c2c0436d816a1c843db871506da33bc6868c73034e00e415c808486db2b0487643638da61b4436680450086463c0248c8d09aa21bc43a849710d90d566a38ced09463544068806121d10a9e17886470c9a192c06e81d70d9e1064248914100ce1e1c04080c303ea09f41c1855f0e5633fc6d9923907f203440309151056645f2151c0410d9a30dc61d8c2b054e0eec1fc8a39146e312424b8a3518ae) (q (ReplayFast.packedGroup 6 0x33fe335851299fb0e54863450d8cde14342e84cfb8b7e14ca67bc60319eb16d42e64ac78aba14cc02a8ac699e70ce4090835c99df18dc2dc861e99db18c404b82cc99d7013c0504ce99c663e8c673c47b1f4933967cd8fa70c363eba671c6ad19993386128835e99bf1b9c2aa841c99b73f4c76d82b71fd133662ab8c3e99af090415e4cd58d4e16e433a4cd38d5a1262668c3af199b1b9c24c4ccb8aae1072664c21d02e9331e10e841a998b087420b4cc3887e1442660c6270dc132f624b9062996f3bec77b81a71d3932d635186ba99670ca41a6449384824602247c48f09261bfa658c5b70b9d32ae2a48a3c877f0cc41df4ca9995632a477e81a91d7d32ae6558f52995f1a6c37043bf83060efa656c4f90a2532ae77c81ab1d6932a60d281a71d3d14de334866f0a6d329e15283bc9947038c2784c9f80be089431c4c9989b6108c2f48474992f01fc26c8702992b032c0688dd8991f049c1af40df81be32360f280c299173b6c01b8f0c9643183c3058b209633181430486011631203627c8562900f16dc2e847f9900e1fe421e880c900f10fc21c880686f30bfc1fe437186e219b41bc4c898e8e1c6c04347b585123cc23d8c0c7005e1ec42d084ed03461ed23b4c03f0ed11cbe242850f0e5e01b2643c0e701de3a42397c72f0221320e31d870a94df01745374c8183aa0624919813c98ff0adc114921698f701540154c798b8a1ac4349420185aa0c14100921698ef137c2f1846e98e7344c1834c6f83d203ec0a44c6b810612ea634c3cd07890b161628c6581ae0272631c3df18c30cec1e24c5b8ae2025c0e44c578f52106a629c5570bb5307610e85671839313e27b853b0a25312e2da85ce9893155c2b585b0988b0c5420d4c4187560d6261fc3b10bad30ee1d68c3782460d62619c25106ad30be09583a706b130ae2b386e0984f03d40cc4c2588621442610c68d0a6530762d8841b0f52105a5aac4f70a7a144a581c6e30dc1117633885d088ab115400e845c959f036404e4ac7884a115a560d0b10d02157255ac68f0a4d2a5637583210ccd2a462a486bc9513095c1af4a7f8dd21b8253dc68d0aba14cc02a842708ad29de199835a94d711342934a658432105a52dc5c30055292e3758321083528f62898a398cd61af251bc6690b9928d609784a2941f170c2e0802a93a70ebc20949d18d421af24e7c5390d792736098835c939714e44e4c1250a45271617f82be92d310c425c43c186560f0247fc3a506bd06be0fd81ae91f716dc31248f989f2159247ac05f0f1644d4885800ba2f2002c09c48ef80fe136c38148ed809e026a3d8c0e10f6123ae6678714910b06ac042487d806a033c243806c90f715ac0e4487988de061c03648758086026a437c0bb0c8d1e7e042879f03fd21b684c805102460d14435c693213200ac2e0826290bf0fe40e8806a9083076c1b4813a8ecb0ad41138764816b0da405a911d04d11fd626984568ecf0b143b347eb86660d5a3f4c4cd08ad1f3690f80868f73333c89847b78cc20c923dac4b1010d1ece33286630dc11e3e063878e8f63168411047af86c20fca3d6c33b07951ea617581f31a110bf60f982fc8f4f107c23647a581e605223d1c1ef00ca0bf23d0c1ff010e1e7e8d8874c8f37134c22d4797802611b23cac7050e311e4645681fe8ea71eac382915d0ea601b23c7c02f19711e1e09e909d0d111e0e38482088efb00a422c477b86620efa3bcc2d70bca193c85281388eeb04f4667872c8ee314d40a0476b8e0644c23b4c50f02211d9e268809c8ecb0b548de82ac87d703bc0e687190e2a1c6c8ae80450d8e04ec0c481fd06c20edc1fb83ea8ec702143b0c7190ebb1eac65c475981b202623aacc6119710aae03e82b5044e0aaa3a9c1110a7a04f23a8d0f719711d0e2b4822089a710a42138692858f013416384d301391d0617983f28e770ca41a547398dc6423a1c6c0e109d90e161c2868507191cd687f846e8147017c05142ab85aa0aaa037c07900dd11c602f84708e67017c67d473181924682395c07f159d1ca603091868e4f0b64909472589b245c2391c07924410d8e0e783628447073c1114721839e23ea1b2c07906c91c5e16e915a8e1b0104842407180b601c2036c05b00d9062603d818884d3017c134408980f20222156c07d0559062e03d818a831f01ec0c7446f80c211ba042c0790109128603f84a088db0184236447580c211d2239c06108e509b602f826c84e3017c138426f80be09ba0a0c05d028104f602e813c827f017409f413b80ba04ea24fc07f093d021e03c8086856301f415846798f6a19e2382c7b50e611aae3db86aa8b7b1edc2de47038f6e48fa31cc7b70c711c063db878e8a031dec28046fd8ef61ec237dc77b0f511be63bd87a28deb1e843d746f18f421e9a365c7ad0f3d1b263d6879a8d8f1eb43a8463b8f7218ea362c7b90ef91b0e3dc87528d571ecc35545bd8f4a16f2280c7970a01005638280148d131bf400a46798df2005231dc6f5002918e6378801480d7033402d806a8c33017c67b45fd81de017489e45df8ade42ea135c1cd04d517768e886f68bb71a5436545d98d2a424a2ebc6952129167606e84f28aff0384846455d8d2e17621adc69b06b50d7634d835c8503019c14043c78d9a0f1a291c6990a45052603281488a671a5c2eb45318d2e) (ReplayFast.packedGroup 6 0xb5c3818a6f0e12341240fc81f016e13b4033806500b2363c24088171fe63f0c7a584bd099a033c16b81dd20b234fc7784d8f903e02dc276806700ca01647f78f451f7620c406781dd05ae12f4266904b1dd634fe64b802f10431c2465c481f891211fc40f881d0b1a3c6c0af8f88903f15042a283b5106520566cb85af80c616bc6de840f0a3e207c410815f102a01940318d8e904302dc276806700ca018c02c8e4d1cf6383471d84dd03ba3a2423c85e71ce212f42668e831bce1c940658d3e903f147c03188211cf60194706853500ce38ec62683b91d1211e42f38e71103e35fc2fb86e10cba1b9470748218a3e36846bf8dd71b42367c03280630706382c73f86e10a5a1b9437488209c2711f42418e6c9b7b018c709440f80c6103c6de8e139bf237f423e8e009b7b103c6de848108fe3c7a6decf1709123c6a6c7ce0b1c4614b42c6881c902b018c295847d103a163471445af9caa396423e8e5c881f202c05b806500c6103c6cb8e551cb230f423b87b31ca613cc6bf908902f1103e28f8815081e1b5440580bf016e1ecc27984ef051e0c9437285af09620acc6de8e0f102e120423f84cd1f163e646c78ef09c1f147c03280631bae383474485351041375e28f852b104936f605b84ef00ca018c6de8e7b1c1639fc2968821904218444114dbd896220c42668dbd09123e547c38d8f1dd536f67c48f971dda363e06680330de6487c0444831906240ec244903c906312144184815902a367c6de8d5d902e36bc2428d9c902f11ec240847f2089205640585730dc2057c2d88d588b3f14d440e451f9aba205440b8d8f1bae11ec23f859f0a3e16648214dff845211c22cfc815102e363c2cf8dd69be309041a8459f88f611fc6ff859f1be137fe6cf8da29be311fc240847b00821b846bf90449baf205440b8d8f1be2167c02085991bfe36bc82884871bae40ea45fc2dd117d37fe6c78489090a205440b8df10b32167c020903d1b6a375e3708d7f816e132c6bf84ee9033151429e88188b3f375c2cf8df1a09e12248294dd7890211fc2cf905a9ba3076c383451f8046005c28f8dcd8ad2115a6e5ce7f08ee39d26e4c017159e371631586e09b8739ec6e0ce7108f23a226d0c0631b4239b42418e7e9b43018c6d04dbd80c636966268c4708ee310a6d0c47708fa39d26c7c8171b1e02f42c44d9f8046005c34c869708b5363e0318e871cfa11f47454d5f8046005c264851f08ad205e40a8d5d00c6357c2cd81671cb5202e0338063004612bc039c073071d1fe63fc880b0876205a6afc8151abe11ec243859b20a5357e40a8d5d0b36357a6c3c023002e116c31684569abf357c0b3900c9abf12042d285a91abe14748234d5fa08e0104011801708b6115c34b82a2902b357440a8d5f1b0e21140318d8f02ce365672e84791ca5361e42281671b29357e40a8d5f090236926afcd87017a20742c38d5e9063121c82848159b3e3574418881502ce364a6cfcd5d1062018c0b38e54906302f46de8d9e902b361c4228833106220542a585591b4120c66c38d5d108a20cc6db851d089a20c43078dbd20a136fe336834c9b7b361c4228dbd106536de05b84ec9abb35746db4dbd8a8a20726dbc0631bf23c6405e8f1b0912214478b4d5d9b6e120423f8f1f1e42166c6ae4dbb834e1d82116c22d045619d26dbc0631bfe01946f68df51b0e36dc6f8816d1bfa14bc2d0881c9b6f018c6ff806503ee05cc2cd80631aba37fa6d9c5e71072210a6c3c58b108a361c2c74db19d1a11e473b4dad8b7e157241cc6090c1e20e26d5c69b20f51cc603d87309b5323bc3844da588fe357482d4da1817a367e2c3904e9b370ea409a45fb8dd634622fbc5fb0d0217da6ccc02f21bd365e6cb848908fe403a6cbd00b090240626cac5590a3a364e6c9848708f6403a6c9d0030902401a6c8c7b30539363e28e85588ec300bc3b080868f2b06ac3ca4d8d9b1a3d5c0d48ec29b1b06ac0d28eb8901f1a5c370862d0c4e203a6c3c54d0a82208a6c2c2251a75360642285589aff008c00b86290c4e11626bcc423093d35de05e801f20f6066a3eec4f90a211f3e3e787dd048220f26b8cd711bb206a47094d71835606946eb4d6f8482174a3cac0870f2a04426b5cc8300d921e6009800310f135a61948cd49acb189c299439d8d5e0e746664d638c5e1b826a5c6af072e352a6b0cd610a76151c3ff4d61900a14f440e4d5f80ca018c7438e0f0a5e39f2422c3b5108a35740328067202e403479d8fab0a5e1244356881f0bce40726aec0bd0b0d356605b84f30c5213b26a9cd531f8e3ef42f18fc89aa7354c82985e520a9354e2f385e920b921161da8d59017a161c29c900d108a20242338d529ab302fc03386ad093217ec37186469aa7163c40e4d51865213dc1b547df87f20da43ef4d4d8c5e097455acab506ad352e033806506660e2a6a3c0671a8716fc2fc4d3f85ae23d269dc2d708e11ca639481389a6f107c23b846c9a6b0894699c2e5027134be05d864a898b1314696c425094d349e2af818e8283075407781408e2f10b434946fd85ba09c2180c5e900fe186c114847102721c5c3af83010dfa18f2692c42d0951348e1cd84169a430194031821d02e534760c185629a331b343704d178d3e1ae2689c6ed0dc1344628184589a1f1abc1d0841c9a1b10f4681c5b70b99)))) (q (q (ReplayFast.packedGroup 6 0xe0c0d585a30f2a1c6438d850922ba1d4c36382231f7607fc2ac88450d8215d437085710f8d146e81f848720ad1046163815f019a00c428d84108fd316946af451b8eba1d3a208c58b058e03340ff80bd0346007c0af82c70822066c6c64411834a068c05e80b7003e005c04d8569099a066c031838319ba3d946af84851ecd0b1e031838302be01946238e551c16039c28d82c71cf6104471181cf027a45743a787e90b4a204c064880e902716942c5806300ca382c0e78c47070607fc0d5880f9abe378a3f4c06300ca382c0af8e550a36104471181cf01ce04f439b80631c4602dc27687e9006e00fc6f184cd1cd91fa625891b100c6019470580e700ce38dc02c85a31bc6133473684c30fd239e22d1c1ab0b451fa62108e410eeb01f4114863a8b470324043441180c60b1c0b68e7a858f018c05e80b70046005c16385090a8e143c2a58e6d08ae168c40784110ad208841d988328823361c0318c4707061b8420890910dca208a2d1c2c70a12008c00b80630a1e39b422b85710b461dd408381c88eeb08546b045a38046005c3f442c780c6019429c8107017a007c3ba8de3058e38540cd84c5836e05ca163c06300ca382c08387751bc614e40738c47070602dc00b81d5027a1cdc89c82c701360264318880f0f8a133c409881b0a4a060c2628e791a4e1b8473e85a3212d203e03180650a724342163c06300ca382c07381d5027a1cdc1f791390eea378c29c8107034604440c5803f007a39b471784c51cf2157c73e8173016e0b1c0318c47070602f40df86e10b46160a3bac06300ca382c073883b1c2a07543ba880e907700dc03180651c16039c05e801f0336068c088872d0e0a333c38c813d014a02146cd8e40901f00dc0d481108fbf008c00b85671b991e860d587a08a37146c2c5806300ca382c623838302be041c01180170fbe388c0e78dbd0b4a16a42a98557101e138c22b8dc91cda378c01f81ab019207fc3a684a9236239e42598086901f018c73f8383016e13bc258883d0c1e1844407883a907b018c73f8c470706212430682a3107936f63ef8d3b80c601940b94843806e1fde06487948fbf018c0328e0b0b4216ac73e852d1cf5146e6ac80b709e613b4031815f1caa0194705851b1cf605b471180671c6e041c73f83b50ab215b41cf83af0fee1f7c74085e5108634ec41c4dbb8d1a128a3efc0631caa0194705851b1cf605b471180b709e60e7c1d780671c6e02f43308e490e821f7c73147f7817e02f403380630bee19841f98e491cc60fe43fb4da18ada34ee226870d9842128a28dc52d0a821514422883286cf179c16b80d111ea11d400680131a75057e28d836700c6057c6ca8e5482bf146c0af80630e1a059c6fc4d5f8b52357c3704d9b856e0ae4724828f1c5d357e36b80b709a237242774c9983ee018c02c8c9901e232540648ddc99330b5c64c4d3f89ba02fc031878d08ea17842f486491d191e4605b84ef0c4e1fe2386c3670a361e440af45738ae602f403280630046007c1b684af21b214d4386881a99330b7471f482b80ca018c40fce0908f238423c8c79100c611e40b38df68f23018c0b38e008e430da439047258f2232e228dc725090e146c415881f1e3520ae1b38d92903316ac6ac472586ce146c801815f02ce3c4228fc62719f5146e1b38d9302be0d9c23d848102ce3c521b3c15f06ce0dbe011801708ae02dc2a984ec86cf0dbc0af81671b3e057c03183670a3615a440c451b80c6146c28f80650e4a14d46f684811de91c9628f851b06de057c39284810e4a137405b806700ca01647818ef5097a133427981dd1e3a3aac03f882b19323c8c3308d051e0d20ae063807f00ce3c0c02c913522f20b74782472580c612c426e80bd00ce019402c801f1bda37cc26484bd099a37ec2118e010bce1c943c28c93093e157c6f7819b105305b40e4481f82ce057a40ec2a520c9146e0af851b0b4a018c1c18d9f103335fc207451b906e057c28f836f016e13b428d8555089a14e440c88291056183c35f48198aea209228dc3b50ab10dbe6cf815f016e019c031818d06de35fc28d85af9b2213ca28dc063031a103e2d486e086df057c01180170a36132422b415f816e008c00b836f02be103c2d784c908ae159c27645af80c616bc72a8485200516be23f84771ca5103e0af836f00c63c2c72c900b1abe11ec802415f86de008c00f801702be15a42b5856708ae16bc6cd840e8b5f007c00b85af026a0eb440c88130a96208a2d7c0630b5e37e42428f108b5f11fc23b8df682bf0dbc05b806500c613b4264856d0ae2057c20785af02e60ecc848440f80c637f478b847b1e25057e1b786d30dbe02dc27686d90dba35dc26785710ada1324258851f00ca018c00f801702be04d41d683a70b5e103c40e85351c1a11ec7a0481d903a1f143f987bf83f6165a2d7cd611032204a207c0631cf63e1c7758f67019a36ea1b7c0650b5e0dbc240847f1e96147c20785af06de120423f881f0f7e3fca40fc0671f850dbe2d7806706de3eec2448fbe86df16bc032836f102b3d142448f4886df103c2d7836f0e7b3fbc2448ff086df0b5c2d780cf0a3e07742078815103e1cf4383836106de34fc244852d076a1aec4114d3f808236bc8148d3f0dc2363e6bf88309a7f02fc05e86ed07e51efe26e805903ba14d43df8d05819e) (q (ReplayFast.packedGroup 6 0x19962408f7a8b3f120410482d70e22453c1838ec708c3120415b8f768447002c163848108f60ee4208816d1f09002e163848108f6057c1dc80b70016169427684b10992133c33c400b858e120423d815f00820ee405b805908c2002c2cf8d5909e6088c2ca86c10cca369c37046c18b2a3fb233cc0cd1dce06ac3b04223819a00c43a880b709da12c402c848101ce02f4206822308be118c13385871de5167e0e780cd0062039c01180170b16166c2a986c10cf2115c25887a10b3e10347794679839e039c33c915d0e9e07fc0d58ee68d83033402085950ea219e620690468b2b367c39e4461819a0b1c240847b02be00c402083b901ce019c230859b0aa616542cf840d1a721cf47db459f819a1d422cac3b90b36162c0e7815f01ce0b1c03385951d963edc0d587b9081916561dc859b02be0b1c0338023002e115c25880e71d9e3f1c2d188eb0819118606680310a72039c05b806709da12c42308595097a3b3c7e0849f8b461e5426b84230e2a1c043ee849e8b2b019c7dc4461816e13b403384cd1f71002e0e780cd01ce082416b87090f56333c89f822308ce118c005440780f2089420386f308be320a203c22500f2031c3798709199e44fc64f813d08c202bc09c43b982be018c083806502e616542d082c7077211fc24084110b3e1afc203459f858e120423f905a8b2b0b1c20886790b2a101e29a84068b2b0b1c33c859f077211fc0af810700ca018c0b981f70b29167e419859f108919e616383b908fe120435f43b987720b1c2978824880f0ed441143b982be041c032806302e6018c62680671c760ee420882c702be02dc33c84ed1ab213cc36086eb080e3994370836907360e9c109856d0fc61f0c08687d48d83018c16380bd016e057c33c822109da1b046f381a3096207dc37c85871d0d1be60af803701ce0b1c29a840d0fe61cdc8d880870196100a360c063189a0ee439e8dc08cf3039c05e80b700c6007c00b858b0b423a1c0ee84dd0a6a103439f82150df21f142bd819b1c2e06a42af8de71d06130c04d441180c61b041638d9500c61b040338c3d031a02dc3aa84c9082216ba133c03700f2039c0e785a301921c6438a915d0cf21c0c133813a882310440af810700ca018c3a9475582be041c05b806500c613b420887538b5605da39ecd7f016e133427684ef0dd21f7c37046c1858e02dc24086c1018e03346c98d971db63e0426685ab09d91b060af803119720b1c240815f006202dc033806500b21c2c6c98d971f5a3cf420885ab01ce13b425e901508461dd47e9440d83ba0fae29a813c858f0b1c2068d930d820b1c0af840d1afa0fac01880bd016e007c6bf85ab09da13cc25884c9099a3b5c0638cb90e1646c404381a3035242447ad86eb1a320662360c2c71b2e10361f582c702be10343c1873d0f061d546cf83eb02be0b1c3608063070602dc3a98d8f211213b2360c7c701ce033c05e80b700ce0164407907f0d8212247df904d05ae0824384870b199e46c4420902b080e1ec43e490528d83033c05e80b700ce01647dd86c120960b5c10484070e121c2c8d887b10f92413a407ceed09123baa3e4c1dd192d1f1e03288148f0705b41f5475d83ba04ea3aac3eb058e05b441846c1819e019c0328f451f7640a416b8dd0881b1d54360840c8eab20646c7440d820e02dc0118017081a05b441884ed08ae11642d385230d1a1d0e147855c881b10343a18063070602dc84487b309e51d0e05e80b70ae21d0a3a9c4cd10611b066cf8db50867121c6ce43eb858e057c1f58f7d0d823de421987531f1233e40318383016e12247c387e909d91d4e3a98f888867019479380e700ce3dbc01880590046005c7618079018e1d543ae8719010e12c41478f690de60894385863b07de10cc0888f830a12115a3aecec3018e1d723aacec30062068c6c6801f017a06641db8f730eaa0ae41478f688eab019c7b7822905ba031c3aa92168d83057c1f580671ede0b1c05e801f04120b5c38490e10d82068c3c18ec31b1a06647b983b718fd1e0e0af82c707d61b040d180651e4e039c0338f6f04121c2466788410e22453c16b80cf016e005c04c82b307fe0c123a9c487099a3e0a360c0651e4e039c0338f6f04121c2c1f791b1019e00c408885090d823e0c2438f888d83008c00b8457096213340438ec28823057c083806500c605c21f5c3eb039e01940e98f47058e057c03181070822146e2cd8172882301940668031016e13b42588f49090e3cfc65c84cd0e163abc8d885a287d70b1c0af80cd006202f405b801f082213b46ac84f309621b0428d87530f0615c4264819b1b1a0fac24387c70e32168c77647c7819a1d76018875c87d702fc05e80651dc63cfc7b285a301ce0fac38c902322ba21023c1c4b1019a00c4031838300b21b843d9865d0f06121c65c87090e1646c42d18ed31dde3b8c16b84bd11de3ba23c1c0311dda3fc42d1921f04111d4e08380650d2e1b746cf8cbf1b3a31f40e480e703561e5421e87c88a3702dc2798d5909da133426184cf0a361a6434a8d9d090a15646d7451b819a00c4031838300b21b843d9865d0a360b943a98487207236a465c475385ca033402c904d1fe223bc3c146c1816e13b4163815f00ce3e943608ecd099a3ed42438fbe8d8301940338f2d01ce34c405b84ed09623564066803100c6) (ReplayFast.packedGroup 6 0x152429d8afa8f9f043428b47cb8a72145a3e4c1e104411f1e18b82d08f8b144c3e1c67306991f0683789668f7b151c2a4897e8f7713dc66a430185aa0c023cfc0c90f3d01be02f806e8447180411140178192005a3d8c0cd03fd02d617180b48f5f205c41847a5842a31223d0c6011641037e17580de8f2b03bc6404791806e2212393c0d10e4d1c8e01787228b0b07b42c2478383da066a2d1c0370b451dd61d98cde8ecf17fc625474183e61d022b9c3a515110f5e06c876686c701741b14365818e0d921c1c0bd00c60e0c2b9858907ad1d8e19a83c4820707b40814761824633f23aac04d04c51d4e2f486628ea3007425446258b72189239ec21d0b611ca635086b88e4b041c1a846fd876a423a37cc6ad0def0ed424c46c18d5a334233cc68f0bf119963d2817a8cc721e4394459f84521bf22cac0510269160e21f8806893f159c29144638c1a181c3088bf688bf2c9431b8b2a882325e4571810d1111103e2ff860d0c162c8a1edcb1b16322c521c7c02f071d040e08181a08773034c43a43ad8b8e00aa1c7c0c70ec50dbe1d6849886db15ac3748dc4858f07bc1f94267845e0a02111c69f0d75057e1948674811317a4699400b80ca0b1c005808902be11fc2408f4a82bf01940318e0d08fa3842044c06500c6002c20882c70112057c0b68e0282bf1204032816d1e510226044800b058e057c08381f7044611ec24082671b6e0e3c1b783b900ca018c1b680b700ce356427986e10cba3ac47978f4f0bee06ac2f487ca877301942648f42871f11ec240806500c60db42ca8f428447022405b84ed02be002c0328063044637540d581f701120b1c08380b706de3564279838f0992207a1c7c06300ca019c7028c2306da1b8432e8e110bee179c3e5436f8ae20722111c00b058e018c032836d0b2a207a044c00b058e057c111808884cf01946cf8cba844712042cd85ab00ca088c13381d31e99099e0328f28844712042d580651e52120423d806504463d0c032806306da16547584223819a00c42c581ab0e490226032806300160db41638c23041235fc41540598ada128a020c1b70135005e01b87a080170b1c0af84110772002c044838f07b605b40208023002e116c2a9855500b2088c07380bd00c616546f28dd900fe135c2078ddd05ae0d9c29a85831bd1088e03380630b2a376a02cc01700461164258845b0a12039c0338063006e01643fb8e1880b3020400b802308b212c405e80b700c601641338e2509e6108c1b7845f1c3a325411181dd0b0e389a22fc06700c6198471485f71b650dbe16b82e51c3a1984715404188be0f6c6cf843102da0dbc25884c9089a010401b853901ce019c03184631c3238e4064849e88c70204031805904ce38747128c9505ae108c11181dd1c4e166c6c0422380b2099c01b807901ce018c11187751c35099e01b807901ce073c06482670b45117e1ed816d01ce02f403380630b2a37946ec8ddb00fe135c2078ddd05ae0d9c29a88511bd1103e1b784c91b3e01063d98040871f02241c783b884cf1c648d8915d044604f4059845f04cd0e3e25e836e8113022401184ae841316942074089858e0ee4005838f011210440b6815f01ce019c03180590412118c26b859f1c6a38847238e6105ae073c0688a548b3f018c23c8e2908f2018c727847900ce018c71e80d1039e039c031805905ae45541b48e6888c7018c2314209858e0ee4005838f011210440b6815f01ce019c03180590412389471c8e6f1c96073c20f803f01a20b5c11187751c850d9e0e780d114dd0826163841107b60ee4005838f011205b40af80b700c608241b384ed1ab2135436c86dd0ae215b46bb8d710b3e211429a87c48b3f15641dc436787b60e3c0b680630b4a166c2d4855306ce073c0ee8e2686cf167c370842309ae018c1b384b109c6198c23c8e2900ce018c71e842309ae018c02c8267193237a429a8d3e8cc7019c03180591c6a38841338de086cf019c03187911c6a38847238e731cea14d41b3459f80c61b6c34b8c4309aa1fe2104c4d701ce019c03182090b361fa46288c29186230e40ee853501a20b5c537420989ae02dc03184ed1ab2133c1048663039e19942cf80d11c9d199603380631c9e0b5c71e466380c638a22cfc4d7017a018c53785350b063a2a104c0bf017a019c0318479041238d47108e470dc2179c0e780d105ae10243d78732880f1a542ac43db817e02f437b8038871f018c011807f07b612bc1c743db87b601fc03184070986118e73784791d09101e05b806309da1eec2a987e90f7a10e462143db80f2018c6f084791bd5088e39b922908c604f2044c00b07721044163815f00c6082402086611b62019c2fb8663076a018c073806700b20c6414783a90a62022471e8e751c6217a420f803f044a1f041ed8d348113018c23c88390f9e38b2020c0b709de13cc04485a50b5218c4020420998aa11e46214089817e02dc1d783248083202c370400b877210440b682c7008211ec240800b011216547c2408980160b1c24083b9082205b40338f7100160b1c0af8031077210440738089090205b402c8ec7018e101c1478f6a8113002c1dc841102da0b1c0af82230112031c0678eba81130dbc258816d01ce02dc33282090e12333c20680890b3e3b1432684618b3613ca044c2090e1646c401884610111))) (q (ReplayFast.packedGroup 6 0x7cc1e44eeb8d2e18b47084b0396062f7264cc4ab0c5a3262774c62d089a33ea745c5551d1538d617f8e349dc7041c0fb81c29da7143c35f4ad995b22ffa767c2ff0c22195a766cacb129a0bfc5958c0b0c0e195a716c2ff1c593b2e11b85289d8f0bfc32a4ec58b7e14a2761c2bb06a13afe2ba8bc4984318b46104bfb97f6182c3088b1697f72fec3078b269d7714e47454eb9849641b275ac6a10d753ac62268eaf8c5a14ca50bcdf3142d3a2e09285249d13155461f4d198c563462743c5430a9a2bda741c241100d0d3e120834e9d0309044a94e7f8b8614ca73ed06f12a939ee8378a209cf31a845d54e77824a1c3273ac69f1cc139ce34f86a1178139866108e609ce314e435c4e6f879a0f22736c4a5094614e46dfc1071b7d390e2a28bac869f0d3c72185d09ccb10c46814e61939e1292727c5c31c9b092c2ae4dbf9b7e1af2725c69f16b1392621888069c8f41ac35f82410c1e243a721c431020e128a720c33b07ce0f12711ccb320de041c29c85229c371b8c37b4e198d2a1b3419d86af0d25385e3138b20844738241118b7b091a259c5c14e1585ee38526d4c4ff16d9324627c84f71751231e3138c988447088c31484aa8deb1bd43c5485d93fa35a45ac442d8b6e057c46f42238446217421686e30d2a231c70884aa95b310fc21e8ad890bb38241118c91193221545ff445d88ba0d2a42ac9bd129a305c6d48bea8447088c2168c9119321b8c34a86b50956384445e885d1c462152708c6cd20f5088e1118e0989c612aa6f4c05508b5088e64c82229a4f05f41e548fb9bae2f523a4c4390c7f151c3ee4223992210b42468d271bd2088c602895304821cec47c8e091461088e27c864d076e384488488fb1c2e0b84085856111f213840ec81890e921bd4111863e9c232f8c2a486bd0d4623e45108e0982fa1eb26f4cbcb17be2f3c49b8da98a92363e120906a9a4f26ac4e18e090676349a648cda9095512fe2ba8bbc885b326425f842d137a04345ff8df1129910b66d484ad085a2b1c6d484bf17b62ffc4de8b5d09f2043421f8514897f32646f484ab1b5212fc2468e111922138c6c74c91821a068c366848d221212bc0148027003a10ac09a82631c823864120880719220d3c77f843d064e0ca42f189ed18f22c9270cc10d1c32386a720ccb11a1a09044874e3b848232c26c7c48d1b1d384637486e317e22f7c707d063179137a625f810d0956385c64c8de8897f38ec2558e0f07ee12fc7084e3f8cee19ec2f94e0f891a32644da91091c7e138c707896c9c7f1b8c4e14d279a4e0f2a71dce3b1c0a260271ec6850d1e17ca71dcc99136938e6339834e9c6f151435e4e35880638d41604a5b8a6215742288a5a9c6b06ac1a84e3186421052717c543131938b60fd8402910f15244434e2b8d1e0f2a714c6b10715389e11b855c9c4b151c29d8afc95e314fc2a58af09c47090439d8807087a223c70188609c43090440a4e1d8dc6380a70dc10d196623a270cce03121a10f428b854709c624f270bc351069a19cc33685150b961aea6f4c4e31bd138560fb84029c2325b44e186950bf5257e837895e9c1f18d433382f7080607ec4d84e0d8c063432705c54b20dd05fe191817e9c1326c42a487c09c0b183c6864e038d5e38061d084989bfb09f48f64dfb84820d2a6fcc6a723a537de02680a09be7090439d4def8a1e201a6f6c43f11f612e415c85828e2f10ac38b4deb846e36b26f4c83d17c5379e19d83df078d379604184b69bc709042c14de1810612e2590cb2109513776026809a9bb70ca46e64dd986320b2a6ebc69f0d79371618c8dc4835f07ec1e583c502fa0f340d7840101020bdc1664dd5821a1f0a6e8c6a11565373611b834a8f871f0c28a4d339a662f8251ec10d1479372627b8cc29b8b094c1654dc1865236f627f86749b53130c6d44ba189ee2e826d9ca1520de2f7a6d8c33b07d20f124add06f12b5201600588049b530c641664d9f875e0a5a6cec39f052d366e08f802a9b2f1ae46cac6a10d462842591c1fb1645364e35790c29b1f2f8c5de9063179d3636305860d1651361e05c84f2946b15b42278a349b0315542914d7f8aa616c26bbc54d0a8a2eba6b8c54320dd35861098c5a9abf07ac1f84d59820e47da69fc5490d7d34e634a86e50dc134ce29d8bba9a4f05f447c4d178ce60d2a66fc31905a1337610280c2997f09f42fb4cbb8a6610b42574ba789ee2e9a64fc183078132662578b21885a2c8264ac53f0a962bda641c5490a7e2eba640c6051a2d31fe2a49070989310c42994c3983d203ec0cd4bf781c213ca591c5750b212c8621285329637182c35f4b199b7e1aea581d063178d06ce0fd81b295f713e40af4a898d5a17ca52ac5430a9a2b724b3d06316dd1f8e3f1853d133d23ae5ef8c1116622f242338575209d221634a8b028ccb19940bc48798c6e2e4243ac6a12199212635c88458d422692420c43d215920f60868caa907714fc4e848398a8e14ec57b4833821a32ca418c10d0a25202600588089057097c29348238fae00aa40fc66f0a21206e0f080c2903308dc1a84817821a0d3240ac10d06a11f5e00587d69027094c298480f8a8e152458d480b887a201a3fec53902e91fe600587fc8fef183468641ad83f606b23f9c54116d51fa627b815e8fc7151c29d89728fbf03d409a47d58a8e) (q (ReplayFast.packedGroup 6 0xc9c6e648f9817a02fc1f983c8846318b4777845104611a26111827f02fa1a243738eeb17d623e40be89668d1305f413f868917d6259c47c49a98dae38024b3cb4d1a8e2f2a47ccb71166a41d427f8b668d13088c366862d0ae222143448beb17de024c316817d157620dc49f8bcb05fe136c47c86550c36389c82f4963953233ea424c539218520d673c8e4a8b7725646b8898c845b3b8c1a64223845a088c4d4827f131e20ec4ce422384fe08b42dd8999044626244d784f91376212483c4795a0de258a2ddc22d04fe16ec4cd85490f2a0cec3e0479584fe088c1168eb9133516ee13f89911076267a116c223045a16ec5ef466d84ee17e22ddcc1717e236cc5b1422d845a16ec3ca85491472152428884310d7a19b434f8bd50b7e3bc23cac27f16f516ee13f8b7110762e7a116c22312ce08b42a485bb20de1e54515849720c628423cac54920de27f22ddc5bb067613e41e5817d243641d45e245bb86760f2c0be921b168508b65f58f0313e613e483a807b03460edc77e853f0f2a20d450d83290d460ddc1a5834d045a00f42dd4efda0de286a4f9c9f31dfa41ba781c33b17d613e477b8b4c9dff189c6d64efd8a7e2cf277ac6270a613afe1d7817a92cf3afc344827f172e125c4b34ef3a4362daa75fc27f16751a2613f8b828b7741e433a907503b216ec07486889a2f345c83a4957a0de255a75dc43918412c465ef8b630e922cc23a3cb1117e11a260c487470d113ae669388f91316125c4de4e4d8386071c06a809c9c5f243c30489489a8f13e483a4d3b8c222e6a610c6bd0cd61442588cb1317962aa42a587dc95c309642984aa9969a10e458944db8b8617047254301a026406c26d83009533112454c42319c5618b4299855d089208c47254a999a8e39342ae4a198a9a2df2049c5710c5a007404984511049201650c854713d5141e2838aa88bf717ec4bf89af0a8e26622fdc5fb0f7b1ef471745fb92ee152c4c845078a9a2a62204c9ff0a962782111c27f0446156477585710c5a1a5c28385fb15c210244024ae188a211241e28341016e13ca402c2131a76018c03281788fff1ffc3ea8a55184120061a083c48fff1ffc5788b108fff2d9c5c0854515c1141e400827f0446141c05e80bf100a0fcc3ff83c88a0f1144224862d0d2e1b341a08e4b004a170c28386930d66092c6d64e798496296a400c33b044634ec40283cb0fff05f400587ff24362002726c24b1c9534ee22884491c96170c3168e4c96232c4429e8bb28603405c80d8f3920163ea47f38fd1202607741804c2196da1504575470d8d461a7c513422384460236316808d0b8214ca046c5710c5a209404684f2844709fc2ac85710c5a088c26a80930a661a3c2e185c10796392c0dd81b71a7509fe73c90bf0e1a113473c827f13621f642b781250aaa177c2c981f7039246740698c2102f60e8c6374e798e1a114c225844d1cf20cd4098835d049e36dc7254e7984fe39e44d845df8ade04942ef919d038d39e64d187d90b1d268e73c854d0a82268a73cc97f1903150c4b948498aea268a411c5f90be609ec323470d9b7e1c323ecc9ab0aea2692386c1250ade208c38684a30d1a141428185250a7209fc2948e7913861a3434188490fb2351c2fc822f04b241b23eccc8104b21f62640cc811d1718444bd47d98fb23ae2411c27f0ade189c299868d0b861704251811f025e04c44114e7984c242d483e816d016e02740e44e6186820f1a725c341005632ee0ca83ca99331b5c2ae434186820d0c0154c21842207240698172904b12bc26a47d182221f440ff470d8ade18b461084a30e1a3bd426a470d8c5a32ea13fc70d0ade09fc218844d104a2d245838bab097615040408efd0b2d209664c8e4b089a10c4412857509fe150483c8ada9c972cac2a08bc4993310c475f8e0f104b39b42268b4284ff09fc64c882517be36fe2b78e8a904b15bc75d8dbf1d7e20947078b43092e2f245e38cef0d822f02412ce0f1686125c41286d717922acc4978bc705fe33bc32a8bc10c6a16fc35685290bea0a1424c4e0f8ade15d490d859102fa42f26dfc56f0d9a39d45b18c171b67125c7074c998c5a20962b78e7684ff3bfc4128431089a114c47d827f11f636cc5ee8c99160d36ce47d844d086239b45b08adb1933184435f48fb8a86153457e427f8ade1ad46df8c991c9620b447d827f1b65392e24b84b90102071c6f5c17d0d7a19ac2b24c998c4e392c6f5906a904b3bfc4128f03193239e435e4c999e0627445a184970ade165c25b81f7010236fc0e448258c5a32642b784d5104a1a847304825904a024c3168ef29e0715bc75d4e4b9c961af277fcbdb1d0e3afe75f858e9dfb07dc09281c89df71ac413e85bf0be93be629c85248e1b2fac5e5870d086211345a68e6d892e12d2386cbeb179632642b786cd1cda2fc45da84ff1cea2fbc3868b4d092e1594677817d17d216fc294823707960c9c1a54ef583763bba73ac627110939b65e5856f1cea3bd47368b4c9bfb1ac46fe4e6d97d639b427a86911def349c83a4ef58d6a15bc3168eeb0dde318c50d86a31cc139d62b786270a3e39d45f44ef38a6615bc34685c30b82366c2514ef19b9a14a2386c62d0ade135477781bb0e193bbe71585328e1b18b43864819820e206213fc33b0d2e1b342df86b10d2641b413f85f89ddb) (ReplayFast.packedGroup 6 0x2e8a11fc7f9045a08fc2b7856285831b045ea423f98c61b34160823f076616dc408885d16e213e440688f920f22d0a406c5750abe24bc6f68b4285830b041d9cbdb178a2e5c2ba88f885831b9c2db883f10220ecc109841b05ee217427c880d20f205f447c892f168609042b882c091f314ec2c7485d96de0dac504483f8b6e20442ba8b6f178e1fdc57e4811975628546a88b7a8ff308b485f89a5137a26ac3ec84ff20f2262c90d857104261fe4344c17d0385158e3ba8683080108fe2b887e4845b0084116823f179e2d4c5ff8cbd177908fe116823f217e20442b18689107e26f460a82410dc61cec7018a2a907f125c83189a50482201c21d8afc8ac7262c5a185631225204685f822d17b624dc4d58b490482201c21d8b068f5b125c6f6473182620d6230ec107046e0d7211fc22d217e08fc30e89130d13253465e892e8c3b187434489bd178a090490d873b02fa1eb45154689892e418c25a8ded086236fc5b7461d93162d0c2b1c24124361cec0be87ad13f908fe85f823f126d126e82f861b1d8d08fe24d89aa845b08fc010822d02fa2ef490d8bce8ac310c42e8423f845a05f436685710fca158c2b0823e8ac724bc90d89368ac342fc2b089ab243626922b0c49b24362f1471d860d15f9126e5ed8e3b0c1a2c1a11fcbdd24362f1a116c22d004242fc36685710fca12c455f89b518062ffc4a2883f177a2f3c2ba84ff0ac6158424d823f0f5a288211fc2ff0d52057c39d83790806187411f83d50e622712116d0bf0d9a15c43f288111cde08b2200c1251b0108b636685710fca1eb43448401065208b41ff4401945e23a417f8241080207dc160c2c101020712344c9d7156e2acc3448aca909b16dc33a4811938225b446989a505fe1fe40e181f71cde10023fcc107024a313c4cd47e58c5222123f1c5b70c411d263018c4a8e8f10f43ee46898b6e0dae19484ff06d518fe21f87dc89b710fc681427f87520f62118c39306b1088e19a81b9875230da046c43104ae14a2010c02104460cd486d81b900420234111863f162506e60dc8021011a088c13f87f909b506e6010808d1dd61bbc11181b90c7e2c1a0dcc3350fc606e42a482310c7f002c26dc3350c5a0f2c0ca87e309b614cc2ae844920f908c63ee86bd08621a7c28f8b24837318b4598884d0a8e06e2046c27f011a2e0c04680210e8d024e1f78784811b09fc0108223011a2e74576854d20de1d84504408d8042088c0468bdf160e15348378761142902360108223066a1f8c1e580930c4e05f404685470e9220440dcc4db18921f72049c335079605f40498bdf156e2c1c49b8ecf17b9024e0468749154e2d8c5b08ecf122502363f28ada804306e43668689046215c40498e75011a112401089b10d1208c404985710d9a39d40468449004206e413f899b0d1208c404985710d9a39d40468449004210c40dc89ab0c7e06e44c040218c5a0cd43b183cb03d6065442e83d914b60e5c010883490bb093c42e907c846308c40dc90bf131508c60dc827f217e08c242ecd4b106b00ac05f87e987e61d8a3f2cd4710691f8e096826106b908c611889b08d1306e413f86e71dd642fc3448977130e26444d384390fc61f72344c98b046308c44c08749133508c64c78975087242b44ce41b98fd209fc1a3822304621a240dc86e71dd621740be87e490bb2cd47798b74906b1d2459541b9868e088c11886e71dd61f941a3822304621b3441a8e75037221261d88a4a906b05f413f8347044608c43738eeb0fd220b43608a98905b351c5b38b068fd309fc1a3822304621b9c7758b5d0dce3bac360839d16762d2427c885c8fcb38ac1e58327069a0d2c08382370aba14a436f83419c9a013c0e342318d12088c13f89a90fd208c42df86ad12c623e41a08a150e7608dc2ae86d70ded0d062df83410fca125c25a9063086214a411b873b14211f964fe8aa712260bfc4d7817d16e10d065b08497160508c63f489a90d1209fc11887e515320d0427c882d181e2d644a48ac5144e351c17f817d1c5626ba416c835065220b241accd5105b28bc51c89fc8fcb09fc3d6817d16e20d065ee8bd5126e2adc31b8ec684631fa44d48689105a09fc0498231011a10c44248449032a064c31688350d1e0d042ae8ddb0fc920d63168093078a0fcc05f88349093212427c87dd0a8e27b46b48b2490932e44558892317362e7c576482d8fd226a4111808d0862024c316827f10922dec41684db1ae121264f987dd0d5e21224f9cb9117362bb430389f29ae31abc2998e19086213d442485108fd3088c31386e30fd233be3568dad0932259e2df82850bf11fa636682231cea15c44d4868904fe38744b3817d16e22f545bd8a15175616e435387e896e3486c5a18d4716dd2d9e21c90ad175526a6344827f16e22d9c47cc2230d5a23e24b1c2230d5a23e42df8e190d5a09fc4d48a7a91f316fc316809312c508c647c823096e32dc47668c14973f181c8334b7192ce05f45ed921b17892d9e5cb8b5d166b2cac3a48bda95332cec5bd8b91173628e624b8cee93e7248c5c88ab1173618dc3ddc2ff0ca512e615c84b88d13088c13f868918c62e0c5f58a1b065233443568bb50f762fa2344c6891c562aec49f896717de0bfc4d787ad143526be194873b08060d3411b81f7020e157436f81c292cf38ac31383cb0aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ec1d58285106a140c25184d30d6619642fb47e9852605ca2d6c335058204c41ac8393119e235c010833502620d741e581930ad616b442e81c9009a027405d87e891af0cd4098835d079600840c9835919762a6424f48cf80421a642b586cd0dc218cc42ec33502620d741e5819306b232ec010856b11f22174011883490bb092451589d68ff3132c29247ad89f22e9a398d06f1429126e01086ed0432126a30ec3a514950b06160861d066a0cec398832711c62172398c7f90c3a0cec19a867d0582008446c86e90e621eb4835824111ba1f74837843f11ad1eb64ab843f0f5a1f7446747ad8f5a251246cc61d06760cd416088d91b1e41bc58d88e491b32c6c3ca47f98c3a0cec19a82c111b241bc6c789588c3b245c160861d172e244c01086e90d361cc43fc8bda8c3b247c30e89370fba10f4487461d8582245c48f861d12621f7421e895b130124c61608917123e18746c789aa8c3b0084374869b0e62187435e86a11685247e48b82c1123e248c1608d8f1335247e0108b7b0dd21a6c3988b3b092e37ac1e5491985d60fca46cd06f11b1245e16081b9122e2c6c16047e38fc61ae248bc9c11b1e2542489c9bd1b1e2532473c9d706ad237e3508bc69023033403642c18582204419d833512e9215634290b09023008434286e50aae42c23f2ce3b13351ef64a78241137d18fe5e18dc916b5126e1ef8d2285830b0424d8b9d0f7a18fc5b1449b89361f945cb87f995b21f723f2cb45174a37245ba449b879605f485f87e509361fe431f87dd087a2b4a3fccb33122a26341208d16893713fc1e5817d00421b9424d863f1226262c6f98e0313f91f965a4893716f6378c4d5449ba0ea2cea160c0210582138c24d47a583263bb224dcc17173a30643fb8b3085830084160849b0e8f064c37285890f49126e01082190ad61b3469c84d103890b06160849b172e1f7421e8b2a89371b34010856b0fca0b043fc849b0e8e2cba24dc7f9079605f43fb890f0fee13e455185130aca041c24d823704820d744c047f98d9a00842b587e517360f2c0be892315622dbc27f8565093608dc120899b07560d5a160c6cd004215ac3f287f919a21ab45ed881105822f4c7068b04858324dc27282c09023245c5bb84e50d822dca3fcc6cd004215ac3f287f918c20f3455b893706f22f723fccbdb0b6e2dec40887f909ee2eaa3fcc513020e31044d547bd8ff22ea2329c5b702bd16ee27c8da889cb17fc31b8652847f08dc658422d89ca030a010c23f004208b45f1442d8b721882116c22d047e008443a8bbc846304c4118434f820e148a116c021047e08b4602423f869e215419a823f135a24ec19d8a16847f2154348823f0ade272c2dd88e6847f247c3de896d069e215419d823f1232237c49886a309f210b211fc83f047d247e4b685b7069e215419d8335064e25744c886a3238a269a3dec96d0b770d3c42a833b1df90d3e42a86910f7a15bc4e58855069e16ec48f833b064e238e1a5824111c5247e2dd834f045a252c3de856f10aa1a4451c45bb869e215419a822d0b7626ea3dec34f10aa0cec19a896d0f7a15244ca8a051be6247a3dec855067625b41a789c48b770cec42e434f8f7a16ec2b788e70b6e215419d83270d220d3c4a48543125d1ef6473885506760cd411689a30f8116ee2dd88e710aa0cec1938dfb154e25222ddc8e710aa0cec19a822d0f7a27442dd48e7845a27fc2db885506762d4c473892d0d52370449a4b5393fe25b42b785b710aa0c9c348834e93ff215419a89fe966b1a342fc4855966a21545da86a10d76183c58943ad8b8a0eb25a3ce490a492cd6116885517e1171e2e3866c9533140c41a4a2ba0da27ce22384a290ab21544f98e87166921564f98b350a9a150c54c88550ade240c29c824106a2201c0838a2a91c741bc4714b359532391c4f94a99953206e411689a295332a640dc88551c1e2692581c39915b71bac7184acb879a37f2553c5430a92245254cc9f310ea2eaa51cc2410ac30d441a581070ce215842514975938625d44a949f393e60f2c0be822d24362f22515c4310a4927fe11689c293e708b45ef4835849209541c9883493af092412a802a935f37cc4f6498f945637cc4de4949a0de23a242ac96d045a263c4d788551c0a275c4a4898093af24dc4ad89aa93a31f04837895b11d126be4c78761135d27168378a2a935f152435f860f135341bc4f6499d85e60bbc2fb498f96f60f2c0be921b16dd25b6116802112da30124c3c3af149525b6116896d12a525d66f98a3092db08b460b822d12da088c4e18241100e10f4598496d845a2e724b1c6a10d4628324b0c9d11419256e1208df11bde41aa4a4c54920d61f742e586be91bb41bc46e49459b1e256a3f1c6690b9d187621f85830c3a145a329ccb10ca60ad43f148f9825a09541ae485da0de258241fc241100e143c1a8480d8c1638ea3fccdc9168d1cc63148e108ac70e5c398422d8ac608b40108be28ac708b45f5822d0ac6318c3fc4563845a158c406833b17962ed45a684ff1ded203611687f9a17e1fe22b1c22d217e15c43fc833b0d9a1f9455d8bcb127e2ed42b184ff1a4e15923fcc93f143637cc4d8456393622fbc120849a847f37cc4ff422d804208b4631823f217e2ef45e78bff136a288427f8575065233545fc86ad11f21dd45c543b38ece) (ReplayFast.packedGroup 6 0x199c32590d523e1064631382110a3e242455089bb0d2e29ec73f8ae10a6214cc2e080bf0d0e2714340868f073e1acc0c88117005506461cf86b30db23934435814503220e2c1c4827907e102fe34386810d1e08dc4c686e90cce256432580bf10d6085408b8345038214e407d87e98fd205d24e2c6eb11ca26ea4c8d1390e15242631382110a620a3c1418313064214cc340868f1542242431382110a6214cc34382370d2e23944c6caa70689235e0e08c6f02e1234e4a288d290bb152c3e0c53f15f917c62f886928da7086443d42118d2e189c108919f154215ac4c8434591ae41ac3e04211a1522a8436982110172467c1c681a1038908461088adf068a46741cf87ff10b924d613c864a90bb15644e2893520310d161088323233a189c1a285d505220a0c1478ac70ab21ffc80c900b1fa23b6472c90131f52135c24085e7018e0b7433143458c4e068c34b855d0d0e1a3c34087f500922172108c6d32152189c53d8aa10d2e269c1f682110baa092c563834500721a4c34e87ff1319084634b86270aba1a1c34786810fea013c02981c9042213b24d3c6eb09da02e410b80d9134d21b619184ec8da7189c36c886d0da626ec56fc5bf12eb09f456c46d38da60a0c1478e170cc225d256cc6b10bf125d62fb85590ffe406c7d4901920263f442f2861b18151b4e191919d10da189c36986970aba1a3c34087f50092068c42ec559073e1ffc76c885d1fa20ae47c7486d8c4e2a8436986d9215229ec34b897509da26ec05b80b901b203846d681a1038208dc56c886c92eb189c55086d321521a5c4ba8457005217041a2855d0fea08dc56cc69d131a2a9e2fd873b0811263635e898c92eb0c4c31382591b5a192c36c89749543189c34b87e1942e00823ebc7d700161cec3f048df9246237a414c65d0dc11026204882891f3114c47c4a9b952e46044e14a998d1e1a044844a7f8d2e1eca4abc95715a1297e05d84ec93230854472887b038a045c4c88a2a817b068405e802a947f049410a85530b6207040818522945f0ccc63c4645864e0d621bec64506f928ae2558038942f1b344724a05937218244c049ff88ce2f224fec2b507f9274622585030945272e313855c938b3f447f382b71db1269e37092150389235e46b89a6937f02e427649bb89da34bc33349ad80aa14ca4d3cb9d0fba2f7a4d1c33506b1265615282bc932307ac0d043c1854a0f024a8c383038a07244a880f52352014c01c898f884a00aa4a5c94b148a152c52f494b8a92252a4c6cb9d16222fc24bac5710c4e199c4b6c0e309d92576073813c91af235c5b142ad8c360ab24a8c029004a44942578038881310242a6895092b702e42c4495989c62b3a4a2c94512a5255e54b83cf1461237e2c088de92a3276c4f0854913d525363ff86bc9297153451f4949854a29424a2cc17054a2a5a49dc55d0d1e0d5a49ace2f12a5047608e802a926324142a4890092530cdc19c802a91f3112c47c49238e1a1af248bc33d122d1ace03380bf0d652436486893d0a8e248248fc1f102f123ae32580bf05e623ac0154917867e00aa489c05f1a0923e609888f892130e1c1c581ef07e123e6679835d066e00aa475c145070923a62b7906d0056047c29148e58ad629fa102c1c9038e08140d048df91d62fc246bcb3108722e72469ca970782270a42ece59071e3b6242ac12306bd20a64028a068a0f141c5508aaf0a8e2ae2283c5070a96152454d480d9ffa3f9c1fc8f7e81ef03dc07c86928ff315bc41485228fcb084466e46b380ca02f41f883848b5b39cc35d42318ad6344a111c2c10a72088c010856b0dda08642d642238042138c160823111ca0b0429c822304621acc010856b0ec221746098d8d1376049429284311ade252a118c2c104461acc010856b11ae08c43f287f90a72237a3f2c7e5178e151459747e5901a234a118c33b04611ace16087e50d661d1e3a38c168fcb0b04111876111ae1f9442a48d99d6a2dba46bc2c10446235c4a9853910b9235e11186b30ec2270c71d8c190c1a2cc2359c2c10a722174111c02109c60b0401086b30446235c46c89090a8a24a246cc7f90a7215ac46f48d7858214e4359822311ae2364472cb2b0a8a2f1246fc1251cca149246cc8d30482236465848d3930215144d242238d66088c46f894d0b6e248c46988e9126e1a8c57d48df84461acc160898f0fcb1f9446f860b0a9638ec4c048df8a9620fc4be47e58fca182c5cd485590aa152c29f890290ab24542a289008e8f3254573854516d51c96392854b0a7e2bba392cb650a8a2b7a359c22312ea0b0401086e50a722154010874707950b0635980210e4a0b0435f82c10c16237c35e48e38d7a1a8c51748dd98de070a46cc60f0c161fe46f989e88ff3183c305890a8f4b3e047f483f91ffd0b0601082c10d661c9610a80210dd215ac2d6c5b10f4a1622160c7f9182e0b043fc85ad0d6600842b589c31d022d1c2d687f913863a0439248cf8d0612923fcc6b3058200842b586cd1a7218cc3fc86910996129242ec0210dca343a3fcc02105821b942b586cd1a721acc31983cb0ff2064c2c44835817602e41f947f98ad61fe40da85b08d6700842a982c08b5b0b0419a813106b20e942d646598c0630322d6c2c10b5a0cd4098835907261b34010856b0d321ba4370833502620d741e5819306b2)) (q (ReplayFast.packedGroup 6 0x1bf26f5c9d706b5378e2ab85809b9b2b1c22a401b8036116e014845a9b8737346d64dc184fa0a7253bc39514ed36fe1e78ca69b7715d42c74db78c6241ea6d9c5b90c6e0a9431046fb805e185463186fb0e252c163138b048cf31a1433c4da9834e07fa1c3c6b104fa17e4347838694b718b452d4d9d84fa0c646ce4d9f84a22152442c62b1109363e2b6844d1b7621b26c0c213024a316a415c62f08a620aa6b8c2cf01ae026a6b4c5c3049a21b2197c25105950426197810906990d9690f83649abf1a5c34d8d5f12f218044bd4d5f8d2e1a6c3078609136508ae112822b06953546112826c8ce319c41a54d4b80e2061e0c38a3e9a8f08642d84d39899a1152476c0d9099a23b2699c1db12b9349e10e89869a471b5436d86669a2f1a5434c8bc910ba2dba687c6950d321ffa486c69b0d2a1a642fd8697121a09046998b889a0b2b8c3008ae499e71a5c34a869917122e643068aea99bf084c75f4cdd846e46023bec01b0ef9332e129862f0ab932f62b6844d09492dd617082dd05aa3e7a379cb750de532ee2a985248fa3039c0e787d08d3b010c34e4c79809a2b3a5e9c05309491ace31786b2975331e45d48bd2993318b42984c958ade128a641c3930fd531e60d58bd28ea7137c3a94c63818e01b2625c399189309f414b4c1d8ada1492606cc0d035206947604c0d9d6e06ac7aa4bd39d7a06947594ba983523d425d3c32109dd2e96017808497470bbc14c4b9f81de04f25bbc0ef0315256e4ad80c296eb49841824b738a5e153a5b8c6a30d4227725b5c0b909dd2d9e2ea8b448403089c15a820085573a6c74a82ab1d312d9616a830a96c313341dc46f591ea11bc006c00d08e3004c238463d8dea18f25aec62715292d6602e805f06ed2d4e095835e968f084c4c34b4580aa098a59dc3ab04ae0d5c342868f19321262214c3a908512c6e494802b02320d62517c27b07e91f8e30587e28853189c12b8e4f210615741ad842900a60464015437386e60ddc0ed813c8f3b1a6c517457b8af6062c89c879c8ac70ccc2b14b1184160f942094b0586421bac77f86670c960bc46cf4afb86421bac8db43918722431a577c3910fd52b860328e6101f600aa553c55f1eb12a6e2f485e5201d2a660df86e08637016c18d4a7f8bb6423c37184f2932300c407481a5019a062c4c8806c94f70774296895c94d7137469b41138e6e0fbc0894a3f89ae108c23649c981d207340c549c58b1a074c3d849bb81f61e0a397c0310e5d1dc60ee8770934f03742cd84ec931b0f441fe473589be089439a49518ade2722484c183243523ae1d7817891cb14d47d548df86620f3c1b9431d8c561bac18e866691a7026c16844018ade1002463c62f102521b63168a6a8f2303243c8486b8d5e1b941d18cca891f01fc24747f980ba4552154c6ed1839028e15480a28e6b17a439a80888fd3073c4ae47d7808e430239ecec308051ace1298dac88af014c22b43898aa6127a180c5530e790bd66418ae70a9a2dfa05ec0c10c8d022e313808b04ae0ea449d408b8c4e022c05e809704a6337a05ec08b09c602f213cc7af1b8502f604585710c4e02f42268e76817b202431380bd0a661704347868d1c9e022c228802b022e1ffc13c8105028a147c17a4279822e189c29985c10ae2209429880fb036e15643f440bd8ffe02f20e3c145071502f6313808b038e17542248a5b022e16fc347868d017a04140a282f4817b189c04581c70baa112452d85bf0d021a3c01080bd01f60bd41cf838b071209e46af42f58ab2237a0e3c08b08a2189c72784490056045c2ae8021017a1a5c2ac87ff0b02231c0e3839f028a25d40bb8287052223ac18041c7822e15c41f680390dc20bd426681c6898b1a0c342810485eb045c07d84c502ee05d41438291036e0bd2262c28f050a0a4c26282f58ae2072432e82f50fc91146313845115c102f62b886270d2e1bac85786e10a66133410989508117189c34b80bd04a60c642ae82d10d0e022c47284ec8d3b034c04e45198b82112c299434582d60722108cbc9166214f45ce40bf8a6215742e08456817b2a8405f856f067a02f4374886a817b189c3fc8dad046e02fc28f844b0b7e0cf472780bd11d2019c56c87d6817b2a843fc82111c2e190428f80bf0a3a146429c86970c4e15bc4d3844b067a393c2df856f0d2e39340be8d5f007202f408086b30d2508463fc851f017e14e434b862704222a847278dad046e112c2df833d0cce1b3c6db83450d3a1af454d47f98ff21ba405f856f067a2a84435c959147d1fe63138e4f0d2e189c05f856f042220244dd86cf067a41b43fc85310a66128c3478681023e21aa3fcc0bf10120cf422588e9042202fc2258aa10d2e189c2b789bb0d9e0cf456785390a32147472681c902fa05ac3fc829d053e019c2ea83450d671a7435e88d2867b189c2298ae08423189c1088dad05220a3c0c680bf0ade29fa11ac5c3049609d419e823484230c8c3138aa106420c4c108886d233a02fc2b786b28817102c01c486d8a6214cc141828f153108465508323017e15bc1088259013a1ace43686e9147d0d162ef802b20da42ca108c313064602fc31385310aba467434685c3050208420c8c16d032108462b781250a461fe40e4819182d60a6a05fc6270d2e29ec1088ae10a3e14c4299868f0d02242405f81910dd2) (q (ReplayFast.packedGroup 6 0x4fc1228ead05e23a5c74c8229015e017c737813880bf04fc1228ead05e23a5c02f80fb1d220bb474d81e703ae01ec057802717a21d6c8bc4245855a1d5c09f82451d360ba474b8e990452385a156c0fb1d2204fc1228e9b05d63a7c74c83bb05d23a5c11480af004e455c158861b0e4d091675182451d2e12a46e9805b01f63a4409f82ef1d3e079c0eb807b015e137c8fe914f06160fe4156430b83ce0c2c75544a981f63a4409f82451d2e0bbc74f8e9907763a7c7328e9307f2079c10082871d290b760f385e91b0a39fa122c5f103ce075c02f80fb1d2201ec05791791d46389c72341d7827e02ec07d8e91015e007c05281d9039a075c7548e931d3e0bf473282ef1d5a374c74b8ea3048a1d4a09fcea3027e3ab400f80b5018603142f78e9701f63a4405785e909be0b7209fc01f016a030c09f8e9f004e435432385e11d461bd475284e709511bd600f80b5018603142f78e9701f63a4405784d705bb0b7471386f4827f11c407d8e910bde3a5c09f85e11d463a640eb80af004e37fc3adc4d70e4f12bc752413f8c9604fa238c01f016a1fc209fc01f016a1fc409f8eac82af11c423a413f8be23a8c74e85ef1d2e17a402f80fb1d2201ec05781d722f21eac89a81571c3204fc6e945f189be3a8a2f7ce491d46007c05a80c30fa6007c05a80c3018a317462f80ff01fa009414085ef1d5a137c2f080fb1d2201ec05785f1048a24ca2f8c01f016a030c16ec1cd05b3038474940af804a317c62e82d305ba3ae475682d9050202bc74780fd01fe17ba057cea3015e03942f886cb816a103409e82039d5214bc10145f185a6007c05a80c31d563a8c053909d0e1e0dee06e8dd30902490a16cc2dd1d7a3a6c16c837a8bdf17bc2f845fd8b123aa216ec2dd1d2d0ab673b8e9282830b9429a85e9028100163af913f0f1a1c24237800500e109be17082ac830b02d40c2820390a23a9a0c2c0dd1d4639947498063016a3aac23e80c31cb23a6c068826f1c620bc474f8e971d3207441fc85e7117e1d6c5e886c70eda080c0c28b6484df3aac7518ead0bc63a6c03180dd016a030c169826f050e09ec74c82c91d2a0ad4483426f9d563a8c75685e309be39947498e9b01a23a5c71786f5052e073c0c7c1571d1d04fe036800508dd02d609f8e9b016a39646e9413f816a374c75580b90bfa13cc2c5826f0c9e3ab409f818f1d2e0b5c74e818f1d2e03041498e95044a04e42f08648827f399474980d1031e3a5c16b81cb01721d6c3638e3b04063a9c1fc8e9d1d3e055c0f98e8f1d5214b409f45fd8c9a09be0c78e97016a374c7558e2f1d2a089417b82971cca3a4c06882d700be072c05c816f02ae3a9c74785fd0eda1c9c74f81eb03e63a44754807b0a5a45e409f826f1d4517f60c78e9705ae2f4409c83058bce3a8a05aceab031e3a5c18280cd1d26078c0f081e51d1e3a4474f83690bfa02d484e80030e1e3b321f5c66109e50c16182818f1d2e072c75185e709021bd41718e9f07d643dc921430581520c1475484dd1d450c160c78e97039607c40f98e8f22c63a7a137c0b3031e3a5c2f384dd04de3aa40f881f31d1e0da474f418f9d86063c0f3c0d1019e3a4c7328dd2831f3a741468c871d3e0b646e986cb0e22453c0f38ea90f56016c1428e951d9e01146678ec11d26063c75f8304990f3b3c66783eb1d45063e0e581e303c207942fe8e8f1d22321c74f83d5079e04f403d818f0af245e21f5c1cb03de07ac0f98e8f190e0fac7544ecf8e121b2c767430b85b60c2a365ceab1d86033c36592429d9b01c4365c4811d4517f60f181e10bfa3a3a1bdc37b1d3d079e0f981e71d9915f62958a6b0afa1b2c3c444738a6a11ca767ce811ba53b367608e929d873af474d4ec19d7a1bca2fec5fd1d211bce74d8dd31d3e0fe416c80cd1c563a543798ebf856a3a6275ec2891d390c2e327830a9d730b8474c48218e06000c4104eb783e62142759c1ef02913a061468e9c84e30b4c17482eb1d2e3a7c1148369028309c488e81408fa703746e947418fa601b2202c4050e8109162408eaa827f018c3ab875b22ae1b0c84e813f027a0da400080ef190e3a7474f829303d63a540618e9905d6091474d4e7f9c5e3a5273cc011002604f488e81388f171e243c5909d221604f400781389c1f01f416f917886ff383c1bf8e7782a63a72707c15b1d390b7616e8e9886ff0d847538e0f1ba605ec1bf8e971d4602a4059847f1d3208a46ba826898f73a741bf8e9689a7134c63d4e6f8bce3aaa732c1691d39398674d8e59852a3a72725c2b5060d39261bf8e9c86f70dec74e4dff80fa37fa723c5e909be44d45e8846f0026022271dc16f1d3938c603180dd05f938be1498e9c9aeb44fc6ba47078e0e3a3a715c2851d39389e74e8e1982ae056c6e9847f1d4d385e0448ea29c1f055c74e4245844e0ad412291c9242d32de06e829e865f18ac18c832e97532ea465b4e0d87f23dd2546cac5151a0f3c5134a8794422afc1e78a869b9f099c14f487f955e21fc086896a9b73107c63b4d3d9b9e36d42f48d3c826b012c09a4d4180a604d2698cd310bca179c6dc4d319a82178c6984e0582860412700c01108d937ee1e581eb078937c610685b0899f036426784ec9bdf10ec6354ded820206622e5c5cb15c529a65048a69079e2ac2539ca7314220f3c55946fd8dc6) (ReplayFast.packedGroup 6 0xc7c10b841a88df11bc18e45cf8d2e33022cfc6ad12ce36b22a8c6e50931149e2a88522816f1bb462b80b68a37154c4a844c5820e1a22254c56b1a8d129e2ab83b50bb511d634b8d628603159c18041578d32055a22dc05508b6098a239cc11183218dc60b447180f2016c0638d98872b0e5458d8127218d11be56d8a4b08c7038401644058dda32ba1f9c56d09490f6e03e9132872f16ac1c6437f9f360eec7d0437b85de0a021b4c1eb07e50d761cb87ea86370d5c342841c86170a0c33343058d3a05c2172c21b04890b7633885ce85b310f428b42d796620ab6589854315f90aae306860b1661091618f841a845f073c0ff42298cbe196c370405380a61e6a112c3cf1545080e074872e84030ea42b3812b0a461a4428185051bd5079e86a83c483b703d40cd41d78096026a0c7c397218d00160028463031e183c3048bf4831f118c60085c908c619620c5c03b0192069c644818a830b0ea442a416d8c521ba483b41578dd230aa0a0c5290d1e0d7209fc44f00b104ee1998395024e0d6a09bc251190503c636b8414818b15d45e340b78dda299205ac62b0c6213ba059c0e309e502a631b86070ca1028e3178526811314fc6e4407191ba05c2033c60f0ba500ce36c86d70eb21352016c2f31919007e06880a280270bb43db400d89861d44567400587b61e842078b2c8007000c0098e9b05aa3a62001c0031d46019c747800501121374070801f1d51000e05980031d2e01c40098e9b00ce3a3c00280c50112374c02d90df005a000401a80330ff23a8474a83610019000e0338e8f000a01c40548002816700140338e8f0153073c16c400380263a6c0338e8f000a03140448dd300b61c0c8bc90df12261c245e88003248604e42338ea280e301f474c400d845e001405d80b70112374c00682810bc2263c7528ea30e563aaa033c00d016a052463d8ea31cde004c74d82d70112374c751800d016a05241bf8005018a389c331401381c60016751800500263a5c0448dd303ce3aac2f384811d3235d445f401380ce3a641788ead000a079c0448dd31d56193c7158e950eca004c30d876d1d4a1eac83f887d1d41019e03380b50185004e16a8e4a800b3a6c755813f060a02246e9800500ca019c74780a91d2e3a8c240807101e21f9c1b48e9f1d3a0a3c74a8225006601b43848793227e004c09c8ead016610142398ea881e300140448dd31d4612040338e9700ca02a41b080f11d2a0a3c74e40718112374c0028ea30902019c74b8065015219e403883610d620e2c1478e9501e33544019874080e33a7400280f100ce17dc0448dd31d4612040328e8f080a3aa426e807108e503c60448dd300ce3a5c03280a91d3e0b8c0784005827e0b7475680891ba602d417280c3000a3a8c26f84810cc5028e16d91788113398471780891d5a3a541568eab03ce089475f87788113018c06e80b50186079c17b8e651d260bc41798e971d323a7c1fc8e2f1d2a0a5c155820101460da40c74013a27e1e4c044801318ed03c674781db0e0d0396277856909e502a675180cd1d263a3c054852f1d4e05b474e40a99d1e079c74d80b500d200147518481015202940538d0900ce3a5c2f38e790f1611ba038c4810f121e3484e8713081a000403840059ba6079c74d80a905da0ba47568e971d32179445f8ea309020012057c48118ed017e0e98c96803f02d42c381370a35003605a801f004e017c7478ea301e23a4400684df09ba135c7568ea91d4a129c84085851d2608b417882ed05e63a5c74d8e9f030a1c846e9400d801a3aa405a8588801b003474b805f1d1e07747518ebd1d363a740f3828d050a02bc6e98e9500660912057c28d1d5612046e9400d82763a6c75180af1d5a17a4072847100190396751805f1d1e03941758e991d3e0da40eb8770815f04ec74d805f1d1e07747518535015e0394176847114de009c03f87268277079c006c05f1d1e07747518535015e39bc47a800d08e903c6751805f1d1e0174057807b03aa04ec74b81411d3608a40f385e104063aa429a84dd01e21e340ab420382823a6c101801f016a256a0a0c1411d5a007c16ec0b504e30bb468442299d36080c0a08ead003e02d469780c28407079c0a08ead02763a5c02f8e8f1d4602d41798e9f06d212a426e85fc828304ec74b805f1d1e075475180af0bd2137c16e81411d36079c18d836906163a7a0a0c2dd1d4604ec74b85e900be3a3c05a82eb1d323a7c114827106d2050410142dd88e23a8c26f813b1d2e017c74781d500f6017405791fd22160dec74d82dd011220846e9437b80be3a3c09d8e971d3a3a8c26f81d5015e01ec02e91fd221617a41478d351d290c6e75184df00be3a3c0ea80af00f604ec74b85e90e6504ee05a813b018a079c3bb8e9a82770dec02f8e8f03aa01ec75180af02763ab474e828d1d56374c2f18d00827701ec02f8e8f03aa02bc02e831b06f6211c84e80e5004a0bc4140836102750dee751801f016a137c26e8ead1d520bc44ad431b86360bbc238805f1d1e075475180e5003e02d475580c306f61c2466786ca8953017c747807b03aa039405787f8863705f402f801f016a0c6c17880c301c2038c06e86f31d250c6e2628e3d0be61a34082430b85d63a6c74c81e71bfd0ab67408e96848b02bc74c807d0635075e88e859e827f3af474b405f9d46)))) (q (q (ReplayFast.packedGroup 6 0x8542d88103038510465848411195521b6447853f11052026404886c9037202440d439590120e52215c809085519e640486788f3720243cd411b9012046a231c80908c502de40480b68be320242f8446f901211ba0bfc80902fd08064048200875b20241d644d39012134a138c80904e1261e4048a0e90032024400494b9012444a214c809085124ce4048b1a8fcb20243f248e9901223a2494c809125123e640488f8845b202411649179012245a492c80913ad24164048a5a81bf202406f42a990120aa217ec80905f91ea640487a89207202468440c39012030a015c809005523fe404906c91e71a6c0b648f18e7632cc11b810700ca385462d48e790ea2bda46fc90510ea240a46dc87515a522ee08690c890e7252c527480f901e2c22438c24105b9218e3188097059d20de51b86ba877b0cc41e786a311be20ec1de83748fdf20ec57a47ed8a7e2bca32cc65915f11f8e25a8ad68eeb27744b9888310662b72394c1190c1720244734447888e0fca08ec809025a04722c8c41f0885097612e862f127510161d386ed19890c162b4840485cb1bb46ab425b8d22127a10dc6e90b9d04fe1e789fd20c9019604b863105a1018e052806c80b3048c4d1402382623254348835880070ebc34c8c2f11fe008c348868b0d0a0ce429c85530006275c0318065106e05c40fb85968007008c2aa8553185e1a441d790c7131e1cbc09f805905ca000c0cfc19f0c16184458e419f9806183c5974003827e0ebc4c790c7004615542a98c2f0d221cbc02c82e511fe0954670825b0006067c3068b5f0876086a172c023075e431c85a832114962b6c105816b145e0a7210dc55512a631ac465400380060ebc67080230aaa23fc12a8c2f0d221cbc12d855305c904fe1d78ce111fe095461786910e5e096c01185550aa6000c09f821b05cb2f845dd88bb12122f3210dc0230aaa23fc61786910e5e08dc0cf8bd716c5067e0118555166104fe47f8255075e338461786910e5e096c863813f0d421a8c50689dd13e2236c6f78862827f39c40114067875e0b9202cc00512660c844c3816b0539008e0958c2f0d22148c2b68389004500b649285451209008e275800b871a261a001c12b074e000c15485531a41000e61786850eea0ce4348812b11fe0e9c85a813f0016325402c819f19c2095c12a80a100462a145278a5d10ee29c453c88f7087615d40418ee5000642046064023825623fc12b83a7185e1a4400585210a72016409f90b5046e008c0168067148e29043058575149a16440fb898680cf183c6dd8a6c805b42d411b869102560164290853904ae00b434885210a721ca45204023948629d43078022805b008c3948a6c80471ca44388a5280170e9c0958ce1025623fc02a83a7216a30bc19c898f0046019c015800b0059019e09588ff00aa10c46178691074e42d4397844b14b2096c4798c6b10e5008e09588ff00aa10c409f83a7216a30bc342877506721a444c7802311ee1fbc015872f04b629746358876804704ac47f8055074e42d46178339131e019c01680230a862902016c7ed0055008e1d390b5025623fc8638c2f00ce08dc01189c70d461f8c35c8a4d0c02261c56d8a49043600b471e425b82560e9c863856f1c9a084c0e48c6f0609019e218823700cd04fe1d390b5025630bc342877511fe08dc19c898f106e2a0409f8055148a00ac2258a7d0c1e10c42e9413f874e42d4617869102560ce441b88ff0d0a1dd45408a45027e00ac3978a57046e096c6a68a7d10e310ec033425b874e42d441b812b11fe30bc34886850eea2a04522813f10da0ce464a88710dbe00ac3978a5711e20284041825b0a3229f212dc60f08763b9a09fc13f04c2096c02a804d14ae29f44788c95087621c40418ed4931f0cdc61749678c5a36824adc56f0a49254631b86509267297c140491595261834527491397f62ff46c68c128fb31f644d848f58d321ffc6e348dd8ab21ffc80c48bf8c5a36b203ec07d00f201fc768487d8ace1492436d06d09451e7603084df227510ae08d8520872b0e54215879c908f0e9c209482180da1c9c01880028ff314b433143c383d60f0c6f647f18aea2bf23f3d0491fbe186c82047d78a8a152c48a47d3a0422a6c7d647b78a7a2f223d0c031019a32e23cdc6910a0614144eb89cc8f171a1434785f48ef3154c6ac849e8eef32f4346886c85930f3485c41b1820e0b2404081b08ee3094c18c8ef50edb23b416847659142152c448475fa152350225dc4390a8e145c2cb81ab09751d6e17182df1f350ef63bd83bd0cc6447445f475381fa3aca080c101033d1aa63548a308237046c094802a8ce307343384741839a2642111c5c904450b062e482c08e67135c6bc45278ace149a1f5c0e307d50c06376830089531bb425444cf8b32133a009c0e300251cbe2b689f28e570ea46cf423384662d9a393c02f18c51c862958a6a8e0f06944e446f587362c42379c1e921e51b2e33f86870bf2190a1c1c0e1070600b2031c0630fad0aa62a982a88d1318bc6e240d59b9e0a72020c0d5008119e602890c08ce303246d4466383aa2e7a22cc2b71749109e0248b61099a467c129845908aa109c4a8465f819631cc042465b88f236e232cc53f215517f63008b1e8bdf17bc01045f18c5a113428c8d650d1a170c64a8a351b3517be3188e10842f) (ReplayFast.packedGroup 6 0xe121f9c0d911da026c251816707e50ef625f8bce805b05dc01683bd0ecb147c22986270e4b14647278528805b0ef40bb85bf1d6224042a685450d6a147c218808b005a228c6358b3c832f065c7024385870a05fa1dec17702fe0ef40818384877b183c0bf854509060e1449384e30c1e2cfc63588a482ff41bc307800b12c105de0bf86b3077a2bb40bb8d3b077b0ef40bf8257077a0ea40bf8ec508620d7c08385170a2a13e439244a984ae22fa1dec7950eca14fc4b987650a7e05fc25487950eea002c2f083bd13ba0ca439d834d046e041c76287d7842a467c43d43bd8d6a10242838021077a21ca3b2c79500161d9473e477580161f5c29f87748f2b20c400581770c22152c3ca48318a961d960bf876520d51f5e73e88310ecb08dc3eb44a990ba14e40bf86b50eca12a44b78a430bf525be6ed896e8953002c254496f9d8a36b436f862d0862152c3e18107068205f44be896f126125f68cf86d292df1ad417a8021078221ca254c6b5075e12a23b2c85d0a9605fc00589810a961d9411b8955902a1cec43047659d8a10c46ea876490bb217444cc00b135120c68378861021a38e4418485d82ee18440bf85bf0016308421884391d5e41bc4fc47d792de3b120bbc17f0d6605fc77f825702ee1ad40bf885d1dfe08dc28f84310116002c3ff84e312aa15143eb889918d62cca0bbc17f1dfe095c0bf8eff10ba08dc0bb485d90ba05fc28f896f886230824aac9db0e7625c21f0c3e10ec505fe0bf89008d1715142a58b6882db1a6c0dc8123030a1a2c0b6493587da2a1c7fe4901801628ca41fc54b163a2cac41f890e909f24746f989011066213a48ec95510c2278c4ed8e2111a9245e54586091499242e3048605121524164808609123923362248eae90df0c5c65b46f59fb238347e645058c5a2412122c2450c0a3a2a122c97d0c1226da0a0c257028101d612285050949002e03a800b0c0a184456f8b248a0b140c28287c88017002c37a8609165d1bd600586f5181d21b613e8d4290af095c64147c984b2092c015452991fe067a122c5290a621a3412241418a5205042e085c30241127e43784f2833f046c1c441058032114c0cf8a74801701d400581050c4e146419e8e4f11fe2b7c739811b139e127a1adc8cd12de31ac42b419f8a321a5c299868d0d0e1a040cf420d8d02071c4c3410580ea002c35a808b15be138c1068627046e041452d835b140a2054576860917210d6e35a886d0c12152c44d420d80ea002c56f84e30dd2189c29880bf0092083433389350531083603a862706260c8c298800b0d6a022c27180bf009204143af80c3073e051c106817082ef41ac4cd414594aa2e0a082ce4f07260ccc12b90830aba0d6c2e0812108ad002e03a86271c9e29ac35a808b073e002c5328519067a23fc08d89170056051408281770a72296a0bbc17502ee01dc3e44a5b8dea296a532c6b514c920f6585888b15ca20f44bd4a198a96286253bc9bf219509866ee82cc8277098409d442b8a3214cc34685c3085529d6298855d08a6261a536c02b130e11246b249058a6211244824a6b80ea1ad4313896714cb1bd43ff8a5a94bf15d45f449678a3211344b385330b86046a273c4e701851bd656f80758dea01d452c409f813e3b5a081c5670d321ba409282150aa6040c4ad8d19233e072237ac0750de923ce36688f28fdf1fbc572434f8d3e375c33a834d0a7213d41a74a5b9ce61af21efc3df1605296658e8a578c122fe237ac6010c1e2c92078c6eb01e2199a1bece87161901ce039837c87d3060c83a413387ce0fa406141218266048233cc56d0a0623fc08d844f0a4919065e98522833f19e4251417f90ba190203ac19f00ea0e641908dc102fe1bd403b83e30185294e4c0860f13691906576860f171501d603a8aa30c1e2afa03ac075033d0e162a6860f1c8501d603a817f873e09f435891ed070a1e2c0a38641018605fc03b8dc092eb0e7c13e86b1038e294a03ac39f04fa1ac40e383cd14ae01d44ba4a57a19e3702529ca45075a2b624bac3ad12e90cfe07183248243048401541c7867e071a13ac27504920a6a522c2550275091636f84a4843f087c1224a43875e02da4f9c3af14810aa61d782a893a720cc4bf494d84022cc2443ca950c520e32100c9ed13e6080458e888700060ebc4c0846f1be6243a443c6a31a4e25323bdc21d13a508065218225148a27b452888911546080485c8b1284032a8c448906f0a720ffc3bd8201034a32cc4c04881910e22023f6c7ed15c529163e089a89487290c5a389f282db085443d836d02da31e2521c9f313da291452182d720dd291e3158dd8948b27b45288b1d15da291455141c5812e15c40e24a459bf20ef2521c6e902051e6e3cd852288331bb410c841894831bb466349f396620aae15589f28f831f0457644a98a72102405bc219016e12a2155cb1d05562cba379c56b042a070c379817490db21b44404225948208944ea4a339b2a1af2112ca41044a28ca520ca51079e27b251bc97b146b37cc4834a2f92ee21d44b94a0f961621d457a4a0d8aa608024fec431020e3be2001c12b000527ce5b886ba93e304ac53b430d861a0c5c06142c58392013c16249d78862256a4e6c5750b2527264038912932321d457c498f990225da336c66d11fd220e3468974820715bc28d81250aa6)) (q (ReplayFast.packedGroup 6 0x189c28c833d1c9e23fc0cf800b010605da100c20103cf0414300802d14b10416041817f005a002c58f890711160b5c313810515ae079c29c8b010856098624b84311bc1079e041802d001641bc4f24105801600b4041820105ad020e3048611005a002c0418a250d461af42a28bbe810705fc041810302fe020c2b7802d070a189c28c81050be2079c29c8e4f11d1079e2b781050a3218240058e4f0056047c404843120de288c4fb8e6d1425020e04182c103cd020e0bf81e704c2020a156c5671c4509863138567020a1c92041c1e70c1200b4100808309061534459893918d62d2a041c17f03ce00b483780828403189c4b3817e8107189c304800b10ca288c470896713ee020c25b84971425079e016860f14ad05fe0bf81e7040218145974201805a2c920f3c17f055a00b435a826103ce0afc572860101162b8a0f3c62b005a002c35a86e90116080450b83190cfa079c33342bf8d6a022c016800b0d6a1c3415f860113c6203c83742bf95222c2a130c2ad02fe00b41308ae50c020b045714261855a098415f42c18c561dc2130c6e90c5600b418c84e30cce34bc13082ca857f0ab4315817f005a20f43008319057e10420bfc2ad005a183c308860902fe2fd45c7862f04a6152c2988431171e144427b8bbe82ff0ab401686b505ea05fc16042f58c561824307834905ea1dc45c243498c561824307877113650bd631587710a9618243078a3d11710b0631586090c1e2e1418c825300ca0b4404880be82ff022c2a5817e857f204c129876c855b00b417a82ad0582008415f8d5f048a25ec50b86010c4e25e215fc2bf055a00b41a4866d0a7e2bd43028af886930bd416080210ad60ab4366802d0dd2173c68282f50d9a0b04010856b0dd2173c41f82be85af279451b8b1485830afc15685fb055a00b416084090cda20cc28542c1855a0afc35b800b15da0d2448e884f1066222215fc2ad005a0afc6eb897a857f0ab401682bf20de102215fc2f50d9a00b415f80210ad60b0437485cf14b10afe156802d0016375c4f28ae51066222a156c2f5005a183c3088609055a152c241854d170a24145c78b7d0d2e189c27187e1166e31ac44d42ad8c1200b4005895f005a0ab4308800b0c1241bc51242ad8c12183c17a86cd005a002c15686e9057e15ac2e782d6855b182417a802d00160ab48378a02855b41bc01082ac85eb0bd41ad84bf0a0e17ee4b8853f12e5141e29c802d0a0e102425183290cda205c2858a430bf618144858b270c422a7a2fdcb1f120e188454e450b9116181444645078d6e002c35a820101162bb41a4c955046e3bd44e584310b661f0c28583490ce912fe1ad88988947245c3028a488813002c4f2860513d10d6e17a802d00161844304835b0a96120c4c9890514c6280c5c78b8d09c62cdc635889b0c422d1c55642bf805a41bc304800b057d0bd6016800b0d6a128c1008765126217ec204887305ea12fc3108507168e19b463f85490c0a2c2a310c3291b7d12fe15286b50bf6002c2048329110220f465388170c0a16e41e78ae90c4212fc283476589462262336cae50c0a2ba225fc63516b9128e016860914320d6e304802d00160d6c4af86090c2200b4005906f140628948358c21046e10c477a435b8c12183c00582d7a0de287215fca03055b28f4432402d855a1acc016417793c221d44ee402d801605dc01682ad13da1a8c35a82ab0c560804366815705ae1af2156c02d02ee002c35a84a305560ab43eb825710b90ab60bb82bf141a00b425186b502ee002c1558ee90eca1a8c15686bc857f0afc016800b02ee128c35a82ab06b62dc425f42bf805a002c0bb84a30d6a0aac774883106b62dc44f388d513d2275443089d911460bfc35e8083079a14e433682bf08a6112c1528801138d0d6e016817700161ad425182ab1dd20d6c3b2c9e711aa21843b289d8914723544f4837913a9217647c8ec48a872c3c837854315f120c60bb802d00161ad425182ab0ae61f5e01684a3106205dc3eb86a300161ad415584bf8d7a14e425f866d8ace01d225fc02d02ee159c4c08177005a002c35a84a30556114c2df866c86b700b40bb84a3097e002c35a82ab1dd216fc7628dad0862114c36f866d06b520c63eb86a30d7a20c401684bf846e12fa418c02d02ee002c35a84a3055616fc7628dad08a61b7c4c7866d8cda388a3ebc02d0fad1d9604184b7092e277a251c4a31dfe095c016817709463bfc11b87d70eca12fa3ebc00b13d912fe39d8a2e8947128c0bb8a0d005a2c74005802d0fae27b2251c02d00161ad41008177094612fc58e90b7005a1f5e4878df314a512fe0058a0a89472264016c60f0c2200b425184bf0a8a1acc5dc44a3894605dc3ba802d02ee183c30884bf0a8a2ee47748483168224ac63588a68cdb1a0c33647758aa604943eb895a894700b430884a3097f184401684be830b095c0c24573828215cc86d844b066e048225fc00b11c5128e2a2854d17610c7612b8b52805b00b435981770d3200b425185670dd23464005831d1b2a12fc005860f150e0fb42a9877505261af4244879588fa398a3baca8707da3fe423e8934897f05dc315831909d2138c2b38553020612fc00e88d2897f12fc2e3877d119d12fe168811b11da149218ec1770ace18ac34c831d1a2613a4704803905fa0c02251c02d0d66) (q (ReplayFast.packedGroup 6 0xa6c19b83d906f50516072810509521d1c1d28405043a0c745208311028a08dc12b828306a6244c1aa838b02f20f844a683f50d7e2e521fac9130e8e1afc5e1884117f90f8634d83e10a0d0e2e48981072032053c1c586b1085612b41fa8409165110ae609840917250fd62568409085504161d280e5092a0fd40828aef214e0d7c14f829b066e041c188828107b309841ec410581ca12541fa855904ae244c08243f5874a03943738ccd19c60e7459d868506ae092429f82f71656116460a43d989462f0a1e1c91320310efe4628a8f077e2f62155c517172904161d2901881cb04141d382ab06d20d5c3f5835f066e057413080b9108e0dec14b40b9874e0da41af87eb07b2057405c8165002a1ad418890190ffe1bb420280e507e90da61d380150d6a0a4452088dc860b18b42248ab4855704141d382ab0fd60c140bc853906d10c161d387eb002a1ad43ff8d968557095c0828237074e0054155901919620f0a155c251020a00541aa86b50ab20aac22a84cb06090aae1d386b50ab22904188821f04c2005434d857b09820aaa283c209045a18ca260c3550c86082431984c10a321f9c23d85068af71ad42ac840507ca030a072c1f301ca37c22b9c6470f15152635891ec817302ec05c80db07ea211a2a1cb070fe22c4a18ec359063a05c222fc45f165d14fe14e837b082914667428e450c363a32285c7af1b95141e82b904d0c363f8210fc6ed043d03160628bee8a0345fc4a3438193ca17fc4f14105870212a459884a9020a1edc5ce4105895210141d38a41043a2e744658105020e12fe648851289730a9449044a9874e2904376886b0aae0c6c1488178870312e41c08b31183213ac2548b9d09771fdc6024381874e15643ff838089730e9c25c85d6818b03145ee44b98dce0e9c25c868506b20584059841a89731b9c1d38498896f069c7ad44ad971a1d9c5c3438188e60e02251d0c91729125624a8af715ce14ec5864495892a20e429e8bae892b1fcc5bf410593460d7c082920d175110ae2158bfc88b3195c306860717e510ae21e8429903e17321b7c6ad06dd10466c7844d0ada18b44e88825009a20246b4875881230494048440999fe1ae212fcd8f089a35a412f880887871a2c3f643859ad219e465e4091842a15ac0e4809118b6146c2a98d1112b504be35081ee823f04bc08f89868703190c80d436984c2248a1adc2e905010d0e313908282ff0cd40bf41978686065a155c6b5055509d61c98274869f1a843544349818e116219ec5c111990c761c0875285eb140c39742d780b635aa161c1d90af50b0621c84b4857f13742be4003874a0c7400142ad8c56055a047c631011e1f1a13fc42f0d0617e2130c9750401097621e89ee848b1f042a2854b16dd0486090892506bd067e1d48929033d080600a8d950d7507be00a86ba83cf01c42b881e680e30ebc109807083cf084c46b8171013a31bc03386d91c99067e49980250c1506561618c6482ff0ea439489a282f30ea410e84050cca07bc4754177886237520a2c31513e505060bd80f302f104c60ca802a825b05142a48af0823b29845008b871236207455540f186420a7c14e826705e20bbc0784105878607ac6138358811b04c43cd4083a33a072203ac08304aa092403a408386ae0d7c096892880eb04744948358805b0cd43b183690795005635a802d002a01d40028105005a01d400a86b5000a061403a81410c0a242c03a8083005a005459384090d6a001412b808d153e207413f84a2811b020c00a802d0d6a01d400290db0ae61a3c336808d0cb10506016808300ea142c58f890702822b5c0bb8de48283020c03a802d002a1ad40028257193211343f74083805a01d435a8005002a020c082c3a904b9020e0168075002a1ad400281850c2201d4304802d128e1ad40028015118204145f28083141a2e3a041c61100ea182401680150d6a00140418b570a963aea082c6110c12020c5ab84bb18d62e3c2188140810718440058609144a095c64c844d1c162e3a03ac015010604140bf8075141a00520bfc075002a0e143138519067a24a42144075802a01d4041c25713961a3c214407580ea1824307802d170a2d3c2a584390a2213dc5db407589c618a41c2801508a2393c5368339085100560168015048a05fc041800b0d6a0aac03a862f04a614c4226843119961a34204819f0c0a26441568b0e833f2c7c56b87e302ef125c580407582fe01d43ba81e680eb05fc0f38567005a020c00a8245081201d43028177164d01d60bf81e70ace067c041802d002a142c20486a300161ad41558b1f120e2b5c35e853900ea098458041e7810600b400a8409141e18142a1419f8106005400586b5055605fc03ec62d12cd005600a808302fe00b44bd860112f20cf43138e4f11fe14640cf8015010628ba00ac08302fe00b435a80150ade022c03e81e706522c942dc834e83cf002c4f1860113c905de1948cd509ea388a00ac0150582020c082c02d164a180458e407d805a17f458b401583ce05fc00a856702ee388c346873b046e272a00ac083002a239c5864015810608040bb832902fe079c3138519020a1a7c284906f069a335429c810701da13d45ac873b0a4200f4256843119d601f415f88df0472005425c8624802b125c24a8aff002a21d428042bf91b62b520bbc17f03ce) (ReplayFast.packedGroup 6 0x2a345438a690b6a29cc352817f09ee43240cf867484ff174c11b885484f32e5425c8a6684a30944431425b950e33d45464255811a00b4114ce3d186d067e0838644833717942f18fb082ff14e40bf8490811b000c1f6802d011a066c01c819f0c5219746d542058a2e1434288419f805a190c61b86850d1e208a0cdc02d00ea02340cd832f004e15c4091800d0409066e0168075004e191c32182f10336067c356833e833f000c37786cb1b55066e2b884c7024608120c2d0c502ff1a1461d412195062aec1e78a1a811b04840168c37030a1a44347817f011a066a0bfc003005a048427583ed186e1a3c39586910246061401c869b0336115415585df045231bc0bf829d02e20bc43f2419b885e01d20bfc69d068905e62e2827e824f0bb41924121805a30dc3428121218a34943218685104504860168123024213b41c6807702f504860168075084a008c2ac40b9973621e45cb408f86a62fa2016c08f02fe009c19a800303360304016408f817230cc3478ccb017205e461982510242049c0478685218a13ca0bcc0b904a2048412a819f02f20c6a0cfc0b904a23384619812104aa0e2c128836f02f31b5c08e41278aae0e42090c0b904a22d4c1008c0519c2041c4a68b9d087a049a08ecd71059504061ac83a7171102e6080812118a602e4090810109c6000c080811d033e11540bc894c833f08044ab827882f3000c1008957020204741f683591fae08044a2412184aa05e40908257060a067a090c10118a6000c100810112ae09e408e820112ae2534090823704b62e544208bc284b732c4405860d173504861af8357020e0c9c090843d0a2a19bc2e68913122a329c172417980060fb40bc8b3b04ae0d5c342868f0402255c41182d882f30404629894d02f2040408e8b8b04b639ec602425b8a7a152c5dd417984b604042ed8101023a0ba4002894d066208dc0bc433185d20d5c19b835b063b01dc27742e984b609540508101023a000c2ec820112ae0fb44a6845506b23b74174823705eb27242e942e986be0d5c7c98107064e04847eb8515057219bc17285cc84b7040408e80030a72155c4a6820106b20bd4681860d122a0b94566881d145904762a9811c82f3174c0bc85d3196a0d62093cc910a290476095825a8203000c080812716760ba439c90c50a721a143568c4106ae041c11b8de3063a04742898cad17410c761f683bd044a150c5958fdb1292243a174c12716760c7458e8101024e2cec18e8c0300062a1c17485d90c860fb45f1811d0a8e0d54818431d824e095419882e90bb20c7422f83d9046e2cac403910908621234019908e863b040409382e90bb20f6411b83f484ab095464742e9824e2cec1f08c0305d214e45f1858f063a19441aac35517fd0f86080812700060ba432183ed07c208dc2c083f5044a150c22f903487eb1d245c88c0b0fee303a1f0c12705d20d7c1ab838b82ca0cdc1ad42e985d2092412a89330b8a127c544433f8b8a208a174c00306be059414f829b05d20cfa198c127167613ac86286810d060cc412a8249020211541c58932877b1d241de8b91087a17421adc29f06b60a6a1ecc3570d0a12421e1c5430b1d0cc609383570d0a431427542f58c7e2e5213cca85143e2ff419882f4824f049c12b8237000604044a6820112ae09e4602880b17390b662398643128a3f72093c3570d1e0c9c1af81070006040409389cb129a08044ab812104f20bd43ff82d8874f10e421e8b5086b310ec21e8b38824f0d5c19b832706be049c080820106b213ac182893286b3000c4ab894d1832048425d827885eb2a14653894282430e9c490410180060fb40958b5306b209243488685067208041e1895702420bd46fb8101062216047b18f0f1dbe06a446543c38aaa148c36c841c877f26fc0a440b984ae02e21dec66f0b6a144c5c843a7972a329c53343a592ae11cc80043918dca0c6a12dc25b06b105e621d81788337066c1e5438b895610ba062c31d01890dee0ee8f5e86d3305c5b18b9d0b0630121aac63717f10c7618e83530bfe0ef21a9cbd50aea2f0218ecbe90bfe2f8a188cbf117be15d45e442e5928618344a74279877e28a210ec0e30f6613ba0a2c20909d5044e13c87af1c26142a033c0e702262572001c21d028a0e9410e806700060b9414888548007019c0018123074a0874033839106be0d6414883390426104c7598174843b019c18886e704390c46188806700061bb410e400380061562046c2ab011a1152188c0670246337a155c56f0ae2115210ec21302460872033c00300cd09762b684d48417082c2f285e72021082e7d285e31f5d05e612e89f48173189c49d406781720e9c0338179074e1bac1488a4108361054231888680cf02e457d83a706420a74177861d04161bac03380c2843b0e9c18e841682f30d7c0ae8a4a820b132422a40e59f1a3b2415c8f9a8173041407283a7028a08743a38a4105220d5c1af8339020e059480c80b9122614145948179055508760828145074e039424a8559043a429c1af815d062224ec36b841708360bac14580b90ae640646098b290c0e3022188c3a701ca041424a81450ab20f0a10ec0e5020a051412b836917fa2f0c5ca8841165105e65ca843916b505161d385d7199a05943428c40820b0e9407281050952101410e831d020e1d1c0a28aef214e))))) (q (q (q (ReplayFast.packedGroup 6 0x107620285591bc6053c79581651c663e947d5841b9f5a14d42408afc880b10141d584ec882b0aec062418788fe061a204c47f0a5e061e0c38726880b12c42048161080a3db2204c56d081205347d48fa5082a105e23e8fac882b3cac7d48fa5082714bc57e4409875634a469585ae880b14240b2851d1c663e8c67380cd006a01b438586c50b223e921fac2b71f350f9e7ce8f6d1f42104c43443e58e823d621f0c1ab0f721fa21ecc1591e550ef67198fa5076712047d643ad8f063d621d5c0dd01c60a721d4c1d303a23eac75b8fa085471a5c15143a78c86408219ec33d0f921412167c0970c5e094c16743a583a21c0a1cdc567197501961ff83fd03ee0bdc62d881900c9089611283fe8717460411b83fd05ee0e2a112c1f704490e6651586e0872b08044ab439390ce0434503439182ea045e02784cd11da467c08b812508aa261c665438d89da0db45b5438b8c560b2a1bec37d12f617fc4bc437d8c1a181c4d9421f843e0a2c148820b1f223eb439a9020843f397c2f18e5c834f069c76d4147828e0f941f18399043e030a16cc2d911a10dee35d86a115f90dbe11b8369a0d21aea078c0f10bae05ac424436598d20de21afc6ad1c3509861da826086bb039c3ae43598a7242aa1abc06100fe135c8bc418f906e063c35f4355875e3112108c24504210d4e66787930a6a1374700840c80a3014414f43459f4a13747d543438b02190c22f8543203d046e252844b02350cfe346882b11fd0ce62b385530a5223fc22584a4866f15ac092844d1975013604c8019009a1412199cc17128a10b460843318c4e393c228833d00550cbe357886c854715c4151431b917a26d40868b8a860b13d4083838885b32484086885285931b5c20d42ab921e09044c0427f96c610fc5ce425d8eb2097213ac2e9182109862aa85d8818315546c9405180a2098a04ac0c10c95015e04a8129089e015a12dc16b02ca316a12bce5d018a3b6a12ad11b082d0926124837b1e4909260ea81d91e7508968fb84c52391079e81585e91f65076e3be8b44826f036c09b81db00163ad45de41db81b604dc0ed89631c6e2c720edc0db177a04de011813703b62d3443a8b4283b704dc0ed85670402002c0f386bf106e27f458c41e780163ad44c241db804604dc100800b106e076c0f38b19021a1aec3508b3283cf260c41d898483b721644498ed3163104de01181db040204dc0058837163210c408381e70d761afc35085390a4a14842b38691176a39cc45582c91bf9079e0058837087e23620edc2010016211435d4137826e08040058dd10d75071e1d7846e83730c8462541ad876a048a0c6c503088d002636683ed04fa4354004828b21ea06320d0c3af03cd065634a88f4831707340c5418f8a72275a06dc17f0d66080409b817f073e3bfc624827d1df60a6c06d8126830b35dc1be417f802a16b20bcc75f02e5047e346811f1929051e376839b198904de09b8201002a0e6462485ac826f038c5d3411987362902029c0530a9a3202062c3650f1d0236539822508ce2a32029c99f0a8a25da019c04d0329008e34d802300661b3419a818507261ac413e8e29218e320c079824909a6182c1ca81788067008c00183a9030a0ccc358827d1c52152452281c7028e0fc41d682f30be9008e01183ab167600cc0c285631c3a1abc67e835d020e08dc13c84910c8614e402980b92192144c27c87ad07662f3a029c5812042031480f403380460eac59d82570d36061409b83330d5e02340958a450232380c24886cf02ca014c13a8032811b008c0c781848047008c0c2813704ae02344798021030a0e4c01190c7066a0682046c023066a06e40ed8023030a215c09b8c83046e0e4c8638107066a000c1e5817d216e06b4046817e835b008c0c2833504ae37ec0d683e7045906b63b18022811b095415581ad17da1d9c5f340238046096c083826105b2076c18287ff011a0aac25f827e860b138c12b42e993fe2cc216cc2d9030a076c09b84730c8600144a28fe285b3215c0c242ab913e22a462788b484ff2db45bc8909170102365338a71189e2a02019c08d0065008e1d48761004509e6357855084af0ea401182571c3a21ac275425783b6098413c823704ae0da213cc3a91906008a130c12b04b70ea4863802284ab2eec5c48c4f17c105fe5668abd02fe2b0a128c4e30ab108a62a28baa83b709840c2800b0b5906861e58dfb03b506161d4802282ff2b2427288fc82db148c3418b348247155439c408d8e2e00aa03ac8ff0711016648f8664805b05240b84023805a008c0b68059066a30dc016405980b2008c01681230aae1bca02cc0590c86000c10083ed074901660168059005a30dc011802d0ad60ce40918855042a070c6378171050e1e2c05e81a0804700b402c802d00ea05fc197802d02fe0614045894d011a080401184310452301467b8c10833f40dc81684811cd5008e001820107da008c1a18185129a255c60287ff0ab240947ec843d04f105fe0468003005a13ac12a833d02fe10c412d819f04a2117c13f860d0c06303a12dca8d150e096c301822484a30d54601417f811a13ac016817f04aa000c1f6833d04a2300c1aa900084a3008c128800307da0aac22f80b9087a409c7eb86030c1a140460342ab8006067e1f6900082ff00b401184eb067a0954001820112ae) (ReplayFast.packedGroup 6 0x38cc06380851f4d02be0008f0103c607a41f28f6c810b3ea40008f011c6600c465c87090f2641fc7d180558e423e92022cfad00aa38cc022829a80ab01541488446808b01142408fa480ab0204072404580023c0401b80af1c660a447ce80451f5e0b6c32783f50cbd01160578e3305223e7406580011e0200dc022871507ea0212022c0af1c66011457e8fa5016e3eac0f68588808b01140578e3305223e74065823700023c0401b80550566021438e8127229e1934183808785aa3e6a02ac0011e0201143c980af1c660a447ce80cb046e00dc0408d291a56015425884c90996021c414812780023c0401b8f5901d21c64382810f0e361b1c1d584f30b1619c47b6857f02a24604124818880ab008c119829100aa00041d5831d03b613b4313824b067237347d38fa5147e02dc7d5908105fa07041f340af80023c0401b83ab00d2031c21787270e4612c4384870f05661e4c36390d31f3a02bc1388661024e328c0e583f7041e07f47b640af9f5e41fc7d38fa5084602ba0c5c4bd0126061e1cb8f6c829b00047808f2b039e04940a684b10b46005c38a870124361ccc7d2415d8dc6334a0a6cf2b024a07dc09acf2b000205d47d289a711c904960e780011e0203241d587e907c21cdc2c591b1083a168a052c4b1091a12f426181351f463b2438c871b236201e4064915d0d8e04940528f58824b000478080e90ce2062c831866307b1029605281ed10a1045e3f48f2a814b3e9403080011e020eac7d5834503a602dc914895d05a63cac0f480c281273e941d58d291a56024c08b8e33134e13bc2768fab014a3b24021809d06da0ee208bc0931f4a000478083ab019a052c384870f0f261b1c08b81a303563b243a8809a822f0eac6968fa3029a13c47d6865b1f5e19841d481251f3a030c06f8116829b162c2cd81ff03a63eaa0a5c0010f423c02049cfa503ee000478080931c6600c4066814b0e9e1eac036907f19d1052e0fb8fa5012638cc06680011e023d640e681a50756185c0ff40939eb200041d589a709da3eac2d280931d92010c0e1809a827b000478081a501d23ea43b480f8826b000478084b10986168c76441338756030c0008f010e8a09ac0998f9d05d60dfa099c1cd0756030c0928faf1f4a073403d806109be007a092c2ed05e63e7406f8fa081f7080c07c40f383ee00043fe40df81a2156a052c4dd0b16000478083ab010200dc0798f6d0b56078440d8fa905a614ac09280a503be07747d08f2b01be03ec7cd8f9d056e04cc04281a303320edc0a88e3308fe208438490e10f261e5c90b41339f521c6489a872101f104967d482bf01f341fc7d140f380f2137403080011e020eac0e980c903561dac0ff82d30e9e030c8ae81e91e5614d44ae409380023c0401b807909ba01842c581d90352024c7d485ab1eda0324338879f0ed61d3489c826b05423e6a049c0011e0203a483f8fa30e42024c3b440b78a5614d41ec8fa8800300047d240599f5200ee2418fac806b00d4408400180b23e8c01d8fa9000210142c58477016e14242b384a501f203cc795852f16e61e6466783530cc60eb47d540f3880a02dc02c803b0a123e8c7d484770002162c1d5814b18723db47ac814d1c6600d4066806d0e161c3c36286c70b2219c425881d6816f000405b8ec9024a03cc795412580763ea402c8fa308ee104a05bc03b1f5201647d18477024a00ec7d480591f4611dc000814d1c661c9c38487930e423eac4dd80b6822f07ac7d0405980763ea400084050b160eac7d2806111da3b2403c907f1f4e135c08b81351c661c9c06381870e121c3c295852f0d8e3eac79585a103e23db402c86711eb2309c061813305a60e947d04135822e3e9401d8fa9029a04962098f2a822f3e9401d80ef882e3ea2025c8ed1d9100ee7d2840502ca38cc2cd8fab029e106c795400180763e8c0008ec9037a3db40dd8f59039a10140d1858b009638cc066844a8097000476481bb1eb2012c0d18405075634a469581651f52053479580ef013a0db427740ef81de162c6948d2b098613447d390871f56157c29684d9058500ee00081171d9100060928f6d000238cc01d8fa3080a15ac1d58d291a5604d47d4851d0b52082426584550b9e13ba09ac0c70346162c7d2847f0e4e1c2c38791b10d8e07fc4e281d11f563e843d48f9b06923e72092c03b1f46068c20281b51eb210ac0ea85a10b563eac7d487f90e6e44e45bb855f20fe3e9a000cfa500763e8c0a68f2b034610142c5813502ba3db4117874d23621d3c8ae81cf024a0eac0b28fa90ad634ac297813d0002021c2588455043613ba01dc405007604d606484488077101401d8fa9026a3cac0b281a30b1638cc2d58f6d084a08ba09ac03b0269112e0ff8425884a1d3a05bcf59080a162c24287270e1e1b1c338814b1ed900ee05b8f2b03463e9423b803b096212cc2558fa6807700ec217814d1c6502de05b852f1f49112610a8f6c816f101429c80b70346112c3c484491f49112e0d184050b1642743638663045e3d640da8f6c8893107c23b803b0b161c842368fab0162137c2d08faf1eda1e7c1598013088f0fd47ce442f8e4e031c3e64135829e3ea2079c0f3004604d2216c793199e11b4008813c8857052c79541d783ae3b22212c7ab08ca3eb220ec4b109d9101620e84051f521ffc1d586fd09e5)) (q (ReplayFast.packedGroup 6 0x3eac2c38fa5007e3ea4295803b1f5500fe0038f6d02aa00d201dc0070b423db201acfa5000e3db4795803b006a14bc0b58fa8806b00ec01a8f2b00aa3e9c7d2803f147e001c7b6816b01dd00fe0008f0101ce01547d3842309ae0eac3c2878919264274250840d1a663eac7d082fd19c900ee7958fa500aa3e9c0008f011c6600c401d83bd007e28fa01dcf2b1f4a14d42978fab1f52001c0558f6c806b00047808f2b01ce01547d38fa509ae001c7b684b1006a3e8c2598ec9007633a403c90811f5500fe3c4878d213a1c4c031895c8077000478080e700aa3e9c26b80071eda010c1dc804102d6068c7ac8fa903aa11dc2978769085a1cb201acf2b09623e940038f6d075600d4764803f1f56077401d403f8b4213b201dc0071eda00ec719816b1f5214bc0008f0100aa3e9c4ae873f0f1a105c51f403b80aa3e9c01d84091f5100ee0038186806b3cac25880551f4e3e9426b80071eda00047808d291a5623b40db81bf1eb2075401a8f9d007638cc01880cf007e3ea42d58d9109d500fe23f852f00da10b4384403b82d6109c14b403591da06fc02783d70f66422427540078076011401a800703a601547d380011e023e940258357007e457402e403f808a000478080351f4600fc00381d300aa3e9c0258357226a1eac0368a3f00b238ca033c2090dc213cc371855880bb33a40ac80b7022d012e01d80351f4601547d3800709b2000478080cd1c6605647958fad01ce11e403c403b806a3e8c0038fa9009600ec57e404b8a563e92022c045009638cc7d28059816e001a025c0351f46339c03482d30002001c0fb83ab018605c402a8fa703d22a9c0574045808a3cac1d58f9b0eb60b847d087a31f5d011605680551f4e00d47d1842100023c0401f800703a601fc07387e90f0e0114719804b010e3e72025c2911f1a089c7cd4045a13a1c3c0a54035808a3cac0008f01000e012c3f4915d0e9e00d402c80a7045e162c1d581251d9213342764059800e0114795804b00023c0407380551f4e13640e981f700fe34a46958a6f06ce03240668f9d1d9238cc02184cd233e0e441eb83190289012e29a8fa4808b01141de8fa502b23ea420b8045808a3ea40258f5900b207a405880551f4e001c0008f010756016c01880cd00da1c2402f82d30185016600380011e023cac02c8e3300620334036870906a63e9202cc04b03ee01547d3814d1d92133409a8afc809701147d4800700aa3e9c0008f0101d2157c3a087071c661d148ae81591e5610347d24045806a001c0e980011e020eac6948d2b0a7216340258e33008a07fc0648ec911da1334213919f071a0162022cd2b0e9a46c402288ed075634a426680011e02001c0e980350b1a012c719919f071a14e42138059861a0a5a022c0011e0200d476480450f21012e0188811115a1ec201ac0011e02068c0d5804a800f01547d3800709ae3e92003c0671f5201640408fa103a201547d3807f00023c040038e33006203343ad8034800f001c7d780811f420214049875b00b9024e0308fa4810b3eac03381f7000203447ce827103e205d202ecfab000e3ebc0408fa103a201547d3807f00023c041d5922923fa1c0c8d8914f0e9601747648043010a068c0d280991eb20acc0f680c305da081c7ce408583a201547d3807f0e061d2c3b580df0b160fac7ce405d83a2000478081ab0f22037c0fe82b31f3a0fdc009400781023e840e880551f4e01fc0008f010c6a0b9c0038ec9006e03240d5805d006a3e9403084230f3a23bc10f874b01be3e7201ac05b006901760338fa900b3105c7d240358ede2042003c0071f463eac1d58d291a56467c26680b5210e13b2003c0811f420b9c0e880671f5201547d3807f00023c04218850f006a38cc042805d000e3cac0498ec900b2029425883b912b61fea052c0551f4e10840008f01007e110c3c082af0222068c0d28c391eb101660338058812712cc421408580ce3ea401d80551f4e01fc0338fa901023e840e882e7006a38cc0008f010a1e10c47d58085019203447648f9d00860f5c7d68291099e3e3429885250b95021602a8fa700fe074417380351c6610840008f010a1e00fc8bc92290e0a1dfc8ab8443096212cc76483b90d3a068c1598769001e09bc7cd403580b61214066876f006902067d583ab1f36019c7d480551f4e3e942118fad08fa0bf43d48faf19ca2dd41058f9d18ee193c31e4067a4963eaa02ac0851d9202047b680011e0206ac0338fa3007e015404984b1014a38cc674842e810b130c04240b182b238ca042c0811eda024c02a408180ce3e8c02a80011e02055479580e701563eac7d28345081a14d439f878d0f4e11e47d64079881a14d439f878d0f4d019e0c5805580aa443c76440559f5200047808081006e019c7b680c9035601547d580791eb241fc7d1850f010a3cac3e8858b0b0902164dd887b0b0901e60338f6d00aa3eac0008f0103563ea407981f100f21c1409e40798e9e04ca033cfa900023c040338e33018e01e47ac81a901f501e6033848d010a3eac2d0858480cf03e47d28fa902a23cac23b8fa5083e0004780850f00c207dc01b807901ce14bc06580e51a6e02c40338787065a3e6c113834a81cb143c3c486c90b26153a065ca7b213e1c8202ac0011e023ea406481d3035616340ff907f0e9e3e8c89a8054810b) (q (ReplayFast.packedGroup 6 0x1b1c0ff85a3071e00dc035800f015a007c2c584b1138a0fbc3848ccf00b615dc26c87e905820454058801100b606ac1c781d3006e01ac3d087090e160fbc8d885a301921c3c36381ff001e13641608115016202b400f858b0962017e4b68fea802325b405b400f80f6007c0e981ab01921e8438786c703fe1c2c8d885a3138a1c4437886c307de1c2489f838f006e01ac3d5805f021e0454008800f01ce03b4075851119863b1c259824701560ff415b82f90c4646d426e8577016a0dd41b886a7027102d689f8269016902ae0e9806b1d8e44fc3b990e100b6217c15e8e0f09ba15dc05583cf054a186405ac0b501761af430a85ec817719a434f86150bd502d630985bd0d7e1aac33a40ab85be0ac41ee8cd50c3e04e4334837680bf074c0d580c90f421c3c36380ab015a007c38591b10b4627141f786c50e121dcc1c7803700d6016c05883fd015e017c05a82b905be460439d83dc816b335c15e82390169017e25a805f05c602dc3da815b05123f1205bcff502b63cda05ac0b50022042c22240b580f602d408840b180f603240d5803705760be4058834b00be042c19684b5016b10d431c40ad80f6007c0e981ab01921e8438591b10b460fbc384838f006e01ac02d80ad05760adc17c805f01620b0431184b5086a02d408782d7065a0d2a05ac10b004626f2058c111022a03ac1a540ad83a606ac1c7803700d60fdc15980ad0156004c7f484811fc902b601b81ab03a601ac1c783fd07ee0acc00980ac815f074c0d580c90f421c3c36381ff0e12333c01b806b0fd20d8c2bb83d508e102b60e981ab01921e8438786c703fe27143848ccf006e01ac3d581f7015e13742bb87e9015902be1e68ccf00b611c470783d50dea0d740ad8f32815b3cd40ad8fee803f01ec0e981ab0f4200dc03587ab00b6138400f80af08e102ae0e981ab071e00dc03580ab05f202b4057c2e707f902b617c80ad07fa0b7c7e540ad85f20fdc159801307fa0b7c7ea40ab80f6074c0d580c90f421c3c36381ff006e46d42bb8afc814f1b9c6228c3f02d60e7467186e7062a035429f82730539029600a807f80a61afa03dc82f00f601fc2b284ff104d027e31387e081373f947fc83f91ef9026664d8c9d0dc102561a78bc8812702ec2794081918604345c840758bfe180c5974053840209140298539002a04bc0498081046e0da44d2812b0276093c03a4035870a0cdc01a4093848a014c29c8015178a2ef46818cb1086208dc43e89f1020e2c644d2405380a604b201ac18d0822113431681290069014e04981070046005458c8052812714e400a88fb0132026c11b81850126340c218818f0129026e01188fb013626c204cc02311f626c429c80150131026e00a836881330dbc0404095983a04da049ce431639021e8c08a82810b47240d291f6803f074c270801e81031ddc06d40798b920bd2039c6a303dd01be09883ca80db2c744f6806780ce38741d0832f10d60d0a033cb3100160dea031c7c308623b2c1a8405d89ee309202cc30f0599013e1208e34809715b412f4049876a3ffa023c6ad0dc61264313859e808b3154015cdb508f6369a00ec73d0365001e70180068013138c313801d0aa6155c023804b0056157429990a90012000c0458595075e05c4190877b02323aca004c6270056138c00e8553158e011c0228039001201ca022c697003a189c104402b803a154c34386270d2e13a42d28066803b189c374802b00821a0485886270056010402c86e9003a1a3c02585b10032159c2b5804709c6011406d8ef511da115c0b9817b075e0e7c0a48dfb18723acc4ab804e808b09640154041935a1572015c627005614cc27186e900b2012c2d88567017e08dc274856b01362c8402380230dfa349c3af817302f630e43a1839f0cce08043d183c9008a255c6548041118a22bc44a8497205d00ae02c86e9009616c42b584e30ace189c05f80470d0217042e185d52162044c0158023073e08044f58aeb13a6223a015c1410055011e02c84e30096189c34b86e9008e157477a86870d1e1a0402487f50ace35fa023c6270dd20a44274825309c61a741498c530cce12ac143804b011601740238175187200045d48063002a08047e98fe91db6322c1b0806e80c730e446288af112a1e8c24b83c91eba3f3c7fd83bb10ed011e02386e900460a4c6298059009601742d885670116094c271869d050e1d7c3ef851f1aca16cc1068201182201b4031800080db22a442d88af06d6219a031c0630bce027c25b8f7c80c73d840d38f8080bb1ba4313829105260a1c271804b0d2e16940ac820922ea0e6202cc59b0c4e1ba42c4805d01161ce456083fb051e016202ec4e30956162402e86270dd2138c34b81f3012a00e433385990439017627186271c9e166c01184ab00963bfc28f858903e607c401c805d02ae1d7c0ba405d84b2008c149833902f1016604a866680ab0e4c4b2404f9952232a025c62709c62c8431386970dd2422402583830816199a025c6970c4e1ba427185a707310116527918112fd0106020848908fe40aa020c7951cd100fe10587d280772b445f881fb119500d6257825c805300a400e826280630ec436080f0800f099c178830a8003001c7b6803502a23e9471983b300023c04018803b00aa3e9c6a58fa48077001c7b6803503c63e9401f8fa90a56) (ReplayFast.packedGroup 6 0x1a5c34c8455099a12c4020806900b6002c34a829f0532001413d800302ce01b42ac858b045a072c04780171852120467c408f9942120460f4011801600446388c67056a31b2046c2f10c91010662a805b0006002c34b86991ae6347c0208455099a12c420a8c848113166c2ac40698d2a1a642d585588027000c34c80131219016e02d82850d2a19dc33d85f900d2304432180759a6234f2034c05b050a19dc33d85f902fd016e61e8d891afa01362408002808b121c00140298082000a005c029009a002c34b867b0cee1a542fc8661000900a60228028809b011402d400b808a002c014c28b051230f2005ce3f0052000c34b86950016001469883191822183c4a0400b809a002c022801518a9002e71f80450d2a002c60840679af6133463a40458052000c34b8699008211542588045099a031464240458d2e1a6422a84b10052000c24084cd018a31f2020c069005701cc015402980061a5c34c869b0566010401482911bd20112020c2b30082019c001806d233e0116022807380e610cc623407388f21204621406d990a31f42408c1a80cf0a2c14a86770cf617e434b869500ce362202dcc55009b0a546c4404180061a5c33d86770d2a0104026848100b60a2c2fc8067800a005460886611a61016e61a82b91859013668f82b91ab5010668a82b91a9d002e6188c470bd23162001c00b094e000c02080c100150106001802300b62c740268067100626c457f8b8306c2010400583a104fa1764000853904561f74656826d088210dc085805d0ead019e001804d00160e842ec85390785016e0338003801601343608aa30046002c0018b2f06be0132001c98113da0ca41a5804d1302016c448806d00062c744f688f1055501b632684ea800727b4194804d0006370a02dc9ed0652002c40b826115d901360208b24808f159c02d4041808e27b43538041165616e401189810016057c27a840115da13dc57e40419122011c4f68041163a0134597800b0046260441981ad15d9013659585ff12a101060208b2b0016001c02389ed0d4e22442dc8329196619d440b810709ea2bb4208852709d5011e1b0806d0bc2002c70e8b2f00ea117c328404180462602001c0231302000c55186df00161b440208b1d1cea2cbc36b8475121e2cac02380731122013440e8a5080e7002c71684a7162501360208b1d00161b5c36886df08ea129c010404780da0106020890f135e1b5c02340418c62002c36886df110a010427540479c06002a020c4a70015000e02080030016011c36083b1009a2cbc05380730c5a2c741c0837d00ea28d2039c041009a002c1d88c5309d5011e0208047165e0136018800a808f193400583b10d82117c1d34041873a002e598800b166201cc4f6403f849a0472019c32b069a0f048c0810702fa08dc6d98c111b5a3b1436f862d0681004e2a58088800f001c0048580800f1b8c0098007076a1bdc34089cb0522403470e8627008e393c1da835b000e0024023803f011d004e3138e4f000e0c4c70e804705021b8c05480410322001c1908e1d0c4e1b8c0548041051e027c24c867f0d060a447278313008e0a0419186890d6a002434b85c90c9a00cc026801302c202347088221032e0cc204fc1e51231013634b8a99009900ce00382910c4e393c1898e1d008e0a0419086890d6a00242e4864d0066027c1f6808d0025027e003868900820c840048697013e29da054cac1051e423a020c0410dc61bdc34089cb046e001c01180091c3a189c7278313008e0a0486a80a90e7627b45138467142102a63ec8d53137101fe28b8ab080830ed409180ab0662189c0048e4f000e0c8470e86e309321a0402089cb05220c4c023828106461a2435a85c90c9a027405780138152004c0cf807f011e02b2054c543015102be00386e309321a04344800900460c8470e8d6513960a4409180ab008e0234550875f077e05c2056ce67090240ca055c6e309321a046b290a9000e0c4c37184990d02272c14884e7028607d407a8170800f1b8c004800701ba13b437b867f0d02359426485ce800f189c3718cef076a1b8c14e8007053d02a676f8e670df640ca03fc19b03cd00ce01980d7233a14c2005c00b00fd02262a68b8280f71eec557403f8506198401f406b80f646d202fc07b0dfd017603d863a80b70cfc08d8522806f334c36b8dac803f2c1c01b805b17be017400f8bcf00be2f740358bd501522f6a035c3b519c61acc55b9067126d007e02d8bdf00d6098400f8b7a80d72f5402d8bdf076a00dc00f8b7b0aaa2eac233900a80bb016c5ef83b500ba2f3c306860317ba05745ea405d80b62f7c5d583b5006e017c5ee860717aa334c13085bf0dae2dec02e853280bf2eac1da81ad218a2dec34084f7184a359202dc03700b6002c398405b8d7e00de29c822917be0ed42ed8bcb0a822eaa00fc01f00b608dc01b8b07087a008c4d58241126e0c641da86fd094e21bc14f853909da096c3e788b080b7016c01bcbdf006e2d240448baa80b7007c0118e1d13561cec50a4037806e2f2c100800b1a7d00de271801f97ba2c1c3068d0d17b5004600882b905763512008cd07056e342a007c00f015a007c0e981ab01921e8438786c703fe162c38591b10b4612c44e2838f006e01ac23882f907fa02bc02f858b0021003e3d0870b2362074c0d580c90e1e)))) (q (q (ReplayFast.packedGroup 6 0x192095c02b025604e427a851a8273025c05283c5064e0cec04a884d019104ae1e2801f02560cd405b80af064e007c0be80c9069641d411b886301d902be01581470a3600ac057802b042a00ac2b581c3020e025c0528023016e04e43e180de828f1a441e5406781d202546de402b807e027c01586ef1b02019a04bc01f118e0324167843102cd01666d6813e8057025c02c802b09cd02be10a81c4814305f4416409d8142085c04e406f802a029201cc0b701060904037400d99b200e4006802300b501c600a90aa80b702dc08680d08073016c06f400d820e1b4c2b58219001a070c038817d033a443c01c81eb23ba0f8c2ee8d490c8e0a9a038c147020e1b4c2b580a90016134434e807080df0324041899501d500362b581070432070c05486d312b2003400c80af00de449401c40af843215ac08386d30152138c34e8c7909d2070c20c81eb015d016e180810700b6162209bc5b70ba2340c0a6813682cf39b40764165827e02fc052416181ce15d407440038916000a0afc47b0005056e23e800282af11e4001415388ce000a0a8c5410005053630680028297001c04540598c56016208fc83301c9045e01180b6822b04541208116819b04cc00180cd0a82163a066cab30027047c00980cc828b03ac023c0a7016d00fe06480e9003e04cc27f907901d900d63178553006a011c320803e828721c4052401d83f60072052c0a51809019e052806680d302940344033814a00ca02ac0a500a9025605280948283029416c403b814a00ea09fc0a5182104f60528274827702941994139814a09fa09bc0a50f7904d605282e8826702941884131814a2452097c0a508e504b6052887e825702942dd4129814a2012093c0a50fb50496052884a82470294538411f814a2eca08ec0a51475046e0528ab8823302944fd4117814a244208ac0a51311044e0528aa4822302945af410f814a22d2085c0a512d50406052896481f702944cc40f9814a281a07bc0a5124103d6052893c81e7029447e40f1814a2b42077c0a5183103b60528b6281d7029454b40e9814a2f22073c0a517e103960528a3081bf02945ce40db814a297206cc0a511ed035e0528a6681a7029443b40d1814a232a067c0a511a1033605288a8819702941118eeb180903260528c16817f180c00140bb83f601e64e6801e80c702940118321016e0c540418063180a09045ce8003087a01e2041c0a512a5018e0528321173a020c23985bf0046018c05b4083814a0c8423986351df6008c05b8315063e041c08688cb0426020c12c82910341020e6d68ec50dbe18b404140b7814a270a05ac2fb131902c621c8002815f2e8c06140ad8a7a000a055cb55000502a6376821906a901ce09f918080cf019c5ce8073020e04346b088ca80e71b340398b9d17e2313c5e440738c6215a403940a7a30208dc431400b801608c204fc00b0bdd02660058db6811f002c3f040898016285a03dc00b01ed01d60058d1880e7002c689406f80161eca036c00b0d2501a64e1832b152d019e01189c280b70c040f88553075e3322029c6070005010e120845c808310ec001402b83261f940e2402999660c14329401782ee231a00ac43d0005004e0fd85928023047c2e085c308a601ba005c00b002200a434a80131c7e0a3402980751821002e00880290d2e19ec33b8695001600546e380050bea0a346c14015802200aa005c015002200a400586d50db6199c06e8460802b004c008800b0db61b5433380290dba05bc0b485b10b39004e008800b0db61b5433386970cf619dc34a8d890be60012008c01700261b6c00582cb0021004e1498028802300a400b816f0006005434b86950d3200440098943124210f403980411b45004e014801700220ebc02180d3013a05bc00180150c6a1a5434c805b00ce004c03984e319e601ec5cc4067801635b415a8d5480b7000c68d808f1a3e345c271853d19e50046014801702c605bc02d80150dba072400880030d2a1a6434d892105b2329429e892c80b7005c0b48028802b0054001805b002e00a40b78dc680b7151468b40418d2e1a6469c40179b12005c34a80030d3235f423e806c802f1a5c36d86dd0052037402084ef0962000c2c5867b0cee1b5434a8d89000a016c0338d7d0bf211f41788d830186059403481cb0132005c678405b9b12000c23c8d7c80831a5c34a869909c6000c6c484551af60054080402b8016348a014c02b00b6010427180288057343c015405b805614e40018da50056010434b86950d32115427187fe805700ac0448c4c805700ac014c0030d2e1a6422a80291ab900ae02d802b0005022634c802980521a54044405b8962002c34b86990d36016c6b384cd18fa031415982bb08b6345202dc04109c61a640018481080e371a014c0410d2e1a5434c805b000600a46ae845509c61ffc6d784810329023e6878d1a80531a6434b80290d2a01041288454805300a402d40738a7a345a036c5591b05016e628805b184601b4626852d1a2d01b634a86990ab2010434b869909c6000c22a807318a9016e61e86dd0daa1a5434c815b02a631342d887fe808301b4020805b0006027c05480a7099a023a054c483090e3132053cc430912368a04fc04100b6000c27780d9011f1b6c00582d10d2e1a5400a808e80db0104001806d00e5023e00882e480db) (q (ReplayFast.packedGroup 6 0x154020803c80ab020c0b380a4807b0284052402b80aa00ac01e805582b602940a6802f01de138c01d859701cd013e1e883d3014a03bc025c2dd047a090c010810900bd00f60178017026a04fc01e83cd072a0e7c1c3403d826a04fc008803d1ffe0acc258804b009e39a40af80c51dc223b4813404f8ada05bc0b1816c80970acc2b684b104ee0a341428e6900ae031447f83f31dc100f60178017014a0fb44ce827d07e217dc05e80c9047e3672007c107001d00be00882a901d2007c0b080e702a2163a015c023014a032405b805b1961007603e8011822e004406883470039004601e802b01d600f4053803d005e193400880a909d500f6008803d13e60bdc0318655005d00f606f80e7007a019402585bf002238943e28107009e096402a8533086242ac074405584260ebc36b86df0c5a02740e4404f84260ebc6d68ec50dbe18b416282c8809700bc3268047825e04ea01ec067005e0224052402f805e0ebc008402f809600f40238117046e00ba025c0ef0022011c08b83df1a4e03e402a404780222d1c077403d802203bc693801101de2c140528023007a03ec0e380f704821ffc2ac8f8e807b03bc0088b05014a005402387ff215600f2023c0ef1a4e004201ec0ef00222c140528015038e2d1c01183210a2e05041028511085200f4120823b0cd619cc27d84fd02ca049c02e829703721cdc1328373020100e67128029802a00a2010c30303f2100a008c01100420342019c0b7009e020a010c023003b037c07480b7042222ea008c021003a012c07880df01da00440418379079a00cc63080ea806703c4008808301920bfc1db8023016e00e401980a48023005c0758023016e460411b801105ee032402380a50c5e0b2a008c01701d6008c05b91f7020e03c4008840303ee023a023c14d09b5002e02380a500b6460400540478046011c005404b8046002c02380c90046002c00e8083054a02dc02580f101ae417a025c0c91b6604fa005c00b01d500d6029900e803b0074077400b8196002a010c0210016032c03281170022037c0768115042a041c047402181e20e5407581170022089200ec021003a037c07490ab0a76039a010c0df004602dc00480a50042460411b8241148e020a010c009003a03ac6ea800501a10076011801d021600840798017023a00d409691f6806b008c00e802101e6005c0858ab100d201ac0894021803a008c0858431006a008408e8059230100d6011801d156204b45598c4f006a046a00ec0df022e0074010804b00d203b4035c62b086210fc052853119ba03aa034c2cf00dd012e011801d009600840348035010d01a621882371dea019e052805b8482020a025c0830b160194218804b00b308dc1208ef50149012e034834a803b012c06f805b0862020c0118059016e0074068405b806a037a02cc0231362043c07a8e21102a029411b8ef48097037c00b8023016e012c02d8059189e048a02dc023016e47dc011805a8097005c01180b70096016c8fb404b950600d6004806e803b043400e402fa30201641a8400382a6014c0014029829a10a2007c431073500061d1886b1c061b8c0008e5d201e057c80384eb096213340598cdb04ad000670186e31b2614e443580c107460e746c385870002395480684eb008a400c25e900909b2133476b80c7005e12c45fb80b31efa3f940e9806b001e031417c807e800321ac70186e309d612c41d18d870b0e364c0ab804d1ca6396c26684bd1bbe395c0148001178200d429a87331c0e06040a781550e3e37d42d18e1e8003178c2f38e5f011a000201aca5f178100a624f8cbe802f00a404a801680530cec0254017806a0324072802301d200ac07880d1002e029405b80290176039a025c035004602dc00b80a5005603c40688db107960f14839817d079a0ff41ff82f70076159c2b08389046e06c201ac023002e029401580b701be016c00a87c2802f045c01a802b01a2005c06f4035804602dc01580d101e218bc1a3804b067608d419f81af01ce159c01a404b823200ac05b80d101be039419480e90192045439d8107046e012c076801f00ce13fc24b85b320ea028c0d48968823300ac05b811f01a1045665980e482230d1c08c81150e7503e6659834700b501561a3805501f2007c27c81290a25035e11b8241117e029202dc05b01bd034e7fb815f1ff102be0208cf48143201c064408f819202840e1408b8926029202cc0d3021a035a008c56b0022016407387d50b1d01662b780de802315ac099400b8042002c00f801101be13e400280c901ca008c05b873b065208dc66a80588043022c002400b8676002c1e383cd0256379c0a3400b832600ac00286cd00160a8c045849b0dde3904116400b82fa00ac04786cd0042002c064801f0022037c27c812b20ea044c0578110802300140b482370aba1a3c008416980461b340b4800b00c905a6002814b025602dc07880ef0e7602bc07241678482045a0a3c0ef06f203c2002c065004602dc052812b0482001406580ed00821172044c14d05b9001609580a5000a03946f98116800b0cec01180890d9a002c09580a5016e03c407788711be60de40028acb01c904e617f814d0cad032e36b802b019504ae0158082815f0cec1b24065804200ae0648023016e00ac05480f1015e007c07484ff02fa41d4076812b079a) (ReplayFast.packedGroup 6 0x2c29c8df31b1624bc00480990f9e22aa00bc539005a2dbc0148bc6801b002c016800b0a7200345108071141100360108153001a005c5c5400d806213dc1948021001a33545ff4031801614e401189b5005a266c03889a480430014005853917f200b45c8807117810036005853900e10016017805f09d6003402f802f000a33b418b84f2800b017c01780930026361c00280c300460374070805102e1004e0718034801b017c00585390046011c0068c0300960082006c013008e002c29c800d0062165c0fd88bc8097005446487cf138100360058539005200344504013805e004a023c02d0015010e8039003009a394a01cc0d31ca100be020800b80a6012c021802f009600e40a98047009600e4005801280970154025804e80ab015402b809b101a056c3d2405781c6013a02ac04700ae2fda002c03d0b8d000e02a8015000500060008004800f001c0024037806e001202fc15d0009017613c800480b7334c0024059a18a001202bc7390009000e0018a8680ab000c53440539b260012027ca7f0009012e00188348093000c16340478bb60012021c5d9000901062ab8004807f1abc002403d8d5a001201dc6e3000900e60018ab2806b000c192403389320012018c003157d00be0018ac4805b15540024021801a227200fc3b50009004e00280130dc6001c5f1801f017e1be45f4401f800a004c0d68005003e004c0038be31706005401189b10dc6387450d8df3127e01d41da8105200d007e00180050026387409083ed0091004e0118bef003e004c5f78b83004200b42188aa9059e18b449f8cfb17d2014c0018bef15761eec31b8bea805b2e0c5da80ad215500865c18bef17c600540a68d0317d5004e4d888b70026003408687c5015a2ed200fc005176a09841da8be902a600d2009c00504c22fa45f7805312a22faa006c00316de00340098b82803b054c00bc0bf201d004e0a887bf156100362538004800700141d88003003a00540588431001a004c00b8023003e0c6c6278bbc803f001400b801f187e14e4017889711762d0a00ec021002600c400e8b9100a602e4328401d804200b2001c003002600740108b9a805b004c5cd4003802600745b78005003a004c0188c3f0a72000c5c8401d805a005c455801d000900b6002801f187e14e43e7400d806600b4010800d086200bc275400d800a00b40098b83001a1f2c61f4033800a00b40098b83001a30fc29c80328043008400240338156145c00a8bac801b003400b801f00262e0c08688b6805737d4784804d1e19005e1098b47002e00b42754017800a2d1c66c8d87000a1b9c66c809f002e095200fc01f0046004c015899a803f008c009801f0162266a00fc023003e262a018c6c10009007e0118013133600ac218801f004626d4017c00519a21a04757402d99b20012015c005187e14e401190ab1349007e002801f00433874018401f800a008c0098cd91362007c01c899a803f008c0098997002a00140098023132e268400ec359187d005e1ce800480273a240024011800a1ab46a1400f9b0e2fdc016400b82a2402a004cbc1168602bc5de40058016039c0118005001e00240178011002e034407580b70aa60e14076804b09ea007c1f480c8801f001404b8008801700240028097005e162c0664009804600bc078801f000a002c004814b02c20074002814b0012004a005c00f010603bc00580e901da0de41e684ff019241d40be83c8803b001400480e701a20544591400f803a0012005c083000a03ac005800901d205840a584ff1a3a0342005c0eb000a02dc03980e515be011a002c05900160294017800f0042053401580e901da039c07781510082008c05b85970076001401980ea805700f40108165014a05340178017072a00ac020806101dd00ae00580ec80430084007801f02c200ac05285cd01d2039c0a885368043002c02b400f80420044007803d00160f3451582ac807b020c06481170016029407680411d050086007801102060082019c45d07160152010c021004600f405b4021804602dc0528021005e005c0058033022201040214033814a00840088567028605944418a38804300bc00b8082801f00bc0078017000a00cc02c400f8046003c01f802100aa460201fc059014a033c09c89c08043002c05280d901b604c40208d6e801f004405b80910016016405280d10212049407680eb01de01048c0805b016a008411e824307a6007c24784b4801700bc005800f01d2039c01d8078801f045c00f84e30016003c05280ef029a00bc00b8059056600fc068802101d213fc0278d1d01d5013e0ef80a505ba08f427f8579024a03ac0c18c9f07a2013c2b2849d07b500fe0178017007b0164068805b01d5003e01180b70192138c04180a50482004409b800f06a1002e0058116805700ac0028117007a00fc1a38144807f00fc008802b012200f6015800501d6020c04581168057008c01780f101a200ac05b803d00be0172030cd9d046e028202fc02f002e460402d8237072a367409e405d805600bc00b80ea807b00bc015801700b2008c05b80d101d6029401780e901de02d402d83cd072a0f4c1cf83870079016e04283fe80b300bc078404b8ef20042019c02301a2029401980ee807b018409f840f08d611a4025402b805600f4052405781da0104052403d81da))) (q (ReplayFast.packedGroup 3 0x1d52001c00b0082361c0498003001a240c14e4003800a000c17780488007002c002814f0082003400780050016004401e80330d9e00b400680250032009c07e80ff15c201b42df83090086000c01c40118016001402080110292009404982808023002c0208d86801b00140ac800a800b005c0028007005e004c01e805b0b7e0044367800c8027004c03b8005005e001c2794013800a005c1298007005e024c0094017800a005c01b8e4f06b6001c017859c802f001401780070c5a13aa009c01301a9003613d828709d6361c19e807b129605c2002c03100420014005800d177a02fc00b803b005a00265b78a11002a) (q (ReplayFast.packedGroup 2 0xec0058023005a003c00280bf003a00244d24005801e000c002800b02b2053c02f802b005a008c4dc8b91010200540068042801f000c002800b02b2053c02f802b005a001c0118bbd17f20c6c0a9800d201e39540228042801b0014005814f02aa31bc0e0800302b200b402f80070046006c22a835b18b6) (ReplayFast.packedGroup 0 0x7c001805d000600fc02c859d0002000e001805f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36931 : (runProg 6 (evenMask 217) (s36931,get4 s36931 0) p36931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h85 h94 h99 h100 h103 h104 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s36931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4482 u100 100) u109 109),(R Z7740 u28 28),(R u1 Z5 1)⟩,⟨Z782,Z5467,Z782,Z782⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5860,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2668,(R Z6746 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z247,(R Z4992 u100 100),Z247,Z247⟩,⟨Z969,Z5570,Z969,Z969⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨(R u121 Z2955 121),(R Z6868 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5248 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,(R (R Z5682 u100 100) u109 109),Z1198,Z1198⟩,⟨Z2105,(R Z6344 u116 116),Z2105,Z2105⟩,⟨Z3325,(R Z7097 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z606,(R (R (R Z5362 u63 63) u100 100) u127 127),Z606,Z606⟩,⟨Z1379,Z5772,Z1379,Z1379⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),(R Z6548 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3637,(R (R Z7451 u28 28) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4610 u107 107),(R (R Z7768 u28 28) u116 116),(R u65 Z26 65)⟩,⟨Z808,(R (R Z5498 u63 63) u127 127),Z808,Z808⟩,⟨(R u1 Z1666 1),Z5960,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6785,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5020 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1025,(R Z5596 u100 100),Z1025,Z1025⟩,⟨Z1894,(R Z6142 u99 99),Z1894,Z1894⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z476,Z5275,Z476,Z476⟩,⟨(R u84 Z1226 84),(R Z5699 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2183,(R Z6396 u116 116),Z2183,Z2183⟩,⟨Z3382,(R Z7170 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5387 u107 107),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u84 Z1429 84),(R (R Z5790 u107 107) u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2489 104),Z6608,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3756,(R Z7588 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4695 u117 117),(R Z7806 u116 116),(R u1 Z45 1)⟩,⟨Z882,(R (R Z5523 u100 100) u107 107),Z882,Z882⟩,⟨Z1732,Z5996,Z1732,Z1732⟩,⟨Z2858,(R (R Z6822 u85 85) u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z330 71),Z5048,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5643 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1953 104),(R Z6208 u99 99),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3116,Z6938,Z3116,Z3116⟩⟩,⟨⟨Z519,Z5298,Z519,Z519⟩,⟨(R u121 Z1279 121),(R Z5722 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,Z6446,Z2247,Z2247⟩,⟨Z3441,Z7268,Z3441,Z3441⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5416 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z6668 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3955,(R Z7621 u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,Z5545,Z910,Z910⟩,⟨Z1768,Z6036,Z1768,Z1768⟩,⟨(R u104 Z2914 104),Z6848,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5217,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1145 7),(R Z5665 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6272,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7007 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5323 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1341,(R (R Z5751 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6496 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3517,(R (R Z7360 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R Z5447 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,Z5841,Z1582,Z1582⟩,⟨Z2613,Z6723,Z2613,Z2613⟩,⟨(R Z4322 u100 100),(R (R (R Z7671 u85 85) u99 99) u116 116),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R Z7748 u28 28) u99 99),(R u1 Z11 1)⟩,⟨Z788,(R (R Z5472 u63 63) u127 127),Z788,Z788⟩,⟨Z1639,(R Z5864 u117 117),Z1639,Z1639⟩,⟨Z2674,Z6756,Z2674,Z2674⟩⟩,⟨⟨Z270,(R Z4996 u100 100),Z270,Z270⟩,⟨(R u84 Z1001 84),(R Z5577 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1838,Z6100,Z1838,Z1838⟩,⟨(R u121 Z2959 121),(R Z6879 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z446,(R (R Z5254 u100 100) u117 117),Z446,Z446⟩,⟨Z1206,(R Z5687 u100 100),Z1206,Z1206⟩,⟨Z2136,(R Z6356 u85 85),Z2136,Z2136⟩,⟨Z3351,(R (R Z7130 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z620,Z5371,Z620,Z620⟩,⟨Z1390,Z5777,Z1390,Z1390⟩,⟨(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3647,(R (R Z7472 u99 99) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4626 u109 109),(R Z7778 u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5504 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5970,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2812 126),(R Z6791 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5027 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1038,Z5610,Z1038,Z1038⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6168,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5281 u107 107) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),(R (R Z5703 u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,(R Z6410 u28 28),Z2188,Z2188⟩,⟨Z3388,(R Z7200 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z5395 u109 109),Z657,Z657⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5794 u107 107) u109 109),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u104 Z2497 104),(R Z6624 u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3800,(R Z7593 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4722,(R Z7817 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R Z5527 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,(R Z6004 u99 99),Z1744,Z1744⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6832 u99 99),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5055 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5648 u117 117),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u104 Z1961 104),(R Z6228 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z3121 u116 116),(R Z6961 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5306 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1296,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1296,Z1296⟩,⟨Z2254,(R (R Z6456 u28 28) u85 85),Z2254,Z2254⟩,⟨Z3447,(R (R Z7276 u99 99) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z704 u94 94),(R Z5422 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2560,Z6700,Z2560,Z2560⟩,⟨Z4098,Z7631,Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4965 u63 63) u127 127),Z141,Z141⟩,⟨(R Z938 u20 20),(R (R Z5550 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,Z6048,Z1779,Z1779⟩,⟨(R u57 Z2939 57),(R Z6854 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5221 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5669 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2076 104),Z6296,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3304 126),(R Z7016 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z589 76),Z5327,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1358,(R Z5755 u107 107),Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R Z6508 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z7404 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z5451 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,(R (R Z5846 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2632,Z6728,Z2632,Z2632⟩,⟨(R (R Z4367 u63 63) u127 127),(R (R Z7695 u28 28) u116 116),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4550 u63 63) u127 127),(R (R Z7753 u28 28) u99 99),(R u1 Z16 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1651,(R (R Z5868 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2683,(R Z6762 u116 116),Z2683,Z2683⟩⟩,⟨⟨Z290,(R (R (R Z5001 u63 63) u100 100) u127 127),Z290,Z290⟩,⟨(R u84 Z1008 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1874,Z6114,Z1874,Z1874⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),Z5266,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1213 84),(R Z5691 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6368,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z7145 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z626,Z5375,Z626,Z626⟩,⟨Z1421,(R (R Z5782 u63 63) u127 127),Z1421,Z1421⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6576 u99 99),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3663,(R (R Z7529 u28 28) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4650,Z7793,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z5508 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u126 Z2818 126),(R Z6804 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,(R (R Z5616 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R u121 Z3059 121),(R Z6915 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z485,(R Z5285 u109 109),Z485,Z485⟩,⟨(R u57 Z1248 57),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R Z6422 u99 99),Z2200,Z2200⟩,⟨Z3415,Z7226,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5402 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5799 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2503,(R Z6640 u99 99),Z2503,Z2503⟩,⟨Z3825,(R Z7598 u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4934,(R (R Z7828 u99 99) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,Z6018,Z1757,Z1757⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6839 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z342 7),Z5206,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),(R (R Z5652 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1966 104),Z6244,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3197 126),(R Z6976 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5311 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5741,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2280,(R (R Z6468 u85 85) u99 99),Z2280,Z2280⟩,⟨Z3472,(R Z7297 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),Z5429,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,(R (R Z5828 u109 109) u117 117),Z1555,Z1555⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6712 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4249 u63 63) u127 127),(R (R Z7648 u28 28) u85 85),(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4972,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z943,(R Z5557 u107 107),Z943,Z943⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u57 Z2946 57),Z6859,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),Z5228,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),(R (R Z5673 u100 100) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6310 u28 28),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3317,(R Z7032 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z593 76),(R Z5353 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5761 u109 109),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u126 Z2394 126),Z6524,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,(R Z7421 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R Z5455 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1603 u127 127),(R (R Z5852 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2657,Z6733,Z2657,Z2657⟩,⟨(R (R Z4418 u63 63) u127 127),(R (R Z7716 u99 99) u116 116),(R (R Z4418 u63 63) u127 127),(R (R Z4418 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4582,(R (R Z7764 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z800,Z5492,Z800,Z800⟩,⟨(R Z1656 u94 94),(R (R Z5872 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2732,Z6780,Z2732,Z2732⟩⟩,⟨⟨(R Z294 u69 69),(R Z5012 u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5588 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1883,Z6128,Z1883,Z1883⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6889 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z5270,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1221 84),(R Z5695 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2164,Z6380,Z2164,Z2164⟩,⟨Z3375,(R Z7155 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z646 u69 69),Z5380,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1425 84),Z5786,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2482 104),(R Z6596 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3725,(R Z7562 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4674,(R Z7797 u99 99),(R u1 Z41 1)⟩,⟨Z869,(R Z5517 u117 117),Z869,Z869⟩,⟨Z1723,Z5986,Z1723,Z1723⟩,⟨Z2828,Z6812,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z320 71),Z5042,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z5636,Z1082,Z1082⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6200,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6925 u99 99),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z509,Z5293,Z509,Z509⟩,⟨(R u121 Z1271 121),Z5715,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6438,Z2242,Z2242⟩,⟨Z3425,(R Z7253 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z682,(R (R Z5411 u63 63) u127 127),Z682,Z682⟩,⟨Z1459,(R Z5804 u107 107),Z1459,Z1459⟩,⟨(R u57 Z2518 57),(R Z6650 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3868,(R Z7610 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4941,(R Z7838 u116 116),Z88⟩,⟨(R u84 Z906 84),Z5536,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1761 u100 100),Z6026,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u104 Z2907 104),(R Z6844 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5212,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1137 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6260,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),(R Z6997 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5317,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1337 u94 94),(R (R Z5746 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6484 u85 85),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R Z5443 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u63 63),(R (R Z5833 u109 109) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2608 u116 116),Z6716,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4302,(R Z7656 u85 85),Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z5564 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1821,Z6068,Z1821,Z1821⟩,⟨(R u121 Z2950 121),(R Z6863 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5234 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R (R Z5677 u100 100) u107 107),Z1184,Z1184⟩,⟨(R u57 Z2089 57),(R Z6322 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7059,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z597 76),(R Z5357 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5766 u109 109),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2412,(R Z6536 u28 28),Z2412,Z2412⟩,⟨Z3610,(R Z7437 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z772,Z5461,Z772,Z772⟩,⟨Z1614,(R (R Z5856 u63 63) u127 127),Z1614,Z1614⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6741 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨(R Z4470 u100 100),(R (R Z7734 u28 28) u99 99),(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4485 u100 100),(R (R Z7741 u28 28) u99 99),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),Z5468,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5861 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2669,Z6749,Z2669,Z2669⟩⟩,⟨⟨Z267,(R (R Z4993 u100 100) u107 107),Z267,Z267⟩,⟨(R u84 Z997 84),(R (R Z5571 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1832,Z6092,Z1832,Z1832⟩,⟨(R u121 Z2956 121),Z6870,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5249 u100 100) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1202,Z1202⟩,⟨(R u121 Z2117 121),Z6348,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7105 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z609,Z5363,Z609,Z609⟩,⟨Z1384,(R (R Z5773 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),(R Z6554 u28 28),(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3642,(R Z7461 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4614 u107 107),(R Z7769 u99 99),(R u65 Z27 65)⟩,⟨Z811,(R Z5499 u117 117),Z811,Z811⟩,⟨(R u1 Z1672 1),Z5962,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6786 u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5022 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1027,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1027,Z1027⟩,⟨Z1895,Z6148,Z1895,Z1895⟩,⟨(R u57 Z3022 57),(R Z6894 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5276 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1227 84),(R Z5700 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2185,Z6400,Z2185,Z2185⟩,⟨Z3384,(R Z7172 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z652,(R Z5388 u107 107),Z652,Z652⟩,⟨(R u76 Z1430 76),(R (R Z5791 u107 107) u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2490,Z6614,Z2490,Z2490⟩,⟨Z3757,(R Z7589 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4702,Z7812,(R u65 Z62 65)⟩,⟨Z884,(R (R Z5524 u100 100) u109 109),Z884,Z884⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6823 u85 85),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z5050 u63 63) u127 127),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1114,Z5645,Z1114,Z1114⟩,⟨(R u104 Z1954 104),Z6212,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3118 u116 116),(R Z6939 u99 99),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z520 76),Z5301,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,Z6448,Z2248,Z2248⟩,⟨Z3443,(R Z7270 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5417 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1485,(R (R Z5812 u107 107) u117 117),Z1485,Z1485⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4062,(R Z7628 u116 116),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4957 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5546,Z915,Z915⟩,⟨Z1770,Z6040,Z1770,Z1770⟩,⟨(R u104 Z2920 104),(R Z6849 u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5218 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1146 7),(R Z5666 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2070 104),Z6284,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3301 126),(R Z7009 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z586 76),Z5324,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1352,(R (R Z5752 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6500,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3519,Z7367,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R Z5448 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,(R (R Z5842 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2619,(R Z6724 u99 99),Z2619,Z2619⟩,⟨Z4330,(R (R Z7687 u85 85) u116 116),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4514,(R (R Z7750 u28 28) u99 99),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),(R Z5474 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1640,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1640,Z1640⟩,⟨Z2677,(R Z6757 u99 99),Z2677,Z2677⟩⟩,⟨⟨Z287,(R Z4997 u100 100),Z287,Z287⟩,⟨(R u84 Z1002 84),Z5578,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1839 u40 40) u164 164),Z6104,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R u121 Z2960 121),(R Z6881 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z450,(R Z5255 u100 100),Z450,Z450⟩,⟨(R Z1207 u20 20),(R Z5688 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2140,Z6358,Z2140,Z2140⟩,⟨Z3352,(R Z7133 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R Z5372 u63 63) u127 127),Z621,Z621⟩,⟨Z1391,(R (R Z5778 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2454,(R (R Z6564 u28 28) u116 116),Z2454,Z2454⟩,⟨Z3649,(R Z7484 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4642 u109 109),(R (R Z7780 u99 99) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z825 1),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5972,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),Z6792,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1044,Z5611,Z1044,Z1044⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6172,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R Z3043 u63 63),(R Z6899 u116 116),(R Z3043 u63 63),(R Z3043 u63 63)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5282 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z6412 u28 28),Z2194,Z2194⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R (R Z5396 u63 63) u109 109) u127 127),Z663,Z663⟩,⟨(R u84 Z1435 84),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u104 Z2498 104),Z6628,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3821,(R Z7594 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4729 u63 63) u127 127),(R Z7819 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R (R Z5528 u100 100) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z6008,Z1746,Z1746⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6833,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5056 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u104 Z1962 104),Z6232,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3123 u116 116),Z6963,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5308 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5733,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z6460 u85 85),Z2256,Z2256⟩,⟨Z3469,(R Z7288 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z5423 u109 109),Z705,Z705⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2576,(R Z6704 u116 116),Z2576,Z2576⟩,⟨Z4102,(R (R Z7633 u28 28) u85 85),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4967 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5551 u107 107) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,Z6052,Z1782,Z1782⟩,⟨(R u57 Z2940 57),Z6855,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z395 1),Z5222,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),(R Z5670 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6300,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 Z3305 126),(R Z7018 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5350,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1359,(R (R Z5757 u107 107) u117 117),Z1359,Z1359⟩,⟨(R u126 Z2390 126),Z6512,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,(R Z7409 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z5452 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1600,Z1600⟩,⟨(R Z2636 u179 179),(R Z6729 u116 116),(R Z2636 u179 179),(R Z2636 u179 179)⟩,⟨Z4369,(R Z7696 u28 28),Z4369,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4554 u107 107),(R Z7755 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z796 76),(R Z5483 u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1653 u94 94),(R Z5869 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2689 u20 20),Z6764,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z291,Z5002,Z291,Z291⟩,⟨(R u84 Z1010 84),Z5584,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,Z6116,Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z6886,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5267 u63 63) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1215 84),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6372,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩,⟨⟨Z628,Z5377,Z628,Z628⟩,⟨(R u84 Z1422 84),(R Z5783 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6580,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3666,Z7531,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4666,(R Z7794 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5509 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1713,Z5980,Z1713,Z1713⟩,⟨(R Z2821 u117 117),(R Z6808 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),Z5037,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1076,Z1076⟩,⟨Z1931,(R Z6188 u85 85),Z1931,Z1931⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6922 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z486,(R (R Z5288 u109 109) u117 117),Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5708 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,(R Z6424 u99 99),Z2206,Z2206⟩,⟨Z3417,(R Z7227 u85 85),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5403,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1439 76),(R Z5800 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,(R Z6644 u99 99),Z2507,Z2507⟩,⟨Z3850,(R Z7603 u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4935,(R (R Z7830 u99 99) u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z5533 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,Z6020,Z1758,Z1758⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6840 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5207 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R (R Z5654 u100 100) u107 107),Z1129,Z1129⟩,⟨Z1969,(R Z6248 u85 85),Z1969,Z1969⟩,⟨(R u126 Z3198 126),(R Z6985 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5312 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1322,(R (R Z5742 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u76 Z2281 76),(R Z6472 u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5430 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1556,(R Z5829 u109 109),Z1556,Z1556⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6713,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4250 u63 63) u127 127),(R (R (R Z7650 u28 28) u85 85) u116 116),(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4973,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z944 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1790,Z6060,Z1790,Z1790⟩,⟨(R u57 Z2947 57),Z6860,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z5229,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R (R Z5674 u100 100) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6312 u28 28),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3318,(R Z7034 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5354 u100 100) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5763 u109 109),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2401,(R Z6526 u116 116),Z2401,Z2401⟩,⟨Z3606,(R (R Z7427 u85 85) u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z751 71),Z5457,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1604 u127 127),(R Z5853 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6735,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨(R Z4434 u107 107),(R Z7728 u116 116),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4590 u107 107) u109 109),(R Z7765 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z801 76),(R (R Z5493 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1658 u94 94),Z5954,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2735,(R Z6781 u85 85),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u69 69),Z5016,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5591 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1885,(R Z6130 u28 28),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6890,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z5271,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,(R Z5696 u100 100),Z1222,Z1222⟩,⟨Z2173,Z6386,Z2173,Z2173⟩,⟨Z3376,(R (R Z7156 u99 99) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5381 u63 63) u127 127),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u76 Z1426 76),(R (R Z5787 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2485 104),Z6600,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3729,(R (R Z7568 u28 28) u85 85),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4682,(R Z7799 u99 99),(R u1 Z42 1)⟩,⟨Z871,Z5519,Z871,Z871⟩,⟨Z1724,Z5988,Z1724,Z1724⟩,⟨Z2829,Z6814,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z321 71),Z5045,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R (R Z5637 u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6202,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6935,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5294 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z5716 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6440,Z2243,Z2243⟩,⟨Z3427,(R Z7254 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z683,(R Z5413 u117 117),Z683,Z683⟩,⟨Z1461,(R Z5805 u107 107),Z1461,Z1461⟩,⟨(R u57 Z2524 57),(R Z6652 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3931,(R Z7614 u99 99),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4950,(R Z7849 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R Z5538 u117 117),Z907,Z907⟩,⟨(R Z1762 u100 100),Z6028,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2908,(R Z6845 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z366 71),(R Z5213 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6264,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5319 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1338,(R Z5748 u117 117),Z1338,Z1338⟩,⟨Z2306,(R (R Z6486 u85 85) u116 116),Z2306,Z2306⟩,⟨Z3503,(R (R Z7355 u28 28) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z5444 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u63 63),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2610 u116 116),Z6718,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4305,(R Z7657 u85 85),Z4305,Z4305⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,Z6072,Z1822,Z1822⟩,⟨(R u121 Z2951 121),(R Z6865 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5235 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R (R Z5678 u100 100) u107 107),Z1191,Z1191⟩,⟨(R u57 Z2091 57),(R Z6324 u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,(R Z7072 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z598 76),(R Z5358 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1372,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1372,Z1372⟩,⟨Z2423,(R Z6538 u28 28),Z2423,Z2423⟩,⟨Z3613,(R Z7442 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z774,Z5462,Z774,Z774⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5857 u117 117),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6742,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨(R Z4473 u100 100),(R Z7735 u28 28),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4486 u100 100),(R Z7744 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R Z5469 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1637,(R (R Z5862 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2671,Z6751,Z2671,Z2671⟩⟩,⟨⟨Z268,(R (R Z4994 u100 100) u109 109),Z268,Z268⟩,⟨(R u84 Z998 84),Z5575,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,(R Z6094 u116 116),Z1833,Z1833⟩,⟨(R u121 Z2957 121),(R Z6872 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z5251 u100 100),Z436,Z436⟩,⟨(R Z1203 u20 20),(R (R Z5684 u100 100) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6352,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3327,(R (R Z7116 u85 85) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z615,(R Z5364 u107 107),Z615,Z615⟩,⟨Z1388,Z5774,Z1388,Z1388⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z6556 u28 28),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3644,(R Z7466 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7772,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z5500,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5964,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6787,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5023 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,Z5606,Z1032,Z1032⟩,⟨Z1897,Z6154,Z1897,Z1897⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5278 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1232,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1232,Z1232⟩,⟨Z2186,(R Z6404 u85 85),Z2186,Z2186⟩,⟨Z3385,(R Z7178 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R (R Z5389 u63 63) u107 107) u127 127),Z653,Z653⟩,⟨(R u84 Z1431 84),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u104 Z2491 104),Z6620,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3765,(R (R Z7590 u28 28) u99 99),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4706 u63 63) u127 127),(R Z7813 u116 116),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),(R Z5525 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1736,Z6000,Z1736,Z1736⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6827 u85 85) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z5052 u117 117),Z334,Z334⟩,⟨Z1118,(R (R Z5646 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1957,Z6220,Z1957,Z1957⟩,⟨(R Z3119 u116 116),Z6943,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5302 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1282,(R (R Z5728 u109 109) u117 117),Z1282,Z1282⟩,⟨Z2250,(R Z6450 u85 85),Z2250,Z2250⟩,⟨Z3445,(R Z7274 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z702 u94 94),Z5418,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2547 121),Z6692,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4086 u107 107),Z7629,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z5547 u117 117),Z917,Z917⟩,⟨Z1771,Z6044,Z1771,Z1771⟩,⟨(R u104 Z2924 104),Z6852,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z387,Z5219,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5667 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2071 104),(R Z6288 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3302 126),Z7013,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z587 76),Z5325,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1353,(R (R Z5753 u107 107) u109 109),Z1353,Z1353⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6504,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3521,(R Z7370 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R Z5449 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,Z5844,Z1585,Z1585⟩,⟨Z2620,Z6725,Z2620,Z2620⟩,⟨(R Z4338 u109 109),(R (R Z7690 u28 28) u99 99),(R Z4338 u109 109),(R Z4338 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4530,(R (R Z7751 u28 28) u99 99),(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R Z5475 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1649,Z5866,Z1649,Z1649⟩,⟨Z2678,Z6760,Z2678,Z2678⟩⟩,⟨⟨Z288,(R Z4999 u100 100),Z288,Z288⟩,⟨(R u84 Z1004 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z6883 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z5256 u100 100),Z459,Z459⟩,⟨(R u84 Z1209 84),(R (R Z5689 u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,Z6360,Z2145,Z2145⟩,⟨Z3353,(R (R Z7135 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z623,(R Z5373 u107 107),Z623,Z623⟩,⟨Z1392,(R Z5779 u117 117),Z1392,Z1392⟩,⟨Z2461,(R Z6568 u28 28),Z2461,Z2461⟩,⟨Z3651,(R Z7491 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7781 u99 99),Z35⟩,⟨(R u1 Z827 1),Z5506,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2815 126),Z6798,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z5031 u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,Z5612,Z1046,Z1046⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6176,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z483,(R Z5283 u107 107),Z483,Z483⟩,⟨(R u57 Z1244 57),(R Z5705 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,⟨Z3412,(R Z7220 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5399 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),(R Z5796 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2499,(R Z6632 u99 99),Z2499,Z2499⟩,⟨Z3823,(R (R Z7595 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4730 u63 63) u127 127),(R (R Z7821 u99 99) u116 116),(R u65 Z67 65)⟩,⟨Z897,(R Z5529 u100 100),Z897,Z897⟩,⟨Z1755,Z6014,Z1755,Z1755⟩,⟨Z2878,Z6835,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),(R Z5196 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1126 u85 85) u94 94),Z5650,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u104 Z1963 104),Z6236,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6964 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5737 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2259,(R Z6464 u85 85),Z2259,Z2259⟩,⟨Z3470,(R Z7290 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),Z5426,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5826 u109 109),Z1553,Z1553⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6708,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4197,(R Z7639 u85 85),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4968,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z941 u20 20),(R Z5553 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R Z6054 u85 85),Z1787,Z1787⟩,⟨(R u57 Z2941 57),(R Z6856 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5223 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z6304 u85 85),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u126 Z3306 126),(R (R Z7020 u99 99) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5351 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1360,(R Z5759 u107 107),Z1360,Z1360⟩,⟨(R u126 Z2391 126),Z6518,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,(R Z7413 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1601 u127 127),Z5850,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2638 u179 179),Z6731,(R Z2638 u179 179),(R Z2638 u179 179)⟩,⟨(R Z4374 u100 100),(R Z7710 u116 116),(R Z4374 u100 100),(R Z4374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4562,(R (R Z7757 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1654 u94 94),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2692 u20 20),(R Z6772 u99 99),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z292,Z5010,Z292,Z292⟩,⟨(R u84 Z1013 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1877,Z6120,Z1877,Z1877⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6887,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z466 u12 12),(R Z5268 u107 107),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u84 Z1219 84),(R Z5693 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6374 u99 99),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7150 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z631,(R Z5378 u117 117),Z631,Z631⟩,⟨(R u76 Z1423 76),(R Z5784 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z6588,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨Z3670,(R Z7548 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4669 u63 63) u127 127),Z7795,(R u1 Z39 1)⟩,⟨(R Z859 u85 85),Z5510,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1717,(R Z5982 u85 85),Z1717,Z1717⟩,⟨Z2825,Z6810,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z5040,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R (R Z5628 u109 109) u117 117),Z1077,Z1077⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6192,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3071,Z6923,Z3071,Z3071⟩⟩,⟨⟨Z491,(R Z5290 u109 109),Z491,Z491⟩,⟨(R u121 Z1268 121),Z5710,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6428,Z2207,Z2207⟩,⟨Z3422,(R Z7241 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z679,(R (R Z5407 u63 63) u127 127),Z679,Z679⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2509 57),(R (R Z6646 u99 99) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3854,(R Z7605 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4936 u63 63) u127 127),(R Z7831 u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z5534 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1759 u100 100),(R Z6022 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z6841 u28 28) u99 99),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5210 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z5656 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z6252,Z1975,Z1975⟩,⟨(R u126 Z3200 126),(R Z6993 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5315 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1328,(R Z5743 u117 117),Z1328,Z1328⟩,⟨(R u76 Z2284 76),(R Z6478 u85 85),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3498,Z7299,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z5431 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1558,Z1558⟩,⟨Z2596,Z6714,Z2596,Z2596⟩,⟨Z4254,(R (R Z7651 u28 28) u85 85),Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4975 u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z945 84),(R Z5560 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z6062 u28 28),Z1791,Z1791⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6861 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5231 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1177 u85 85),(R (R Z5675 u100 100) u107 107),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2083,Z6316,Z2083,Z2083⟩,⟨Z3319,(R Z7051 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5355 u100 100) u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5764 u109 109) u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2402,(R Z6528 u116 116),Z2402,Z2402⟩,⟨Z3608,(R Z7430 u85 85),Z3608,Z3608⟩⟩,⟨⟨Z754,Z5458,Z754,Z754⟩,⟨(R Z1605 u127 127),Z5854,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2661 u116 116),(R Z6738 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4457,Z7729,Z4457,Z4457⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4594 u107 107),(R (R Z7766 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),Z5494,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1659,Z5956,Z1659,Z1659⟩,⟨Z2738,Z6782,Z2738,Z2738⟩⟩,⟨⟨(R Z296 u69 69),Z5018,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5593 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1888,(R Z6132 u28 28),Z1888,Z1888⟩,⟨Z3018,(R Z6891 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z472,Z5272,Z472,Z472⟩,⟨Z1223,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1223,Z1223⟩,⟨Z2177,Z6392,Z2177,Z2177⟩,⟨Z3378,(R Z7161 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z5382 u107 107) u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1427,(R (R Z5788 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2487,(R Z6602 u99 99),Z2487,Z2487⟩,⟨Z3752,(R Z7578 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4686,(R (R Z7801 u99 99) u116 116),(R u1 Z43 1)⟩,⟨Z873,(R (R Z5520 u63 63) u127 127),Z873,Z873⟩,⟨Z1726,(R Z5990 u28 28),Z1726,Z1726⟩,⟨Z2848,(R Z6816 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5046 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5641,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1951 104),Z6204,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6936 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z515 u12 12),Z5296,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5718 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z6442 u116 116),Z2244,Z2244⟩,⟨Z3428,(R (R Z7255 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z689,(R (R (R Z5414 u63 63) u117 117) u127 127),Z689,Z689⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2530,Z6660,Z2530,Z2530⟩,⟨Z3935,(R Z7615 u99 99),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4951 u63 63) u127 127),(R Z7852 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z5540,Z908,Z908⟩,⟨(R Z1764 u100 100),Z6030,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u104 Z2912 104),(R (R Z6846 u28 28) u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5214 u109 109),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1141 7),(R (R Z5663 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z6266 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),Z7001,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),Z5320,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1339 u94 94),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2308,(R (R Z6488 u85 85) u116 116),Z2308,Z2308⟩,⟨Z3505,(R Z7356 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5445 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),(R (R (R Z5836 u63 63) u109 109) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2611,Z6720,Z2611,Z2611⟩,⟨Z4306,(R Z7659 u85 85),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),Z5566,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1826,(R Z6074 u99 99),Z1826,Z1826⟩,⟨(R u121 Z2953 121),(R Z6866 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5245,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z1196,Z1196⟩,⟨(R u57 Z2093 57),Z6328,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z7073,Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z5360 u100 100),Z599,Z599⟩,⟨Z1373,Z5769,Z1373,Z1373⟩,⟨(R Z2426 u63 63),(R (R Z6542 u28 28) u99 99),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3633,(R (R Z7446 u28 28) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5463 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5858 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2665 u99 99),Z6744,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4474 u100 100),(R Z7737 u28 28),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4490 u100 100),(R (R Z7746 u28 28) u116 116),(R u1 Z9 1)⟩,⟨Z787,Z5471,Z787,Z787⟩,⟨Z1638,(R Z5863 u117 117),Z1638,Z1638⟩,⟨Z2672,(R Z6754 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z269,(R Z4995 u100 100),Z269,Z269⟩,⟨(R u84 Z999 84),(R (R Z5576 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1834,(R Z6096 u116 116),Z1834,Z1834⟩,⟨(R u121 Z2958 121),Z6878,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R Z5253 u100 100),Z440,Z440⟩,⟨(R Z1205 u20 20),(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6354 u85 85),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3328,(R Z7126 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z618,Z5366,Z618,Z618⟩,⟨Z1389,(R Z5775 u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6560 u28 28),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3645,(R Z7470 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7774 u116 116),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z5502 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5968,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),Z6790,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5026 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1034,(R (R Z5607 u63 63) u127 127),Z1034,Z1034⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6160,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z3033 57),Z6897,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5279 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1235,(R (R Z5702 u100 100) u117 117),Z1235,Z1235⟩,⟨Z2187,Z6408,Z2187,Z2187⟩,⟨Z3386,(R Z7195 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z5390 u109 109),Z654,Z654⟩,⟨(R u76 Z1432 76),(R (R Z5793 u107 107) u109 109),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u104 Z2495 104),(R Z6622 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3799,(R Z7591 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4707 u63 63) u127 127),(R Z7815 u116 116),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),(R Z5526 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,(R Z6002 u99 99),Z1743,Z1743⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6831,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R Z5647 u117 117),Z1121,Z1121⟩,⟨Z1960,Z6224,Z1960,Z1960⟩,⟨Z3120,(R Z6944 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z525 76),Z5304,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,(R Z5730 u109 109),Z1288,Z1288⟩,⟨Z2253,(R Z6452 u85 85),Z2253,Z2253⟩,⟨Z3446,(R Z7275 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z703 u94 94),(R Z5419 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1496 u94 94),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6694 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4090 u109 109),(R Z7630 u116 116),(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z5549,Z928,Z928⟩,⟨Z1773,Z6046,Z1773,Z1773⟩,⟨(R Z2926 u116 116),Z6853,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z5220,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R (R Z5668 u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2072 104),Z6292,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3303 126),(R Z7014 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5326 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1355,(R Z5754 u107 107),Z1355,Z1355⟩,⟨(R u126 Z2386 126),(R Z6506 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R Z7379 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5450 u100 100) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1590,Z5845,Z1590,Z1590⟩,⟨Z2623,Z6727,Z2623,Z2623⟩,⟨Z4350,(R Z7693 u28 28),Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4542,(R (R (R Z7752 u28 28) u99 99) u116 116),(R u1 Z15 1)⟩,⟨Z794,(R Z5479 u107 107),Z794,Z794⟩,⟨Z1650,(R (R Z5867 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2680,Z6761,Z2680,Z2680⟩⟩,⟨⟨Z289,(R Z5000 u100 100),Z289,Z289⟩,⟨(R u84 Z1007 84),(R Z5582 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1873,Z6112,Z1873,Z1873⟩,⟨(R u121 Z2962 121),Z6884,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1212,(R Z5690 u100 100),Z1212,Z1212⟩,⟨Z2151,(R Z6364 u28 28),Z2151,Z2151⟩,⟨Z3355,Z7142,Z3355,Z3355⟩⟩,⟨⟨Z625,(R Z5374 u109 109),Z625,Z625⟩,⟨Z1393,Z5780,Z1393,Z1393⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6572,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3661,(R Z7527 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4647 u63 63) u109 109) u127 127),Z7783,(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R (R Z5507 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1706 u99 99),Z5976,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2816 126),(R Z6799 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5034 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1047,Z5615,Z1047,Z1047⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6180,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),(R Z6910 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z484,(R (R (R Z5284 u63 63) u107 107) u127 127),Z484,Z484⟩,⟨(R u57 Z1245 57),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z6420,Z2198,Z2198⟩,⟨Z3413,(R Z7225 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5401,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5798 u107 107) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u104 Z2500 104),(R Z6638 u99 99),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4925 u100 100),(R Z7827 u99 99),(R u65 Z68 65)⟩,⟨Z899,(R Z5530 u100 100),Z899,Z899⟩,⟨Z1756,Z6016,Z1756,Z1756⟩,⟨Z2885,(R Z6837 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),(R Z5200 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5651 u63 63) u127 127),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u104 Z1965 104),Z6240,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3195 126),(R Z6969 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z576 76),Z5310,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5738,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2264 u12 12),(R (R Z6466 u85 85) u99 99),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3471,(R Z7292 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R Z5427 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6710 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4246,(R (R Z7646 u28 28) u85 85),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4971 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z5555 u107 107) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z6056 u85 85),Z1788,Z1788⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5227 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6308,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R Z3315 u127 127),(R Z7021 u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5352 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1361,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1361,Z1361⟩,⟨(R u126 Z2393 126),Z6520,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,(R Z7416 u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),Z5454,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1602 u127 127),(R (R Z5851 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2652,Z6732,Z2652,Z2652⟩,⟨Z4414,(R Z7714 u99 99),Z4414,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4566,(R Z7763 u28 28),(R u65 Z19 65)⟩,⟨Z798,(R Z5490 u117 117),Z798,Z798⟩,⟨(R Z1655 u94 94),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2731,Z6775,Z2731,Z2731⟩⟩,⟨⟨Z293,(R (R Z5011 u63 63) u127 127),Z293,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5586 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,(R Z6124 u85 85),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6888,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5269 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1220 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6376 u99 99),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7154 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z637,Z5379,Z637,Z637⟩,⟨Z1424,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1424,Z1424⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6592,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3706,(R (R Z7550 u99 99) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4670 u63 63) u127 127),(R Z7796 u116 116),(R u1 Z40 1)⟩,⟨Z864,(R Z5513 u109 109),Z864,Z864⟩,⟨Z1720,(R Z5984 u85 85),Z1720,Z1720⟩,⟨Z2826,(R Z6811 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5041 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1079,Z1079⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6196 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3079,Z6924,Z3079,Z3079⟩⟩,⟨⟨Z493,(R (R (R Z5291 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨(R u121 Z1270 121),Z5712,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u171 171),Z6436,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3424,Z7247,Z3424,Z3424⟩⟩,⟨⟨Z680,Z5409,Z680,Z680⟩,⟨Z1447,(R Z5802 u107 107),Z1447,Z1447⟩,⟨(R u57 Z2512 57),(R (R Z6648 u99 99) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3866,Z7609,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z87,(R Z4940 u100 100),(R (R Z7832 u99 99) u116 116),Z87⟩,⟨(R u84 Z905 84),Z5535,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1760 u100 100),(R Z6024 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6842 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),Z5211,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z5658 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z6256 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),(R (R Z6994 u28 28) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z580 76),Z5316,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1336 u94 94),Z5744,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u76 Z2287 76),(R Z6480 u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3500,(R Z7300 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5442 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R (R Z5832 u109 109) u117 117),Z1574,Z1574⟩,⟨(R Z2607 u116 116),Z6715,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4266 u100 100),(R Z7652 u85 85),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4977,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z947 84),(R (R Z5562 u109 109) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,(R Z6064 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z6862,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5233,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6320,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,(R Z7058 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z596 76),(R Z5356 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5765 u109 109),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2406,Z6532,Z2406,Z2406⟩,⟨Z3609,(R (R Z7432 u85 85) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z758,Z5459,Z758,Z758⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨(R (R Z2662 u99 99) u116 116),Z6740,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨(R (R Z4466 u63 63) u127 127),(R Z7733 u28 28),(R (R Z4466 u63 63) u127 127),(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4602 u107 107),(R Z7767 u28 28),(R u65 Z25 65)⟩,⟨Z804,Z5497,Z804,Z804⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6783 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z297 u69 69),Z5019,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5595 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1893,Z6136,Z1893,Z1893⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z473,(R Z5273 u117 117),Z473,Z473⟩,⟨(R u84 Z1225 84),(R (R Z5698 u100 100) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2180,(R Z6394 u116 116),Z2180,Z2180⟩,⟨Z3380,(R Z7168 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5383 u107 107),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5789 u107 107) u109 109),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2488 104),(R Z6604 u99 99),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3754,Z7587,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4689 u63 63) u127 127),(R Z7802 u99 99),(R u1 Z44 1)⟩,⟨Z881,(R Z5522 u100 100),Z881,Z881⟩,⟨Z1729,(R Z5992 u28 28),Z1729,Z1729⟩,⟨(R Z2850 u63 63),(R Z6818 u85 85),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5047 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5642 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1952 104),(R Z6206 u99 99),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6937,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5297 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5719 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z6444 u116 116),Z2245,Z2245⟩,⟨Z3430,(R Z7265 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z693,Z5415,Z693,Z693⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5808 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z3939 u107 107),(R (R Z7616 u99 99) u116 116),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5544,Z909,Z909⟩,⟨Z1767,Z6032,Z1767,Z1767⟩,⟨Z2913,(R Z6847 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z368 71),Z5215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R Z5664 u100 100) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z6268 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),Z7006,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z584 76),Z5322,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1340 u94 94),Z5750,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2310,(R Z6492 u85 85),Z2310,Z2310⟩,⟨Z3506,(R Z7359 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5446 u100 100) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1580,Z1580⟩,⟨(R Z2612 u116 116),(R Z6721 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4318,(R (R Z7665 u85 85) u116 116),Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4989,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z5568 u117 117),Z958,Z958⟩,⟨Z1827,(R Z6076 u99 99),Z1827,Z1827⟩,⟨(R u121 Z2954 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5246 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,(R (R Z5680 u100 100) u109 109),Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z6340,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R Z7088 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z605,(R Z5361 u100 100),Z605,Z605⟩,⟨Z1375,(R Z5770 u117 117),Z1375,Z1375⟩,⟨(R Z2427 u63 63),(R (R Z6544 u28 28) u99 99),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3635,(R Z7449 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z780 u12 12),Z5466,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2667,Z6745,Z2667,Z2667⟩,⟨(R (R Z4478 u100 100) u107 107),(R (R Z7739 u28 28) u116 116),(R (R Z4478 u100 100) u107 107),(R (R Z4478 u100 100) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36931 ok36931)
