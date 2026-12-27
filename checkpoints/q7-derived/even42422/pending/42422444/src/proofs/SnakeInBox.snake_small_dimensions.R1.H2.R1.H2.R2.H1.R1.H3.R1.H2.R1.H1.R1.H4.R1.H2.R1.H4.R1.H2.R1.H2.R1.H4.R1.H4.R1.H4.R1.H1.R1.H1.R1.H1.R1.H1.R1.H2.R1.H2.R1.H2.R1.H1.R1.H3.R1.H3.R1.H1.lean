import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 900805695837372444) (lf 55528894275589) (lf 55528894275589)) (node (lf 4899528773) (lf 1026930672914841672) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1044931880639922198) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 1035927978913873974) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 1026930672914726956) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 1117012562812010586) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 936849888569327652) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 15033172012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 126450682986548) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565960) (lf 6051198665889813790732) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 7969930285327948841008) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 15435874388) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171361) (lf 8265006138411358617658) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179297) (lf 7969741118750436147220) (lf 123710025179297) (lf 123710025179297)) (lf 3342661))) (node (node (node (lf 1138823) (lf 13422878792) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 8412697168098940895260) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 1035940071327039564) (lf 128107668906181) (lf 128107668906181)) (node (lf 130857723248842) (lf 7969714100451206758426) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187979) (lf 1116998268757737483) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 125351037157420) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465225) (lf 1103489670777962516) (lf 5436465225) (lf 5436465225)) (node (lf 136904835801273) (lf 7305703377987562766374) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1252047977422446610) (lf 16643981364) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 855786745484361882) (lf 126452293746740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 1071964475802632260) (lf 3277083) (lf 3277083))) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 1116994970223018042) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 999900282278887444) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 837755296490422283) (lf 1409392645) (lf 1409392645)) (node (lf 11745452195) (lf 119852807651372) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 136347495612500) (lf 13893198019) (lf 13893198019)) (node (lf 131407076245678) (lf 828753601639006240) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139277) (lf 119855827861590) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 1116992771199516724) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 1103478676735262756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 8191237165519779430438) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 102814874558611) (lf 125356808634426) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 900819986804178998) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 696349) (lf 6272640659568023879692) (lf 696349) (lf 696349)) (node (lf 3195179) (lf 1071984267414585406) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454623) (lf 900805692213329948) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 918839882737614912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 7969930269934786052116) (lf 130307766132933) (lf 130307766132933)) (lf 3359079))) (node (node (node (lf 145140366835716) (lf 119852807585803) (lf 145140366835716) (lf 145140366835716)) (node (lf 4228259887) (lf 900822184887795756) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 1035947767908483158) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603))) (node (node (lf 936845490254913676) (lf 10469687324) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135802505322663) (lf 109956800512052) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 1103490772168654896) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 882806693846089776) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 119860189937736) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 100064014532662) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 7969687075554907602964) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 1044949476315889738) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 7527109337371195686940) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1008911878103760960) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643271) (lf 7969732112650693017622) (lf 128108608643271) (lf 128108608643271)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 10469212171) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 8486421093999130017820) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 8412697192288196706376) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899593) (lf 891813891356016662) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 102263910203450) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477615) (lf 981896874993221676) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 1117015861346893920) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1044939578160955428) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 1032236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814563866) (lf 8456421428) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904298930377) (lf 828743704692031500) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 1044957171152568368) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 15033172054) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 900822185693216826) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345441489) (lf 7453250299084138692628) (lf 141302345441489) (lf 141302345441489)) (lf 3260743))) (node (node (node (lf 1204363) (lf 1106004) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 8412724189696705167388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874296258756) (lf 112158642454604) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130857051963562) (lf 828759098794573850) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695889) (lf 109956934729739) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 119855223881772) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 1103500665894404116) (lf 5436416017) (lf 5436416017)) (node (lf 9187586568371679461560) (lf 882806693175001126) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801365660) (lf 8264979114614571089974) (lf 105565801365660) (lf 105565801365660)) (node (lf 122060489244826) (lf 7231817308207136849932) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211553) (lf 999907981276201030) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 819740897712635932) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 9150566947541339553850) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1044939577087213588) (lf 15504007331) (lf 15504007331)) (lf 3277145))) (node (node (node (lf 10000375941) (lf 9060122668) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 136347495333932) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1035947767908483156) (lf 1679437) (lf 1679437)) (node (lf 202317522141232) (lf 7969741125347505913888) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 270353) (lf 1117012562409111563) (lf 270353) (lf 270353)) (node (lf 105015777091763) (lf 102260353220660) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167571) (lf 1103490771363348516) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 7969930279830390702118) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 900819989488533558) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 828759097855049740) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 1044946177378304068) (lf 3391789) (lf 3391789))) (node (node (lf 123708011454609) (lf 1008892084880834588) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 105558888316992) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 1044957169273520148) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162479))) (node (node (node (lf 352267) (lf 136348770959404) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 900825483422728236) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 1117015860944044118) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 7969759141945038684196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1117002666804314164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 134705745100848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 127555698294832) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 136352864600136) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 8265123229802647207990) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610177917086) (lf 6125057704176870785044) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 8781650096957661364312) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 837755301054070812) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854519879) (lf 918844280918343752) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407277777063) (lf 7305658333195195957270) (lf 131407277777063) (lf 131407277777063)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 1105972) (lf 548883) (lf 548883)) (node (lf 3154436131) (lf 981870486714220572) (lf 3154436131) (lf 3154436131)) (node (lf 114912455614661) (lf 9150593976835685220424) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093896) (lf 1044942875756363798) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 918839882200645643) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 112158642372652) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 1103478675124649996) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 7969930278730879074340) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85771907383428) (lf 13422362676) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276715) (lf 119855223881780) (lf 105015911276715) (lf 105015911276715)) (node (lf 16644776136) (lf 7453151215494289850380) (lf 16644776136) (lf 16644776136)) (node (lf 3211543) (lf 999903583229689918) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1032278) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 918836584202731578) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1013431976446263456) (lf 7969786154746709934100) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195211))) (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (node (lf 401447) (lf 1026906485403975708) (lf 401447) (lf 401447)) (node (lf 50033081294923) (lf 8412724216084984234060) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1044949473094664218) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 1026932871938015243) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 1117018059967332396) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 1103478675795738646) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 972878685722574886) (lf 2105533) (lf 2105533))) (node (node (lf 819742003734659206) (lf 125356540198966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211759) (lf 864791189650931766) (lf 35738356211759) (lf 35738356211759)) (node (lf 794715) (lf 828750301761896460) (lf 794715) (lf 794715)) (node (lf 3211559) (lf 972891881070067792) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777233) (lf 918820090991181852) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 1008908579568877626) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542276) (lf 8191237155624174780436) (lf 195719848542276) (lf 195719848542276)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 105557411594251) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 900819985864507436) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436448837) (lf 1035951066443415636) (lf 5436448837) (lf 5436448837)) (node (lf 811059) (lf 1044931881311010848) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 10469343260) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 900825483422728244) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569923) (lf 1103512761596231716) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 1044957170481479718) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 119859653066816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 8412634131997808754742) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 7453367388276404027404) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 1044953873959813188) (lf 3375413) (lf 3375413))) (node (node (lf 8265006124671624773776) (lf 7379517370382741323804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 1035933474257272896) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 6493974572352735019030) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342703))) (node (node (node (lf 1400971) (lf 105557411659787) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 981890277923356716) (lf 11879702699) (lf 11879702699)) (node (lf 1062962225558880396) (lf 8412724223781565628506) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 7305703376888051138596) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 12214255660) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008918473160097844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 134704671424600) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7674728336952530599984) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 123158993305676) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421857) (lf 9150593966940080570422) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018337) (lf 7674584206371291693076) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 8043645193033766928412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 9150503904843137646664) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526599) (lf 1044926383081701398) (lf 131407143526599) (lf 131407143526599)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 12483354682) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109418018) (lf 1116978477548601372) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107132035271) (lf 1117002667207360584) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906463915) (lf 1071984264730230806) (lf 15906463915) (lf 15906463915))) (node (node (lf 385055) (lf 105558888153099) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 125351037141036) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966972615) (lf 1103472078591655956) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 1044957170347261988) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10470203524) (lf 14630469684) (lf 10470203524) (lf 10470203524)) (node (lf 855787295844221098) (lf 123153758814260) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6376087579) (lf 1044916486805815308) (lf 6376087579) (lf 6376087579)) (node (lf 3326231) (lf 936856486981271620) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 981886979388637242) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 891813891221798932) (lf 1859683) (lf 1859683)) (lf 3178833))) (node (node (node (lf 106501) (lf 16644104312) (lf 106501) (lf 106501)) (node (lf 32438747504683) (lf 109955995041836) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 1026932873683042380) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735087) (lf 7231862355198526914592) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695903) (lf 123151745449995) (lf 1695903) (lf 1695903)) (node (lf 837769598262853778) (lf 100061329932340) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 1103478676466827296) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753864851644) (lf 1044939578295173158) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 85232590831888008332066826) (lf 112162668904506) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 9150449851752004452406) (lf 69823350956063) (lf 69823350956063)) (node (lf 794709) (lf 6272631652368769122316) (lf 794709) (lf 794709)) (node (lf 3408169) (lf 127558248497246) (lf 3408169) (lf 3408169))) (node (node (lf 10625756967207516225552) (lf 85770363043868) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505183301) (lf 900825484362317888) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 8191246162823429537812) (lf 128108474425509) (lf 128108474425509)) (lf 3391845))) (node (node (node (lf 1368199) (lf 112155286667275) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 981884780365135916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082885) (lf 125352782102612) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 127555698163744) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 105563585773596) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 1026926274868150324) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385237) (lf 1103478677137915946) (lf 5973385237) (lf 5973385237)) (node (lf 3318163) (lf 127555698245674) (lf 3318163) (lf 3318163))) (node (node (lf 2214830107) (lf 12885934144) (lf 2214830107) (lf 2214830107)) (node (lf 864796144299327662) (lf 1008906378532257846) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 105785658228184424664121374) (lf 828744804740546580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522869) (lf 1044953874094030918) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 9150566950839874437184) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219142) (lf 6493992586751244533782) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457393))) (node (node (node (lf 81000833945388945089052676) (lf 136347495333899) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 105561572507692) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 9150612001129799385178) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 1044931881579446308) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 13690830892) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 5772050484) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 134705745428568) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 7674737344151785357360) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 704596) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 9150620988537844842550) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510223393) (lf 6494001592850987663380) (lf 6510223393) (lf 6510223393)) (lf 3522881)) (node (node (lf 3557138469) (lf 864776898818342940) (lf 3557138469) (lf 3557138469)) (node (lf 1035941177349128326) (lf 1026930672914825288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 7305703369191469744150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 11074289796) (lf 918820091528314908) (lf 11074289796) (lf 11074289796)) (node (lf 48933703852103) (lf 1035937872303800392) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835916005) (lf 8781442895090918227990) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112710479093893) (lf 1116992772475125814) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 1117002666804314156) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 972878685588357156) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 15301640236) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 136347495596084) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601495457864) (lf 6124985642184786214924) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293455) (lf 8191327243009885143088) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 16643981396) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 8412580091001303466042) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490641) (lf 8191102047635353419796) (lf 141302345490641) (lf 141302345490641)) (lf 3162439))) (node (node (node (lf 1204359) (lf 13422362635) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 8486484144393913319452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668971721) (lf 1117004865827668044) (lf 128107668971721) (lf 128107668971721)) (node (lf 130857723248810) (lf 7231862351899992031258) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187975) (lf 105562176995392) (lf 1187975) (lf 1187975)) (node (lf 12886352016) (lf 1008926169741606956) (lf 12886352016) (lf 12886352016)) (node (lf 5436448841) (lf 1103490770289606676) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812360920) (lf 7969786164642314584102) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252047979033116695) (lf 1032244) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12953559227) (lf 7379535399074901999670) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 909835988728627270) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 15436071014) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 102263037788218) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 127555698065428) (lf 15369789603) (lf 15369789603)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 837755301926486044) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 123151745187884) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 8456421460) (lf 14698537163) (lf 14698537163)) (node (lf 7449747505) (lf 7231871362397781671968) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214731789) (lf 136348502523990) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 100064014286900) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322158224) (lf 134702523777060) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884026638398) (lf 7674737338654227218470) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608856825886) (lf 8043681236124437119030) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 630813) (lf 828753600296828940) (lf 630813) (lf 630813)) (node (lf 3260715) (lf 7674737355146901635140) (lf 3260715) (lf 3260715))) (node (node (lf 106113677893777) (lf 918820090991247388) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681115943860034904068) (lf 8265060184905422045248) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132901) (lf 1044949472692011028) (lf 130307766132901) (lf 130307766132901)) (lf 3408231))) (node (node (node (lf 1138699) (lf 125353386082348) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 102260219002924) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323589) (lf 1117012562409111638) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 7305658340891777351716) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 109956934729780) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 1103496269726875696) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 891813893100847152) (lf 3383707) (lf 3383707))) (node (node (lf 2214830101) (lf 123158724870216) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 1026920777310191670) (lf 1581121) (lf 1581121)) (node (lf 123160269373598) (lf 828750302298767380) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359035) (lf 8191327260602071187536) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 837755298235498524) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1026926276613275712) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 6494001593950499291158) (lf 128108608643239) (lf 128108608643239)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 10470121500) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 9150503880653881835548) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436416069) (lf 8486484168583169130568) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129425608) (lf 972878684648833046) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918820095555379338) (lf 1026922976333217803) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 401455) (lf 1008918473160097836) (lf 401455) (lf 401455)) (node (lf 14027448523) (lf 1035953267077333092) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7969876235535350530084) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 12214255668) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414162721943142426) (lf 1008926169741606964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007624) (lf 7010429357724455305228) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227925) (lf 882809992917844030) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 15301640278) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 900822185827434554) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709622460577) (lf 828759098391920660) (lf 123709622460577) (lf 123709622460577)) (lf 3293511))) (node (node (node (lf 1335435) (lf 688139) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8486511165991677591580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874766045382) (lf 8265123241897275113548) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1941733) (lf 891813891624452122) (lf 1941733) (lf 1941733))) (node (node (lf 1302667) (lf 1035937874518523976) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 1026943867054456876) (lf 3557187603) (lf 3557187603)) (node (lf 101553310987325458780586000) (lf 1103503964429336596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854496202495295672) (lf 891813892429758502) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86871553228934) (lf 12214501430) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 8412553067204515938358) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 7453178237092054122508) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244321) (lf 127556637884486) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 837755296490553372) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 7305793440084505690132) (lf 1859779) (lf 1859779)) (lf 3162463))) (node (node (node (lf 11074117765) (lf 3490021387) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8456142892) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1117012562409111636) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696717360) (lf 1044926383752790048) (lf 24696717360) (lf 24696717360))) (node (node (lf 401425) (lf 1117012563684425818) (lf 401425) (lf 401425)) (node (lf 101717107957927) (lf 1008908577555300404) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 1103496268921569316) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 8191327237512327004198) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6862900449933387776138) (lf 112163071557696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 918834385179476022) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 7231916387398939181068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 7969930296323065118788) (lf 3440941) (lf 3440941))) (node (node (lf 864779649745649808) (lf 1026906483658752028) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 981890277923520576) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 5903651740395191353366) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260783))) (node (node (node (lf 614411) (lf 102258474123275) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 918839882200645676) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027697860) (lf 125352782102614) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 1044928583044513828) (lf 2040053) (lf 2040053))) (node (node (lf 5570207763) (lf 136349911810076) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 109959619084340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1103512762401538096) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 1071957878195994672) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 13422805064) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 8412697182392592056374) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 6493992585651732906004) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 1071984269159415896) (lf 3162431) (lf 3162431))) (node (node (lf 15235080355) (lf 7379562406379015110684) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 8043699260418551283784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805324288199) (lf 7674593214670058078230) (lf 135805324288199) (lf 135805324288199)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 425995) (lf 548899) (lf 548899)) (node (lf 3691307043) (lf 1008892084881096732) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125765) (lf 1008916276150272072) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355080077512) (lf 8781541974282720559126) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 385041) (lf 105562176651328) (lf 385041) (lf 385041)) (node (lf 4362477613) (lf 5772050476) (lf 4362477613) (lf 4362477613)) (node (lf 13893198023) (lf 1103490769752735756) (lf 13893198023) (lf 13893198023)) (node (lf 25233924184) (lf 1044949473765752868) (lf 25233924184) (lf 25233924184))) (node (node (lf 10470203538) (lf 13690830900) (lf 10470203538) (lf 10470203538)) (node (lf 105015911276699) (lf 1026943867054456884) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354476007624) (lf 7674512144379207122956) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227927) (lf 127556101013566) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 8265060181606887161914) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564909216) (lf 1044931880505704468) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244363))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 401445) (lf 100059182432300) (lf 401445) (lf 401445)) (node (lf 99739700883462732043010058) (lf 8486511192379956658252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735143) (lf 6125057710773940551712) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433735) (lf 1117004865827602443) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 125352782102572) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 134702523662358) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 999900283486847014) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 12214845494) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 8043645207327418089526) (lf 35738356211743) (lf 35738356211743)) (node (lf 745557) (lf 7231844329804901122060) (lf 745557) (lf 745557)) (node (lf 3227943) (lf 127557308973136) (lf 3227943) (lf 3227943))) (node (node (lf 10625612834976808796176) (lf 85767544471580) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 8486529196882861523002) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542244) (lf 1044942875622146068) (lf 195719848542244) (lf 195719848542244)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 105562444922924) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 918834384642424876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 1117015860944044116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 855785095008075808) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 10469408796) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 105558753935412) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 1103478676869480486) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 1071984265803972646) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 9150503894947532996662) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418591) (lf 7674755338759085572108) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391797) (lf 1044957172494745668) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880453079184) (lf 7527091322972686172188) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026932878649893058) (lf 1116998268757901376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 7010483406417541988374) (lf 1892455) (lf 1892455)) (lf 3375473))) (node (node (node (lf 1663115) (lf 112155286732811) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1026926274868150316) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027648652) (lf 8486511200076538052698) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 7453277329477995986980) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 12482723884) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 1026932871938015284) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348809) (lf 16443572408) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 7969876242132420296752) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 125358016593996) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 1008906380545622070) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 7969732111551181389844) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 109956934828104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 6494019608349008805910) (lf 135805726941383) (lf 135805726941383)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 12482723851) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 85770363371548) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107668906183) (lf 981896874993287244) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040878251) (lf 828750302701420570) (lf 16040878251) (lf 16040878251))) (node (node (lf 647199) (lf 1026926277217255488) (lf 647199) (lf 647199)) (node (lf 12886352046) (lf 126450682986540) (lf 12886352046) (lf 12886352046)) (node (lf 16040714439) (lf 1103478675661520916) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185305) (lf 1071984265669754916) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 47830836371475) (lf 15033172020) (lf 47830836371475) (lf 47830836371475)) (node (lf 855787295844221082) (lf 1035953265466703924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107521051) (lf 8781316788803793485836) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 972885284000301124) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 15033417824) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1008908577555513402) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 909828289731313684) (lf 6913040483) (lf 6913040483)) (lf 3211601))) (node (node (node (lf 172037) (lf 16644137080) (lf 172037) (lf 172037)) (node (lf 90067113590792198824411146) (lf 112155286732844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 119852807929940) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 7453223284083444187168) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 125351037141003) (lf 1695919) (lf 1695919)) (node (lf 169328347856932) (lf 981884780365135924) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322191048) (lf 134702523744288) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438225983) (lf 7305793449980110340134) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 12482936890) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 864791192469504054) (lf 34638576148527) (lf 34638576148527)) (node (lf 794701) (lf 6493992581253686394892) (lf 794701) (lf 794701)) (node (lf 3424553) (lf 8191237178713918963774) (lf 3424553) (lf 3424553))) (node (node (lf 10625756967207516209168) (lf 819740897712701468) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042054213) (lf 8412616123096857378880) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681093) (lf 1044943975133790228) (lf 130307497681093) (lf 130307497681093)) (lf 3424613))) (node (node (node (lf 1630343) (lf 5637505035) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1026920777309929516) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 126452293746772) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007219) (lf 1044942876427452448) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 1116998268757737524) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972254741) (lf 134702523875376) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 7453367404769078444074) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 112163608428616) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327646) (lf 1026920777310175286) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195727) (lf 7231799298206673846292) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 8781623065464292442182) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 8412724209487914467392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219110) (lf 828752501456273430) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023))) (node (node (node (lf 81000834017446539126980612) (lf 8456142859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 109956800512044) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 1026940570264436826) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 855785095276511268) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 688172) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 119852807913524) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 7969885249331675054128) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 14630469716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744817) (lf 1116992771602710582) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332287299617) (lf 828753600833699860) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 6778363941) (lf 900805693018800156) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 1117002666804412488) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 7674638250666331865110) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 1105931) (lf 286725) (lf 286725)) (node (lf 15302172834) (lf 8265060165114212745244) (lf 15302172834) (lf 15302172834)) (node (lf 5436416071) (lf 1117002666804428872) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 855785094336987158) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 702640716170477700) (lf 100064618856502) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1450033) (lf 109959619084332) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 1026943868799320160) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 127555698196516) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 15435874348) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 8456405044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900407449987498056) (lf 6272559594774731063308) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326223) (lf 1044953872617635888) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1032276) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 8486367067296275890234) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 1044926382947483668) (lf 123710025113761) (lf 123710025113761)) (lf 3211591))) (node (node (node (lf 1335431) (lf 13691314252) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 9150566931048665137180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211819716) (lf 112158642438220) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857723052202) (lf 7969732114849716273178) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302673) (lf 918844280247222283) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1026940568519524396) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 1103492969312894996) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360888) (lf 1044931881713664038) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10256777044239291965458) (lf 102266795671606) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12685107357) (lf 837769591886659638) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 6272586616372495335436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 936857586492899398) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 16644030584) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1071957876316946452) (lf 1892579) (lf 1892579)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 864776894657298443) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 125351036878892) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1008926169741606996) (lf 14698504387) (lf 14698504387)) (node (lf 24696963152) (lf 7305658338692754096160) (lf 24696963152) (lf 24696963152))) (node (node (lf 3288473613) (lf 9060728918) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 918836583665713204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 1103486373316771876) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 7969885243834116915238) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 136351925076026) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251527134608588390430) (lf 8412616117599299239990) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 1044926382410612748) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7969885260326791331908) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938193) (lf 85767544537116) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 8412634137495366893632) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108474179749) (lf 8191327227616722354196) (lf 128108474179749) (lf 128108474179749)) (lf 3424615))) (node (node (node (lf 106507) (lf 125351036813323) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 1026922976333217836) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 1026943867054456918) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 7969741127546529169444) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 981894675969933364) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1103500667773452336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 936849889374634032) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 125357748158536) (lf 2214830093) (lf 2214830093)) (node (lf 35738356162593) (lf 1116992771199778870) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 7231844334202947633172) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 1044953874765119568) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 8043618171436002656284) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512367419458) (lf 1035933475868033088) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135805726957799) (lf 828753600967917590) (lf 135805726957799) (lf 135805726957799)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 1105964) (lf 548875) (lf 548875)) (node (lf 15302172804) (lf 918820094346887196) (lf 15302172804) (lf 15302172804)) (node (lf 5973286981) (lf 9150566955237920948296) (lf 5973286981) (lf 5973286981)) (node (lf 136355080093924) (lf 127555698081814) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918820095354028164) (lf 1116994970222805003) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477613) (lf 1026932871938015276) (lf 4362477613) (lf 4362477613)) (node (lf 14027448519) (lf 1117019159881777254) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 1044942876695887908) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981059645083369476) (lf 12482723892) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105016045559979) (lf 1026940568519524404) (lf 105016045559979) (lf 105016045559979)) (node (lf 15034163400) (lf 7231790286609372577804) (lf 15034163400) (lf 15034163400)) (node (lf 3326229) (lf 891817192172601406) (lf 3326229) (lf 3326229))) (node (node (lf 6375612447) (lf 15435874390) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 8043681238323460374586) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345441441) (lf 7305703368091958116372) (lf 141302345441441) (lf 141302345441441)) (lf 3342663))) (node (node (node (lf 1597579) (lf 1138772) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 9150593952646429409308) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874766045380) (lf 8412697194487219961932) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1941709) (lf 127555698114586) (lf 1941709) (lf 1941709))) (node (node (lf 1433739) (lf 109960223506504) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 123153758814252) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 134705744871444) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105589) (lf 909828290939273254) (lf 2105589) (lf 2105589))) (node (node (lf 100065692762246) (lf 12214517814) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356244535) (lf 9150422830154240180278) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 7969687071156861091852) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 1071965575314260038) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 864776894657429532) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 8486511182484352008250) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 7674728321559367811092) (lf 1859747) (lf 1859747)) (lf 3211615))) (node (node (node (lf 13221601413) (lf 100059182366731) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 837769590141796396) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 119855223881812) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7231916398394055458848) (lf 974947) (lf 974947))) (node (node (lf 663569) (lf 1117018059967332363) (lf 663569) (lf 663569)) (node (lf 105015777091751) (lf 1026922976333217844) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 1103500666968145956) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 1044953871946547238) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 12885590080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 918834385313693750) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001951) (lf 1044931879968833548) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457325) (lf 1044949475913236548) (lf 3457325) (lf 3457325))) (node (node (lf 1008894837821505680) (lf 1035913683047710748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713432342661) (lf 1008911876090396736) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003056068993060733092) (lf 7010456384819777716246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3285391))) (node (node (node (lf 1155211) (lf 102263909990452) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 105558753935404) (lf 7449468967) (lf 7449468967)) (node (lf 936861435992506508) (lf 126452293746774) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 828759099465662500) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 10470015004) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 112155823800372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 134703463465030) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 1044939578966261808) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 13690896460) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 9150566945342316298294) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338129) (lf 828752501322055700) (lf 6510338129) (lf 6510338129)) (lf 3309887)) (node (node (lf 12013887651) (lf 7527136358968959959068) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 8265060189303468556360) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288167) (lf 7969741119849947774998) (lf 135805324288167) (lf 135805324288167)) (lf 3473785)))) (node (node (node (node (lf 9518817198302440800260) (lf 1138740) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 3691372583) (lf 1026906483659014172) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147973) (lf 1026930674659786824) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960227) (lf 1044949472826228758) (lf 16040960227) (lf 16040960227))) (node (node (lf 647185) (lf 105558753935371) (lf 647185) (lf 647185)) (node (lf 532529) (lf 119852807913516) (lf 532529) (lf 532529)) (node (lf 14966972619) (lf 1103464382010146836) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456473) (lf 8191327236412815376420) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10000416900) (lf 688180) (lf 10000416900) (lf 10000416900)) (node (lf 105015911211163) (lf 1035951066443415604) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007624) (lf 7969660049559096819724) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277079) (lf 1071961177267748926) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 8412634134196832010298) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564843680) (lf 855785094202769428) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 15301927012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 162730942447652) (lf 102258474123308) (lf 162730942447652) (lf 162730942447652)) (node (lf 12175202411205714526218) (lf 9150593979034708475980) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7449927727) (lf 6493992592248802672672) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695879) (lf 9060401236) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 900819985864507444) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 1103489670912180246) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007229) (lf 127555698212902) (lf 2007229) (lf 2007229))) (node (node (lf 50031738724379) (lf 105565599039546) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 8265006136212335362102) (lf 69823350956087) (lf 69823350956087)) (node (lf 745549) (lf 7453205258689818394636) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 127557845844056) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884652048) (lf 1008892084880769052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 1026922978078392378) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 7674737328758622568468) (lf 195719848296484) (lf 195719848296484)) (lf 3514795))) (node (node (node (lf 882795696851353733) (lf 109960491499564) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1351106279510458380) (lf 100061195714604) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448781) (lf 123153758814292) (lf 5436448781) (lf 5436448781)) (node (lf 2023669) (lf 882806692772347936) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 105558888153140) (lf 135802102669479) (lf 135802102669479)) (node (lf 119860928987282) (lf 134702523793446) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227907) (lf 828759099868315690) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 100061330178102) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424664186958) (lf 7969903243938975268876) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3424565) (lf 7969930297422576746566) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880453062800) (lf 819740899725983772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 918844288368394372) (lf 105561572671552) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808365639) (lf 6125057705276382412822) (lf 61029808365639) (lf 61029808365639)) (lf 3408241))) (node (node (node (lf 1155085) (lf 5637570571) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1035933474257109036) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7674638258362913259556) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 12885426220) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 1117004865827602484) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769431) (lf 1103490773510832196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 8191237171017337569328) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 136353133035596) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389089) (lf 8486529194683838267446) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510288977) (lf 8191093040436098662420) (lf 6510288977) (lf 6510288977)) (lf 3440961)) (node (node (lf 3557072931) (lf 8486367050803601473564) (lf 3557072931) (lf 3557072931)) (node (lf 1035937878814244998) (lf 981894675970031688) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 828759098526138390) (lf 131407143297191) (lf 131407143297191)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 981870486714236956) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311039013061) (lf 1008918473160163404) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040681643) (lf 7010483408616565243930) (lf 16040681643) (lf 16040681643))) (node (node (lf 647215) (lf 1035933476472012864) (lf 647215) (lf 647215)) (node (lf 11879694480) (lf 136347495596076) (lf 11879694480) (lf 11879694480)) (node (lf 16040845519) (lf 134702523645972) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 828755801064947750) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 47832447049751) (lf 15301640244) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844155546) (lf 1117018059967332404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 6051207673089068548108) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 999906881764573252) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1026922976333430842) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 936849887495585812) (lf 15504023779) (lf 15504023779)) (lf 3244369))) (node (node (node (lf 303109) (lf 1106046) (lf 303109) (lf 303109)) (node (lf 10994466657705893576714) (lf 5637570604) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980291) (lf 123151745466452) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 7969732118148251156512) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 136347495596043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328347856916) (lf 1008906378532012084) (lf 169328347856916) (lf 169328347856916)) (node (lf 8265082710607389065360) (lf 1103473179177041956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640414) (lf 7674728331454972461094) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 102815008792731) (lf 12482953274) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 7527172402059630149686) (lf 69823216705591) (lf 69823216705591)) (node (lf 794653) (lf 7969732107153134878732) (lf 794653) (lf 794653)) (node (lf 3457321) (lf 1044942878440718398) (lf 3457321) (lf 3457321))) (node (node (lf 106113677910173) (lf 837755296490618908) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 9150485886046581620800) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681061) (lf 7674755343157132083220) (lf 130307497681061) (lf 130307497681061)) (lf 3457381))) (node (node (node (lf 598021) (lf 9328820268) (lf 598021) (lf 598021)) (node (lf 3288719403) (lf 100064014286892) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 136347898544212) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 7969885240535582031904) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 112160655638556) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 105561572507700) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 1103486374122078256) (lf 5704818709) (lf 5704818709)) (node (lf 3449251) (lf 7969903260431649685546) (lf 3449251) (lf 3449251))) (node (node (lf 1946378261) (lf 13422461000) (lf 1946378261) (lf 1946378261)) (node (lf 864796144299262110) (lf 1035927976699134006) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 828747003763834900) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 1071984267951456326) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878649892996) (lf 8486511185782886891584) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13208400238163494748198) (lf 7231862349700968775702) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539313))) (node (node (node (lf 86321394720901) (lf 864791193073483830) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 109956934729772) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 9150621008329054142554) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 882806693040783396) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 704556) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 123151745450036) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 5682263784414951669772) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 1044943977012838448) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 15033172052) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744801) (lf 7527136375461634375738) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179345) (lf 7305658332095684329492) (lf 123710025179345) (lf 123710025179345)) (lf 3195205)) (node (node (lf 6778429477) (lf 900805693153017884) (lf 6778429477) (lf 6778429477)) (node (lf 44535120453701) (lf 109959619182664) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 7969786155846221561878) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 10470088732) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 8412634117704157593628) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286983) (lf 109959619199048) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 882806692101259286) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7526974222789667537028) (lf 102260219002891) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 112155823800364) (lf 3288719405) (lf 3288719405)) (node (lf 7449731143) (lf 1035951068054077536) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 7969849213937586257956) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122309) (lf 16643981356) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814629402) (lf 125351037157428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449987481672) (lf 6493920523659648335884) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178773) (lf 8781623053369664536624) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 14630469718) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 9150449853951027707962) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490593) (lf 828755799856988180) (lf 141302345490593) (lf 141302345490593)) (lf 3227975))) (node (node (node (lf 1597575) (lf 13690830859) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 981870489130188828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747652) (lf 1008918473160179788) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 129757540335786) (lf 828753601236353050) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433745) (lf 109956800512011) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 1117012562409111596) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1103496267847827476) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812229816) (lf 855785095410728998) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100615985488019) (lf 105565330604086) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 837769592020877366) (lf 12953559197) (lf 12953559197)) (node (lf 122060489244874) (lf 828747003226963980) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178785) (lf 972886383511928902) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 85765396987932) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7969849205141493235732) (lf 15504007363) (lf 15504007363)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 1116978477548142603) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 126450682724396) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 1026940568519524436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963120) (lf 7674593220167616217120) (lf 24696963120) (lf 24696963120))) (node (node (lf 5435957261) (lf 8456421387) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 102260219002932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 1103489671851704356) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 1044943976341749798) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073901723) (lf 12483280954) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 9150485880549023481910) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 1044928581433901068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 1044943978355015748) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454621) (lf 981870486713958428) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 8486421113790339317824) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 1044953870738587668) (lf 130307497435301) (lf 130307497435301)) (lf 3457383))) (node (node (node (lf 221195) (lf 136347495268363) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 102263037575212) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323533) (lf 1035951066443415638) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 1044926384021225508) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1026930672914726964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 1103503966308384816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 972878686393663536) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 126457259802696) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028272) (lf 100064014549046) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269275294) (lf 7969714097152671875092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473723) (lf 1044957173300052048) (lf 3473723) (lf 3473723))) (node (node (lf 11476983971) (lf 8264979100320919928860) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347394) (lf 918844280784126024) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407277777095) (lf 7231871356900223533078) (lf 131407277777095) (lf 131407277777095)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 360459) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 85767679016988) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 981894678385999944) (lf 5973352521) (lf 5973352521)) (node (lf 128108541542600) (lf 7674728322658879438870) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 139275) (lf 900825487650652224) (lf 139275) (lf 139275)) (node (lf 401453) (lf 1117004865827602476) (lf 401453) (lf 401453)) (node (lf 14966989007) (lf 1103463281961631756) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 1044943976207532068) (lf 25233924214) (lf 25233924214))) (node (node (lf 85771907383428) (lf 12885426228) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 1117012562409111604) (lf 103916399648939) (lf 103916399648939)) (node (lf 16644833497) (lf 7305577262904345001996) (lf 16644833497) (lf 16644833497)) (node (lf 3162391) (lf 936853188446388286) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 16643981398) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 9150485882748046737466) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564909264) (lf 7674638249566820237332) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162443))) (node (node (node (lf 1335443) (lf 1106006) (lf 1335443) (lf 1335443)) (node (lf 319525) (lf 1008892086894460956) (lf 319525) (lf 319525)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 1044942876024799258) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 112155823800331) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 1035953265466703916) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 1103512760522489876) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105581) (lf 936849888703545382) (lf 2105581) (lf 2105581))) (node (node (lf 100066162565254) (lf 123157516910646) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956091) (lf 7379562420672666271798) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 6051252709085342334988) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326241) (lf 127556906319946) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 900805692213264412) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 9150593969139103825978) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7969876226739257507860) (lf 1876069) (lf 1876069)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 102258474057739) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 864791188308672556) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1026943867054456916) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 7969786161343779700768) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 136347898544139) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 102263037575220) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151123) (lf 134705745002532) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 8781623047872106397734) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 12885606464) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691372719) (lf 8265060179407863906358) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451415) (lf 891813890684928012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 8191327254005001420868) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453079196) (lf 85770363109404) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907571875973) (lf 1026926274868314176) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 6125039690877872898070) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309935))) (node (node (node (lf 1269899) (lf 105562176487476) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 105558888153132) (lf 7449600047) (lf 7449600047)) (node (lf 1062963875027697804) (lf 136347898544214) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 7231916400593078714404) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 426028) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 981896874993221684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 134704134553680) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7305793455477668479024) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 119860458373196) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 8412724203990356328502) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018385) (lf 7305649324896429572116) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 15235113123) (lf 864776895999770652) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 8412634141893413404744) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 8191102048734865047574) (lf 128108608413863) (lf 128108608413863)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 12214919222) (lf 1106053) (lf 1106053)) (node (lf 6912663591) (lf 1035913683047972892) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013063) (lf 9150620998433449492552) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960171) (lf 8781623039076013375510) (lf 16040960171) (lf 16040960171))) (node (node (lf 253963) (lf 105562176667712) (lf 253963) (lf 253963)) (node (lf 401425) (lf 123151745450028) (lf 401425) (lf 401425)) (node (lf 16040714443) (lf 1103469879568367636) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456441) (lf 8781623046772594769956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771907383428) (lf 704564) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1117015860944044084) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 891820490707484740) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 14630764634) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 102260353433658) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214162190496) (lf 882806691967041556) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3342667))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 105557411659820) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 1008918475173527628) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735119) (lf 828752502127362080) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433759) (lf 119852807913483) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 100061195714612) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1103472079396962336) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941693) (lf 1071957877524906022) (lf 1941693) (lf 1941693))) (node (node (lf 85231410240267290920763402) (lf 109963645616186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 8412580088802280210486) (lf 69823350956079) (lf 69823350956079)) (node (lf 745501) (lf 7969714092754625363980) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 1071975470918910040) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 1026906483658686492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 900825484228100160) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 7969885233938512265236) (lf 128108474425541) (lf 128108474425541)) (lf 3375461))) (node (node (node (lf 1237127) (lf 112159246352428) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 100061329932332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5167947789) (lf 1117018059967332436) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 891813892027105312) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 981890277923356724) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385285) (lf 134705745018918) (lf 5973385285) (lf 5973385285)) (node (lf 3252619) (lf 1044931881982099498) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 136352327729216) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084410014100092207262) (lf 981884780365381686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 105784551419033653416149022) (lf 6051207677487115059220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 1044949476047454278) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 8043600157037493141532) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 8265123235300205346880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 6272631657866327261206) (lf 61029808136231) (lf 61029808136231)) (lf 3441009))) (node (node (node (lf 80999653353768227677749252) (lf 125351036878859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1116998268757737516) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 1008926171754922074) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7969786163542802956324) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 13422362668) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 112158642372660) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 1103500669115629636) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 1044942877501194288) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 13691240524) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744825) (lf 1026920779055136822) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510288929) (lf 1044925283435839508) (lf 6510288929) (lf 6510288929)) (lf 3473729)) (node (node (lf 55528894275619) (lf 9150449837458353291292) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177416278150) (lf 1008916274136907848) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266394310) (lf 7231916392896497319958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 8265123215508996046876) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035269) (lf 1026932871938080844) (lf 128107132035269) (lf 128107132035269)) (node (lf 15235375275) (lf 7231844337501482516506) (lf 15235375275) (lf 15235375275))) (node (node (lf 9961593105864873607178) (lf 1116998269764829248) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 105564995960976) (lf 8456405036) (lf 105564995960976) (lf 105564995960976)) (node (lf 1712209) (lf 1103486372243030036) (lf 1712209) (lf 1712209)) (node (lf 141303956054201) (lf 828759099599880230) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1252030385236402194) (lf 15435874356) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 846779546229620890) (lf 125352782102580) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 6124994649384040972300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 127556503666756) (lf 3244315) (lf 3244315))) (node (node (lf 12819112095) (lf 15301853284) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1035930175722389562) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 972878684514615316) (lf 1876195) (lf 1876195)) (lf 3260753))) (node (node (node (lf 565253) (lf 85764859985931) (lf 565253) (lf 565253)) (node (lf 10994520702000933650442) (lf 5771788332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698520779) (lf 125351037157460) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 6494001599448057430048) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 8456405003) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 1026920777309929524) (lf 169328347742228) (lf 169328347742228)) (node (lf 941365585509941392) (lf 1103475378200330276) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563640382) (lf 7969876236634862157862) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672815) (lf 900819986669961270) (lf 69823216672815) (lf 69823216672815)) (node (lf 696397) (lf 1044925282898968588) (lf 696397) (lf 696397)) (node (lf 3162411) (lf 1044949475510583358) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954589) (lf 864776894657495068) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926090784102505085681668) (lf 900825487046672448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 7969903248337021779988) (lf 125909316706469) (lf 125909316706469)) (lf 3539301))) (node (node (node (lf 598033) (lf 9060401196) (lf 598033) (lf 598033)) (node (lf 3288719399) (lf 864793387331960876) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1026940568519524438) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1044943975939096608) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 10469670940) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 918844280247222324) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 1103489672657010736) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 855785096081817648) (lf 3482023) (lf 3482023))) (node (node (lf 1946378253) (lf 13422477384) (lf 1946378253) (lf 1946378253)) (node (lf 864796144030826654) (lf 1116992771199762486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373646) (lf 7231817312605183361044) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424567) (lf 8191291228506517274698) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 819740902544556060) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 7674584207470803320854) (lf 131407277777123) (lf 131407277777123)) (lf 3359091))) (node (node (node (lf 112709673787525) (lf 900819990092513334) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 981894675969933356) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 1035947769519194202) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 891813892295540772) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 14630469676) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 125351037141044) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 5903624713299868942348) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 8781541988576371720240) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 15301640276) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171377) (lf 864793388674187322) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 7674593213570546450452) (lf 141302345490649) (lf 141302345490649)) (lf 3227973)) (node (node (lf 55528894341157) (lf 8043681221830785957916) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1008916274136924232) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 8191147084731138834454) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p33250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ce03280c5049e010c03b50f181ca047a877c03107b543b603781a721c943ae0ce80bca1d300cc1ed4701814a02a42b4409f8e02027a873c0df091a02f2872c0df091e02f281cd03900f5438e13b82a0a1c30d940d950df80d2412a86ec7830dc91b6e03586db216d436e3ee877b0ef20daa86cc71d0f09435e02c84190bde0fda86ac449097d434e83d81b8a1a30e7c21b411180a20442867c0df219543363c287918fe61e42865c07104e202f2816c09f205a0482864c05904e602f2863c40b095542f60c880672179431605490c381760a72860c48f0ad142fe24e8568a17b03b4161904aa17700e403d50b981520a8285bc477073e42d620283e6a167162c26147058e0a027a858c0a5016e0a72857c6e90f391bee37d809ea15b105c26150ab809e043a1a2c6bb0689407e04f901f037142a605b82a0a14f1c4c38f47458f621d12096c0570259429602b81ab0255428602b80ef21411dfe3f1877ea147015c850c19d02551e363b7878ca13f419484ecffb20b540e681c809ea137012c84cc1e104053e8e04f84ab1f461bea84bd06f06d542561668392a053077c8145093818201dc03090918dd21bca11dc3030475423e2a38c84a01f0164807508d80d208ea845d065211308d439e87ec8ea71fd43a95087851a0daa842c0db070a41c2841c32f06cd42063bc86930ef61fba83fc7fb0ecb1fd43b2507d819206240d9811f20f71c4c39547438f9a1d0a83cc2a9057a1d643bd87ef20c941de3d0876f0df10fc602d848d07460fc283ac04f02291bde3a287b10ded41ce06d907184e60a823b8c2a9065e1dc281ec06d01ae40f2837c7e90ee941b62b5855ea0d709cc11150698eae1cf63ed873ca0cf015c077812ca01f09cc8074fe9855207e47f450658ce21a3a831c419097d418614a83668fd31fac3f447038e06027a82fc7a50f6a200282ec2a905791dc6183876386ce1dc43b1505b85520aea82cc1a506c14056156833d060d3ffe06a90148fef1fe43fb8ffe8e131c243f986e68dc70aa43715057892202f282ac49d0ac9414e1548fe88e7f1fc439f505183ba175c10c47338fc61cca827c1a9059e04ba826c72b0dd31f8c374412f80ae04ba825c09f205a04927f4c2bb1fd20c1a824c7f90ec5411e06e858b03a5411615d90439ff61a3a3a9c75305751bc63f986f0a0833df43db503f8b661cde32987370f6d40f602580848e831fcc3a0503b838e0e5a81cc6fb0fe21bba36dc78d013e1b6c38246ff8dfe027a3c3c7e30f0d40de1cf903589ca0faa819c0732063122c05e502fa05a027a815d02b013d1c4e3f18712a05b1c4c3f186fea0571c047e1811ea02b01b40b990148e1f1fc43875017813e405c372502984fe01641668222a04f1f343905025831e047a38ec7f30e391e0e3f887828da704e438e86d30dfb1bf404f502386f20d72810c7270369407e80b8726829f01bc0a746d786c209d41cb46cf81da027c37d86fd0dfe1b3c36986d70e4e1c7438981b50272151c090473581de04a238ac7150f9a1cd280ec70f0fe21b9280dc7290fbf1fcc38447378ff21f7a36cc6d90e6d406613a80d70539083639b809f0db21c0a102c205003a08320a8c06f01ee054280bc7f10df540560248084a02702940538360a023016413f900f83be088a3ecc7ff0c8e1b7e36f87d8a01b19c47fb86bea017016c1d183f4a013007c0198202a00f14cc5534f7f80de05421adc6711efd0d661ad80b706b11d8605c835c8dc31b843b046e3860e1d8c37187e50d1d3fa67f48762a00b07a40f586689fbf0c9c7ef50039fda3fde7fb87f6a00302042394fff8ce21b027fec2bd1ff71f9c7fcc7f50ea51b763f486dd0eea0d9a7fbc6e30fca1a427fac67f07c6139a7f9c6870cd61b1c17986a69fe3079401a47718dc61dc27f7c04b040d3fb633e86c08eb71fe43ad47558eaa0da436e87749fd71fdc7f4c7f90ea13f9e02782069fcb071c2cb47a38ff21e8a7f1c7eb0ea93f8604081c502fd3f7e0e1808102fd3f7632b8f929fb709ec1234fd98c5a3f5e21f846a898b1af432287f70ff21f4a25dc4bb015213127eac67d066a0b127e9c01b00620f527e8c1e303c20c7a7e7c1e1048d3e7e1d58f9e8d571b143554fcd821e00bc1044fcb814a02a42b0476b8fe21daa7e4c0a9017207327e3c05b07e13f163c48fc38f9a1c527e0c3f31f7f17842f586689f7b02bc05a803483cb078c0f286689f77016c24983f09f4b100c7d24fb980b61a8c34283f89f6f1a8428a4fb5893a02f27d9c0f509a93ec60d085608f5700c408b41d58fe21eaa0e7c1d5014a073a7d7c5090d553eb633586aa9f5716147d4c48f09853e9e06d829e9f4b11e400384df0ade0f9425587831f471fc43cc4fa184ee19027cfc0730926111a7cec5830d713e6e36486b89f2f01cc1d28f968ac7123402d841107460fca2afc5630172157a7ccc1a10b0a123c2b24f9788b2122c2234f958cb23e4e19386b89f23079c1234f8f8d1e16cc7c6c7e70f731fd43dc4f8b8cce197c0d181a505d53e2604186b10d5e12dc0e284731f0f01440c14f8581ea03fc0be4f83896212e405e4f818ce218043188f7f8d1e1afc3f28f7d8ff21fda7bdc0ff02993de6331865f0bfa17dc14082229eef19dc3484f758526192a7b9c2ad065a0c127b8c1e704f208aa7b7c29304a13db625184a71869) (ReplayFast.packedGroup 6 0xa8e06b808885370a8c053829aa44f3f8c3ba522586920abc18c5003867a400a911c27506c1487e90f8396a44318cc323521fa2e6165a90ec59b0b65486e3198eb6a4331ecc3db503f8b3640fa08cc6c70d71044e08c801b0225485e13d835e87bb0eac1f943d387a6007c1ee521581b20222909c04d08be48461d283d486130cbc184520f80ca01a48fa520d8d92163a905c5450d7948261538335058d481e2cf8620a40b071c1c85203887e149a900c5a3006947fe3388690a3fb09ec1ae51098cda44228fdc5a30b4200d28fcc28f04a941be8378368a3ef07140df80bca3eb0a4c12a51f386560da2185c2a9061547c60fd8256a3df09ec18a9058a3db01b406a80bca3d7006c10151e98746104c7e351e7809a021a1a3c303068d3f1627287f11f8a04928f2c26106ca0d028f1c5a50c41478613083650e060e541a051df818a113c022807aa3bb00fc20083e723b7437403051d9a3ae3bec2068eeea3af10042038ef2a3ab068c07b814aa3a714847bd51d18152169489851cf84ea0a728e6c07722d206d28e5c1950586047a8e4c5c507b5471e063804508a601ea8afc62b22bd47160a5814f01fe149a8e1c29d017612fa8e0c049022946fe0ce837903a546f61bc819f03a546ee052829ca373037c14e51b78072055c03c51058b5a44128dac5170ac117ce24785668be317c42f98668a15342a40e551b3875e0eb433451b18b1612ea8d7c27506e646a28d6c3a907a90e2e151838387160e0c35c51ab891a0fca8d4c0df0541469e20a83f2a34b055c0d951a388f61bea8d0c057035202f28cfc5c50c25467602790e70f8d466e1bf86b8a33300e42058453232f01848cad09100f1464e0d58130a32318b431350218e1e40828c7c59f0b9145ee1ae835f064a45ea8c6c277053943ae02b90eaa31702dc0e5518981be12fa8c3c37904ea3e9a8c2c19f0395460e13486fea3030c0c133871b0e7e45f4007823ea2ff162c7db517d8606064409b517b855e0c7a8bcc37322ef09d41505175869a02f28b9c275035a43927dac1ad1f6945c6320916f8b4a189a8b6c39b07c945ae0da807922d31bc4394516787520f628b2c49d2261458e24c83f89f6b0a0c7da516189320fda8afc59f0c4d457638586f2a15f42bc255515b83520bba8acc3a322af12647e351558e3604e28a9c02f022942f6374870b0e2642f403051518a7606d28a7c2a9060945362298078a2970f64317846ea29300cc1045147891a3f1a8a2c2bb1ff21dcc1b351438af606d28a0c4151f8d44fe2f383f8a2231714888513d8b8a1a84309513b8a5a15a21bbc3770d7144e61d18fc6a26f1a84288513589ca0492899c6fb204144c61418640a25f15f4261512d89b6042a895cfd10405429e09090a7027144a61d183f8a24f009410150938e66424a892c30106ad448e2e983f8a2430c0409b511f83ca082a88ec3a307e5446e1cd83e6a23312341fc511788ce022288ac28306b9444e399879ca2230e8c20a83d8a21f18b435c50f18b8a0f62329c7a50ca5439e0178116a1a3171410250c781b2119404450bd821613bc09043a987520e9c33450bb809642d62348088a127064c23d86fea073064c37d503785060d7a7e6c75b0ea13f0606e84bc85df03bc09542e785ce198417746cf83261b3a3d5c01f0f553ee603290388dc719dc3714faf80b63f0236dc47f0db508ee034823a8ff3033486347f580d643423f9c26b21791fc624090368fd7019484947e38cd63ee23f0c04f1f991f6e0c490f08fa3016c87347cf831204823e6c47921691f2603290ba8f8f013c10147c58cd63eba09bc067026d01ee032807a847b01a411e413980ce04e209dc067027501de0328076886b01ac21a443380d610ca03cc06500f108fe034823e886f01ac21b47bb8fd61f123afc7eb0ebd1cee3f5873a8f6b1fac3dd47498fea1d2200ac7e300291c2e3f1870a8df71fc437d46cd8fe21b323c7c7f10f911dee3f8878e8ef31dec3bc47698ef61da23acc77b0eb11d3e3bd874e8f4b1ed43d247c18fb61f1a3dec7db0f791ece3fc87c08edf1dbc3e847b18ede1eca3d0c76f0f411e063b787808f5f1ec43e747a98f9a1eba3bec7cd0f511cb63e6872c8da31fcc36846d58fe61df2329c7e10ca5005636a80148da31b4400a46cd8d9a0052886c3030322099c1a0502581da4092883c187220d435e24690d6a0d701648354fdb80e23f6a355c66b0d553f3e0388fce9f5703747d5444780e6111a046c06d0119022603680888b9719b42e5422380b2088a115c0590455089e02c8226844b0164112422980b208a2123c071048d3e460388f908d4719ac35143f380b60fca098c0570261021e0368086810b01b4042408b80da022a095c0570255172633685c88ba319b42e845cd8cda17322e7c66d0b9d1a9633586a48d5319ac35446a78cd61a9a7bdc06f1ef50536037814c829701bc0a543f580b60fd21fbc05b07ed3eee1d58fba9ee301647b8510b8a7206d2884c62f0d711cd602b8734a20f019c0738155026d44162d58034a207119425f51018eae1d363ed874ca1ff0674097412980ae067409450fd8b16073a87dc049021d43e60d08581039943de2c081ce87f3016c1fc50f5834215a23a1c5810342159a390c7430e411db606e84be872b1ec43b6438d872a1ac41c647978ede1e5a38dc7f10e35)) (q (ReplayFast.packedGroup 6 0x138442f8efc9ffb3ff434748c3a6d2016446188c59d6208c477348c380b60164203930b1d55217e24f8ec31b92217c35c869d0d92230c44b88c51eea493c83241758d6205d42c953438d921ae41c08592a53b4a7420384051e614a76793840f1e4946be20384051ec944be94c85b49eb30fec9b84cf79d8633da6e4c0b50146372279dc28504624cf22c1c6c9016610142038f030b064c6c7804f039e063d8a77ac7f720c905d6011801702ea043a761c027002e19b41ec4dc988c612fa6e3c145055e0c6a6b7d32d1add36e694e905c9b633cec8d78ef49b5f12fc31786129b57016c02c8ec5081e3b0a6bacf57081e3d626b7cd7500b636bc6da8dbb1b5601646be83fb21e208bc6b74daf80b635d46dc8d830afa36dc41784ef1051360e1fd93049aeb0fec05a80a3080a101c6ba8dc71b8644bc6e44d7587f635d49828401080a36b46c193071ae1360e02c822f1afd35d61fd8401080e101402c8d751b0635fc9b18dac9b0715f46d7805921e24d0a6bac0591b0636c4878822f1ae94dc605a80a3097d4d660ab9358a6df1e243c38fc30dfe0024090536d8b3a172a9b5c6130c2216742e753698166028c14e53678f221cc29b2c59b0b613a461178e908bff3fe415f45fb8bfe19742fd5363a1e24d861178d70a6bf3cd42038f2aa6bb3c949adc4011e3143c6013801721e14c4e9889312822f008c00b816f022d4c1e2e29306a6b3019401c80790de61bbc38986fb042a047a8aec16122b94d5e33886bca6ab10fc3105353858609ac8175351864a0d729a7c39f086549ce0c79272a69b1d4c3f3534b83fa416a9a4c1ff0b69457603c915d02154c7e192931e906720cc29c8828878300fc03083c10daa1b9a9a3c3e31b3136ae02d8405081636aa9a2c40508163c5a958c68705e64ac29a1cd81045e35ca8a2c2a722894d0614a836aa67f138c6ea51dd8736477299ec05b00b23a8673182331d414cee0fe9336a6730a5443e5337a43a4cd694c82baa667204402c8017004a082441a81fd1cc937f61188dfc9e0746a478153318daa0efa98ed31d102d4cbe10c871502494cb6011801702294cae0e9832703994ca631986bca64f0cd47f6932586ce4c8e3bc8802a643005c012862f04154c7e0a2817ca61f4c3c1ec531d842e20da98dc0b301460a8298cc22f1b094c5e0fc81fd10c54c5641b882107c620ba989c0591d3e08cc7305311846208bc736530f80b60164986c59d0bf939fe02d822f1cfd4c2e02d930984623b8a983c017004a0822982c0b50146130a981c6eb0f1210141f2800700c147960c591e4a603068c09552ff87360ffc1f252fd88ee112c21983bf0efe1e4a1f9cfbd07e54bee24d83f2a5f317bc93b4e4b9ca208c472552f78c7a16942fb52f588be4bce1d28446a5e3098c06286fea5df14847bf4723a00a088a37bc30304961c8c09b8003001e1bda391c723204e1d1437a823b000a01da976c3250d714bae28e813a8def097437b52e9831e03b409252e781aa05ac04252e5876619a2971c0a301420e940288034a5c3148c7cf52df84ca086296ec05107b54b6e0e484b70b294b668fb8594a5af04ac17852258646489296ac91d11ce04144bf52d3900e20a408288109aaf35bc6b984e31aad4b4602c8225005602f2967c3230d714466214911908594b36327868ea597067c92252c98faa192a963c6b702fe05f40248088a58b10fc23852ad8b3a4ab2908c5cb0b92014c90852c38d5e10ec23752c1878e0f3c01a50ef803643ba95fc1fb257b0a3412c52bb866a0da295cc04d011945be039807122dd4ade75484011d554ad63da87d6a5671a14958c6c70d4937d66fa8e9f05863b7a957c07300da00b400c914ba29611b2956c6050b914aae0fd85b4a553128c32252a780e601bc29552a58966165a94fc07300e2457c036802d003218b494f52a38c8218a2950cd631aba055c684529f88e211bc25983d8a53b1d643f78690a53716cc94cc7bd0ead4a5e15382bca5230c9c036806f25214a560fc9045854e4112949c33d06b5410e821905aa523071c0bf528ba5160c9c947c06d00520064037811503014a364058815020a20b2945c82d0a82202a944c0190056080a2efc5df0cd14a1e261846ea12300e403090910f9121b6082886ca50b02b4050829c9a6f056c69b528384f2079c1125281a03a047a93fc27324ed49f60268088a4f707b40f78668a4f301a412e8702a4ef077c11251a78746469a93ac5d707d149ce076902ca4e301ac24086faa4df09ac0cc86fea4db069418a814aa4d719e435f526981b6499e0cf80bca4cb0e1414d526381b649860d080bca4bf3c6c2058f30a4bb36742058d96a4b7126c1fb525984e20a7292bc48d097d49561388fce8fef1fdc3f24f8d8b6a3e343475253889a112c68652518c8e493e36f87eca3b7476c1f2524d8c5218b4223524b81ba035468952498072113403c508d8a3a10ca37bc24b00ee1bdc8465247831e03b409b512d808e44b2922c07104f602f2921cf9f248318b4311523f84fe088a91ec4db0a011c2620684db0e12018291dc0e501da33f2384c709021542d602690b4a473014c91bc5c5041148d6029803483b7076c126908ca467169c918c6890cd148be12e81db049208f2916c1a301ee04c21eec49307b940be0c4902f024548ae0d2831504f60d5a914c3151fb5) (ReplayFast.packedGroup 6 0x4bea68fcea1046236ba67bc18f204240924e5c4950a4615924dbc62d0b5610f4310485f90be269c0fe89b690bf07e40fd89ca85cb01cc02b82e505ba401433483b300691f6e31986bf0ffa1d7c3dd82c50ca2176a109c65d0cae198c802811784e60892013c04d0109005602b802700b200546ee84071bda4da46fe4027802a377408b83fb016a028c261840500ae01640138deb1c2a4c1c9b48ddf045a37ea0bdc1611e75045e00a8ddd022e05ec2be858b00b2015c10987db031a37bc9b482311bfd1f6e02b80590fb5084e2c5805700b2084c3edcdcf26d208c46e8421388020fec02c80570fb6084c6f39369046237da109c05700b2084c68f93690462348a3edc0c9007615ac6ad84491eb105ee1fd8ddd002a009c02b8059080a38546f590f1045e377a013c0570802101470740159bba10042028027002a016475e823126d23bc200ac17b07f635bc41981171bba1004013817b01ca00541fd80b300b215ac2be885f019237e4760823119ee1f6a6fccdf91bb9217e02c8e4326d208c4726402782f6005442f817b002a37741fd8027002e3c0434c930f26293c061fd851102f53b2e7fb86bc9d9301046ad4e9182c606d2727c57d23693846291814c9b930c347e74db18312033c8164d4b898616262c486b88fb7062407287db0e261cac0da81b902c20d8c8d48d4a99ef15ac0c480c90146005c10987db0e26207639581b502a602123edcf45239636c22c1c4d50cd105ee3ed8ddd080a101c0bd80591d9200546fc85830b2e20747088f00903b01641188ec88b073774118858282f73774200840700b23b2c6ee87db022e3c0c6fc8e9107f6101c2008cf7016601641098dc91f3a3cbc40e817b1c9246a41188e4e82f705ec41e8f4310320c949694f4382662044406832f1fd105ee081817b100e34b60b081551a593cbe19392d29d230fec6ee8407080233dc00a8f4f1b924d0c7484f038fb60fec6ee8407080233dc00a85851e0637249a1882f09ca3a42781cddd0802101c02c8ecb9d7e4da48eb4e919bba101420380b300b23b2c1188f028fb70fec05a80a309863774202840708023d2c02c8ec9235e0fec8788e908533197c33382f0842702d40519102802b005406580c11bba101420093691dca3b847a18d48802b3774202805b00b200549ae8eaf1e6608bc9838e80802b377420080b30146016400a8ea904620a747704015802a4da49839312802b0fec05a80a3002a3cbc108c459097d00566ee811700b23ad41188ee900ae3834072805b26be00ec1fd806b08fe0e7c10887111ade39643ed8189002a085437f421180ae383402c8eb50166028c3688213042240ac0c48195053239641bc8f129e8b065c27281209e87005c8634f3b849e01da791cec704623bf2761cf4708163d5a73fce7f081e10347a14e7f9e8a102c7aa4e11870a4c6a0bbc1770d71381e0b88084802b1c4c07287db042600526eec0b30146016c00b8025053a080c79d933d1b5f08bc7384d8382c2030c03c4d7d8e161c7a6adc16122d5328e00b9126916b0104061915c82eb119c25f411780b6016445a8117265a35f208bc8b5022e05d46518017004a080c73f4ca38166016c9968d83194623046ad4d83a352356e1188d8c82eb356c20588b500b64cb46da411782ea356c205811707f602d4051805b26ba18b425f4175916a05d405980a300b608c414e8efc82eb05d46ad840b116a0fec02d86a126d2360c05a80a31b5d35e6127807a9adf162c9824d5b916a045c0ba83fb00b63c5c89b8f46996b16742e448b59ade0fec0ba81170802101445a8df909d602d4051805900ae008c00b8e07196a383c6ad8de71c221a8441c84c30d2616243f38ff9021e204482e8819064a1ae411793211bb922d62028401022e35bc1fd80b50146015c41784e5097e383a08bc023002e045408b83fb1d8602cc0518059116a35e46e18d851b9208c46c988c1053d35e60ba8d79022d38ae6818de98462341a6bcc6a126d20fec30985c51af201646edc231046635a26bcc0591a9f35e41178d6a91830e1c8cd48b5880a045c0ba932d00b636ec42fc6a107f614422ecc6330bb1045e1fd8ec302ea35bc05a80a300b6015c01380171bd237241ea844908b2119445a8d991c123c8c6a781970902130c02d80c100b23aac02b8e090b16162472b86b9022e217c71548b59ade37a41fd81750a8a02d4051805723b2230470684e5116a130a460d1d91bd20fec0ba8d6f0a8a016402b90f1260a22d42728de5045e376a45ac027002e0f5422c8dc91d86162435c81170a5622d429988c0a3b335bc02b8d591bf313944174de99bd24cb46ce4de9880a016c9968d989b57101c2068f16918719d4348485f81da4d620bad36902ea016c42f8dab1186103c6c1c2311df1230e02d8dab04623bea42fc059080e101476482311e0105d69b48d6f07f6015c4618d831bd210042038df91bfa0fec6b793691186360c6f48401080e37e40ba82311e0905d66b78de907f64da44618d830802101c6fc8175046236420bac4e507f615140ba885f23af08c48eb4df98a8a016402b8d811bda3afc766817509ca217a6f4cd6f1186360c2a283fb00b6016402b8df91d8a35f46f4840d09c205d475d885f1d8d37e69b4805b00ae47641188df8a3b335bc9b488c31b0615141fd805b046236348ec8efb02ea))) (q (q (ReplayFast.packedGroup 6 0x25e2585cafd0a662c2a8a9c01d22a550aea07804d030150a696085c8a84f14c429c8c4ca84b0b3418c53f7a7ee14b290bc31f242e0c6aa11c679180550863a481f904ad507e14a8646a83b0a4c323541b805e00cc26a4c3798aa14fc61b541983be17f2a0ac5392829505e0548566a82b14ec5764af195fa14fc5784c35a82a30d2657ccaf26ad505629c853b184530d6629853f1869504e1408222a8231abc2e84c2b8b3a1732613c4f1184d306e6158c1aa81f05f40c080d50111307600e803307a9306e60e853b0a62306a918c66d0b3a48c25fbcbe70a762fdaa06cee10c863c82a05c2930db950261e485cea5fb18bc04192fc89ff315427f8bfca80f0a3c9f053c1851e4f02a02c28f04a11f6e33e87daa8070a9c33b82c4a75314e49d44bd78a7214cc5eb528780da01cc05080af250d4ffe00a8820804301bc01093f0a75314cc63a52f182820452634c2b506310ade63492f1056e260a634d3ff275231a2a00c53118954ffe61e8c5309ee2fda9fec0dd200131a660884ef18d14fee4ca853313054fe609582e6a7ef12542b353f5923613d448b53f3833e05f29f8c31b063a01c415a53ef80de01c418e42b789ea13fc4af42b5856a0adc01a53ed88e2036426153eb85260d9a9f4c10b203606d2354c6030d514f9e0e18392a7cb4c9435f52d786920abc96b53e383f20aea9f0d25120c94f7e3198644a7bb17f42fc93db89363f1a9bcc62f26f13116336862f25d93076622853518394f667b7874d0eee0d9a9ebc1f927454f561f185d89f1f07fc3388f8ea7a70a4c0ff91449f1f41943a9cf8f0fce19443a953358c9e4cd294cd2992439317e2a48c5ea7a34f4429a853118694f4663a853b185d4f3e2a7854918d128965128c750a6e28b2512c5310a7a28929e6c6730cea31b29e5c0b902994a6e94d82bea7930abc1a98318a78f19ac15786870cd14f165ab853116b14f0e54a8531152d4f060fc825094232844298853714252846622853d14211b7636e868ea77f07fc9dec33522894eee2668c40a7731ef478053b78992318a50fc541143d30b6299853f18592bbe299853f15dd287e2998539143d4ed602983d898cb153c63253b38a6614e45854c2b8a6614fc29c8c2a98ef14cc29c8c76a763343c2728d16a75f152c35e49d98a7227628f9c1af23e54eb62cd86731f1d48062e885cb07a248029d5d299057d4ea627884fd17fd4e9e2928668a69b4d347bb539f864a05149cf53a58ce61a3a9d1c2a705753fde1928ff6a5cb0ec497253a1864604629cfc5290cb21ae29cec323055e0d2418d4a05802a21fa501ca05273a280c29d8a12a73b14f42a18c1c940b14fc29c854114094e6e0258086a73328642a18c22a72f2f042a189eea72b134c0a48528a72707f490e5233855e48ca9a6c2a726994e463428600a71f02e41af4c5f8a96317a456c0151159223e00a888ea71b00c400f8114a71700bc7bf53898a622f329c3c4b501794e1633586c50d71425e84b8690a7070bfc66153818cfa0cd435f537f827a05fa400c8010d794df69948caf995e1ff29bdcfeb0d7d4de61e592aca6ef068c07b814ca6eb037426153738c0616742fb5371820a0afa65ac60319694ca633c9328a6c74874323822d0bb517de34285f6a6bf04144765081a1020daa633c54f18cd4d761958ef4a6b3041446c533d803e0822990c6550d714c560cd8392823319ac08c47f78fee1a42987c4b30a12163a985c6070bf14c1e1e585cea60b014c2395303896a0f342394caf8fd24192655ccab193e1aec657526b8c6649aa980c19b01794bf61e8847291cb041447252fb9b3a358c2b98da0a5e313e427d84ed18094bbe27c84ed12bd4bae27a897883a3066c0e852df8c664a4a561c6710cee2b0a37bc2610ded400e33e9002a393014c8e451cd81864732086c047021933de0648cf682f7033c0bd4ec981863b222ecc6790bb149d60669302a4d30e7497e525780ca4bc2926c0c903693f160cb8fc4868f099c1a346db819a1b6a6f7c49f1bdd46fe06d91be9af3010c6bc520783264baa8ecc48724e94536063914ca3af037c92b51d384ea49a28ccc0c7233108ee133823aa36b120c21b51af88fe1fd2828c26920a11fae01c87ea9d4307a4750519b80a6377a6d7c4771b5d272e0d389caa2bb069c7084d838082360a893c0f72601445e19a8feca20706b481b50f181b2445a3e4c0c10f911f1636287c4a04318ac9034de7834e379a109c5e30425372613d8dc89fdf069c8e94f9184f23e427e8cfd11fdd40760a2852a9fef05142948667063d3fa6033806906153d6624e8f5584fa02f27a1c49923d13cee0e385949e5f077c1114f03855e0ba243ac1fd0b6521ce439828f109521ce315862d1e06212c43b887510e53c0e03280691e0521d63a587b525560ef443a4f038c56212c43b81fb04a53c060fd921c9d9709cc114410d89b60432760c02f00360822750c2cb044d39360ef82269c87111c8af4e218cca17f270ac59f0c56172a707d24d0c4537fe325924f0d2537f633382ec9bf740740304df981b2022a69bc1dd25bd34b66968d371c41323633f86750cf632326fbc97b0a6e237a6f7c4051d8537b6344859d0bed35d68d78d749bd74ad43234de781fe4bba6efc5c51bbb07841034dd18ce23b2a6d7c39d089610ca6b7c36106be0c8c18f4d5b8bce) (ReplayFast.packedGroup 6 0x10fc29650e9850208a23a9c7530c9a4cd23a9c7530d1d082e02990e90415555610f820295172a2c29c8a86aaa708dc3125551892a111a3d6c55702721c743d6554f8c5a046295ac645256a16c2aa6c35107191f063e087feaa971114293554980a65372aa3c6c50a121a8a7e6c67d1f99551631692eca063066c03780dd2061550e0cd814aa047067c8115541a00a089aa9fc5ef234d54f601d80e702aa0324a80c1392a020182a22cea107f2511401982d5044d54ee0cb84e1279d4bfe24292feaa7311e427192feaa6f11fc1cf83e4aa6b10448ac553381ce061c09c5197881a113c8cb41ef848e07bc31055318ae20634926470981ee45721bec03b0e110dc61be83710d7144d60cb9134aa5f167c3115523aa461dca6dcc6751b7154b616082faaa570514333831a899f039426784e8aa530514a93c3250635548e3b29522aa4b041494b552385520c1aa90c0c903663b0e82680609bdf3b0c6f784011e99547e0588023259e1ae4193814aa49f493c34754aba70252ac7ea551d80b6016475584e51d654d8e02c80570cca19741764e138c66384a3ddc59b0ff61ff43ff87b90f761b7c9b14f3b8bea532a0bdc04102f50d1e0c88346943f1b2479d4a11943e28426bcc0c51af14b1631692c4aa3710648eb51e1831647821c5c0d907151b3e03386ceaa3306249e75275881600fc03051dba4ea10147e187cf0022000c8ed45a78b4e3f1aa8bcfd32971514614a945106cd5456082905caa2701441ea551181ba415a837d06f0d1d543e13b9262aa1b188c7c88600aa173b9c741822d1d615426a72829caa0f01b40398470aa0b120428e934eaa07197c330810080430c940378071015602b48bd80208def031437b55018e3a1b9a74bc327038e060a5fbc32f12492fb65fb85390a7e2fb22fec6890bf93a567438e951d2d53fe0cd8f7ea9fb060c0bf80f120e953ee1178ea6a93b00d40a093f0991b3234a4e537b865e4dec82d5491a92213c427e8bb895df2bbc57d853515d953a615494e89df307e477c54f984920d9aa7bc249229d53d60378071063d53ce1978ef8a9e307e458754ef8d62060aa4cc32f27d54e2e9c58246986f526461b54dd80e65372a76c1ad063553ae19a832f149953a619783069d2b1aec74a54e78ace14aaa72c27104ee188aa71d2fd213153861388246a99f167c2e594cf29bf014c2e4514d808a4532a20c66503c651028f5c02f23d553761d28034a79f039409043b18762111a631d3cf18c6152c63a47558eaa0aeaa6dc27f04493c1678282311d99482633e9208a4e7139493953b7865e0da277cd3eb244e416a625cef108023be2265c4cb276e312a7e6d3a31f9a4822a6cc13f0a51535e32f93dca96b1a24a668668970f52d45c354bb80760182988d4bb26223982a6ac1f90469509e0fc905a98ef509c63b54d385da534607d8668a99f167c31390990b95533615894cca943016405994a0a18f013486354bb846652eaa66c2b300693ae677682311d71532e1408224970f2e1c19e8b38a9933ac41178e82a93314e429d8c249feb52644ab44cd899a153c7fa4c13a2ea3ba227fc545195d13e627c8c1309fd531e5d1905b1609531633382e889f3306462e84f91911304e27e84fb182552ce9c094b30d7d530e27e8b8aa9832464a5fc54f122d5156197830493270cb44a34989a8aa264c2a7898889e74bbc27954bd932e151c4c854bba6223a7aa5cc051022952de5bf833d166152d619a94b3865e2cb2a58cb6117463dcc5ea54af827e14b2a56c32f060a41fc36154ab8ebe1ff2a54c0f301ea19a2a53c2f50d4951d63389474a94b163436541d3815202e40e954a385660ba27f5cfeb27014c9e14a9326a943015c058835d05cd2b5656b854f15a917fe2ff87d4a93f0bfc9fc53cd8d1e41949e6549d8ce631b2a4dc32d22892d4e5a9853f16bd45d61188eb486970d2c8ba5499929a13c44a7498792f613c44c35497893210aaa45d48b13052aa62998aa8a92b13f44bc549391f613c447e4a93952613f42788a7c95272a4c27b8a7aa9232edc27b8bc8a91f13bc48b548d827a15a2a45c96909de263aa44d12f05753cde0a2852c9e633b9c79886431e6d521e05380a506bd52160fd8a8ea90714cc58854818d1217e2a3fc33506cd51f60fd8f6ea8f71a84746547989661442a3bc29327c951d633d867d16c94eee34286c50a124a9630386a2985f1b1428492a4984730bc2998535184530be625853f185d1cde39b921c8997132c9dd5473896e12bc05e5335a66a16ca3fbc6710fed51c62a2852aa8df0a4c7ba857906d551b63a48772a8d7320c29c8c56a0ef41dc25554698ef61bba5b4c53316d1519e11b8250a8cb13c44c454638a6631c2a30c09f0f52155a63bcc7718a92a8e2998aa2a8bf020c0c1545d8a722c12a2dc1fd1495516629885391529515e88b8feb9fd64e8aa2ac5490a96261a12bc1ff2692095c3a787bea8a714e42988c46a8a350f432550dba1b6192aa27c2931eea5136a1e8366a8974ad43255449842e176a9c3c4ad270d511e0fe82a7266d51168d983f8a88705f48e0817ea8831724a1fc053040513ce279895ca85b50b44b1543d8dbe1ddaa1dc2951bfd50e607d812ca86f0a5453454358c66501aa19c28f0c8d50c61478dfea85f1f7c3c24b0b961614e42988afaa85b13bc4c444f389e6)) (q (ReplayFast.packedGroup 6 0x592606d90eaac8f11dcb22c39d086949e62e9963f1a2609e4682806904e6341c1408d1b04b649e437d87af0e4e18ecb21c0bb016e1aec68b85670ad6161467f964186ca06e2b1fc2731a0e0a04b06532f832a0b0c00586ff20961ccc007821880170024005932eac7b096c13982751a06342c0ee82c325d3086438a92e8ac770d9437d87270e060e5416082d323ca443467d830119fa40ac69180e32c4958e60c4818b05bf33ec16f8d0aac6f17a468c54d181f25342b1ac0df1a2658cc1178d03014e58dc6879635044958de06d8cff031201a406f8d13017e10148ed84e52b06345c37286e90df658841348d0b22ca346ab1ac03301520fe2b19c47708f258c668895591a1d440e1b99102ac5f344cb16c4191a3144ee0d6861d227558ae2e98640ac5310142038d130afa3452b13c3012c4b054c0a556238316098437d562180d2099c37f50cf84be099468390cf1a09587e248857d0acd58761178d0905a6340a91ac3a92469586e3208d1aac33449c67e52a1832e064c9508cfaac2f190c683561586e63422b09c13119f558467d3960f870a3422b06c6431a35582e3218d12ac130b4c6845607aab658161668d08a4570b04682922b19f9580e07b926cac030c940c155ffa5063412afec2331a014a869168cfc8bcb061409745df8bca177a7a5c4151ab5349e9f5922727c52f8e20084051e952ed669392a097072ddc5f1832d17692cdeafe8b37067a2e0aafec335065e2caaafdd4eb149e297c19e8a78a9d753ac52e832d14cd264e493899312b1249e49389329eef3ddc5bb55f9966a0cf45c04d23819206ca68ecd1d049a09246914d1d9a3a092c6ec55e7abce2612afbc8fb11a204144774dbdabee36f42278d12abef114c2258d109e77126c79d85f500660fe2ae9c0692ba557d62878cf0abe7007404355f180a60f6a848c0c121214e0e3359382ab5f013433695aeabdb1e6cadbc791086956be1d295ae990719ac17f8c9c98af30fc3358c57190613b427a8b029907315c33595ed2b6d315e336866b18ae56dc27881fd1905315e336866b09da13d462b55ef89360fe2af6c4f1162d57ae816936f2bd300441f24d459d0a08bc75a4bf79a8a3532493cbf7124d579e9af8922a72316949c855e5865e0cd45944d859b2608c46c255e381fa052aaf0cb6117460cb45ea55df94f615044d754238cf6508aaeec3270225576e90883d2abb3007401983d8abaf15042a18c20abab10442e4514b80de01cc295806d005a00647d5914aa9cf01cc038806f06423586333852c9a5b34b46b04d339a66445a057c0af015601cc03794e6aba7099c81555d1864653d2943c62f250e0f2ca8355cf855e53d2710c6611c414a8e05780ad00e601c495155cd82ae06d286cc7f121b2481a900c62f24010ae601980310571572e31785c893cf572c4f3853913c5572e29e8541173528b65e6853d13dd286650c85391459572629e8539142927964f285370a66278a4f2c9e50a822e629f8c03502924fc2ae3c07100e6457aa91d2830426188a9dbc32f2a464edaae2c66d0409570e485892b2b83041446a55bf88761882822c0cd23b93ec62918fb098af07f462b4b138cee4112521cb1303f6290aadec295289556e60299149a2920f62555c1fd03f22aaa61fc4d9187d310632882ba8377018482681ba987f56e457c866d187e19ac3a98c40ab7719b43358612ab7319b461f81fd15f11e9e3c187a6ab6f19b462781fd15f956d60a2939ca1bb4374a9b557188ba0364ab855b3838e164aad8c56b098156be22f83daab5b11948f355ab8de201e2a5ec0cd24e9266e48b88e1020a25e24c4c989297a266aad4c5a50c45081e1228206ab4f07f484f54498d025122706ceb51c1a0b0c7895069a0d25352176c2e905da06a4a69812aab4b07fc3a955a384fe0b3439155a183fa1d4aacfc4a30c9556762a0897caa1f1274a87544ba89616d2acdc43f203953b624e849523c542d60d394ec9d4b19b485a81769ccf399c118822f1cf1399e73382331d49566623c847d1dfd06de2b981b6ab2f032c12e809eab2b1adc0bf5593806600ac012801d064a31a29f4c0e503124fa2ac8c04b2429563e53281fd146956363068f08ab170cf41568304a74f4e9c18f55898b4a247a70dc6770d1d349eac48e1b1a4d174631785d0898b18cc33c84c4aa2301c413e9510ab13058469354c58cbe5312ac3c48d07ed387e7b9832d0ec535967428ee9045a3ad2699d32325752226444815b02aa34ca444cd2902c2387a436c86d1111358668a8d6102ae359a6afcd5f02ae3592693cd3102aa349a70dc15b1c352c760fc81fb1639493e927864aab0b561455f81f914b556160fe81fb146545a606181611b0645a40dd4d4584623512ac1c03d00c1560601c8076aaff03b4090557d81da04e2abdc63f0482188aabcc32702fd49ee93d8246aaef125429192f2a38b069418a91c49ff713dc33a868d1ff64f8aabac1892a4155ce28b814caae3122c25f501f84c2407a6e6c18b1b9955be20883f0aadb0e7c23f83e6aad700e40305569814a02e425f5567855a0c1aab2d0cb244a0beaab1c1a7029555860d5812ea1a70624869811e8087055c0218078aabf1b142cb514381a2450aaaec59d0c06172aaadc1e704f2088aaacc49307560fe2992d26b052a4c92a97c62b2a5d555e244863aa66b) (q (ReplayFast.packedGroup 6 0x346c09192071a2e44ec2698568a40f340c1328d0504da346c30e8d1104d6342c867831519fa0c0412f8d070052408c01191d319fe027407180310a3a481c38f87250dd21e5c21b8007073e343c9ed94d387f644f2867cd0304d6342c1328d05005e3f6a811c0231a06433c68982651a0a097c683826b1a1609b468d809304b6038c0918c8f093a345caf6836120460d7416082b319fe0d8c1b9861b0ae6534c17190d319f557b61368d1b092e344424d8d0f073e127468b82651a0a09ac685809d01c60c0418a8cfd0a3a481c3928797086d433e1368d1b02461244867525380660fe4aac83f508ea12646888d171a32106c20a8d151a1a494c2b7839d2bda1fe2b0cc419228d4ba613684e50bae4ba2affc47d090e120c6898d0f1a2201cc3e8527f9a0e0a0468c85e924ee57f279dc195019a49fcb0886e50dd21e0c387811f00120044b038d1b1e76343c23c87cd2c42174caff5611819a323c93a8d0d075201841fd84051a1e34642f783f4a4ff06540668001000e000c01e811f1a021c64389927f0f1a174c3e68d0f0bea346cb03c47d04de1bfa822cd0500d21b9437d84279a16065467d81912c310b96091812a80ab01cc24a96071a36343c686849f0246323c21390450ba6175c681927f04e643241098d0100aa4a0c76582251a0a00bc01996352ca20b9467d504588f24112b03cd0f1a1a09dcb03961119fd581e23c80cd2c0e174c8ee560788f2033430e91651a0a342c034818b04ce58aa8ecc5e72ab1415e13b9056a10b0e6c24383ff0ba60f9c3c686ed007e44f467f90851a0642bc6f45085807e0e6c24383ff0ba60f9c3c686ed210a341c8e5c0cb00c142161ff803f227a421467f513d81920182857d2651a1137ee09782b301f658749188ec11a0106a6139829c830b1b6469b4123824658cc68981a91a1e02e4207840b2c0e3452091d6331a2603340d48d0f0246340c0c2847d08f611dc68d8d171a2206ac0d681a7075633ec6858cfd058640947e18d190dd63d2c6ded2751a190616b198d13019a048c681818500ce00040048cfd0346069467d8d0b1bf6472a0c2cd19227a33fcb198d13019a06a468781231a0602e48ec8d1b0bce469c686818504d609946858d05035a187468b92751b7a15cc8574185817206a468791d91a36179c8d38d0d2c66344c06681852c571bfc3749274a3b358cc68980cd0352343c0918d03030a02e413686ff0dd249d468691418746450289ed6331a2603340918d03030a06740cd819f2cae33ea3f9c41b1a3106a6b198d130246340c0c280b9016e11e43f98cfb0352068c0d5819d1a1633f468b8cff04d6019c06886ff0f0e10148ec913d09be3454b318d1b2c560f9c1cd8d1908423432b31d6331a2610140918d030fe633ec0ce8cff01a211e40d18cfd00ce06140d48d0b04d61bfc37487870bae586e030800707cd44f60918d030fe633ec0d48d0b04d606140d18cfd00ce58cc689819d19fe034420284790dfe1e1cb0d913d0bae598c68d513d87ce08bc1cd8d011a12346489e8d0cacc702e405b962aa3b3048c68187f319f606a4685826b030a068c67e80672c66344c0ce8cff01a2101423c86ff0f0e02e405b91d8acc30ff48b6561bac66344c3f98cfb033a33fc0d58d170ae634542c8840309be2ffa8ecc3e923b2174cb0d47f3ac66344c23c81231a0606143f98cff01a259842728d17035a069cb2bcd0b19fa48ec13582c32cad5986b198d130fe633fcb2ec47901a2476a3f9d6331a2611e40918d03033606840cf8cfd1a2e342c06684e50fe559662428d0f0912120468d8d110756356ab27c2311a0558ce0918d03016e08c48dc8d06ac0f47a468655ef882e561a16ed6051a1508ee2f78224824f121c68d4123830a02dc0919277250608a468096591a0a0b04119961d1a3601a41348d0719f63424b2e82cd235257bc6898cff2c6603340cd923b2055048e68c8185014a02dc2e985e90bde17b468d8d0f090e048c67d81a9034606746858cfd19fe09bc03380c923ba1bf46868741024e088caad81d71a0a08ec147964e824f02c40558c8f043e587416e8127246a3402091cd190bd2346c2f78d0f090e59840918d17035a0684b035661814a02dc11181df1a0208cc68382a12cbb34241198d07070a0dccb03d5ef19fd048e68784e51a36174c0c282c102461c643c6965d07d6017c0068011205609bc13496071a15596668082332cb2341ab2fc4171f75597627283e8acb7108c85955ef814a02dcaf782c11e5e3404119964f853a341aaf7cd190192342c05c8c8f2bde34041198d071a12596468d964f1a1e17bca225659814a4632b27c18504de121cb2784e51a2e069c67e923b2caf019c815564fa6de40bc034800d1a0a0fac2e99282abdf346406480b703be4be493b8d0f0ba617a468d848723ba48e46864d6f8582088a08dc1e71a0a01a40ef8d0119f657bc13f84e51a2e06b40eb85d32c9e35bc688811b2cab344c06f96538466341a6b7c21f03ce07a413f81ad0e02148c6b756518a3e383ab27cd0119f6139468b81d70056009405e848f092a344c688811b873e00f485b86db0f0a046c36855ef83ce34140ef8d01006600ac01282691a36593c7da8d1709ca343c2fa95eeac9f09a468d825d1a0e58dcb1a564d835204c2b03d6071a09592e130826f1a0e346c06f84912191) (ReplayFast.packedGroup 6 0x3e9a0ecc13b0462341c13b81d9036233ec0cb83ef1a1e139416e80e3205904ee034806b1a0a18746884055840e04ec68d80551a0606c467d818f00ce0fbc68782dd01c6008c014812304ee07641a380bd01be344c23c8d0924e640ac68b82c10586440c68543478276346c0d88cfb031e019c1f78d0f05ba11d424b849d09221c146888d171a261e341cf84e5080a0f92103cd0700aa593a09dc0551a0606c467d82070276341c065834705861fd63fa8d0a8277081c05d83ef1a1e015468185d7036233ec0c780e3024609c413a8d051a160774b1e830305864ba42719051068e345c68a8731019a1c746898e4f0275081e1f78d0f00aa340c2eb81b119f6038c01180290246081c6fd80bf019a032c08b80bd1a26341c161848f0916342c6848d171a220dcc89290d89bf701546818de9036233ec02a8d03068e34241618d0b040e048c6de434787de343c24381b119f6063c16e806701c640aa103c3ef1a1e121c02a8d030bae06c467d818f00ce0b7407182c12056045e1f78d0f036233ec07180230052048c05f80cd017a344c247848b1a2e3f146884055805e015410380cb022e341a103c055068e00bc707827904fe09cc6828d0b1a0e081c6fd4e0f80aa433a3d4c48f0afa15821a3c3ef1a1e008c0148123090e121423c8d1b1a2e344c14090e524fd0156017805504fe58141114055836204cca81802f00aa03340658d131a0e41ac13991a905660bac1c280c919fd01562e98d0b1a32178c2f487a907de343c68d8487036204cca818cfb031e019c16e80e3004600a401781230e061c1437d904b072a1e3439384e509c6345c68a83471c1e341c872906b1a260acc17586a1216e1444688842100a9383e0d88cfb1a1634642f48d1b0bc61ea41f78d0f090e063c16e80670e060e5437d8727068e00bc6fd8d051c1e0c041234e0f87de343c0d88cfb00ce063c07182dd2096138c68a84e51a2e1c0c1ca86fd0e3a47841a0813719fe0d8c0a990f69bf70fbc68781b119f6019c0c780e305ba412c2718d1509ca345c38183950dfa1c748be8303221a054c8f0836321ee33fa1a3c18f04f209ccb1f8d051a0e344cb2183468f530fbc6878d1b090e06c467d818f00ce0b740718031005e0b043e58d070196088caad86fd0176341438e83030276145c70743ef836233ec1f787a91a0634241618d0b0582048c3fa82311a0e36f61b9835e8feb09d46f447a98f5217bc68c47f3836233ec011802902461fca3d4c0310f520fe23f9d17301be342c86482c31a051ea60d88cfb05ba038c23a84990926123468b8d111a26065c03580cd205a123468980cd036233ec23a84991a2e065c16e84931a2201ac37d86e5006213841fa8d15082636f21f7c1b119f60b7407180310f5211d424c8493091a345c6888d13032e01ac066904b09c234541f787f307e90fbe3d484991a2e06c467d8475032e123468980cd01c60b742498d1100d6412c2708d1507de342489b8d188f5300c43d48fc6800b001410c47a99bf63f0c3758e2b1a061ea4683962d1a26032c93a8d0d2a7e34623d4c02f02461ea413987f49c5737ec7e186eb046238ac68380950f5138ae68c8419082a36f46894dfb836233ec6fd809b031e33f407e80ff2c5e1ea46838031191e0fe42f8960c9bf706c467d80e3023d1ea60d88cfb05ba00c46fd827304ea09c46818d0b1a0a065403487a90dfe0334689962d1f8d1c5638a8d369bf706c467d82dd01c600c401180290246323c05e80bf01b633fc0c4811f20563f0c03380010dd633f403080fd01fe0fec7d78d188feb57fc68d85f504491f2e139802f1add1ea639991231a6d081e1608226836306c41038d1b059f0a0468182771bd1081e10380f719fa019c07d80f905ba323c1678d070f521f2c68c87f51f7e343a3fac4870dfa03248578cfe8f9706c41678d0704e6340c07b8cfd04ea342c1388d05060603e419087cb1a1e175c4a147cb836202ec01883f88f5303dc67e81b1059e341c13a8d0b04e2341418182731a06077416e87418e8208fa167c2311a0634241699206840f06c405d80f719fa008c0148187032233fc68591d304fe38aa0d8c0290046048c10380bd0362342c8118d030462341c68482cf06e6521a103c0a90362342c8118d030462341cb0a82a0836303dc67e806705ba06440d881d9040e11d424d849d092e1c146878d171a221e5c28e87f4840f06c407d80f9191e081c2ef8d1885af145c2b442078c8206c20ecc0230052048c05f80cd017a124468941b181ee33f40c890231a060b7407180230052048c68d81d9017e033405e8d13091a123c6878d170bae1aec0d887cb2aad06c60668d13091e345c2458d110a3a025481387a9027215640a9856b03623f2467f41d99a3637ec07b8cfd00ce0b740c890231a0657b438287970e061ebc01881d91a2e081c2eb8d0f1a3255641fa96191a221054689851d1b5e3432103c6bb05ba555a0ecd5ed0062458c6878d092ac2408c68185d701ee33f403382dd03221c0c36c80fb01f2006c64782c105ae34dc10c86691a0a07641188d011a0e167c1039254abdb121c24196309bf7048c6fd5023ac12408a903c123025d433e0178224a04700bc11142dda046096c01782232046433c68d826f05b9433e811825b005e58dc11250239a060994682826b1a16433c18a902304da))))) (q (q (q (ReplayFast.packedGroup 6 0x9a4a8d84490352077414e82751ade342c22d84631a223434241839d086a1e4c3ca87330e8a1ebc69b823f067a18ea0ecc1a91a32343c8618213001a346c14d81d9097e0b7422484871ade116c2318d111a1a100421a90cd07cd0b761cf839b1a2209c468641d9883e34341cd841f1a1a00fc1fd848707ce1e3437681d884e3107c1084213a186343c0d481231a2637ec68882131a0a01c486590c91a0638ac02b8cfb04e21b6c1358dbc84e306240ca82708427343c0d48d131bf6344485b878b0db2393c1098d0304ca34dc70786db0582179467d4213846e37ec8618d190246084c16e86289c9f37ec6888d0f1a26393c8388d029c9f06a413286db22ee109a6fdcd0f1a2611e406690c30016048c03990c91a0637ec7158d050542438c13a8d1b1a16109cb10873320a20b0416196129c57048c98d90ca9bf7430c09180732192340c68781a91bf6346c13b80bd00ae33ec707861d1a09383e23c80cd1a120dcc6858427058658843998d369bf711e420280cd035209b4684838506e633fc685818b24b2341482296210f0e586a6ded6151a1535be64788c11a1109c66b78d0a83530a6c0d48d030ba634648c6829d1a3602ec12d827504e2175c68791a71a1a00fc6de860f07ba457a6decd1907f6106468980cd08fa41140ecd13d03b136c680282249adf0de467f47f5a4b2341a3f9c2630dfd1f463fa814a8f9711e41fe911a85bf346c24b8d11093a345c03580cd08ea077c0f38d011a0a097416f87030e8a48ba16fd2a1032e066416f423b9a32494c11d4347824612641a3827307e64b421a3c4991a0e0fe401994cb2c19049668487cb1a0e09cc13380692c720324160805902460b4c1a38cfb1a26049481795d3247601bc87687d12761049606f8273024611d4aff90c9024a346a3e5c26700d258e406482c100b2002c09182331a123464680963b03be11d43e58db100c21fcc68680531add36c623a8059001600dc01f8d0d1adf5374a9f8d1108fe343a3e5c3650dca1f2c3b587f5860247923f9c3fb080259646878d170bde45823e5c00b02461b94375876b0e5a4434691962519f90fce76580df1a260fbe684834785820b4c16682d5059633ec79d8d0a85cb121c13180cb05ca3414034964f1a2a101c8148e4d1a160b4c67d84e3032a57aa172d2832c9d081e2cf85ce801b081c00642e18316590216ec2810bd24b42167c0dd0922596a106c3a31e95081e13b91b883b3583c67f41b180160b920c2c18d24e104ee06f905680ab04ec02a93691a0d04ee0928123001a09dc8724125801600ac00c802d00e6344468c847f1a1e179c20c83f280ab0164b27400d9a0e08c493f8d028017048c014802300620fbc687805519fa002c23a8487090a11fc23c8d1b1a2e34446898523088e272c16794728017015467e81b119f60b7407180230052048c0058d17041a04940c28d1b0276127405e800d1a26492c8768cff1b62341a006c1851a360764681800b1a2e008c014800d19fe543c6f4400d824a002c68b800d041a0fbc68781b123b633ea0c2c00b1a2e0494006820d00aa33f41f78d0f036233ec01183471a0e43b4689818523b633fa0c2c1250016345c1a38d07041a06c467d81d91a06003416e83ef1a1e175c1034125841a076468183ef1a1e06c467d82dd024a0b8468d85d7265e1fd2092c0bb041a0764681800b1a2e0fbc68781b119f6038c04880cd0196344c68387f304ee09c40928d1b1a0a1c5c2eb818485c308340ec8d03036233ec16e80e3050609f46858d05032a0b0c86f420d83b2340c0058d1707de343c0d88cfb0246138c68a820d019a032c0068d131a0e02ec2be87f304ee09c42b08d1b1a0a175c69b936705c108361f78d0f036233ec2718d1503b2340c0058d17004600a41068189032a33fc68585810f9608c4683926306f2074a3e5c0bb0e8508360ec8d031a12083468582311a0e1c561b9829a841b06c467d81d91a060b7407182c3041a346c09d902a841b08340ec8d030016345c02a8cfd07de343c16e80230bae1c5437f87870e6608c410c8d07002643b41f384051a251c560058d1700aa33f40118029024601ac68884950a461c0405e420d841a341c1a3c1d92c9d08360ec8d0307de343c16e827704e2346c68285d700d2083469b41d98016345c0ec82791a0a01a416e82731a0e032c0d88cfb04fe342c0ca87050f2e0b8405d81230ad10b8602a8cfd07de343c28b8523235e34420ecc05519fa03fc018801b004600a40178c8f04460894a5a85e31a31045e24a8fb0801b008c0148123017e033405e848f1a25002e017800b1a06076413f8d6f0016340c0ec827f036233ec0cb83ef1a1e139402a8cfd01fe03f416e80e3005e323c89a87190f1a045c825806900d600346828d1107d6174c115861f05c219a208bc02f022d07660058d03005e342c0ec83470196341c1398117822e174c11243479a160fbc68780e3036233ec0ec819709ca0b74825813b1a361aec46341d98016340c3e58d0701960b040d88cfb032e00bc11392790445002e0d88cfb00160b0c38a8d0a801708c468383ef1a1e076468d85d7068e06c467d819709ca0b7407181170016412a38ac2311a0e0fbc68781d91a36175c1a38123058236f4684434787de343c0d88cfb01c609c413a8d051a160b0c38a9134840f4cbc6858d0906e6) (ReplayFast.packedGroup 6 0x11cc2234e4f831206d271fc17f2af24d42719c1ad050612747da924500de55e48bd4e2b85525222172c62f040e4b1402582e49c1f17a48744d819b2208c46c04df380a24e341ec4dd780ea34746eb824f1be537ee8d98fc69bd300748734dbd814e462a6b7c02f0066307490083d89a9b23a44c08105123d351e36492ce9a7f121481a40958f0a1b9c1f2809500c1348e7cf84251a37122c2234d19881a54c4826913c9a2f450c80d912c9a2b039c1be4d1389024232688c17f009205f2687c04f00960602686c0f10299342e078819b029934268d983f49a0f18043188dd0970f2e1c5bd4d0598c63222681c55d29b13406316935499ff00cc123827d136d33f62d6834699f73b942058ee0991f323c119822f1c7d323e71a82311c6531863198deb1e01314e769822f1d352d3ea26864694331b7ca0f499980e6125493041e783ce353469f82491a8d264e35786b7071d263e259847292e331842a58c728feb0c8c1c844ed8fea26644c184ed131d249e0d38f7e8feb1fcca32897c8fe713ec97547f192da25c427d89748fa3197c33382ea8f5f532c31147958d920c9c902478b864e0c8c0a5476f8d0e1d1689382ea8e43166c95a427180b209c238bd10105751c56318952e8db318ac12292c1231d08f6ac59015047a1c8409c463b81da429a2f2c33527d5109e17d8f3487e72d3c29f8b5887df06b42b34347887e4642172c08501b23f6216fca190a8214f462942dd81464ff406e954908dd0b569d4940118a508ee06c808484470a0c9334219819e1fca109c92713260cd419e893483d30c9c1c941e783ce3b5c1268e7883cf093c1258e6a836303448d14127809a5372091c641092e189a08dc09d00150156036832500a9027606b925880ab020ca4e400f8876003631691e28017002c0068d0304be09ac6838d0b0e2a3422006c00b013a00340508123001e342c130964b1a0e344c1f781e8801f002c04e811a8017002c02a8d0f001a02a40078d03024e11f423b8d1b1a220eac89f8d18824f003468980df1bd1003e006800f1a02595402a8d0f08f611f468b8d1b0bea0d1a02ac479090e12146898d1b00aa345a007c1df001a029c1128d1925f217a40938d0e8017002c0078d03023758140d88cfb001a02fc05382230452404468082331a0e346406f80db0bde344c67f8d0f0236476a007c00b036233ec00680bf015208c41178d071a32340468480df01b60dcc6898cff0312079c37d86ff0dca1e1c93a800f1a1a001c001902b042e1f348a08d0e83cf06c467d800d01b633fc0c4806900ce48ac11d400f801a02fc054927500c2343420784051a2a47a4687400b836233ec00680bf0152342c0ca81e71a0e037c689800b1a060b0c1178d19001e3402005c1e71a0e002c68581e9a01e340401e800d07e606c467d80df1a26065405f906b2ab634640f48d050bda5884374961083cf002c119823103ce34040ef8d0283cf003405382310446340a005cd0b001a028c00582191a060b54034806b1a0a34440f382131a1a55246809655001601a468281e700d6344400680a32a9234041f79652822f160408b421385aa002400082c1036233ec0ca800d017e084c68380df1a26102c940806084270b540338cfd00d2341400482c1036233ec0ca800d0016048c109924b19fe0d9408f907d0e2e054c1ca87d084273464109928285ab0b040d88cfb032a003405f80a70df61bfc39387870e260b741f782d51a0e34341198d191a024be493b8d0f0ba61f2a16ec1b119f6065400680bf0016048c689924b01be33fc683902506ca478467e96271a450b5600680a30142002c64783ef1a0e342416582d52bfa09c60ef923484330b040d88cfb1a16065400680bf015208bc1188d011a32341c06f8d13001f08ec37d86ff20561b943998003001e49d403082191a1a10142e991a71a1d08ee00680df1a2606c467d80bf00d20024682811f23363f0c68686eb24e908761fd8fba8353122c13841258afa3ea2006c1a92c9e06a400682811a36582c00682811a3606a409282331a02346468484190846107c6878d151a1a421417241d98b0a045a092cd19024a435c687412583b206a40928e4d2bf904960ec800d0502346c13c8d0504fe342c0d4812519fe08cc6808d0922fe0b920ecc00d0502346c13c8d0500d209fc685825b017606a410e823b1a2209c4686839b03b108ee68d8d0500d20e7c0ecc5d3090e032c00581230466340491c8d0d08020f9c3c3812b0dfe065467d400d80b206a4065812303b2344c8198d1100d608ec687847f073e08cc68c800d1a02342468d927720523cbc16982630ba6342c67d81950dfe1e1c1f387f107f6101c68b8d152c523eda11dc1d91a260164091848d017a00b468c85ef083246aa0eccd1903520764109c5e92c1907660d482850246585c11282df25a106a66838d1903b2084c68981a91a0609cc2f7823a8353084c6898d0703b2016c09182dd035211f423b8d1b1a2209dc03980bc83530b7468381d900b6048c0d48d1b04ee438c94580bc8353341c0d487f51a0a09941098d13019a109c03486ff0e6634dc38187450e0a1dbc0ee829d04ea18ec11f833d1a15109e6848d0722f2109a16ed0c31a0d084e68381231a32076424682dd1a06084c14d42dd84e617bc96842139a320764246800d1a36048c02d90cb1a0a)) (q (ReplayFast.packedGroup 6 0x21ba43fc885052a37d243ece031dfe138c783486f852a3b7a3e2c7c5016602c41af8015113621fa104c88f112602cc0518059002e0094437889f0f8a1824150820926211f163e2883290df383444e88930166028c02c805705424e9498887e70fca07cc7fc8f7d10de21f4173832b24d6228a437d3a310dd383670688930166028c02c82a11825383605980a3002e009430282a10412224c989489b80b2015c70648939126228a44bcd010cc6480a449c83311260bfc44780b50166016c02b93bb0a12227432086790c66225c7ad8e1709ca226c7b54893911e02d4059805b00ae225c449889f2776386444e864109be13847094893912e13c44494e19912e223c05a80b32776227432086330cf6016c02b889b1eba138c70c489b8c121eec44d51bf8cce374c122831ea37b19a418b927aa36f39b43508e76a2e33eec81045cd8796572a2d1c60928221824351865d0b99077e2d181df0b95440e27d8a3c955711343e44a439556290a838c06f26013d7e23e848909063d7a81cc3d907aa18bc9b64d2b80ca01ac6954fa58a3e12541d84f598cea440a70ec6691ba7134c26880349b9b01ac8384dcb8c1245c26d2c59f1b3744d44be4111a15604442e74d87a2c61092369c6d3031e06240ca8e1c8da71b4c0c381911ba51b4e6e68dca842b01c47ac411b842a36846ce86d30235357603390388da71b4c20d8da28da7033423d83fb1b3e15bc255879d0dd2368c20a94bd1b2d046e6ce83fb1b323e9408d82311b15046e066847b07f6036c6cd84ab0ad61b4c8db8787023649bc8de8d94823701a4032811b1b0d1b4e2b580db09ca15342a38d59214606748df80e301ee07346ca8d5d02a609ac03386d29b371e743cd87990f0e1e448db84e51ab2428c01480f71aba019c0c986fb04b609b4b248da5092e54146cd51b787f645b46cb84211b453e96066847b1b3e15bc7d284ab0f3a097e3748060842b36846ce847b07f6358c97d80d109561e743cd87130f221bc4928826504da361c6d282151b3218746cd839f086908561368da504d6365412f8d8b04ca361c24d82151aba0c5492a822f1ad908561328d8700e209ac6ca825f1b16096c6b182152342035c8db800a842b356410a9024a4a7138482552519b3a4bec6d0847b07f6358c06884ab0f321e74374818d0df60004a694313834a0c4caf14c6598ca3212925c5490a8e301a91dc323063148ae85282f0a43f07eca2d521789ee23f2903c54312d9282e9cc85410a7e282a902cb0909e22c12900c359056a485a8f2c3bb11bd478614d8ee4a3b701a412e86fea3a3037c26151af8cc219942fc51a388de009c235518f83fa4a649a5518d83fa38aa8c5c49725e545fe21f800ca2fb37ec300517b9c2a0f2c3085179834e053a8bbc6771ff945c61e5909ca28318149b6513f8796081a699c58f0b2e15146995137892e111a699c1af1a6544d631f91e2959f1064aea49e9959e27a40828ba2a223014c888512992f6041448c5125930623ac0828920a2470cb4ab34c55943614f462a49c98a72272278ac9f3065e279a516cf0f1dbe190c78a49f3945a150429c89f2856719941599428a2370cbc992426784d6099c74e4b8385920d6259bcb371705443607c964ca20719dc3388b669903318c640504d830e41321a2c199068944060c3953c9a3300fc68c50f7835a587a876c67b275d439e19393e6a1c701a4acb40438186010a82bc66320ad1bde0c886f6a1bf11fc9a750d98896591a86bc6c92b65433e23c9660a19b037c87150c38b5255ea85ec0c12ad542de26f92fea15f0554a994021805a0082646c68b1919429e362930e9a1705a4685509d8c56463a0a8c1a302a1423606c95aca10b039485e507d864a5272838c0cf23c1415e26894d6804300640104c8d8ce232324afc95f2915414636492da80ff01fc98143f19f760fc42374f558c42189c24d8f549fe3013c7f8504d81865732825c18f2afd34fe272904b042e34fa825c21526dd39fe12595808423122c108434584de0d121bdc1a524890dbe1b7837b0d7137f632f8dfc97c739fc2038be29e4b4d14792475f84fe08a20b8c17108dd0b163af82c4a08b1a149b9930d26da0a047975035885a44a4215502fa5060c620f8c21f03e11eee31987bb265116c62cc85b0a0571b24193921f0f2940a6259846aa047494434750058ce21a3c80287eea0370a5486d50058ef251fa400c59b28911e9633d84c909ce1e944004fc98c064ac27e2c3d307b201342374fc183fe4cda7dbc18d03161fda630c28f18c125f6313862104fa1902390c6330e41257e4af84f72929257e4ae84f112bd13ce279942d12f9375e2c58fc09a4301441ec4d1d9bae34746904fb1857246ca3e0c63324d61f042ed4fa9a75648727a5c1fd25350c0e74e83031d4d3cee29e89b2840f18ac1034ed38c961b7c3ab4e3f83fe31063dc8ff9188216ca719c3470cc64cd21aed09d23fd0c1e18386b31da638cc14181ad1c7e0d74193818301e21274380852322e2045400e9228860f0a0c0d68e3f093a3a6c7698e33050606b471f835d064e04cc24e86310a8a0d246f383ef0d92459434491d10cd20a941648397050a0d2419583070fb21b0a183c6470faa1d9418389469daf108c25d4ed386ba0c9c99681829d3715a40a2836086bb0a0c0d68e3f093a0d740a285689cd7) (ReplayFast.packedGroup 6 0x305c8bf8bf090674054ac58133046e14fc7198bf0905f2ff42a08a00860b2d0c4198305067a303c5fe43058cee1a343f387652ace0c145fe8bf50a32400a182c2ad0cee1a343f38765060a08dc60792930c6220bc29992df181616949204c0f8a66303a70bc1c72522385c86b4025804a3bd27a9c68f20ca19dc5a44b43967e14cc5a14f4b8c7a18fc05e4f498c7a4bdc24991e290c7218c8f14f41846e0d1a77fc0a90172072a766d1cf0721384e2cd8f4a80b7016c0c0483d857237ea0cfc6630cce45f2055c0ab016e02e40d2819f107a384c23395949d8f06949f9489d913a236a761c0d70115000e00191be842b000c10a4e63800641c270ec0031c39374e0018dd29c97000c7f84e2f8006480270cc0031ea90ace00182b286f7000c1bd4e17800640aa36cc0030db1266600189989adf000c6b74e1380064b6202ac00300a938360019032824f000c0934e03800648d26fec0032a9104ee001813a8447000c1114df5800652d26f8c00327e1378e00191fa9bb3000cab24dd580065442634c00318d1371e00190309b73000c83e4d9f800653721a5c003069535a600194729a3b000ca664cf780064e1a15ac0030569328e00192c0991f000c9654bf78006432a5f5c00324c52f9e0019244971b000c8e94a19800647b2502c00323ed230e0018fb4915b000c8b948ab8006439205ec0030179228e0018f82806b000c01a489f80063de244ec105122121be1de895a90c73eec3004857893e3dd239bc59b0cfe1cda424c54113f920f600180b92ad24b6241cc5a52a1920de193954e906b08dc3114833971214cc5c6482f905e2fac2998be6905f14d429f8bf490533d4c7a4851d1c5d023604692b90096081a412c3252a563cda410cfc51fb1206640c831526692066316843f068e18942d29164902f480cacd86630fe9204660384f117f9203624e8566861f000c31592ed2b8e167c887830f05c9201e3ea941c8feb10fc1a391c50a550c3e1a383d1048a0c3c70e47db8006374caa580348e2b40749cf86191fed1b4e33486c180064412161cae309e22b8205ad087287a5072059c2370e2902c621f862d240614ac7ca84d30295016ea7f818280b3066c0b481ca80af087ca404015a9a204aa001c8331946000c058805900ae02cc1798811105e4ffc9dd931d00b600542718dd503fa20d43048df0802b02c400180b305e620cc9ff93bb263a005402c93330c123b3202dcca30006016c02c8e6303fa20d43048ec68167005400180b10d8e1a9c34280b3016a19047f98059107a20dc98e921a802b0054001886f1041043e2a2935c81471b24193903a8007000c9ff40258a8a435a011c2fb0719005e10b87da800720cc05886c90ad602cc051805900ae005c01282c30006008c14e8203101a2044403828f03f2071c0f48dd9191e0cac1a48cf720a62062011c2c3102d000e05980a300b20a746519311000620e401188352b4a2042011c8492b42218a001c0590166028c14e8ca30046005c0a98085058602c4364856b07f6015c012866d0d724b3ca8f838106da091c64786d3101a02c41b180571a3a032486981b900063b0a011c0b301460a740a98023002e0094101810f0d824b4c3fa46c18d8207e498b862f0a86215a3fac0591ad208c46b546c182a64b4c0a980b301460a7402c8023002e009410186c1021e353a360c28f10910d7e142924e858754b4161882901620d7c0e38541100d0d7e41480b10d921654259853f10490b0e161883909d602c436485450b0220f477a900306561fd440c42c39072386c3f28f7d0cee016c02c8057105e0d7c7058eb11e4e0b0c27286c11079226e2848ff286bf20bc2788828841337641178de2823718ac9c241079c9605845fb40b186be4ffc41980b12a8e041c9ff835f105e08243508607263620dc14a811b107902c608393ff06be4eec41b86870d2e02c2447c3251b8d2216195952890fb11e41f248058a2e04e21afc2ff020d02c605980b106be174c05a8641041220f440b8633066a3d023e2c32d29f23dca3d1c68b05fd13a6153917686630244030411b816a02cc02d80570c66190443e4107905220449ff87c50412046c4198107020a0fec02c80570ad622142758839105e19d446184c90fde1de419885450f4613a4a8e8de489d30184375872d100a016c02b84e9013612140da8e0911360da23d1c0c90196425a274c0610dd61ba4396926f06d2139e0c681b4866313ac46187ef0ef21f943d186750ad6139c274833106d20d9c0c480cf111d0cc6402856b00b2015c195819511360b9ca8e88170b0215f41988e411d5e032423c9132910b15ac1fd8839110a20ba44dc05900ae0cac16182e7102d221602b867509e2382c442818911270324447cec30369221602c909710630a14462411ba7fe1f140118017023620c4417811509e2367a418c7c51071046e27580590046005c41c85410a6614fc419882f022a201c41888251b7235ec25988190236160498f48818a223c6a3e2c05900ae1f146fe9363278e52823e2c8810f8a08244428015111e4e0450c87fe911f016c02c86310c664e4445548858f8a22b2440c7c5140921fe34286a690df142441947c58166028c15082090162016402b835f10fe1f1430380b3016a190405182a110de220431993391dd521be10480b301620d7c05182a1066a))) (q (q (ReplayFast.packedGroup 6 0x123c2c9489f8cc6197c44f517d81be470a792cf3308163c7a717cf25268a4d6a626cc4d1e35313e30192b2989b10047934c47872e0e4491182752375286e50d853718992c464d98543150d2bee4e785371621271e57d89c70a66271257dc5410a6e2bea5e6c9cf0a822c124f7c9ef0a6e2f2a4fcc9f90a822f524e8c9d1188e14dc50a435fa10e0a340fc835e93bf2d842a089de93e315044f8423d854e08f25e1cbc3178214ec5e64bc38a7214fc5e14b97989e514ca314af99b7238bc01a42c3858613f427b8af897132e2427b8b96a2ef1a2c3084acb81a244ca546c53b17210cce29f8a8c858f2b1c29c8aca823b0ccc08e82c693e314cc4f8446d9ea611b28b9d55908491746317936b0ba144ee33b9294a21b1f9c882cff927ad439646f84f111c1434e29e959ca1970a54841509783fa4e8a842c49f28752cd659a8539166129be1478a6ea0fb234c2a08914a0f315e49a05071a6b22532717c1411d8e38ba822c2311dbd40ee48a90378a7e244a562cac70a7e2b12819c1fd03f628da818cdbd143140be29f8b5089f7150427d502b81a24fa280ec163210d3fc60608ff09cff19e43dd4d6f818239fa015c02b1add06de06881b69fcb1b247f240578b52015a613c5a1184d34ae0338d2aa0070b6c8864d3f890a34fa3b7c2f30edd0b7604082dc9ffb1b14a534ff7893a44ea7f8c045232d1eb60c987ac9f8b00ec8424fb58c06411236cc0710db135be00e8d6e9f07033cb1141b1831a06c26f8d4e71be13de65f789a09d4b035475241b7831a06da7b5c62b299d31a69f78c689ebb18bc2e5493d927613c449e419f8cbe067a7adcfbb08d532161dd83b912d9319e24884be9023204461dc4f709fa310a5abcc590a723212507ca0f0a6e30ea4ebcb570a8214cc4eb4b5796ae14dc4ea4c5f96b614e45b74b99973214c45cd4b69a78a14e45b44c4fa8a6313a4edc54113b530c652a854113512fee4bf854111cd2b7e0528ade962b14fc5fd492f962a14e458048dd81e2045227dc53f11b913d649784fb09ea2d52515cc310a7215045154c3198a214f450b4a099eb6575c50449c39862271429f89c2986315042a18aec985b19d433b8b62834b069481b4c1f8cce198439191ae95cf317c5734bdb828200d25cac147172a14ac33390b4972b051c2964b45985a307c29a8c4695cb2e7429f8b94940f2f6c29c8bce92e3281c5a2454992e2152463345198a322b946184b45968a28527add5d7142d30e662d84fb190d2bc6a0a8af0969730e429f8c5887e70fcc29d8539169530965f0853917a928366128a1b0a7e2832612c5410a8630927aad3970a8214fc4f64b599256150446a49d993b22d6429e89d4940f150429f8a0697fb07045fe489fa832227a7a9c01f010920ce191883293a7274c5a5854313a9274e2a0853f13a507deae481f7189d043e345810e9b631c042ca4c718ea21d6c7ea4a2f8a8214e451749d98a822762632c4fd12fd2a5629f8535152930ce07895949547516455193c2984f0f24ae54c21a3d6402410184d503c9306607d82ea982f012c027818295fb167498683a327b927264e489c50a7a2bf260ac6c91f252e965d28c330a7e3142607c1232a5d303607a94b8981702ec1fc4377814e02ec260436d86da0dda604c3830b292ff62ae859497f713ec61347afa5061eba5fcc6b1205d2fd633294410b950d768ff87ef0ef21f9c3b2832f06ba53dc84149eb93d6262a5f7c98109e22632504c53f14112eee298853918912e9629c853b18412806500888e971f00cc99e4b458a86307a5a1c7d11b612b9e6328c7095cb14fc6274adf837a0c9c09f8d11011255e255ac033048d07be0f7862495030c9c0c14355814a505a1a9c35306aa02f22fdc3a327b5159e2b381a70a59169e2fd85f90932169a53fc5330a722e9253dc91509e2245a514c99109e22612510c48d1bf527262a089c8940347cc98f49fb878a11aa4f5c4f112fd27462a08533144126be82d92272105110e2ad84430a4d20be89382f08dc7087c2fe45198a7614e460f435186a202f20fbd5c90a8228a2087c519105e1b8c0fb810f135e1504aef8f8f15c126be4e08f8f135d043e4e889eb087e566c087882493d72fb4288802493a327447c78a7b0a6629fa4e8cae10a662b921afc16504b100960e386c90ce200942cb832b093e0d7c1824833869631a2417cb451ea61f9c7fc8ae727ae2a02371c6e3106620bc83287e71ff227444f58ad12a4a2eda4e8d0650fde1de43f2875b066a0d9c4fd8b13045a500a419c8330a321b8c4e890650fde1de4ad089fb8bca28e24e8cad11f1e29a2419c5190dc607dc5dd8bf9066a14fc2998bef1812300427887f70a8a566a28cc51918291da64e88541167d1b8e5a28b4914a23e3c55a4519ab422baa182c6c9038e07a20fbc1f7171e2d1c60c833d0cfa2fec1828c0d14021da441943058a662fea0fbc93703ee0c145fe8b3f13f62b8419e86e302ba41e211ec1051ff907de49b8153060a2ff45fc8b3f15c20cf483286e30ea63e3c83c92931dea1f9c0c9851903ee039c31c876504790c1649b896516860c144b582ad15be13c433884d91ffa2b8a56fd1ff0a7e1f9c3b290152b1604cc11b95a71c662b7a182c93712d62d0c1568671060a14cc26c8ffd15c92d0e4b2893712d6569c55a4a0190061afc935853f0c62) (ReplayFast.packedGroup 6 0x103c26c895c952b0e9c34589b10c560bfc8a0829b0a223a0a543ca95150d20be157882f063528a617f829b1e6128368cb8596936326c434583a7191a3fd45148f7929260a4c31990229363081c1d389b1181e45da471d12911c51d8605d87609073087c17841f1856207c21e7d4a3214a0b9a1d3c68b107213b41e78e15074e18ac86282072282108433688c11f42548ca6443cf9072306c5068207074e0f1c1e78e150c56450421088390b3e571c4d88adf1be236ac1e78ca31ba6050c63f4df186460d2491282451be136ae7328f910437086c8fb4bef9fa652e40c143a7874e081c7e98c1d0b3e385431589b10cda1a2c6d586110d123e2ca7291ed218a0a745f792fb25e60d2478185e920412fbe06b8bef1502538497186269f1726c470a868b0c221a241038fd30b3e19b47c592fb055e160a7c5ce150d16081c41c92f90cda18ac6d589b11c2a167c1d3868b0c222fbc56f82071fa63074ae394b91f16070c7a5952f1f22542a7c5c327040e060c1c6804d1fb648026d5c3a7040e307441c859f1c2a18ac4d8866d0d1602348bb868909763e2c5f78dab29ca0a741b794e1014a54bc2f494c526020ba27c5cfd30b3e19b497d82af273a19a47c5814c9b57081c70a92f90cda18ac70a859f17de36ac8e282472a5e17a44624dabab8e55341c680e11fb63d2ca974bef8d120abc1a4939d1e0619a42f485250c410e9e1038fd3136252e460e859f0c5619b48bb8689141a0c9ca1586b90712060c93e804d014e0f5490083a72379283650188398d1620e41038e15141a18144af4a0d8d921a2c3088a890a8a28a49be8bee907347cc315866d0d92081c70a8839084244d41c18e82907318ac3368c151b560c8c8f986c90b3e38544d8868b0c221a2495988390bd24c448be8c090a8a341c50651f38d92081c70a89b10d1636ac191837f070247cc89ac421226947ce70a86110d1247ca97dc59f0c56184460e92db0c7a18fc97982470c4d36ae315866d1f3527561e783c71b7126c64ea83f313621a2c6d552d98a7e2bda545c2372a5d2a2620f84210b1d275634589b11b56275433b868f0fce3fe49eb8a8b0cee1a3c3f38ff927ae14ec29f8a96950f2a245434dab8c5619b460a8daa93ab275497d4dab9b5638524eac62b136219b460a8af0847b19dc11e49b193a6270c33b82a70d1e1f9c7fc89b113aa150c9f18a8693ab26c433b868f0fce3fe44ea49b18cee1a3c3f38ff913860a9ca92853f27c626c2588cb110a824b62741ce8304663b9a980d5e318fd45de8bb8e14a5ff39ec753822d1dbd27564e289b327ae275297dce150d1636ae17b8dab25d5468e21f8d0112fa185424891a2a5f3108428551f38c56385428891f31cca17a441c52f7a5065092607c59f1c2a18ac210829b1cca4a0c3d7821b181d4bae14d9310a5d353ec73d49e38a86278a96dd52f2042091c05d92f290c7169443152d9936614fc4d84a77852a29da969c43b01794b46983861084a70a3c12952cb87921742960c0bb22714ae676581e8a56b012c1514a77851e29da959d1f30c254a8630291f2a2f745ec10352518c56089c6d581dea46b0a541478a5ea2e70a3c811480b976a202a625d251189540d66b4846ea05f12d46904f0787a2173a6afd497206922264448d5f00153b3e76782311e0d160e1d4858298ab48d418d45db8b36176a517c49d12f9289e5178c549437286c2a08a269ee745cc2354c73a2464a6c7b94c5191fe14dc4684baba05e2d6a5c0c53917552dfe5c0853916fd2e6e29f8b9a97772eec639853318a127c64f895e52bf14a6e11b8e33826638ca544c53315114a663198a08a52b15143188896a50316949208f910bf1289e2998a26a4ff1b2c502817e9e7f18b405280811fc211bc21f938a9e7b3cf42058f3e90df25744378964a26b107c2cb40ad8b5a02b250ec5330a822872814c5a5226a3f3c31340ad8d8202b403891d29a0b268431989a4878b0f14316843d205133fe0a284d1088a14b2637c0bb271d2f862d58cff190127c65d88be1065a2dca30ac0a701521902056c6c10c3618540568d04858b19f435f82c50ff915262a48c6e93df27c44f7527babc249e6a5b832f066a2c927b6c62d232209f43104bf19eda2fc293ac53911bd49ce36286a6a4e317a4311508f8f6a19442d94c7ba11e31ea937c0b912f93ef612391f69bef37dc2a0853311c534162d591d31f7a1902640c43d232131fe9fb85288a93152463f854718d931be2a48c8698c7318c6828c810a8e31ba933c62d23ed486e30985152435498e2cb859301be123c25f5261867a23b2083c1071b09495610b88e8a4a3102c2028eee98233044206840f1e99491654989069ecb00c41ec40ab835a02aa7a8c081098530467a8840b1ec92fc65f884a5182148d689382e6a44f3eec92d9020a4370adc79a4dabaab6383ca97487f8d8e21fa626cdab189948061038d9f22bd47ee75584051d5d47de0918622a3e73eec2f39020a3db036ca84427d84fa091a8e9c6230c4a01cc3604ea3a0d648fc1c94e659cca08bc1188e769ccb3a8c1198e64a37f561c8df96189a6303040648d30a29317148a451d19cc2350c1268e9ca0233b8c2008ee0a01f403c808838ea39f17ac6fd4ec59d7e100476251c5814e02dc0e651c3891a47428dfc5eb236546ee01d8039001546be06481b8a32f)) (q (ReplayFast.packedGroup 6 0x13d4259823d004a0f1434582f90ad618b422481530b2a1ae4ab09163145d2ab6316846f0c4246440408214945f0fec6778cbb19da32cc06884790312287e255879f0e5a06d24f8c141063d208621f862d104126fe67f8be0902f28bc31044f589ea26fc40b49cda7122f2a4dfc025047a203403f85b124f214e44f8480d864a2e44331880c902f2a8cad28b0a896b12d480046018c02106c2fc41ef8c5a02ec21d81ef0daf18b421d849108d516b636b83908b573f1c8a38499143d13d62d784f527ea2b7c5894565830603c4a5c407f937e14e46c58a9e804b009411e89cd064e1a2c2d7862d102e01fc17d928f2436159432b85ab0b5a0dc46dc83cd1861159634582fb038606f4102862d23da2c044e790e90c1a359203fc8170b5e08144e6862d047a1a2c03f86570b4a335c1b68af280ff2734316807f22de4a8a1a6c9b72482091401a407f902e1a2c01289cd0c5a08f419385af05f6486c1a685650c1a273c0408fdf00fe4bc40c149cf9e962c022b2c2051d0a1594521434da1620d341c645659cb20c9c406862d0aca3ce42b98f33096a33dc58094e50502304a40bc025139a08f49458817037a2b7457d85a5139d205e94589cd0c5a08f45568816955310fc316808115024b14817846e902f4a2c01289cd047a0c9c34582fb15862aa4623838d068e42c404e881699af0c9c33294f50b5a16ac02a8db91f0e30c62d685ab0cca18b491d80550c3e11c25c8c43f1e6d2c0631692410c42090c96945658c5a159482a95be901b10fc680959b172a203257dc6630c5a10fc901933502d617cc2374add847a070c0de8025139a2aa4316843f1a020d1c7b68f4b042a375400e897d016214ac97392c2958727343168025047a2b0c556caad1fb92b0e1b08aa9087e0d1c8f7852a955b00942d2823d139a273c331843f266a52bc0a1881701061b02554caa9058e31dc6d28b68827f10fc09f852a939f273c554d5a51545273e63b93b316022da240bd4ef2af203c4a5c92c51efd043e0779442804b273411e85af102e13ac7f284b3021e13f44e795a5004a2a7a4e7c4eb004a2c1240bc9cf0d261f9c71f823d0d922734193868b0b5e18b48878f9515522ab42a2881715b92ab63648327221e287c259861305f633ca4e7cac30d1a1fb436f823d0d922734193868b0c5a443c4e78f950a8a2aa456e832b15592b7632d8327216a0c14a9490c50ad12aa63648327038e0bec62348178656205c77a8aa9153d2ab677a881714bb520c5824361835a0d8413d82832481273e11e86c9139a18b47ee81c7064e287c828849f096612bc9278645050a18c418292410c420decab8817e939b16bc3fb47f18d161fc24dfcaad163126f657d8db88fef081419945b1a01a4a543fb423d937a2e444e685b12b4a08f45c889bd139a16c433b89bd0d1e56943f787790fce3fe427489bf2a4a058c95d8a6c937f569433b868f0fde1de43f2875b19ae26b22d8c6770d1e1fbc3bc89bf139e2b74525868f0fda1b7c3f387b90c5a507452e8f750c6210fc24f8d010b6211aa4e7c6770d1e1fbc3bc87e51efa150429b8ad3222e51fc9c08545052618c444b8a40937f26fc4e7947f0526269a4e6cc31139916c61da85b099af335c4dc4c09a7024a5488b4afb848a31a252ed5a515f527364dd8541156d26f6ad089bd179908f652e8a9f047a26e24dec9bd20ca1f9c7fc89d9212e27224decb91139a169460489bd0a823cc46d28ac72b4a298a4decb911be236944de4c098c5a351c32c8c0909ff3404901863109fd26f64d58f8f1379369683287e70eca4a4cac58631046e49024e6d0650fce2e443b28ff91b4a27342a08f3116024a5cad2815d202a298a580cb0125be2b1a798cab7186356946184da58c5a351c32b91a3181330244e349cd9be216bc4e695a51b4927364e692df137937c64d48f8f137536964d489a710be2c4a69fc23728f9335e58982a728fe32361168fd4990b033c9f44aadab4a2ab227dc4fb240e237a2ecd32909be1762640c59b27a9303e4b9897f076e2592437cc8510dd3026ad28c5097fb524c4f595a514f52d163158b4483e316a40f84b898d922ff25a8c5ab19012d2e0cb8d3e90331b24604430f8cda0c3a055c6af01551f6e95387da902f206440b4b4581763692159c2b105652bde17d8d6495e718345c4497193860e9cad08970877b19dc5b04333877a0ccc548ca3b2b4a2a4251dd2d916090ef61de833314763e3c6074a3b95e228ec16090650fce1ee40fd8f01255615ac3a48cd715da135c1479407280a50c484586370ff2444c69b4333874e0ccc5a54ae58c9e1f547fc93e286670ef41d3833312e241943f38ff9168a56d4572942715e614fc57f4a91952214fc54f43bd96a20e9c6f8921f1e6232349558d8b077a569457b4f3194ba2a4454f8677077a3e326f8cb1f1b572ddc89d8ab29b1756945824c8d8f7a1fb434795a515852d461d390650fce1ee46468b511f1e4aac48a83bd1225335e0fd874908ae2eae147825896a341943f38ff916a214fc5d593d715fd32361998c0fab4228ee51e853f14750cce1998a98972356844e14b5195e64f5c5a84b898ebe351256fca4303f607f48814a95999e08bc66b49e1971213c4a6149b1972215044f043a793620e9c345862b040e4504a8b829b05fe2a54549949110220a4c338924f1b16) (q (ReplayFast.packedGroup 6 0xd6c195942304922ee48118f63050a0c145ff42498492301a3dac6df2839092619f8c030c660cfc601824906564c92124c7b51fd62d041248b8b055e29f4149941d016a1f543a48f6f04b208dc0b28319064a27f2403c2af25ee20ba3dac1f914f9092619f942305520cbc3da937b0d7e1fec40187650ef25154841824914f91ed619f863318051d46603833f1806318453e470383fa2b021cacec70ead0cfe53e8ae3067e30043da86311c7e1f54a1943419c7e201a19fc7510c06301419f87d70fd22fa219fc7b50c620cfc3a88603180a2b8c5f987af0bd21a24160859d0ba622a43238645050a0a541458297180e3e04657819908f61c0c37f83950f0e0d041f4905b03e6347a5f9c7590fde2fa68328c0695cb45cc57294328ea30cfc5f486498d12167461395cb07a24f74aaa9038867f1ed431888a9168229f41478ae303f24f5c3ab87510e9a1b7c7be8259180e19f435f86bd0c920cfc0cc847b08aa15b40638fa28f6b1ed46028ae314fa2fccad28c0097e72b8c53e862b2a5e08dc5f9868910c6083c0fc828f280a535439d874a97e72b8c53e8b41221a1ed46028e1b16811ed653e8ae318f63004328823717e519460fe94050e963f8c3da93e30ca221d25f9c5a524822fa65f4853f17e532ce14a93bc98fb3d741d3484990922fca63dd17126e52e562028b5e970f0a545c348398cce197c41c4b87851e29ca5bdce71080e39da5bcd00923d64f2c2234b7185ea1a1c17f4b5fa376018255ecabd0a722ada59ccdd111d92c06035847f0dfd16e62dc8ec095cf1abc2394aada0662b640fc8a7283d31b1c0f449dd953207e457f43d988de11ac04183d8910701b4039846e8d8731f410b8b6c8ab731ec5738c6a816302c48f28b6c816347dc4ee8b5f172210fc31688830d862ce460a80b10cae15742ad8b0115592d965c8880c96a732cc9944b2d8c5a468a560c295135d1b0e1b18b8716f62cb45608b530d8615148f68b710a962d92361cb7915820aa4a5686c3046e1fec3b28e3329d12e46192862d087e2e44acd8b950cb2198c7ce8aac96bf2dc429c8b5ea3db47b40588b38a437457c5a28fcea40f0f2c2cf93790c5e25f436b9020a40318bc98351f78a822d7a8f9c32723df1b24884483d907a3f1a058c6c9027e02c28f6cb2d16f247bc3fd91eca3df0aa43b294e9253651528f6d47529652de6318863322fe2de28f2c53316bd17762cd85dc8f5f179c92d40c5818a476a10dd28304361eba3fcc47708961fe28e2c77b1b5d4706387878309ca1214af48f449c8f00fc03094bd0192391a63dcae718f5465e147829511e908261048d1f046608c499f5177852a0a3c53642099a3e138c10450418b02550c2944a219bf628848204a6f852a29ba8b5c28d27b142e605d90b8a253495446a4f6580363d920e9c1d326e9444e3439272a20725ac4d183e31321430e06095ab0e6142d6248864099db197c676508b9d561214759505fabce18cc6a650558c061a92820c4990b2940be141952ea01b13ac70b84ec9eb718f4a9744cba506536c18c44c7898e30c426547c18cf21f0260ccc190cd1312e7ad8c4a9feb1a1c36286a49f1b417c9944f8baab2561c805846a9f0f18bc2cf91a29ef318ac60a4f63a7be15b49944f518b3e47da623c5b1188e0d1c1958f9129893cee3188f318b3e3402763c6df286539664e6829315451d161578745063536962d28f9124e128c65188da5163d37c61e483d11a3936960828c5897bb30946308af997a214e45ee4a9783fa291a4dacaf9152e15044da453d8a7a49d26c5c63122fd2d0e343866b16860b9a6b2d1e511b533fe0fd81fd11dd33de99a920323aa069caf182ea8feb10fc901852b0cbe198c33391270fea0baa3b7c2af06921dbc9ce4bf18d5e1adc1cb45138abe318c25d8bf1056e144c7b14c89887611aa62ecc890a723172679d12718fd33be1e680832589287e5f083270c5a10fc00e80831eda4b142378663143e3eac9014ced8cc6199c1764b1787762bb2581cb170a722c0a5efcbd30a722f7a39bc1ff0e6d335e251944a83df4b140f78f511fb108ee025823a996741049b24c47a40634041a3933506aa069c10a4c318c5a480c21f881697fb269c2a08a3c97af14e448d490191f614e44804b19887e3f649628f6d003a08ea580cd9b1ad12bee7a585f895f314e479d49cd97ae2732579d45d16311f0e00c802d07b2541a2ecc7c30ff6176256ec3491e0527ee21e89fa95871b046804a1f87b23484a2f44f581064c12069c0d30b5e2ff21e2c0c322d5034e069868b004a0bf414d85af040a3a0a069c4f5004a4a7c345829b047a16bc1e280d3040a0bf450f81c5037e0bf430685a51e964904aad9310878b1a2ca3c84f481a71a2c288868b004a08f42d78205078a034a50fcee904663a121e2c3251585034e1fd868b004a0bf414d84f50c5a08f422483c50842034c041898e878b15ac0a98ee919e6396479980cf0d7215fc50f40d381a613d411e8025078a4a7c14d862d0842263c25a846b08762b744de8af315f23b1c86180bc95e716bc102868b004a0bf48e0802f15bf48fc9884add8b5e0814345802515870bf414d835904260be676f82331cf5034e2d783fb0d16009417e829b09ea15ac11e844902a6183417c8ee91cb23ccc2bf80d3143f3ce423d818d143d28be7a5800e85f3) (ReplayFast.packedGroup 6 0x56844e4430f861e4ac435489f3052a07dc4e481fd0653081414d8e78861f19ac1878a0306521a7488743298d5207dc524876f06522722524c9b5051e1aa40fb81fb0536081473646a994220c3c501862f023227cc94386a9142628ac4e48a491369284e31786870cd632d49bc859d07a237c43348e1d03be415a354c66b061e280c31786b9144e04644f986870c061a6c34e8a2b264a0cac78a82af0d523c0a187c9c9136a0c3c5158a4914252a3e0fc828d152929260fc828d1406112454781f714922a563ea87dd05571d247fc877904b24f8c15f93eb210e0aac0c588b50a723b22547cc61144d29265018a111e765072509c30f13e60c8c52489e7055226d45158a0314224f8c3ab87bd1e023e1c0fb430f861e27cc1918a49144e279c4da832903ee3f2416f88e583f2427a194c9e7136a280c50881ff20b61d5c3de92ab0b660ed42cc8b18861f26d41878205065214e44e481f9051a0d8c08988e5053635aa194c9c9061e07dc8698a131c7e1dcc3ea946e861f0d8c19486b10d12280c1878a1094930c9c4e44a4395462e5c4e68b0b16d24efc63b4a2f8d0a1442512c6850d45227644e895c82033bfc6de8e6321d604024ead3191aed23769eb81f90eae1d345d548078cda3de23f9c45907a51d460649132837703240dd455ba2de3d2a2a4c5e9050249da104c2091cc9144e57a81f9151d132e291955086930e742278d1328d201e2182c509214e12cc6af42e7a42a23740c1422d80d2460a0a4c5170abd051e0a48323244a09141578147099608b4336859f0c560b9c32f830518620ccc101804f0692205c2934349ab6a0c8c91282af0692187462a8d470ede2304276850f1d9e417c6c04305845a18ac2cf81470ede144c18292d11c290c162899225048a051c11683230c5619b435c8d470abe0abc265876f2136080c0278053060a11c484e8ae70c3a184421184ed1312371482f8f688a2748941228147029208b42cf83230c5619b435c82af09964e7419991eb060a05345bc926e860b0d2419182af0e8a0e2462a42e786460abc26583490ea22b72116c1490646051c1a4876f0c1a0814199862d045a333c7428d47100e197c32e866f18621a3c2af87e71d321ee42a4921d0ab508b60a48205066618b43b781470c1a0c8c9128245055e132c1a4822d1a8e0c1417388c1148618343f9850f1e090c16893939c845b0c8c9128245055e051c2658a948293051c3b781490cda183410288ab199d05261919225048a0abc0a384cb2ba20d243b781490ea2197418286b91a8e23041c485132b6a157c631822d0e8a38542e789d50c211d1660b82028c2f2d04571422d8c1a0814ac68ed1045a3a62289c50f09da44940898d80860b051c1919225048a0abc265876f0c56185c102860d17d105261a48323055e31520a3d22504860abcae8939d06920c8c3b78149060a051c35986ad0cda478c5dc82050c7a3d2c19985130726439c5f94513813a037c23741478d120c140a4814706920c8c2898205066618b4006910f1a8e157c41787450bd20e1c4c48e9904663c224e7d38d0305144e3448349064640847b585e9105d0c163b781470292169434482af273a0c1435786ad0d9219a42898c0d022605b423893d08a270c14364876f028e28949ce82af0b4a1a24356866901fe052435791e30d92051c91282452ba20c8c3b7813d1e96070c0c1808100fa036401a91b30752143c2128512876302740c1430586460d249ce8bb90292051c2d28689055e1dbc18293771a1a3dec17886690d6644948f185e919590c161a48147244a090c1d88305038e0a7406f8db087630c8c1a4939d177205242d282af2ba20ec4316800d139e439c040813b08dd0ec60a38c1a8293051c9128243055e57449ce834906461dbc30c861d07620a7452486b917720e4c33680bd1a1626641028a2f066605241828c1a94934e7415785a50d121ab433480ff25ca051c26a48ab95622c740fe8a488763489430c81470b4a1a2412282af273a0d2419180a5015222ac356866925ca0ec47bd805503863ecc0c148aba44a4e741a48bf90e0222aa5fcc0a90646050487381c3013a037c0c1938d297239aa455c0a9014a0534018844720a228420a4c66d040a449445541478b4a1a2491282af273a0d243b795b50292051c21f861d22ba14949188669040a25c4892811311573264655921f1561051e344939d0292051c45592d72b6a3fbc32c834906461dbc18082c102261d145fc86af0d920e1c1c491e30a1e13b431885f517fe4494af394072bed2ffe6e28dbf1ace369c6c88db7090a37325fcc6b9221e18ac1028971141522ae9ce81470d120abc2d295b5244a090cae8834906461dbc29392310cd21acc356820523c653b47a5811317e60e4c04e88ab08de25c48928c99194a329c0058ab1089a52125f9c1130d66036c6ea8a1908de25c48928c990466326a5f4cd0518a52ee6858931495632c745584b8b8d164b2c1d34b4187a2081a571c62f1bc650246dc4a7d8c620d6a4fec31d063618646b046a98d4e1aa45fc48a98d0a4152424c59d0c061a149ee8f2f01760a047e39372849309245714395872a509a3a8c323100d0cfe147821720d24f5a124c2491772212419f8751106e2fb23a8c24917720c9c3a8811b18010cfe4248c07180a0cfc60190650fca3df43f686df0c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab416a958b224608e45858a4303fe1d5414894571f9a3fac24486ce85ab01fc4e680af12021d943b985e4858f10fc316833d0d7e18c444b86250a8a08dc7f6907f2b1507be0f782b7815e04fc03f890116fe14e42f29323181107be057813f00fe24040f78c2505260cb43b18c7283df02bc09f86bf0c6218cc44b917f03de151499340af815e2af405781f7027e24045b4880d144e0adc77c832f0fb50ade057807f166905c621f862d1a0230c440b897d0cb214ac2488171221d07be03f8af8815f04fc224807f120207dc0a980af139a31dc0f782b705a907be480807f053607bc18789cd051a04fc0fb866b2a8a2c2c0fc82c7040a39b434e8328858f240458581f903ee04fc3359545064a573c03f89cd051a167c6e582c70d3a309c84e8f6b1c2a484c02991eb29fa0d344de81af0c620cac2ad8754858f167c9e38901161607e403f89cd051a39b480491eb09a909561468a8f0c8d07be03f89cd12020cbc77c8b0a815f01fc09f843f0c5a112448081ef015e309457981f920b62a3c3ab941d0e9a18c4aa98f6e815f07bc0fb813f120220345f0807f015e095450381fb17ba45fc2d28631068e50cc11b87d50e92501212ac803087e18b4a4c832f0eee513c36f849f283a3f5c1ec8631079a45fc0568d00815f07dc09f8901101a2f84057862d087e0b7c68e915f1f2208dc7988631168a167c1ca807f051e501c32387d50fba1d243bc8255293201d42fe8bde83df04fc21f81f71202203403f829b0a720b1c5018f310b3e481c3188f6d280e07bc4ec42c7920201fc0fb813f101a2dfc630831d22fe18c41a082c68aef0e5470a455b8c9e4f9229ccbb10a722e8a15bc2b7161514660fc94f287e7180c509431d83ee04fc5dd880d14910ade0fc828d05561a3c9d2864f27c61d5c39e874d29aa094412c8d370072430a155c28d03f21f9c15587ee827f240409f81f915e104fe578890100fe2f0c1468c1b03ee04fc1f982b70d5226bc61b42b7864a0abc0a2888f063e0cac11b916a827f240403f8bc3051a306c0fb93d7293645143ab86a906561d34192814528ce0c72058c681066a18cc9f2407f80fe02c409f802507e614643f883a6827f01fc48080b10d16051c2bb86a90fce3fe4a138af080ff0adc058813f1422240403f84f99b16501a15bc0b1142204fc0fb8901101a1a2c9bc82b715e613e434987e71ff2509c0fc8a2a898f0e240be42b7856e131c508450b8c6250ca263c1f7101a0e5621f921a856f07dc1938a11221204fc2ce93790c5e19b41ca8689015e2034058868b0b9e0f446f88e1d0a160adc10f8c47070e39921caca11027e02c4345917f0c623d642639379056e1a343f38ff90ab60e543ed455b92024f5c2ad44c7942204fc8bf86310162009462f84c716ad156e0fb880d15e627cc16344c783ee284440686bf140504fe26381f71422240440680b10ab6501c0578631100604fc561455b898e02c45ab89012b4207ec9d6892e80ff01fc5ab44c794223cec058890128661f5c3f483950d264e9461c43958162501c48040b181622c0c05889e715e102c650881f7064e02c41ca84c703ee30d440689d8872b284405889010ab630d479886310729156e0fb8327098f18ac08c40b1816251ac0fb88370a3102c60fb8a11064e27f408c8c35101a26fc53e813f03ee28441938119186a200c05786c11a0202c41a3413f99de287a058c63103ee28441938119186a200c21f880d13b20aa47c8861b04fa07b426394af027e197c0d6922b18ba1afc05844c7986a24040ff855b134231742638679207d29f60e18aa894932e7c29c8bac93fb27f43168c3493fb1abc4808a1103ee0c9c41b8a49028e05144fe871507e60cac2a28c371fda44143fd4a4983ee20dc48081ff0d520aa471f8e2b266e1ce43ea8ba5051e50cc34285a50c9608d4318840b041e4c2c5f64a2ba98e14e45d84a27964a14e45944a11983607dc508883705a92846585890103f231dc84f8b13061e051c5b44a0397022e724f9cf310c621afa4f3c83703ed1fc60f98b1315e115de61a868f0d2619d43f88b150a7630f22bac5770af215d484045779bfe15dc86d49d9974214e45d749b58d423bea0f7ccfd03c220347c881ef00564c4435084f31cc917f63358d010c5a10fc34392c508de55bc85a85fd2aba181c8b348038286134c99a47fd83fa32ca3edcb610a722dca354c6a917362e4a354c53915190c3e53f8b9885bf020c1e8847083ef07dc3188a2714062844319917f145507de18786a903ee08f416f8a2714222764501862d0d7e279c4da93a113e64e044018779144e0c3c2f289d88d7f19f419e86be8d530c3c4ec8a270cfa2844501866d0c5e1aa43ed82df0d8e4b3c4f3833d0ffa1afe35f87fb0eca562c94d90148ffb280c79d8a108fb7280c5088f3b1406289c18789d914920cf44f387fd14224d5c2a2939505ca167c1a3824507a21f6a524c30f13b2289c33e8a0314221ff47f692950d7d1ff618789d90ffa1fa470d46a9944e0c3c4ec8a03142227cc19a86a905be29f479846a98d5227ca4e4c29327791aa618789d91392289c19a8a030c5e32cc99281f32aba28aa187c30f14922a8c0fb430f861e0b7c54a86a903ed2a5618782df140618bc5138a95051e26d2551ca031f0e284254aca0314224f84318843f23c5292618782df0d53) (ReplayFast.packedGroup 6 0x35c18e8e9e81333acc04c82b6865b0cb475b409986523ab418e8e9f01b60ca47568099018a3abc23d81db017e02a466a8e4109121b9437586ed03aa1cb43d084ab0892114c7cf8ea90a2e156431c955923d23adc2f88eb10a4a54c40ab8e268913076c85e4329818a3abc23d81db060e1e743cd86e90f220ca474f80d7217a350a194c263050a304c75b80c51d5e083486c8ea8860f076c0628eaf017e12ac226844b1a863aa406b8e9f04c60c1a15bc0c51d5e3acc15b8d4301ae035474f83290c860c7475b8eb51d5a08343fc8ea8865339040628eaf03b602fc0d8c79d0f321ba40d8800100c10c760628eaf0c863adc8ec8eb4856f03147578eb308f6076c05f80a900ca0adc6f281970df61c143cc87b109561124229844d1d523ab47cf85170aae1384177d1e91d610ade0628eaf1d6611ec05f80a9014e028415b8e412c923a7c177830f9aba449c71343079d6e083475a42ef83b6031475780bf0f3212ac321917508a63adc1068ea8856f01940628eaf1d6606c40ed80bf0dca55aa0edc0c51d5e02a41fd81db1d6210242018ea922723aaa156cd7b03df156c75641db83b602a40f791e91d5107be062840b1d5d076e06291fa82f70ab437e40df8b8a56e2062c0bf01be036406e8e9f1a8639040328039056e3adc062823300c239841fd81db22ea05ec75592b703de17148cd86f11d3a1fcc12e8ead08fe1bf20bdc2b71d6e037c74f80d91a8603148ba8039017e01841fd87ae818b0adc75b80dd1c8203646a180df1d3e02fc37286e70dd21dec378817b07f6076c1878d7b05de3acc062956f1d523ad42f38d5b07ba0e64756844f090210d2062c3fb00ca4adc84580511f06031475a8ea71d3a377c7308d7921e611240a981571fa649b471342ef83ca3ac401c857d058e4adc0288eb51dae11246bc807b1cc2092c2e282d59bba3a72163c3fb0f5e3ad20f2c40d080e3aa475a820d1d55076e0c682ef1d663ac42068407058e3aa20bdc6e70de21b9439f82b71d6e03646a1803901ba390406f8e9f017e33540bd8099031a062c0c381891d663a9c7138de5060e4754b0180f70e120c0474e82d51d5a076c2278e6103ca3aa2163d5351d5505ee375872d0dce1bc4372871b01ba390406c8d4301be3a7c05f80a7058e35ec0b0817b036635bc73083651d3a3f3c0f08ea7060248a48838e26858f0b1c75886e70de21b943c182b71d6e03646a180dd1c82037c74f80bf014a0c741948eab091214e420f8ea9216e3acc2ad8d6f0659156e0a981571c4e03c470845398dce1bc437484291f2e187474e91db1ade422c0ab85231c4d122606f8e9f01b2350c15b8eb7063a0f64375872d01ba390422484bb0ad6059492643d9a1220f5e125832d8c3a3a72194cfbb01be1064609431d9d5a0ca418e8eaa86530b1c75886e50f060adc75b80d91a86019406e8e4101be3a7c23f95372ada3e0c26f85d31d4e4594759431d9d5a1b9c37882b71d6e03646a180df1d3e45d410683291d510b1e15b8eb701ba390406c8d4301be02fc177830f1af60b1c20b87af18250c3e375872d0dce1bc40b091511b050bbe0c6818b1d6643dc75342c79d561bac39682b71d6e037472080d91a86037c74f80bf014a0b1c23f908b1d5a15f487b89cb1d4e389c1b291a4858f1b940328f831d4e43dc75991c105de379215bc0d91a8600e405f82b7061e4adc030830f1d56121c18e8eb301be3a7c13180d91a86019406e8e41017e1b9416386fb030e389a187c30f1d620c7475982b71d52037c74f80d91a8602a405284171f8e1ea47dd83990a2e3ab4241844f08661e5c37c8329851e477a18ec0dd1c82063406c8d430912037c74f82b724ae1ba475a90bd256e4c448049618861f0adc75480df1d3e098c06c8d430072019406e8e41017e103489e86e5061e3acc244818d0df50c3e05f80df01b2350c06e8e41056e3aa401c840d227a4c44375872d0dce1bc43748e9f0152029c66a82c71c4e055c0c38ff11ade01e40d98d1524ae3ab474e844906ca35ec2438fa51f9e3a9c0278eab0622187c30c8ddd07562b3c7d785c8858f1b9c37886e5056e3aa406f8e9f04c603646a1803900ca037472080bf058e3e0c37d8ea70312379407b82d5089e3ab4291870902a2054c6b782df862a3a7216ac07b00f2092c0a9926d1d390b1e05280a70142121c2418eab1d5a4b842918d691f950ade06f8e9f04c603646a1803900ca037472080bf19aa55bc7558487056e3ac4203913d0dca3e0c37d8ea7031a061c0c48eb31c4e379498881e581ee0294050812f20060b8c70181e50a42506a15bd56f1d56121c06f8e9f04c603646a1806501ba390405f841d056e1bf4378931103df014c8ba85c5171e07ba15bc0dd1c820ab60c381890523389c0fbd1271bc907be1eb8d210892360c6bd41df83be504a09fc727019615ec057c295037101fe09f862d015e01fc48081f703de20344e68c77066a19f41488b971cb202c41b393e517761dcc31885a50e9234fc3114291815e07dc09f81ef101a31dc33e807f139a0cd462286cb1cb202c46e593e5177618c463d41ef827e02bc03f890103de0a4415682c7184a2d5c6398f310ece18c43da42ad856e0a460f780af00fe24044e68c77061e2e5c196867d051a387c05993e483df01fc05782c1120207dc0a985af03de273463b830f065a)) (q (ReplayFast.packedGroup 6 0x1bea050c0c51d5e001c759847b000602fc06b80d51d3e390405090031d4e0d9413081b7061e1c9a050c0c51d5e001c75980d51c8215cc06b8e9f03b602fc0548de51c9e1cac39386e92382391c09f8eab0c863aa48d385e71d6d001e00181db018a3abc05f80a11c820b840038ea91c8e00fc37286e70dd61c6c378872d055a389c0ab914d2a4206d46a1856b01ae3f2c74f851706ca04e475380ed024d055e0ab8d43014239041568e2702aa35ec00180f3060e43ea156c0071d52076c06280a11c8e1b943bd830700063abc05280fd029a45741564157800e3aa40ed80c50142391c372877b060e39040018eaf014a055c1aa8e271d5a03f40a685171b5d0c1e1838e2702a6001c75480030142390417081db018a3abc05f8e47007e466437286eb2a42350c38d872d01ae06d474f856b06ca3f2c7538517200604e40768de4860f054c0038ea90006028472082e10cca198433381db018a3abc05f80a719aa391c8cc86e91a86035c24480811d3e46f49708e9d1d5a11dc8ed42e1831606247538127a0063792003c0a11c82031475780a9014a0b846f28189024e3ac42bd832d1d560e8c7e38415027e1b9437586ed0e5a1e8492683071d5a001c1aac1610a710c1e0628eaf017e01ac23b83070df50cb6271965c865344047134127814239041708de50312000c0628eaf017e3d0c75584790a9a035c0268e9f065a1ba48ed8e9d03da0ca403580671d5a389c07e81268653000c0508e411e863aac2a680d71d3e0b846f28189018a3abc23c80bf009a0cb437491db1d3a07b433383291d4e086475b92291fed0cb60019311027e078c91b4329814239047a18eab0a9a035c74f80c51d5e11e41708de503120d947c18727235e15ac1aa42e1800603e485240a185c23aa405080a9014e2fac74f80a51432350c00186610cce076c0628eaf19aa42f4372873f0be211242268ead074a132c71383290fd6056c6bd80f300a200d472581ed1cc248bc74e43298006029c050824f0496398474e81e300a60ad412342e1814202a40538beb1d3e029450c8d430006198433381db018a3abc05f8cd508a60b8471391992122056c1278d7b1cc203cc0278e4b223e0e642d783c085c3029405380a91432350c0628eaf08a602845f58e9f03b607bc84842ad8a2e0ab20f7c0030cca198433380a719aa092c0f742ad9b5e3ab20f7d1bd1d3904fe0ed90bd000f350c06b8c12800707bc6a180c51d5e035c74f832d018a3abc30f8eab08f207bc6a182ad1d5201341948eb101aa390406b8e9f000e076c66a82e1227a00048ba813f00063a9a09fc18b1f0604fa170c0c51d5e07bc6a182ad1d5201341948eb101aa39042bd80d71d3e001c05f8cd50dd61cb475a800305c23a9a001c0a9014a028438083ef2262165c2ef86b10d92445429080028c3f0ab475480a907463f1c2fec4151d690ab61948eb103de350c06a8e41018a3abc2bd80d71d3e001c0ed83b50912391c37687a10c861fe475b8ead07563eec8b185e7085907be2fe8ea9055a02840548007014e07bc7208beb1d3e076c0628eaf217a4244372824b0ef63a743218eb70c3a436475645fd855a02840548007014e07bc7208beb1d3e17c60ed9091049e092c7308e9d00a637742e28eb48ab711dc75642ad8892001c0628eaf089a3ab42298ea9074a028405480a703de39045f58e9f22ea472498841ef80720ca4758800703b60314757857b227a1b9c37586ed0de21cb43d0904d1c4e0ab475481ef089211342fe41ef83b6031475780bf014a360c03c84ab1af611dc0f742ad86523ac401c81db227a1bb43d086e70de20314757857b000e0294229914d0ff2360c15645398ab635ea194c53906523aac00380a90a9a1d0c720454d9a860314757847903b602fc12e872b0f3a153475485f109564134224844d0c37389c2fed5771d5917c606285791d5d15360b291988a730ca400380d709123aa402693111d6a10848a4448981aa390406b8e9f018a3abc755847903b602fc01f91dd00c2174c37286e90ef6190c75b91651d4e062cb1090d90a723a72194c0070152335475a841b239e4582003c0c51d5e02a466a8eb3000e15bc75883291d563ad420d87af07ee067c7df4329818a3abc75984a509123ab405280a70152031475785731c8228646a180db1d3e153412583288a9b029405380a9018a3abc2b98e411432350c01c80db1d3e15bc758847b03b602fc3e486f30f0e45d4988828b1f72153486783e91d52174c2e284210c1d12260628eaf0ae6390406d8e9f014a029c0548a191a8611ec0ed839f089a0a3c55586f30dde1e1c3bd95370a8e10ca003ceb3000e12246a145e5a142379229cc61d1d5912260628eaf08ab11ec0ed80bf04ba1e7422a84aa84bb076c04cc6e92179001e04c8eab1d66031475780d71d3e001c12e832d8c863ada12ecead018a3abc75982b704ba3aa215bc7f90f361e4486c425d9d5a0354720818d01ae3a7c0628eaf065a3a7412e82b70db50cb602680d7262237742e28f6a800f0354720818d01ae3a7c0628eaf08f602fc00386e923b60ca6321832c863b187475b400781aa39040c680d71d3e0314757847b017e190c75b861d1d3a476c00387870639001e06a8e4103b6001c89e431d818a3abc06b8e9f0c863adc3e682b78ba6185204cceb3056e0ca475680991a86) (ReplayFast.packedGroup 6 0x31c255402b822601fc2b581530072350c0b9816d1c82389c0c3802b1d52011475780d1036a01ee39586e9297901160158ea90072350c0b98e4102da389c0c3817900fe054c2b5800319aa00fc06481b50e561ba403083fb081a4adc758848d097e119c2c4402b8072350c86380391a8605cc720816d1c4e061c033815300fe15ac75780d1036a1cac39786e90f4200ac7558479226647ecac180430516398495a8e9e805700e46a181731c8205b4713818700fe15ac0a98eaf01a206d439787a10e561ba40bc80030056560c73090bb270a010c95a8c13082a467a021c44908be156c255402b874600e46a181731c8205b4713818700fe15ac0a98eaf01a206d4396804900da0fec076840f1d6a3ac42bf95132222010c0158034807301fc0a9856b00ea0114754807b1c8200e475780f507f603b48fd86af07460fc4a8940f5818242f407a86eb1d661cb427340398072389c0b7807b1c820114754807f19aa0c44758841d0b12118c1e985c10b8e3512188c06f0182054c2b580032ade3aac20390bd0dce1bac378872d036a54c40c58eb31d4e123c1bd88ad061f3a746b78e9e807301ec720803901820114754807f02a615ac826872b0e521ba437890bd00f20fec224951681db165c2ca8f4323f501ee0228ea902a601fc0b481bf038e389c2f2818f00f616142c58eb31d62494c388871d2afa145c28e8f971d5901ee06080651d5e3ad4076807b08f211dc7558ead082a3eea076ceaf01821bbc3729249217a3ab41fd8fbb23f501ee0c7870f0e361bec812924704b60cec160830106ae3a9a022c0c100fe03b4758807b1bca01141da81530ad6000c8cc8eaf0b163904727872b0e521ba437890bd00f24adc75a844901df1234831407b81da3ac403f81530ad603bc8528eb323323abc2c58e41031a06d439586e900f642f2076c0ed1bca0c3c713807f0ad6103485e86eb0e5a41348508e40861f03b46f280ef02a6000c0d1816902de39041878eab07fe0c44229844f1d5e3ab47068d191d66148c7bf824327921cd2188c04504190c3e0b48e4101da3794022815300fe15ac187844900f21bd439681b50316456c753430f82d23904022815300fe15ac18780790dde1bd43bd872d036a026c0c68eb325c25914756430f889e0c4c75640ed808a054c03f856b061e138c2708eab1d6603b40b48e411c9e1ca437880790892113c9708eac81db1264022815300fe15ac713818f01da0c4422480790dde1bd438d872d0272393c28b90f51c810c4671380ed031e01140a9845700f21bbc38d81390a2e3e7c28d8eac861f01fc2758e17008a054c18887890dea0c3c03c8eab0892113c7568f9f0a2e0c4c713818f0c750c4e0a992e102d23acc68c8e408623054c03f856b1f861cb48258e4f1c4e05a4720430f87360ffc022856b2a7242dc1f295371d5e3acc04d84871d5a161475b8e41239a43341eb8e9e841b42f406091948363096c05e4121a17a304c6a2903d1a8500463c1870f07ca004409040f581a200e485e86e70dd61bc4396807924924134224861a81e70634068879d0f3e06c4374872d217a560c8d78d430512398481e8e9e814b0a9c6389296808703d407983a319aa0292015c6f50192019c22480031cc200ac0218233041a350c74f8eb708ca484c14e8f5f04b6027a183d4bd0dda1e843fc8fbb1d590bbea5e844b073a4cc437342db8abe262475942ad891e1302143c7a70a05097620381ee848f101c27181efa1ba42f20f6c77b0869078eab78eaa83b7108c75a41b7833a429407d8cf30abd055e24b81278c6a3ada062c41b1d6902fe2108eb4815f09dc24b90ea814b3efc1fa40a1a146379203dc0ef29723aa401c83fb256e102c7dd8eaf228e449c75687ab1c4e054c1a44007853a3a7a001c0a11a86035c74f80071d6601ec72080c51d5e02fc05280031d3902960c6857308f6438c39680ae800702846a180d71d3e001c759807b1c8206340628eaf0ae611ec00186650cc2199c05f80a719aa07b412391bd0622389c753806706ca407a050c0071d6601ec72080c51d5e15cc22a407b800e3acc00180a9014a029c50c80db1a863a7c0938d7b02ae1c7c03d824b03de3a74713819303da091c0ad80e7224101ee0ab86f3014a029c0548a191a8600e405080c51d5e02fc8e38aab00f63aa4756844925e5055e05280a70152286412e8d42824f000c093815703c6080a0abc0db2621049e06d804f2621028600380030cce145c29480a102a6031475780071d6611ec00180a501fa0c4c0a58ea7062e066474e81271a86035c06a8e9f1c82438c2b983650e5a46ba093c0030142054c1898ea701fa02940a583171d3a001c7598199018a3abc23d80bf04ba5882050c0c51d5e001c759847b000602fc0508d43024e390406d8e9f02ae06dc6f282872afa076c71342878072019481386f5013e0a1c03b41db81b63a7c0ed81ef0fd506de07c90a282af001c75980030326065c0cc8e271bca3a9c16d922c824f02846a180c51d5e001c759847b0006076c05f8573031a049c75390031bca04fc75481570aae1ec439781b482af001c75980a909ca13841778eaa827f114c83b914c824f001c759818d018a3abc2b980a11a8602fc0da80071d6606340628eaf0ae6019423d81db017e1c9c39781d50f42156425586bb089a3adc756861d04ce))) (q (q (ReplayFast.packedGroup 6 0x3ac4039802b1af603040808eab080e42f40a78e2702b6345409c803902963aa20a7c42f04723acc2918f9905a9040621782391d6606840018999092a01cc01583ab043a389c29181d90072054c7bd814d029e006c07e82431066040210ec3ab005635ec0ad821d07c90c0e7d58eb285ab00ac6bd816700710a462178239818201da108c4191d69074624c8f9f089200ac6bd8fbb07f615a418881a7034206b439487270e5e389c7208ea70de21e840aa830323023abc74e861d095611f475b40779d623ab4039802b1af600ec00180771d5e103c2b7847b00c21b9437586ed0f061c3c3c7877d0f4254ec2558de5089208e41088ea909b642dc2808eab1f3e0c1caac8517085a174c2f381d11d6e02f412d95570aa6001c45c86fa847315bc756802b1af6124c75584df09b21402108ceb100ee3abc2b7840f08f600ac6bd803b00c21bb43d084ab08921b94387953b1bca1bac3be807300064bcc28b81d1017a096c6ae8e2701ee08441e98c1d1f7637f475583a709be1412108ceb11d5e103c0158d7b0076018437281d50f0615bc23d85fd1d56137c43e83e90aae15541d081990f8107460158d7b033a068c1948e4080ef3ac4001848b00ee1304245802b1af600ec0018cd50892117422c845b1a863aa42068061041a1b940a9816102b61dac3878e411c4e54ec73181d11bca096c1b1838306e2475474f8ea706020f640cc83430d763ada03bceb1005635ec03b84b308b23aa4105c40d09b6257203bc003041606a41088c131a8a104495a8eab1a8601dc11c8e2684173ac40158d7b00763aa420680610dca1e0c85b8eab03c30eacb0c8eb4832300ac6bd803b091612347568eab080e137c057d0dd00c100e601c8c1300723a7c148837b00a6171405787eb04960b52057d11123f500e6148820b05220dec029802b1af600e40738e2700de03946f280e31d5e031c0208003041a42f4224844d0dd23ab41d28d9f099607847598e9d08f6064472080af230e3adc753819904590dee98883d705221fac105c3fb23f60e8c8628fc6826f014c10583d50b8a10aa01cc02b1af60104757829100723ac409b837b0fd6083422483d700a6082c2df83ef1d3e092c84c8e9c87df18ac001950887af01d4001931124b247421bdc403043a3aaa09bc0391d623abc0158d7b00823ab4226840f041900e61488eaf005635ec02080391d5a113410683fb23f603d61d18eb522223f1c862931080730a4475780c7005635ec020807507823aac8fd8b95041a1b9437384490e1e1c6c3ef810b01ea390425280391d663d146f290a3224e00bc87780fb1c4e064c09b852906020dea01cc02b018e01d41e08eab172a1bb43d08479074a01cc2c0803913960f5a07aceaf005635ec148819101ea3acc2b589cb0a6642bc71342919d5e00ac6bd80411d524534379870b052213740854291805635ec07280e705210f96039802b1af6010485e820d08923e7c26583d78a2e04e471343c188263eea1a4c58b069239021ccc459065a375c720437ba3164b6a0c8c02b1af605842b980f4827300ac6bd815b01ce1b94373871b0de2064409c4357805635ec713815b0182000c75491991a2a3abc758848b061f162c2604191805635ec0ad8003032606447598ea7092a323c5c6830e86ab58040a8432d805635ec064832d0dd61cb41aa815302c237e46a143558916000c26083498ad615f40da818d1d650cb6064802b1af600ec245800300c20fec25f4313805635ec0aa83131d610c0e0158d7b0892117413dcd831a8508660018e0d091600ac6bd871f220e086474f8bf704ea0c0a10cc02b1af6039c0c3871f0272145c0018e0d062e3adc0678129036a3a9c13d832d1d62086475583ab082e490c2d291aa8433061c033848704310cb62b5848b0ae21584759431784ee0a0c74f81291d4d0c4e0158d7b030e450c75780c92a6234547598ea92a6a3e5c7558517080e4402111c187005635ec0738de501923f1468a871f1d5204e40a5c5171f2d04a606790e080ef122c2b58073005635ec0018041062639042c5819b1cc6096c18b80910332065c7538de504f6088c5c680f71d3a3a7c125832d00ee054c0a5835302510cb674e8eb10de61bbc3c3873f216e3aa41d284592a5e48bcaf88e60862f3ac403280c109be121437f94610f0e145c85b8f971d510c4e0328485005635ec001818d0186058489981b504b61cac70687130346379427293ce847300ac6bd804100ca12142b580e70326056c0fb8eb10b163904061904d239a44cc394825b0e3a04e48838517060208e468d8ab51d3907de0158d7b01ce121426f87ad0a2e3e5c75490b7285e44b2076c4e503ed001e0768eaf074617f49ed8eb71f8e02ec0018643000d0c460158d7b035606840d38de51c82389c0aa8e4e81db03b4754856b1d5e0adc756828b818a3eea0bcc49902df148c2b440ed805635ec0768de501ca3aa47578eb10812136c2b594bd060e1b9c37586ed085a1f7c3be87a1021a141c3fc8ead2ab21814ad0897e81db03b40ce8ea91d5e15ac66a94bd060e1bb421687a10ff23ab4aac85eb0bc20052076cea91d5e3ac4204802b1af6136c0238591093206ac07685970d6205f42b485170a4649a475640ed9c823aa4758802b1af6136c0158d7b224e237c0aa8e26808b00fc89e4039892a554497a84491a86) (ReplayFast.packedGroup 6 0xc074848f17ce3a7489e86e70de2431c6a181611ade3a7c13a91b881d3001c75880131d5a00ac6bd80031d5e038c068857b1a8600ec15b840f227a3aa4376804d0f42010c04440919d620fec20484031d5201ee8ac8eaa800f3acc003809123f63acc03d800302490246759807b005635ec00180910076032403086e70de203a4247857d097a1124232827a81d300ac6bd8eb30076032403086e50e361c3c0098ead000e3aac23f806b01c6350c0748de501ca062408f86fb01da069c0d68e271d4e0cec88340e99d6602440718d43009a01b403d8249000e3aac0098ead08fe0e7c0158d7b0076032403086e50f060f9c33f84eb00d6000c66a81ab01da061c170818b1c4e3a9c07b922d11860b8c75b83a90baa00d40eb86cd01d203ac32984ce81db01b40098ead08fe0e7c3c183e700d6000c37d825b017a127409340e3805635ec0b080388123000c071848f00f6024426140e380263ab40038eab08fe0e7c03d8ea90122038c07683e700d63abc068817b0ba6096c31a8eb7093a1902076c07b00263ab40038eab073e11fc3c287870f3a038c2b5857d1d5e034422584aa81c71e440098ead000601dc757848f097a11240a4843280ef1e4403b407b817e01ec05f80919d52004c756856b0afa0adc757407b83b63aa40098ead1d5e52f4372877b00ef05246d74007818a000c03b800709323f1c1d680130ace157a03bc4990afa42b2009c02b1af6004c0488e4100f6350c0b080392cbe01ec6a180911c8200ac6bd8161007201dc754804700260cb422492b7041901ee0488e4101da3acc0c680e308ba3abc076807b02a6038c22e8eaf012239040768eb30ae611ec0688449020203cc25540ed81da3aac0488e4101c6117475780d1005635ec7dd810d07f6389c880851720da074203dc0911c820344759807b0ae606d2086c1a702f103b60158d7b0122390408b8e2702aa061c03380ed021a038c22e8eaf00e6000c090825b017a06b4753826f063a099a090c47901a215e48994117821a03b40d3816e81db038c22e8eaf00ee3aa41fe8479012239040688449005635ec759807b031a15cc0da84ab02aa1e74713878701da433a086c0e308ba3abc03b8ea907fa11e40488e4101a211240158d7b092a10e4759807b031a15cc0da84ab02a605543cc8e2723824ddc6f240e38122390403b8ea9005635ec00180e31d5e034408680b908ea124c24a84971d563acc03d8eb7031a15cc0da815302aa021c713801b297a47740a686e50a2e07543198558821b04340718eaf012239040158d7b0202045c7558f9f25c2145c194411781c63abc0488e410af2038c75780771d5252f4375872d08f204340488e4101a201cc0158d7b00060c4405e825b022e05bc713411780ce061c0aa8750821b024472080e31d5e03440158d7b1d6606342b98e9100f701dc03d8ea8820301dc75483fb07fa3eec75540e38122390419680128123004c00180911a86038c245845d061d038e0098eaf01c60a2c75540e380ee3aa4a5e86e50f061ba406680130f96038c6f2808b033a389c033810103263acc24a8742820311e403980030dfe096c0ab80bc81c711e400980a100ee3aa4a5e86e50e1e1ba406680031e8a3acc2c089cb1332389c12d8067031e1bfa050c02b1af6038c07280a0812301dc04883fb1f764ada048c02b00ee35ec0488e2702b63aa4023820d08920d5a048c065002600ac6bd808b1bca039408b8eb3032e02446e3825b03c23aac84584e5018240b2048c0130116379408b8eb3032e00ac6bd80e500ca01dc75480031d5e00e40638153012211ec75584931f76398c1fd841b04b6405c090409187fa11e4042cf4509ca1c643c6916c80ef004c0158d7b00ee350c1e08eab010a3abc01c80c702c2056c7208e2723f62d7c372808b1bca470408b8eb2811703dc85140858026122c20e839880ef004c05f92128027021475980131c4e04046a18eb1085e000c03b814f01963abc74f848b08ba078495a8eab080e022c0a995b103ed022e26f802b1af642344b88ea909b60a1c85b4085805604046a1808b08be3aa40018d7b0026389c073844908ba3abc048808502a604e4720846119aa05dc2c3807e812300ac6bd8eb109b6011c204804b1cc252f437386d50fbe0f0c0fe810c811712540158d7b0026389c07381011a863ac400181d91d52022c0448153003e44b468a84470e0e024428b9154827300ac6bd8eb10026389c073912d0e16061c68b8eaf027206ac11141d98202350c001927c8297161426040138202350c00181d91d66004c0a9915d00360212009c14b1d5e3ac40808d4303b23acc24a852325ea3aa4204802b1af6136c02381a7000601cc05e82191bca039489687070e1a1cfc3c187812a723aac7cf8449077e004c10e917902d639042bd902a843b096c1808243047e3a7210cc1d91d66069c291849500e6000c07b815123260d4c9fc41d982963abc217814f819a01da0a5c1011a8611746fc80030202350c0a58eb3085e05ac72080c900ed052e22e84cb003e0222080ceb1005635ec03a8041020239040618161052200e4759814b1c4e148c7cb8ea909b6053c6f293e90ad6272a0a7c52306aa1c220a5c1011c820a44759802b1af6058401c8eb101ce061c11181ab02721c2c89683131d521ca47cb871d100904e639582188203)) (q (ReplayFast.packedGroup 6 0x379407280131d5a3aac23f80071c823aa495b8085008e3acc27181a11d62160404885f31d5d02460098ead297a1b943bd90d88087001c720858100060ab2008c02b1af6379407280131d5a3aac23f80071c82000c22480431d5e004475492b7010a3acc247814a808f011c8b6807b8f121e347e186ed06624f3a008cde500863abc2248eab0022350c0098ead00f6091c758407b800e024472040119bca010c757844900263ab4755847f000e39040158d7b19aa42340b58e27031e01ec74f803b019600447588091883a46c2008c40709c6018400886e480f70134022d0f10715010e22480131d5a000c226844b1a8649f47544007800e0114757857301a2004c7568481031a01ac0158d7b0086058c899404380f63aa40218093018617ec75b826301223a7a061c04523f61ba40228eaf01a202fe01594bb1af5024e02280e31a8601ec754804d000e3abc2b980d1031a000c40e409184b601140718d4300f63aa4026800319aa09bc75382a308d20dbc14f4043800e0114757857300263ab402182b71d51010e02185fd1d55010e1fd804501c6350c0038eaf0ae603440c680131d5a000c1cf807b1d5202fc75884df10fa1e243c3872d0f3a010c8a1407b80263ab400380451d5e15cc15b4045800e06340098ead005635ec03d8ea9008e0244022809307f6105c0758eaa8127024403d8ea9000e004c756802b1af6024c6a180c3089e360c0c286ee812701ec0498eab256e03b2049c09301d20112076c091005635ec03d8ea9008e001c0c680131d5a03ae064825f160103a60018cd5228e007c24690f11c0e352a049c09300263ab403d8ea9073a001c0158d7b1c4e147485787250f2e344c1db9100812700ac6bd807b1d52011c00380131d5a03a471380e702aa1474049810a81d3032407480eb1bca15ac048802b1af601ec754804700263ab40038481031a151403587510dfe054c374937700c2149c95b84d1228d03ae074856b012200ac6bd807b1d52011c0098ead000e12040c6806b000603949f480eb205a054c6a184e51d563d4c8a340e98122004c756807b1d520e740158d7b008e001c240818d00d6000c25d84c30892123406486ff0efe4adc1df40459d62004c756806b00f63aa40038481031a0244022409b891a4352049cd7d215d024604880070126084475584df03b63ac2049c07b0026000c04992b71d6a12341fb85e7001a418a049c07b01d2024c0158d7b1d52011c03086eb0e5a14341a4815311390246049802b1af601ec754804700263ab40488de5013603b475592b7015d03b612d8003091a451c1fb802d23423ad475385e704de3ada074cea9005635ec1058eb0813700ac6bd807b1d52011c0098ead000e12041fd80610dca1bac3c1877d22da3aac20b8eb10ae248f2048c02b1af654647e186eb0e261cac049825b005635ec03d8ea9008e001c0c6800300c24adc1fd848d098615ac04d81b880f7001c0c6802b1af601ec0488de501da5464389872b01ee096c04980e881ef001c0488de501da00ac6bd80e500263ab4240818d00d6032481640ed89ca078a048c09107f601ec0098ead000e12040c6806b19aa03240768e2700de068c75a81011d6255bc07b8eab0a2e0e7c9bb8151021a1d44580856b0a8e1e1c1f585d30c221a6caa284ba821b01bc001825b017a124475b826f04d20b7c75341018192004c75680070902063403580030ae206440d8875081ef55bc75580ed1c4e06bc07b80131d5a024406483fb00f6001c240818d00d61d4437e856b0f22437c22484ba81ef03dc0d1806f0056000c12d80bd09223adc131826f04d23a7c7538e9d235249b419383b081db03240158d7b00f6004c756800709020634035851d215e409c38d809f0e4e096c074c1b301370d8c14491a91d3d024603d80911c4e01bc04d81a300263ab40038481031a00ac6bd80030076032403086e50dd61e0c3bd81850e5a096c0da80bd091a3aac1cf95370a8e10da04dc007005635ec6f2803b0192018437291c103c5024600380131d5a00ac6bd851d220101ee0158d7b02a605848468d42800f004c7568eb300f611fc23b8eab1d5e001ca9a8ea8800f3acc00380131d5a01ec23f8eab08ee3abc2418eb7058e3ac40158d7b007644f4375872d0dce1b54372873f013611d400184db073a0efc224844f0862350c880806d1c4e069c10a80bd02763a7418b8e9f02a648bc9cd8e6080f701ec75b80071d62079403d8eb701d23a9c0c580071d623acc0098ead00d600ac6bd80030076032489e80f30dd6099c396821501220c440d38d430af6389c75781551a2a431c7544091831600ac6bd816101c604a40d98e9f06c6433203dc0e91d4e062c0098ead00d600ac6bd826f0122350c02080c301e603b475480071d623acc1fd840700f502460768ea9000e3acc0808091218e3aba080c0e91d4e09bc0c580131d5a01ac0158d7b00760324079d0172279010e0a9804323cd03b60748ea704de062c0038eb100263ab4035804481d7113c45a4045881a032480b804481d3001c7588eb300263ab40158d7b000606b4074848f17ce3a740758ea9008e136c1ce840d0192011437286e70dd21dec36a83bf089e350c03688c31d6e08b48da81870312145c7138de502a203dc1a9919281d703a40038eb101d6101c0f140eb805635ec01d8eb3035a) (q (ReplayFast.packedGroup 6 0x5945a3938500fd0596338814e82b729440fc862f0cda20dc5a3909f00fe351c59141578226368a0aacb3d0a7e2cfa0a8c75f0005024635086850c563d24048414f8d1e1f9c3f687490dbe05367b780b32839052e1e392ac829302ec223413f827e07fc14982590292059c15f41499ff21dcc0b29086827f07fc3a5874d1fc61ddc80e82be8277370c2058db2827342e48c441359b3a1a846e04127877207f48979096818f031c09f4121a24a08f496a411782d640c2080ce5f0802396a07bcb131259021613e92da80f7245481b8085124229ec48a807b123a112407b81010a82234a042c92300fe245c48a866b0d8a021448e853320fa2464aa2890d022e23ba042c91500fe0484488948f0d8a021448f8127122e248c48c94c11f1a1332093c59f024b05c459641219246245c33d93bb0966429c284891f0a8a048448e862f07963dca090c7bb1245021648a8bd7122a40dc30193bb102a18bc613955d10920fcc042411f8c06289208bc07b124219ec08b8837121d045e19794770c6218ccac48d0080f7248c345807a8213142403f4095a77601fa03dc92100f6243c83287e70f7223bc04a8f01123d02562d2903b0c5a245403f907d0a661b2404a891880f723bc49090650fda1b7ca0e90650fde1de43f28f7d0ce2204c4778109122601ec48c85370a62530477a8293249e421c31b863906722b2a03dc67100f6502a086c1470049042e400921926c9042629f891482031a2c477828f1bfe127c48884a712361a4c3f686df286618c42888fe5145103de4899379123e19cc07b868d0fda1b7c04c810111de50cca188631093e538ca97410192260f2c17289c681ef13ac1e593790c5e4fd42598f7281eb16749b680eb184103ce44e8d4d07c6266a076c86d108503aea6f85ca81d341ec72740e78cf24f92071c5a10b9d034680490991c85031690f8ab303f22c7a01cccff0071030e1a5923a817f169441a40af82fe344487840a1835a3a6a04dc68b22f60e9a04cd13f074d02567ca84fe812712dc80040918b3a1724045d1e91f690216299891880f70cac03d843f104a41f203dc32b121a0cbc19e890f1216021449088370d0e0bcc03d87f50fa2134c8524085922e19ec21f862d010a196433183471a0218c48768caf1236151460a852b1f22475414c4085887e18b4901933509fe151489386650cba169435e82f10c624a0c312407b906e0bcc67b4047851e57ea021c2311dd500ae20a900a80270a6c102804700560a3c009402b808e010c015820505361d4c51b8295002501de2b5807e808f33fc021404583f628fa021cb87040a0a6c17f8e6d0073240c0fc891c800b1ce43b987d5046a4d041b386470c960324135818b0c6e581c0798733000900ae53b820511560a6c009c2ff1cd900466fa8722800f1adc3578ecd17e1000e0018011000e17f47544007800e3ac400183fb005635ec01d801100263ab426d82ef04223aba003c003018a0042001c0071c82011c7578003008a0c0a001c0471d5e010c01c8ea9000e3904001840d21663ac2022c0471d5e00440218fc7003e00ac6bd80071c82335403b94bb217a032c6a180451d3d01de12480131d5a120403b80391d520e74372877b0866153c4b54077808e3abc00880030135011e0098ead00723aa420594bd056e1b94373856b0ef601dc6d7924b1d65010e01c8ea90022004c756848d09323abc759840b297a0adc12486e50a8e471201cc0f50023011c0218153000e3904008819d1d5600ac6bd800319aa00ec01c83fb080e4adc7588eb50b16411c167932b06c63adc03d80851a86022c224846300f206dc0c083710dde3acc9168ea70ed60b041a2408b800e390402380391d56101c7588eb50b163b5a042c58b08ca3b5a03dc0c11a86119425d4039805635ec01d80470086054c01c80131d5a3aac1cf80071c8201ac66a81ef2a6e02546a1878d0fbe05ac3768e272976039c06586d102123a7c0fa838b1cc2012c8784047a3f63abc06680131d5a00e475595370f1a1bb405f404380723aac0098ead005635ec0218eaf23f600ec06680ae80870044021800721fe3902021c0071c82010c2c5801119aa011a021c0071c8200440ce8003039900e60218039000e3904008819d19aa04bc023cced00563ac40038e41033a004c6bd8003039604bc893939d1fe6389c296912521ca261c09a893c808700e40038e410022004c756802b1af6000c851808b01f643e47138eb30a5e14744714039800e3904008819d00263ab40158d7b02a600ec01c90a30142022c07d8e27008616042c58eb31d5e47ec0c9851d019a540201cc0111d563ac426f8eb30072006c85240399d62001c7208011033a00e4023812f2226257a023c4f31d6100e67558eb109be3acc0038e410022067466a8039025e449c676804398fe0b6a01cc153000e3904008819d19aa16142c3812b007210940188d431d4a05dc23483da8023379475580131d5a00ac6bd803b0086004403d9536802300ac6bd80111bca03940098ead1d560e7c23f83fb23f6011c7598f452b6e1c42023c0071f563902021c0470022379475580071c8213942718eb31d62010c1fd8fab23f5010e0158d7b0076004c7568eab073e11fc0218eaf019a01840f686e480873aac0038e4100263ab47cc80430a2e119486f8d4301321e4a023c02b1af6) (ReplayFast.packedGroup 6 0x7a46ab80052bee0a3c5bd837f2a9d07be715812483d307f442f854113b9078e41b807f0d8e3eec0f1920d0b2e12648ab81c9227211b20f1cff30d8e19acac391470d0a3ec4191910e830b3fcc363807f030a076e87f81e2830b01dc03f81d50c5e1b1c0c281b7023e3e2c7f9866b1182494410441d58cd608148f5862f182a01dc8558ff303d2171431793a1030a1b1c08f8f8b1c9a19ac8f793430702558c2cb823b000a076c0ea41e980ee061431786c7023e3e2c7f98e4d0cd6055460a88c103d107b66b98e952bcd07a679180f31b090796af384c51a9905ce24c91630c0e1f8a0b4ce8b00ee3fcc8338de102a60d8c01f95751c7a0dd41c2817302d23a1c7328e771a7a3894aad86f71cd1078eab08592836f06dc36386850d46181c7f9824900f6078c0fe892d054e0aec3ab87bd0b6a0eec4bc41e3836e1b1c34286a30c06262a0dbcff300f606dc4c641e19ee23a843af923a83b700148948889081a34b20ecd26111a906c619e8124808b06c40228b06836307f40d840afa70a498c05784bf03d2029c05041d7982a01fa0e8cd75201630420e6c75f2571072e0e3807e836f24b419f88fc836b4e3488c92dd297230cc2e54155a3d641d203bc07b039607340db863300ee1b1c7d68ff302aa18240ec81b503a24ca40f087fe83a315142a58a8916dd06d67f986c7036e07340aa8fad0c12076403b8633076a1a9c337859b26ca1edc3dc87b30faa17642ed8647041e20c20aac1cd00ee0ed40db807f02aa2d4c0e8872082ab3fcc0da81b700ee21fc805807f02aa073470b863302264d1c52b81f903bd07360db86c71f5a3fcc43f86a70cba07343638fad1fe62d9c0eb85af0c1205540f181b70d8e3fcc5b38fad0c1216bc0aa83e310fe076a0ebcff316ee06dc0da8e1280ef3fcc0e581d700ee2dcc70b89de83c713bc5b041dba44e3c9a0ebc1cb036e06d436386a70cba21fc7d68ff303b616bc304815503c60f8c0eb86b7064e173c8ce900907ea36620f1c6c71f5a076c30481b70c66072c0da86a710fe3fcc5aa85af02aa078c5a684a3076e3c8478c861518cd078e32e862f0b9e07cc52b81df8bfe50ca0edc1cb1fe606dc0ed8633036a077c15f875703c31b7ca198a5a83bf3fcc0e5958483b7072c0db81b51fe656147d441d996c6318452b41d79fe601fc70b91ef13a5072e0e581b6839b085c0018e0f1ee2073435b862283ab3b1420684071d7506de03f8e170d8e1a9c32e887f03aa385c36386a70cba197c43f81b683ab28242a08533165a288a0dbca170a6e31246188a08836b06dc43f81b51a9907462a2849f241907363af8ecb071d06de0db81cb8d8e3eb443f8ff3042e000c7078f710ebe089c765801d005e264c8e941b79fe606d40db95c11fe624aa0dbcff3156e15047f989bb036b385c03f41b38d12218a0d8c1f9154106ae621853f1851069650e8a0e8347376c6a741a1851e50da0cfc99d131624c410b8dcf1c92138c722419d8bde39320cbcc27171d05ae0a08b510d8218b463481a50c45045e08b816b1dfd063634292a4824b01fc0c88125031a226c49293bb128601ec19f88f2831b064409293bb128606344a0859b00f624d44a3863310ea064e14a8dea831b064428486c50c121a8c5b88fac824b064c0cb894103221b140c6859f0aee180c092419780f606740028197077624ea0cec1270321065e2d7819300f606449a48be10f721f5449d85410a66235c49f88371042215c49a4191928a06440c78940832306440c9c9390a7e24ea0c8c1910fda1b7c0c9893f1e6218c4a1988f283271124315807f0cda064429b88d7182a23cc49a82ab00f506464a390651289063ead0807a831b24fc299893a83130ee466b412799fe001409385b5077623ea093c189120a33fc00286c50cd61efc3dc87590faa416c479818d0c62063c47c959f232e1dbc09388f0831f45fcaa28c50831b1b1433592a911f25514468854111f5062667f8005243a1edc3d988fd190224220adc7b70f661772002c07b000a25a40ad95a112c9056e315866d000a25a40ad81f3074e257403f85330a82258446d8b65182a25ac49b895f11ee0d744a4415b800a25a4589892912d619c484f8937028e25240a788f681173f8c3f492cd05750016002807b011624a43b78937055223dc0ad859f0c5604640fc93e3064e1d5c46d874d0a8614dca02895b1e8225820adc00511ee022c494876f126e01ec154896503fe3f0471f82bb12ce1f543ab85a50f7a1d34a02823702b5022e160800500f61b1c47b833f03f24f5c14789670eae1a142d287bd0e9a1b7c128823702b625943158603196a3d6c04586a282b70a3ca1992ab0c9618c4228924112b500164a4807b000a0a9c4b583351a4e23da002c00500f6056c49b8325031100164a488f712521a1c03d882312d6056c49b82af000a2594315818d12ce18cca198a8f270a14ec4b1418d8c56167c33586032aba03ac7b59099274e25849c2853112c500160fc829318c238fc002415b82b625aa0c4c8db0a8225720c2c6090309061e32c819e822f066c08b4129831604a2061d5d1018506169dd83048303383c0ef417b8b521b8a007c63d001d05e625b8f3e815b1694056417187f6491208ec683023905be3018c2a82b723dc28c894882ab2d240aa89650ed229440fc862f02b62cbc5608b23064a))))) (q (q (q (ReplayFast.packedGroup 6 0x4fec4d2806900ce06445b2806512e901a647585411305019e197807b0552349c48340658a7e260a02cc5a5068d002e35b84690aca5652000c00100161f9c02c40638c5a10ec36b86208017019c005808f03e6018c035809680c71d24031400b8e92002c032806901e24afc42d40f180d21d240058065257e025e42c884b0a6621843b28fe90a82213c5b2883e811f1d9400083a700d6025a034c7490016019403480f080cf019c04740f1a3ea2192047c53f08921d2400088bb074e07cc031c06310b5019e3a4806500d214fc8f8885a8017000400580598d1e00043388675118d002e02c800b000200943f38765011e21944268067074e025e425885b1fd21504299884f107e2d9443040678fce3fe40f993a31095002e3f3874900ca01a48fc87e700b2002c3b28001021a213c7f4884a80171f9c3a4806500d2002c8fc884a80171f9c03381470015023e3f3806b8e92019403491f8801718ac3b28fe9001619b40eb40678eca21dc7f481471115018e032806904a50166438885100ca01a402c94210fcd0166000868f0cea2262000c05900c600042a0885a80c70004033806300f5019e0fc807a80c70a4c032806923ea1d343bb836b0e963f8c0b182be8003000440440598002067c42285411129002e4208541110d0006000818500b21d1c824819f0002228403f806700d2233c184888d1722002c45940598002219c0cf920f1141002e29f88bc8003000403f40098cd20c6c97280ff09a900060cf806700ca01a408d8509037606dc000955f038a002402c8fff1a4a186469540098a12557c0e286c50b1e1adc9dd80090016503c00f8d868017019408b800b00c64b84212406380d601946aa8d531aa2136422888ae80131adc284806b00ca50ac93e95770016355426c882a800306dc08d81bb000221cc0d781b50a7e161435b80670346225445f93b7110d000625c850927761b142b581530b264b1c004816d07f6000429184cb076600cc7d280f100ca01a4493862b0c323f9c9e38d39044e08bc6a040018002025c0358065112634d2004c0630d8a14242c984b9258e069c45186b702a6023c004806b00d2060c86392150036007c26581cd124e090c6c48edd06fa3b6a0e6c145039906ee31681b783761b1433592ed036d046e08d81bb90e221cc4259385064a06ea08dc1e10d8a19ac0db811b03c6443c0328069116222bc42c88a50776095a0f1c06700ca112429f853507a6216c45d88a7116e07fc1dc81451c463f44694411f823e2e1a0f0c3250399076e10281f9236d07360db8871109606ee435806700ca01a48fa874720920c2443d41b780ca01a440f880f10363fa43b3874d23e906d60328069112221648fa946d210d068e9c286c50c5a22bc29a8715116d067e03f819f105615044048327270a14fc3168826833f22f40cf8541108d067e433807f100e2334034865110f106164648533117905ce286803682d317a4a65415b8d16004a08ac6bb2839042e2d78012820f0d3c1a840af8c4644dc31340879dc63c341b28e5680ef014c212404da12a0e5a024cc9d0d7100de03f803700921b1c0e38a0d1fe60c9c7f290d7030a02ba024c18509f500de0838205020e05cc08586c7010e164c2cb81b71fe6076c9dd83fb0ad6013489a8049022a08240ad807706fe06141b1811302a605fc17384cb006e06ec01c81531a5e05a471c8ff11c7504563638ff3022a056a024c6c7010e165c25c93bb030a3fcc02481cd2be6089a024c077020e05cc08586c7010e164c2cb81b7141a3fcc0ed93bb07f615ac0c2866b06c608241bf88c1013a43c47d08037009242c476190c102a605f403d8039263e132c092862920b616643ab81bb0f7a16cc0cf404d820e05cc08580872776013488c4115839a37a4113404d8d8e164c2a28597093e3fcc0ed818507b64b740268114820f1b1c043860902e6165c25c8ff300ee4eec0c2866b223249f40d191eb20ea39342e38e9727420db446081251d72041c0ec41a3830a1b1c0438597097218240b993bb223249f4351865d034606d408941a3830a3a5c27d4173821605cc30483c7085105ce00f86c7010e165c03b81b71fe6076c08593bb0066089c5c782090cd62304878938d02b71b1c2c985450b2e127c7f981db022b3a5c0db803903ca355a085c6c7010e165c25c8a0d1fe601dc9dd81850cd607d40f180ef0062007c08a810b171e399c4608fa121e2314c74b905f13a9042e36380870b2e55bc0fa90090b45021e3638077010e0e0430486a30c564c82043c1c9038e01dc1c283751fe61b1c0db81db27760fec2b581850cd61a2c0b9807b02b6068c0fb820f2ab639340f0822721d2049400e81eb010e00e46ab905b0eae1cf41058697046a55040658b5f0c521bac7d2877d03da570c6a692d520be141c26d810a84174eec1ed911883ef3fcc03b81b70d8e076c1c2815b040a08220d1c033171e089c104415b80ee05cc03d81c7070a4eec0db8ff30cd60f7c0f181f5171e068cae18d4d25aa1a0c10b81fd02b648720fad3bb0d8e07d20b9c1c700ee0e147f986c7036e076c9dd87ab1bd21f8411382091cce05ccb0c920c83eb05cc1fc84b12419078e11480bb288906160c2807a83ab57dc0fd92d4830b1b1c03b807f0cd606146178381221d061603f807703c620dc0c281d51fe61b1c0db81db0226) (ReplayFast.packedGroup 6 0x87c0f8823706164a8421f813328e2341a08ac1090c5e03d400886490d121fb436f8da510c618c401a864682170424317801100ce054c33680f50fde1de403f856b0216298460a8a6714be50ec83093410952128419c83370001042e08581f90011042e00480f50fce3fe40354109801203d43f38ff902120e9a033c00901ea1f9c7fc8067074e07cc82d89b10a7e278a076c1f91525019e004806701da042c317859d03e6173c6f883d10cda053c08a81f91365053e0fc8a62822b14dc34480f50fce1d947fc905d02ba0c2c11b81f11c3a25ea085c1f910b903b6ae385410a6603b4317859d00ce07cc2e783d100222e2c33680091bea37c407a87e70eca045408581a4822b18bc2ce806703e6173c6f8800905520f440088b8b0cda03d43f387651bea042c6288ffb13fd042e3448e1d09a6087c0f88237229e0c2c21f832b026648ac29540ed80ce00242a081f91355019e00480f50fce3fe482d82bb057e0a9403389e501da18bc2ce85cf07a2004432489e10cda1a2470e8669043e4a8421f89e91a0e3e042a2832b0a56475441c4067802219242ce85c51632002407a87e71ff2416c4f240118b3a019c30280090d12042c1579231201247ac26a80110cda3dac36c93a6802300242ce806726f200440858147064a3d52085c0f50fce3fe4084c1f320b61a2c0c8401180220d8c3d1400980fe167434480f50fda1b7c3458009065604243028115074e170c950814f059a042a08ac0090656042430281150c5e167434480f50fda1b7c950814f83663e0431894331495045600482cd0c5e0424302868b021700846d2410980121674344868b18fa0424161810b032e4f7416685111e69042e00481090b3a19b4344862b213a03ac57e82d923590426004832b0b3a1a249bc8011059a17e4318835b147500260048a3b00120e9c345859d15de270c447862b2436201c084909d2bb60bfc0084109801203d457789c3100e18ac447859d0d121fb436f86051b4a4a8456281b31f020cbc3189433146d00260048109055e54a45e684f917f90426317866d01ea1fbc3bc8109149628f451a8541134e30548658a368213002407a87ed0dbe362ca194009a6f20b0c317859d0cda1a2407a87ef0ef21fb436f89c70c92297440392a1021232bc68386311b4a408415783250011042656a94bf148204549f540f58d1e19d48328b0920ca1a3c33a80f50d264194408868f0ce619d46369379035503d6ad08c6a81c30dac1b3825903160f12063c1f301172b9404586310e960422000c0012265027e000935280f30004382406d8002027a02bc0010dfd00460368001002218142ce866d0d12174c16083ed0bea000c31595c71c2a2b3c0758df521323ccc07a8f6b1db2033428f852504ca34dc79c90931c590046302859d0d1217e46f6805704420fb42ce86050bf24de4336862b2b8e408407580111ba63e7a036c6050b3a05ec9bc866d0d1218acae38f4901d6052c1598e1d088e3daa014c6890b3a00a201ac28f052a29e2014c2af0cda0bb2010c689028e0abcadd85ef0c260a6c0638021029e042a010c613018e051c03c85e3055e0e9c317803500de01c4014802106420444195806d09fa20b2036c06d00de1a4c3f7877902be452c40540358c2601e41d385d107a2178c5c582af0d1256ec2f480c70bde087c01a80e11831057e62893eb13dd03861d38147053618bca979021001e0c3422c845f06a61ae494e94a501c1053e0a3919682174a240a740798c26042c0a38a770536057c0a385ef1dc6067c195807915b61014a27419f8c2617a42f7868919b616741578c19043e571c810814f25ca081c01a83d10b0654a4505415f853629dc00982af02be0abc14d8a77002619b497585c519f646fc808415f90d23ba4344866d0bde17a40a78e6d153a14fc2898f31200d053e8f58271202101e653b829b00f207e410f85ef1cda48e4808407994ee0a6c0a780790ba61844774407980060abc4d0868900f20ba20a7c00314ee0a6c15782c1060207e477486110ba61a24174814f04ca34dc0ee87410e61053e7368ed5213642646e483151a92343c714815f13ed01e619581f906ce1dcc7fc87770dbe1d241608f6f04b20afc69b816700821cc4378959f0c9612a403c40c7818e042e5748a830d12051c14d81a103f239b40cf8603177a042c3188a8b03f23dbc8b5874b06561cec781820f29a9042e5a78eeb0656152478140c7828e0abc08589652462031c0a789c10a822b82063c10b12ca051c0cf829b0342068c5428bbf15ca07e4736808b0aea17143a587750fae3b8495e835f1eea11f406341a3828e41943f387ed0fde1d2439e877903460cac830835b14d218c4084c1092a5d068e2ce866d055e1a247818c19041e17a411a94d503e621541d3820707a20d320a7c3252b9e2bac5688a3920ca19c414987ef27c21de4318836b06ce54bc0a781af065609140f98f850c2e0e9a085c68b028e042a0cfc29b03423ba20c2cf1f08023caa0bcd5a9134105b61dc8b1682371a847174117936a3bf2086c7171edd042611b93c081e3042401b4097864a4e12047c08f049a093c66c408f997e092c6604069896601fa033d201074d0196034806512ea019c4ab83270c5a20ec4c1807f0a661b244ca8f951fba2e4421f84431a060d1c6cd8179017901ae82d812480cf)) (q (ReplayFast.packedGroup 6 0x4520bcc0db0d5e265c4658df716a2057c322941d093e2f64573900108d6020c21d883282bf18c4319817880a7036c3578df7064a1f544cb815f003a006c27a8c170106343c029849f05ba04f423886451c1a18c4319824302f1057e06d86af1bee0c943ea85af11962a9c6ee8b51056a0c7c0a0850b23a5043e0308b0e81b700ecaa28df6819b128c00240cb8776001205fc6090d0e551a047c0f500221f9a03cc1470d121b24316916f250218c4657854520a23d2c0e085110b2501860fe8c4080af00248bd404d8c6202fa024c33520c100feaad95a8807b1e8403c403b8cda0814024803b0cda19ac01e860d01b500f601f803d0cda081402685e900c101363368205009a08cc665404d8c8608cc668403f807600f42e98ce90bde33842f48ceb19c600fc64895c51982566433686570d66031466d804d19be56bc310404d819a00ec33587cb0f0e0bec16682d30c723374658819500ad00fe01d8ce919c657146608405000a19b435a86ad0cd61acc03a801311560ccc224888308e61084848808f04f2556c03f8189009900f601f803d084606ea024c03b0092057c6604049807608cc1178cd2807f571401d866d0cd6184c087403d8092174cae2803b031606cc1fd803d1982333c664841f007e331c1cd80cb0dca1e0c1f3848719a217a40afc2311979032e01d91cb198100f60c5803b007a08cc670403d836600ec01e841f02bd00f6024818b036606d401d8429007a08cc66f403d807a0fec2e9803b073608cc1178cd30bd233ac24383e70f1a1bb489e8cb9036e032c7ff8c9b18ae30fc2c284df19cd06de24391dc836b00ec1198ce48367062cae2866d0cd600140d981b50c2633e20dac005007619b4335840d080e33d467083d308ca324c1278170836733242038ccc831757140db866d0cd61064309415f846633a2087c06119d1032e01d80cb01823242024c03b0092036e67495c500c308cc66740498cda19ac306403b809200ec335895f0a2233e201fc03f007a331a024d5bb00774a1433686550cb61ad4356866b0d6600ec06d80610226043c0e4838506f206cc02482e905d6449413990c9025600bc0af800f0449043e06d90a880c300ec030866b05fe57149c1822f20e6000a030c66b070a073201dc0612b8a054c1fd82850caa196c33581b905fe0bec1b1837303ba32dc662818b036a5484107803b05e2043c64c41dd8cda00e20dcc66d0cd632ec064806500f6330cac181fd0dd627ac4bf899f0e5a3edc885406182260fec142866d0cd60184107807b03724b540fe81b4837301ec335820f050a19b435a86ad0d66325c0248c8305f60b4c1b181b5192a07f401e95750a8225fa030c11303760fec35a86ad0cd61acc03281dd0ad644d40f08c9700923284064803f00c20bfc375836306e61cb40dc818b193d078614286570caa1ab4af380f50fda1b7c9f0864b0c62417c24f86010b2d0776335806500f6044c33686550d6a143c2768cf11952048496a95e705fe0dccad3882f0249043e35a9127021d07360e3900d2be9072605c80b70caa196c1c283792c9206f417581b2837757140dbc66d0072333a0dac065211203d20d9c66d0d6a1ab433586b3022604840244001866a0a9c15e8ff90ee60da42a08000823b0a5462087730faa41e43254001866a1d743b987fb1faa04741b39117270209b40678551000106aea3d8e7c816750cc0599404811707e404541a5900e01fa0d1c325030605f403a814123ea096411b81f32b26185a0d0c29b1cd900a6315859f0d16026c3088028833f3f6c7c8829880e301c40399190832f01bc0a086c1064a18ac1d385cf02d60f2412283151b71064662889c72b4a27420c6c7c30966220a08dc11b1bdd06260e481c11ad240d44cc920c82bf3b04199414f8d221f9c7fc814f2b0a217c0aed52513b9053e82d934d165504a6345842682170cd415387790eb21b841b38c8d274503b603f93851415031e5988ad3054e03b40858bd10d16031a08ac3251379042e5698a6d02162f4c89d8b308217042c5e780ed176e29b48bb81fb03122f0431681150c6256a411b865115a5045653694330faa38fc569410b80fe042630186851ff903b60848bd301da1b1403f40ed82122f4c076860917aa2cc45e48683021601fc9dd954717a2198432e80170b9a0cac93d81150ffe1af42a78bcb2a523d5208ac6df286629b2085c10917a62f54319810b031a2f42085c10917a603b45ea863317a20244454410981da02640f98b3116262b4a076cbcf01da2f4c56995a514d903b6076809517a103b65e78b31288e2b4a063d33b179e174c5e98611274a1f9c7fc82bb00db07cc70a406783160984094872d00d900a6075909880433c1c1d340119ff227946289427138d002600480210022031c1d3402180520046008864900ce051c34582ff004100a60048067028e03d43f787790fce3fe41d381f300520afc0818b1114022a1a014ca6b0a7e29b2010c68b004200a2033c011001203d43f38ff900ce2784076905a80cf002407a87e71ff2042c82d81f901ea019c084810b00fe47cc3f78779022a14cc8bb8a6d21062a7a08ac0670212004403f91f3022a4abc8428852822b019c084807f23e60424317859d001203d43f38ff90216416c0f985cf1be21d9400883d10c9219b434487ef0ef204548658a711c3a) (q (ReplayFast.packedGroup 6 0x1240f985c30b8a020c28a925f189a470c0ce88c4810700ec2a08c151626235202cc07b002207cc589892a80930164012801103e6012447a86930fda1b7c3f387490165012602c86930fda1b7c3f38749002207cc012814d1212016434987e70e921fb436f801103e600940a687ef0ef2012447840598d1600440f98025000a30eca48816502e1011e315859f01050086008800509ee01ec0f980f68023011c0298025074e0044224853300b2008455b8a5500fe201c15580c68043023c012804700a614cc02c87e51efa1f9c3b28ff9002201fc33883a70c5e167c0108207100e031c9c08335222e18c483785452a5e40840d7823708b2117c2ca958b29de1ac4081817f252e065c563408f804a011c029853300b21fbc3bc87e70eca3fe43a483a70022571c0688a9f160a2d84274867700fe040c40380c70f8a502c149908717460cac0d781a280b341941de868e808f3d643478025074e167c1a3801116ca340431882370fce1d9402381a524f60d6ca584047804a167c1d3801116ca3404318800509fa01fc40387ed0dbe191c01a80470b61004601d8005004a167c1d38207079218bc0108e152b8e004415a8059011e286c27e807f20ca351c3f780c713ae042c4e3408f874e571c2cf8e150c5e008410383c9056a0164349808f18a1016601d8b2d00b234041228dd30bbd023e01d859f074e18bc01095c700fe351c04789ef13f22cb402c84ff048a374a047c7ef0ef21fb436f83a7283a4fac3188f3113ae0cd450d4011804a023c34987e700221a4c3f387650b3e0e9c3178b2d00b208dc7ac80d3021e150452a8a9f2b16298a087c9b9135201344d540d39a0218c48b9408f804a167c1d38005011e34043188f5922e6485a068cb0527462d82012c075000a009434580d307a6034427e83bb021d034603a811d0d16001403a814920ca1f943ad87e71ff2034c1e9802505fa045403f856b047a054c19a815f02da2bb47858c6f290e12fc068415f866a19c49d192970402482436e8c8520dd052603a80d31521050629f8976823b2adc5b08f8f14a904560028075004a25341dd84fd0d16034c1e9810f85fa220203ac025000a319403a8b1f004a00146328075157e00940028c6500ea043c3f78779022a51fc1498a44822b00940028c6515b201d66d5810f0fde24c40858952804b001403d803b004a319408787e71ff201d4193897f0a7e25cc03f86c9221d01d696a8075252e276a087d1ff1eed002e01d8c15038e002a06dd2df009a2c6a03acaff252e2d6a01fc62b030200fa029c05300e903462518f1880af567c002405380ae25bc02988371bed030e717800480eb254403a807a815f127c056c061052a4b22045c1fd023901d64cb807511fe014c6fb862d00fe025c28c812480eb25bc02bc53f12f5014e029805700ea022c5998e1b0fce3fe403a8ad727ae29c2045c99700a6022c02b90650fce1fb43a486df015a29640a681f9157502b614a900500a5022e03a801280af23fc03a801300a603d43f686df0fce1d240458057074e07cc0a6405780a601d402b808b80ea004c029808b15ad015e00980f50fda1b7c3f38749029a07cc02b40758076014c03a85af1bee1fdc31681d6810b40242cf862b015e3f3c0a4921a810702bc04282411f9d01d66fb81a500ea2e9c0a38b6b154a014c4cb86710d1e1f9c7fc93d7161901d65868053132e2394552404da0ca1f9c3b29293009a562a029c053184501562cf862b22be02bc1d28441003e034410340539bee014c63c8aa70c5e265c465859f00aa48049bc83cb03e6268425a8075051e18cc32387d50fae3fe439d82350d8602f45d4905b161d01560298c790b3e37dc553862f132e232c04185cf00c607cc02a8ba901b602b45ec86cb012602f45b689c9161d02f619282af06a60c64a938243027a02f2056cdf700aa2ea4192805318f2001455391ef028e31d45b68b0f094e0a3c76993d680ab014c63c80830c5e167c2e781f3000a37dc5538055064e47bc63a84a7161e0a3c769905a80ab014c63c862f0b3e020c2e781f3154e01544cb4083807637dc0298c79154e18bc4cb8083175201fc60a8b0f03f2015602a8b0e8107014c63c8df701b6232c1e483d1022a0cac4cb805318f22a9ca78862f051e01fc3648bd9169e45ac11b815e80eb12b46444053821e014a02ad4f317b1014e01d805317521fec3ea89971bee2a9c58781ff00aa416c3ab862d0f7a057c2d98645283a19345ec86bd0ada305463a4055954e08dc3288b0e80a71f544658df7064a036c357805300aa030c03a808308be2a9c0a08b5123220ad44f880ac82830ed411b8257161d030e02a817901b61abc6fb8325119611bc0a092c30186090c05e813d031649fa061c99701b61abc6fb805502f24b0c2378141154e10f42d788cb02be50743238bd9050a062c061883303ce02f433283cd0c1618fc3114141954e10f406d86af132e232c6fb8141048a057ca194141864a05043658f8917b63f820a0c3251fbe070c0a092e3030505e61da8997093e3e5c32287210c6200344d04055932e2a9c0bc8245031218c431989b71342003c02a849f051e192a0c5c325037a4dfa02ac0db0d5e232c6fb8ae7200201541a9832b06962db45ec93d3161d062606d86af119637dc322941d093e2f64573900108d6020c21e843b0696) (ReplayFast.packedGroup 6 0x86c34590992a5e499c14180b7293d006e01080090136021401080090136486c00d84452ab200fc315868b03e603d43f686df0fce1d2484c952f1ea218c40118647016648d401a8295213e28da011c80706ee143c09b81b68037002404d862b0b3e086c010803f003a006c027804b1f7a02dc0118a81069e062c1c493f8804718ac34580090042167c00e8fbd004602dc00d821b293d008601f80210052026403f862b064a031c2cf95c7037240248f581ad027a018c02a8245048642643a28ca3114607142c680771a463862031c1ad100e167c31595c7064a0f2c03180930966263c05e92fd213605aa014c03f00121a2c014860d004a019c14d8205007e0ccc0af83871a89019e004803f00520094345860d040a2bda012d55b044e1d7cac9402180420094014c14702b5008601f832500121a2c315859f004200a43088f512a5e03ac1418c68809b033c0334047a746416c526403f8012063c023803f009a2914a1a8b1a809b00fc03880090b3e2cb44e3403f808e00fc00493cd0fce3fe40c7807500f207e442f804d02ba296a026c18f001207e45578633028e2994a8a804c80f300240c7909f162601e4a1a8a5b028e299203ccb75028e2eca03ac009279a1fb436f87e71ff21d2404d81f3016657dc15f4071808e00240de404780124f343f686df0fce3fe43a48071013607cc059804680e3063c58f8a31018a0afa023c9b914960afc0828a9e807f00249e687e70e921a2c00987ed0dbe026c0f980b316223e1c6284023816e47f48174011851e0a5453a400f852a293a004c03f00fe063c0048011185a011c316868b001e2cdc0bb820505f6048408989eb1ada053c062958501b62b32007c009031e004403a84b3008e003c31685a50d16008c311807105f601e451683592026323c364859480f305c414d4071808e169431680230c463e448bf8011001e1a2c1b08569016e42c47e782fb25fd008e004818f002201d425980470c5a16943188023087e0d1c7ec846f20523db47c8809d005e01c42a2855d0262399c65785e70842082463540718b4a008c1a38009031e004403a862d096610fc237809d008e3e44814863f0d1614ac038905905fa4bfa011c009031e004403a84b3008e1a2c011807106b20a6c5c382fd1dbd01c62d280710d9241442ca81c11e95008e0048011008e003c2d2868b21ea0d8485f90b10046004a026c18f280e2a62023c0090d16004c316814900fd0046004803d0012004415782b100fe18b42d2868b1eda004c21f8177032100fe004803c80230024008803d8d161fdc0094011807e18b42d28689011e03d43f28f7d0fda1b7c004818f0d1601fc0b680470c62004401e9356808f1694920917f2836135407d80ff008e067a01ec03f00fe15ac004818f07f603d43f686df00220d6c0cc844901ea1fb436f818f280e2a8432386450aa20a5c130803c808f4e74009403f80fe03d43f686df0d1200240c7868b0026184c0a3928100f218c4008d433156500260048010804340245c540118042169401f862b00224de4302814b255a01fc02681c301d61a2c84c91eb008e54bc31881c9100e0624088808d05f63cd4209841d113e304c5c4817120821e2c2a28bb51671070e31581490391013603f862b0c0a00fc345804d0292070a026c62b039a48140eb81dd09e2013455c41dd809a2ada0ebcac709e22b220e6c62b002207cc0e68f590d1e1f9c7fc81d709e24e8c59341d7a7462c920e6c62b00223d640f9904283931a2c0e1c29b05ee304a008d1410021059e0fc82bf02ce09620decb112532501a0ddc88500a506e60a281ad864a343c895403d807a12aa0b6c4b313f502ae193816c814705dc03f402d8a4e014a005c037000a071c948800b0f2a028c055802d04ea35a20b7c3b7000905962848036827713bc0024139868e014a099d31f00a5046e2f185ed011d03de09c80370c2500b6362859507f6046c7928def0d3245847dd915709320eb4019801f005a06540b7813a805b0fec08d8f251bde455c03d801f005a00cc1d783ad093245841ef86990a8a13ac36292b101ee04940998f3d032e0b2c2d3863102ca26140d68b8f133e07f41dd8e8c835b080c70a4165865e253c3d2894c82672e0c0d681650ad1046e35083fb0266046c8b091570c061eac92e8b8f00f64b540fe8e7d08163a02099c6950d420fec362811b22c23eec8ab84990c0617bc1d6819702de0ae41e7832b035a15a403d81250a5a04cc01c905282df0c9479b938d291a05f209dc13b040605ba09dc205022604ec0ea8e9308163a320dbcbe3084a00120dac07b268241c20d9c509000a007c8ab811a834701ec284812725a906764478052807700ec7d84197807628820cac03b1079062e01d8f92831300ec7cd418580761b4a0c0c03b1a1105fe01d8c1e82f300ec1b64177807630520b8c03b1031005601d801482db00ec8874165807638720afc03b2a89053601d8dfa829300ec6a341298076380a08ec03b2b45045601d8176821f00ec8b3410b807652a207bc03b2465034e01d91b281a300ec1c140c780761ae2047c03b0cd1020e17d85ac80b30b2c710404983fa2772010c011004a1a2c002804905f6008402c807b011e04a428a86c901061adc31785c7201e3c940c291d71825020e0f98082811f1a2c0128011000a0bec010805900f6)))) (q (q (ReplayFast.packedGroup 6 0x316c3de864b277602342da403180f600fc003894d001600c419a82a7006e349c4bf8109052a02c454d40378062001c3fe894c806300fc003800b129a00c45ad810916ba18cc52a854304a900c6003800b129a04fc52a4029a2723eec7e383ad006200b2005c07b0016001c4a68bfb027e23ea005c007129a0a540058163005206d2005c007129a044c14a800b268200a63b987491ff2059c47d400b807e001c03f80bf0d8a253414a89850a861a1c0d781590ee20494157819711f60a6c6c68a8f01323dd2003c07f007e0594003802907a6022400580370d420814024801d1d1900a601f803700160bcc04880a6800f00fc0b280070052029e01f808900160bcc03d892b11f60cfc4c04007800e029a024c04900f5022604480d7014f00fc03f8165006e002c3508205007235dc089938d1be616ac05340d780fe1504315803f006e002c35082f302f24e149d081772bba035c092400b8112040403f803f01ea002c08980f1006e059407580fb1b3201e42a088e8820300fc07a800b022603c401b898100fe059407580791b3203ee01595ef1b2e02346ce40f592f2002c2a088e081e3022401f80f1007e313c00581e900f503c6627800b022608146b640ed8b1601fa075c00b000e055a071c0cb2319002e0e5800a819f1cdc4cf400b807e038c00580cf07a60c9c363839722fa43141c890190186273c7e340cf807e1b1c1938391072e002c071901917de00fc627803f064e1b1c1cb90c50016038c8be80ce801700fc078803f02e600fc193800b2709038e078803e805300fc3178fc92aba00a442440db81323662028c0512071035e0ec8da88157402c055404ba7da12ea018cfbb1f8e011c018804a81a303447a6809b1ead011e414808d008d034604680991e8d033e1fb80c2815702ac79540c180d2549a05ed00b2b0e3c2c0468f0e81674ba417c85ef04e641ac8d495d90185029e747809b1d1902860428ee0813b00fc10280370536347c732820914de0114739825d1a750226003807e810708dc2d2813880fb085c162407181fe01da033c08d01323c5a004c0091b2d0196785809b1e19012e0cd9572808f38c47b3851d1ec100a68048028808301a4029403d9c16024c704401d80ca303a004c09b1b31001e00e8007001257dc01e80370b160704275928d051e010408c80d107023b94774808d0132011c77092c11dc5010635b862b000e00f401b81d5040a553c96a803d07a601940d54009800e00f43648041064657dc147954f009618ac004404b807a4b540ea820507a6012c03380651cf9019e01b86a106e639e2025c03707221a840328e8c8083001c03395c3008200f4af38037218a42c4911807100fa313c025407d800e0dfc8f784fa80e300f40ea820500e21a840d88e8880e306c473d4067800e010401e86c905e6431402588a925aa07541028e3700f604948c681631ac9012e82f83f71f4203cc7964041800e00f401b84eb251a0104179954d1fea2fc41c6834f2bee011e147807b03f213ec8db8d6921a2019a020c007007a00dc27595e70d92570c020838d065657dc00b828f1a9a01ec77488a903b5010600395c3007a579c01b83630ad61a84023904f00f657dc14788dd1ca23804060804102c245a429f93e8808f57dc14781b11dd900760b2803d000f040c02386c9038e0c9c74b859501b2435c0bb800708ce0224ac8801d007e059417986a122fa3a8c73340478206071c193817d1d2e1b2402580a70152035c8738397008e0bcc0504047864e071c36481031d2e012c06b839705f6040c0e3832702fa1b2474b804b01ae439c1cb807d0152069c948814705a20b246f3818505ae011a025c10300e200fc19381c71d2e1b2400381650166071c94888c31d2e1b241b982f30d421a640bb804b1cce1d7c08e827f02fe198c0cb85f680970814025862f011101c608180b3038e0c9c0be81a725221b243ca8393218a0a74139827702ee020c350869902ca169c16b9161008e01c404e80bd018f16f410240bd8d4215f405e80391bc616ec0d940bd9d260264747409d82063a5c04e86288107071c364832707260a74081817d034e431413b82731d2e02743ca91271bb20b5c03880830cba18a2041c103064e05f40d38393218a0b5c038809d01060bc43328628816700dc01f4007872e031c06b80068157026479940a38a2228bc352400587c2001204dc4010009026620280048127101c002408d8816001202ec05d0009017e02f8004810b10340024081881e001203cc3e3000901de28b84d480a714ac0294075887e014a038c52300a501a60a2805280cf312c00240658b5e21ba031c1ff068218c4ad482371ede0434847874a80b7395c3508e5c80ab0404002404f83a20012023c14300a5002600480ec807f0024032403d80124492014c62f0792038a011c52900a50086157808e8037040c299813280270a5459d4009807e1a2c0048013007a18b40514009807e0694345801b00124f343f686df0fce3fe43a4809b03e6494401082f7000602cc0238a47042e28ca00dc01b007a18b400d803f0d16028c009401b804200fc00495c70c56167c04d821b2436006c1ca843b23d6008c19380ab20ea016c040909b020e499c05b8f7f098e4fe2011c009003600fc2cf862b0d16008c07592fd00d21842011c009013647ac00d862b0b3e) (ReplayFast.packedGroup 6 0x2e3c06f80091b2e451c0468090804700140c881d50006579cae192d500f61ff40e640058046001c0cd800507ee073c05e4005800e000c00295c31a9a008c0cd80f31e1a085c0a84005800e000c08980231b2a06cc0f48d630336073c1fb8d991ab2036c04880c900f6440c2be8da109ca03c44c6892d014a00145a54023800e000c089819b0046368c07d80070006008c089819b1ab2366400480db012215f42c5908d1b42358c69884e5090a01ec88180f1125a027c0524023abce570c19a801f839a01ea001c00703360644001801f0046028c01281491825008e04b8007033606442e0815f07a5007e00180070336064400f8091018600ac01180331f8e0fdc08480a30bde2e3c0a493108067001c0cd80c30176126c0d080070122066c046940c80470c940c88595026605f424c81a705ad007e0018325012e001c0a9819b0afa162c0a4801f0046019401991530f8e2b7a019c1cf000e162c19280970336060c06c8174803f451c00f938d21e2060a011c32b000e066c02a80231dc63ca4043804d01e215440ad402381363b8478e84850099000e0a980030046070c0b5800703363c2c04d8f0d1e26451c0c7803a8047001c2c5857d02d6066c2b5956f0046070c7028f111b2a3c34729805f01ca139407487ce800705ac003819b0122000c01980df007a04240e180b2807b001c0cd900b02d6001c0cd809903863c32019c0070336064405180aa80070244003819b0322019c00180a307ee458401980bb0b2a06846094003800e066c048806702d606440c7803b032a0fd48ab80bb0bde16540d0800303864112015c007033606449c6802300ce0fd47e38189014617bc05d80a902ce178405f93108047001c8a9819b032237cc053815503aa089c6a24007804600ac03f819f028e081420c81d70292010c0038169008a4c4402581230ebe137c07f402380fe00ac021958702e205240119561007a05a403c806109c6079a03cc02b0292010cac381e31dc5008e0a48043004601840f38079002101860498ee6804700ac0a480432b0e008c0f38ee2804700ac02195871e523c9c0c8813f0cbe05c400384e10a9e008c704402b80860244015817100fe067c0a38061009501161028149008a079c7364061832215142c7404b840a0524003804b03ba39b4ac293270379012e0a480071cfe004473681fb152d00ae24f802a800f05240038043831205bc09f4007800e04d402182951dce024c0258ee28087010c0038b21026a051c645829500c202b43b9808b093e0dac643804f835e06e2003c0070087067c03f4007809e001c30788c52622171401a80a0800f001c1409283009e54bc3074007800e05c411440079826231400390b50122013c0404007918a304c001821700860224003804b009f051c027404b83e20284246911c800f001c0c581d7027e1abc32180910832158c02540898006010c2eb9308809f08140628088805700ac0274169918a39347414023a45a008a091d2831c1e05a4140818b03d6048c357813e8067089c11480331815012e24683dd009507ce0c88592805707cc04c802b01023c9a0f9c081011a3c6a07fcf2d0d763c3207ec0ff01fa023a0f8c081012105c60eb807e82df064403f411782de021404d811682df3bbc0498ef280a34e340aa8050821705e4065816f02e102fe08590748027078c01c8e74800f001c00940b3800e02ca01fc0bf007d068e0d1803e801f001c0074011800e004204bc097007d042601f8007021107b6003876083d3001c8c241e7800e29ba0f2c00721f9045e08b803e806b001c01a4127824e00fa0f1c007232d07860038b7083bb001c5c341d3800e074a0edcc7b007d07667fa803e83af444c01f41d5915200fa0e8cb43007d073e0038c6e839b001c83841cb800e3bfa0e4d1b7007d071e0038ffd007d070e00382128383001cafd41bd800e2ab20dcd55f007d06d6aa3803e8367001ca4341b1a77600fa0d5d3c7007d069665a803e8343001c7d3419f8d5600fa0cdc509007d0666351803e832f1a7401f41918d8a00fa0c7c695007d062e343803e83131a1401f4185800e27d20bfc00716f905e6003894c82ef001c4f64173800e2f1a0b8c007178905b600389ac82d7001c1ac4167800e0a820b2c007039d058e003894a82c3001c4a9415d800e23620adc00712b10566003895482af180c01f414f8c0e00fa0a5c007149d0526003829a828f182401f41458d4200fa0a1c6a5007d04fe353803e827b001c5394139800e23d209bc00714d504d60038be482631a7c01f4121800e297a08fc0071709025604a803e823b001c01f811d023e182414d8d8f040a35c400382951559047e01f8007023a024403f8b712a8d047601f8dc3026a04740498db4823b0474805803f1b8617bc6bf8603023a0e8c9da9360823b00fc6e18135010a36b208cc03f000e047a08ac007015a2532088c00705e9041e01b8a14820300dc46f40f5855e549c299806881e3001c4a740eb807e1b1469940d7806e2712058c4690229029ea5c8df3007e1a542db810a8123001c8cb91e080b7081473c4055807e13ac02a86a100b6026c72a4089800e00d40d04049800e00fc14d8ee10d423bca01bc07f0063002c0188b05007e001c5b0803718b2042462d833f153d00de003803f129a0a54153909703fa018499d87570faa)) (q (ReplayFast.packedGroup 6 0x5e2002c005003e001446880050a820032002c005121201ec00281f900f600d40a48001130a00640ad4005803a18cc0108005052a039c195832f01ea0492002c021002e0014146800e800b05bc002802100f6005c00e863301ce008c0fc94eb188a004a011c021000200740a4801900f50016010801d000200140ee814900f600e400c402180420cac31981e30fb249aa010c017003a18cc03d802100020524011814b004a0a3c0ef84dd09b201242e281c880470074319807b0272078c0fc86470a661f540ce8ff9007500860028160802f18cc002807b054e085ca558017067e04f200bc07b067e05bc03d80170c660a9c10b94ab058200740e08c450a7e04da00ec63300f605e400e82a7066a01f200ec02102f200740148a6300020024011402982de057a010d11b02f10076002807b12da00740bc863300f607e452a829501ce0cac1978535033a298a00ec1790c6619e49bd801d15322d6c5ce828d055e00ac073401d82f2000400e8295001205e4319867926f6002c066807f0a6a0afc80d8021020606bc0998a62800b00140bc80290c6601ec0c99392805714d40dd4029930a001603d8029000a4d7c0b7918f024a057c0a0400582de01ec319802b005a057c9c987b90faa507c002402d8c6619e403d81fd024a00ec9bd8757277204e2015c0470053384c03d40278c1e0002011c07f00430a3433c8633244202d43e981af03e63df4905401d828e000200cc00900160afc26c84dd1cee4344779400b80fe00243ab8ff90dbe1dcc325836b093e013a001c53f02e50006000800300fe002c03d890905260064499806d130a0644a4d81250a8214fc4768c4512ed00664c2803f0031002e0178001000601fc0f1814900da01ec5608e79024a47ac80490751b26011c04b81ad018e01a403881aa800705e4000853f02c614cc005400180fe000c000807b0322008400e8985133e26440af84c9024a242415480cf03fe268c0868533010500860c8817902c2057c09282a902723f040ac81b1019600aa00ec07b0002000c0c8801d02be1c0c092401d92060a4c0a4803900b5000e001800502f1000e14a807f000606d41e9801d02923bda000c1010a8213ec080807b02ba23b4473807f0a7a238401188d5066a00049e981a30042049a011c07b031606d400f8126804312cc07540198a663dac315800b0b3e4842009c53f14a5002e03a8f6a800707840014009828a000a003c00300160024003814f02ae05141e981b70bde004c00c8021046205240408ef08043020475e40198006004c0038145029e00240ab800b07a606dc2f78ebf029208c47794013800e055c0a7800b0039003601b89b28017001c0a781570016037c004814903c600e400980810391002e0018007028a053c00481b70bce3eec00640098006001c0ab814f0016051406e80ef01ee0f4c08b80190eda122c7d580090062008467f807b1c56049429980408043055c0ee4019852a042a00ac0d7022a041a005c003000e49940a7849f02ae05140d7800b002a081400c80851ced0056001800702ae002c102814f24ca0054246849f035e006489c8e6e8033436c0de400b802a00c40018007029e065c0a2811901963eac2f38035091a17bc00c956f03ce04ec00540199f76061c01640158006001c0a79265028a00540f18116802b000c003814f03a612bc00481bf022203740ab8197028a06a401384631eca06340958a0504420272005c54f1e9d002600180070222127c0ab807b0016150447380ad02b9001e00a80ed00fe00540c481b500123eec2c081c7005216940038043004603f400c82af0042034c0a680770082072a00cc5a5031203f4aa185a5037e07140198f4b1f2218a2003c3d323d24abc0034009800606240da81c7002a00a409880590012043c1e98019008a06fc0e2803c808b06240da800900a20114023c01f2bed011608e80991b75010e0378073004500f67a5815f250100a603f8029031206d40df81c52b8e3d2c0ed403b80d601ea014c015031205940f281cb038e06d42c0802902f60024a1f8e14806706242d28afa802b062400a4031852a05e2013c0d50162009a017c111000500960fc814a803f01fc0018025051a01ec0fc801f02260444017803f040a05246b5400b8016237a017c56b00f6007c012805d005e1504018402f83f20afc7fc87730eae1b7c3a6828d00ae0382012c1790a82057200fc01f004a353403d828d09f61124af38a8f24410096001928d03c20444012807b005e4b54031862d09f500be0ab8e14804b08148f5862b02ae06947b58bf5025205ec1e0801582de0662004c003036e05140684007892602e4054862d1c31001629f816280070014001807f000e066c0c8818b03aa167c00483f7030202e4157801500490026001807f03b200242e085c50b3e06440ea814904364c42004c07f00060764003819b09d605240f18009009100ae0af81ff03dd00160a48004804b000c05d81ed03a1008e02380528007000ca1c812f025a02dc01780f90046009408d822a804b000c097812d0046001c001943901f2063c04790b10b724c42011c16f000604bc0968143031202dc017822b2162304a004c09b1dc50016102803903c639b2001c07f000e15ac0c8819b0006044c00281d50146008c03d8b59001235b40fe8161131625fc000899e8013) (q (ReplayFast.packedGroup 3 0x464bf800f8002002403d8027000e000c03f80af0371003600688e7001a1504083400d804e05bc03f80010012000c03d80070b2e127c00a81fd019656f2001c00102c205e4002807b03fa000c065814f0292081400884d70391000e0b7807b02c207f4000800302f200148c685b50f7e1d64006814f023e057c9b88184801b05bc013800702c201ec0fe85b50f7e1d643a7918d000611240bc8149040a0afc082800d0242057c0b6400d800205e41478259039238d49779168800705840bc8003019601ec00781fd01c6001c006817f0a8205dc2da87bf0eb2006c15f400f804e000e0008179000a053c001400d8a7e) (ReplayFast.packedGroup 2 0x809500090006001800102ae0016002807b02b20a544c08001029224140fc80188007003c013800100120044003800d000601fc299853f0372127c009807b00060a54a28800b0c960cac82e82bd057e2a3c15280c12b1d004e000800900fe06e424f8533020604cc14a864b0fba1de40929083133d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33250 : (runProg 6 (evenMask 217) (s33250,get4 s33250 0) p33250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h86 h90 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R Z5001 u127 127),Z884,Z884⟩,⟨(R u4 Z1822 4),(R Z5674 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z7246 u52 52),Z2665,Z2665⟩⟩,⟨⟨Z288,Z4350,Z288,Z288⟩,⟨(R u71 Z1174 71),(R Z5252 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),(R Z5837 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7526 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R (R (R Z4777 u12 12) u76 76) u86 86),Z436,Z436⟩,⟨Z1447,(R (R Z5377 u90 90) u106 106),Z1447,Z1447⟩,⟨(R Z2264 u12 12),Z6887,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,Z7723,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4863 u12 12) u76 76) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1644,Z5514,Z1644,Z1644⟩,⟨Z2487,Z7103,Z2487,Z2487⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4002 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5030,Z961,Z961⟩,⟨Z1858,(R Z5712 u106 106),Z1858,Z1858⟩,⟨(R (R u117 Z2766 117) u125 125),Z7303,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4463,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5279 u86 86) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2036 56),Z6138,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3117,Z7581,Z3117,Z3117⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R Z4797 u12 12) u76 76) u90 90),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1499 u125 125),(R (R Z5411 u90 90) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,⟨Z3446,(R Z7747 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4896 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),(R Z5549 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R Z7134 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4067,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1062 117),(R (R Z5200 u86 86) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),(R (R Z5759 u106 106) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7413 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4590 u107 107),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1341,(R Z5325 u90 90),Z1341,Z1341⟩,⟨(R Z2080 u120 120),Z6358,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7609,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z631,(R (R Z4820 u12 12) u76 76),Z631,Z631⟩,⟨Z1574,(R Z5445 u107 107),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6959,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3519,(R Z7796 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z794,(R Z4940 u90 90),Z794,Z794⟩,⟨Z1735,(R Z5598 u106 106),Z1735,Z1735⟩,⟨Z2598,Z7163,Z2598,Z2598⟩,Z3784⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z4223 u86 86),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u7 Z1137 7),(R Z5223 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,(R Z5791 u107 107),Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1385,(R (R Z5353 u90 90) u106 106),Z1385,Z1385⟩,⟨Z2196,Z6506,Z2196,Z2196⟩,⟨Z3339,(R Z7689 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z663,(R (R Z4841 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1605 u127 127),(R (R Z5472 u106 106) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2449 u107 107),Z7064,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3579,(R Z7835 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),Z4968,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R Z5637 u127 127),Z1768,Z1768⟩,⟨Z2642,Z7211,Z2642,Z2642⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3975 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5007,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,Z5681,Z1829,Z1829⟩,⟨Z2706,(R Z7250 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R Z296 u86 86),(R Z4384 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u20 Z1187 20),(R Z5260 u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1997 7),(R Z5852 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7537 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R (R Z4783 u12 12) u76 76) u86 86) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2285,(R Z6891 u28 28),Z2285,Z2285⟩,⟨Z3413,(R Z7730 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,(R Z5522 u106 106),Z1651,Z1651⟩,⟨Z2497,Z7112,Z2497,Z2497⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4010 u12 12) u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z5036,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u68 68),(R (R Z5724 u107 107) u127 127),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7343 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4479 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R Z5291 u86 86) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2049 56),Z6154,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3121,(R Z7589 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4801 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5424,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6924,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3470,(R Z7751 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4922 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5564,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z7143 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4190 u86 86) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5206 u86 86) u90 90),Z1077,Z1077⟩,⟨Z1924,(R Z5763 u106 106),Z1924,Z1924⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7419,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4643,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1368,(R (R Z5331 u90 90) u107 107),Z1368,Z1368⟩,⟨(R u57 Z2086 57),Z6374,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),Z7623,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z644,(R (R Z4826 u12 12) u76 76),Z644,Z644⟩,⟨Z1580,(R Z5453 u127 127),Z1580,Z1580⟩,⟨Z2404,(R Z6982 u28 28),Z2404,Z2404⟩,⟨Z3528,(R Z7806 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z804,(R Z4945 u90 90),Z804,Z804⟩,⟨Z1744,(R (R Z5608 u106 106) u107 107),Z1744,Z1744⟩,⟨Z2607,(R Z7170 u52 52),Z2607,Z2607⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4248 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5235 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,(R Z5800 u107 107),Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),Z7508,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4746 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1389,(R Z5361 u90 90),Z1389,Z1389⟩,⟨Z2212,(R Z6526 u52 52),Z2212,Z2212⟩,⟨Z3353,(R (R Z7695 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z679,(R (R Z4847 u12 12) u76 76),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7082,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3596,Z7850,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),(R Z4978 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u3 3),(R Z5654 u107 107),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2646,Z7220,Z2646,Z2646⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z918 20),(R Z5013 u106 106),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1845,Z5691,Z1845,Z1845⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7270 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4427,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,(R (R Z5267 u86 86) u127 127),Z1196,Z1196⟩,⟨(R u71 Z2013 71),Z6058,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7557,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1484,(R (R Z5396 u90 90) u127 127),Z1484,Z1484⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6895,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3424,(R Z7738 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R Z5532 u106 106),Z1655,Z1655⟩,⟨(R Z2502 u110 110),Z7124,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4018 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z5046 u127 127),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1873,Z5732,Z1873,Z1873⟩,⟨Z2825,(R Z7390 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),Z4531,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5301 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z6190,Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z7593 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4807 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1558,(R Z5433 u106 106),Z1558,Z1558⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6936 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3500,(R Z7759 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z773,(R Z4926 u86 86),Z773,Z773⟩,⟨(R u65 Z1703 65),(R Z5571 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7149,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4203 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5210 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1935 46),(R Z5769 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2946 57),(R Z7442 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4734 u12 12) u76 76) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1374,(R Z5340 u90 90),Z1374,Z1374⟩,⟨(R u121 Z2126 121),Z6398,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7630 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z651,(R (R Z4830 u12 12) u76 76),Z651,Z651⟩,⟨Z1585,Z5458,Z1585,Z1585⟩,⟨Z2418,Z7010,Z2418,Z2418⟩,⟨Z3563,(R Z7813 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z808,Z4954,Z808,Z808⟩,⟨Z1757,(R Z5612 u106 106),Z1757,Z1757⟩,⟨Z2612,Z7191,Z2612,Z2612⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5239 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1975 u110 110),Z5817,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3019 57),Z7515,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z5366 u90 90),Z1393,Z1393⟩,⟨Z2245,(R Z6554 u28 28),Z2245,Z2245⟩,⟨Z3373,Z7707,Z3373,Z3373⟩⟩,⟨⟨Z686,(R (R Z4852 u12 12) u76 76),Z686,Z686⟩,⟨Z1635,Z5492,Z1635,Z1635⟩,⟨Z2461,Z7090,Z2461,Z2461⟩,Z3614⟩,⟨⟨Z859,Z4983,Z859,Z859⟩,⟨(R Z1813 u107 107),Z5661,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2651,(R Z7225 u52 52),Z2651,Z2651⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3994 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u3 3),(R Z5019 u106 106),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1850,(R Z5707 u127 127),Z1850,Z1850⟩,⟨(R u117 Z2755 117),(R Z7292 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4435 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5271 u86 86) u106 106),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u71 Z2021 71),Z6114,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,(R Z7564 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1495 u125 125),(R (R Z5402 u90 90) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u46 Z2299 46),(R Z6899 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3430,(R Z7743 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4887 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5543 u106 106),Z1659,Z1659⟩,⟨Z2507,(R Z7130 u28 28),Z2507,Z2507⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4042 u12 12) u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1025,(R (R Z5196 u86 86) u90 90),Z1025,Z1025⟩,⟨Z1899,(R Z5742 u127 127),Z1899,Z1899⟩,⟨(R u56 Z2834 56),Z7403,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4563 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u90 90),(R (R Z5318 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2074,Z6306,Z2074,Z2074⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7603 u52 52),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z621,(R (R Z4815 u12 12) u76 76),Z621,Z621⟩,⟨Z1563,Z5441,Z1563,Z1563⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6947,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3509,(R (R Z7766 u28 28) u52 52),Z3509,Z3509⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4936 u86 86) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1724,(R Z5589 u107 107),Z1724,Z1724⟩,⟨Z2590,Z7155,Z2590,Z2590⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4211 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5214 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1951,(R (R Z5778 u106 106) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4738 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R Z5346 u90 90),Z1378,Z1378⟩,⟨(R u46 Z2149 46),Z6450,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3326,(R (R Z7650 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1601 u127 127),(R Z5466 u106 106),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2425,(R Z7043 u28 28),Z2425,Z2425⟩,⟨Z3570,(R Z7828 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),Z5630,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2634 u52 52),Z7204,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3829⟩⟩,⟨⟨⟨Z269,(R Z4307 u90 90),Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R Z5246 u86 86) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5826,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7520 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4773 u12 12) u76 76) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2253,(R Z6694 u52 52),Z2253,Z2253⟩,⟨Z3380,Z7713,Z3380,Z3380⟩⟩,⟨⟨Z695,(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),Z695,Z695⟩,⟨Z1640,Z5501,Z1640,Z1640⟩,⟨(R u46 Z2469 46),Z7096,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3619⟩,⟨⟨(R u20 Z875 20),(R Z4990 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1817 u107 107),(R Z5666 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,Z7241,Z2661,Z2661⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5002 u106 106),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1823,(R Z5675 u107 107),Z1823,Z1823⟩,⟨Z2694,Z7247,Z2694,Z2694⟩⟩,⟨⟨Z291,Z4364,Z291,Z291⟩,⟨(R u71 Z1175 71),(R Z5256 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z7527 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R (R (R Z4778 u12 12) u76 76) u86 86),Z440,Z440⟩,⟨Z1461,(R (R Z5380 u90 90) u106 106),Z1461,Z1461⟩,⟨(R Z2266 u12 12),Z6888,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3388,Z7727,Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4866 u12 12) u76 76) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,Z5515,Z1646,Z1646⟩,⟨Z2488,Z7104,Z2488,Z2488⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4003 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5031,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1861,(R Z5715 u106 106),Z1861,Z1861⟩,⟨(R (R u117 Z2767 117) u125 125),Z7312,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4466 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5285 u86 86),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2042 56),Z6142,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3118,Z7584,Z3118,Z3118⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u126 Z1530 126),Z5419,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,⟨Z3447,(R Z7748 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R (R Z5550 u106 106) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1064 117),(R (R Z5201 u86 86) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2888 56),Z7415,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R Z5326 u90 90) u127 127),Z1358,Z1358⟩,⟨(R Z2081 u120 120),(R Z6362 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7613,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4821 u12 12) u76 76),Z632,Z632⟩,⟨Z1577,Z5446,Z1577,Z1577⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6961 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3522,Z7798,Z3522,Z3522⟩⟩,⟨⟨Z798,(R Z4941 u90 90),Z798,Z798⟩,⟨Z1738,Z5601,Z1738,Z1738⟩,⟨Z2599,(R Z7165 u52 52),Z2599,Z2599⟩,Z3786⟩⟩,⟨⟨⟨Z194,(R Z4230 u86 86),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R Z5225 u86 86) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1962,(R Z5794 u107 107),Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z7494,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R (R Z4743 u12 12) u76 76),Z387,Z387⟩,⟨Z1386,(R (R Z5354 u90 90) u107 107),Z1386,Z1386⟩,⟨Z2198,Z6514,Z2198,Z2198⟩,⟨Z3341,(R Z7690 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4842 u12 12) u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1606,(R Z5475 u107 107),Z1606,Z1606⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7072 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3589,Z7843,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R Z4969 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5642 u127 127),Z1773,Z1773⟩,⟨Z2643,Z7216,Z2643,Z2643⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3976 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5010,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u4 Z1831 4),Z5682,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u120 120),(R Z7253 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z297 u86 86),Z4399,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5261 u86 86),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u71 Z2007 71),(R Z5856 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7542,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5390 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6892,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3415,(R Z7733 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R Z5523 u107 107),Z1652,Z1652⟩,⟨Z2498,(R Z7118 u28 28),Z2498,Z2498⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4011 u12 12) u76 76) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5037,Z969,Z969⟩,⟨(R Z1869 u68 68),Z5725,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7355 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4494,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R Z5292 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2052,Z6158,Z2052,Z2052⟩,⟨Z3123,(R Z7590 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4803 u12 12) u76 76) u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),Z6926,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3471,(R (R Z7752 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4923 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7145,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4191 u86 86) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R (R Z5207 u86 86) u90 90) u127 127),Z1079,Z1079⟩,⟨Z1925,(R Z5766 u106 106),Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7421 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4644,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1369,(R Z5333 u90 90),Z1369,Z1369⟩,⟨(R u57 Z2089 57),Z6382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7627,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z646,(R (R Z4827 u12 12) u76 76),Z646,Z646⟩,⟨Z1581,(R Z5454 u106 106),Z1581,Z1581⟩,⟨Z2407,Z6984,Z2407,Z2407⟩,⟨Z3530,Z7808,Z3530,Z3530⟩⟩,⟨⟨(R Z805 u76 76),(R Z4946 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1750,(R Z5609 u106 106),Z1750,Z1750⟩,⟨Z2608,Z7173,Z2608,Z2608⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5236 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1971 u110 110),(R (R Z5806 u107 107) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7510 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4749 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1390,(R (R Z5362 u90 90) u127 127),Z1390,Z1390⟩,⟨Z2242,Z6530,Z2242,Z2242⟩,⟨Z3355,(R Z7696 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z680,(R (R (R Z4848 u12 12) u76 76) u127 127),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z7084,Z2454,Z2454⟩,⟨Z3606,(R Z7851 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z853 65),Z4979,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u3 3),Z5655,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2647,Z7222,Z2647,Z2647⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3987 u12 12) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z919 20),(R Z5014 u106 106),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1846,(R Z5692 u127 127),Z1846,Z1846⟩,⟨(R (R Z2718 u84 84) u120 120),Z7277,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4430 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5268 u86 86) u106 106) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2016 71),Z6074,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7559 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1485,(R Z5397 u90 90),Z1485,Z1485⟩,⟨(R (R Z2293 u76 76) u107 107),Z6896,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3425,(R (R Z7739 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4876 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,Z5535,Z1656,Z1656⟩,⟨(R Z2503 u110 110),(R Z7126 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4022 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z5193 u86 86) u90 90),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1893,Z5733,Z1893,Z1893⟩,⟨(R u56 Z2830 56),Z7398,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4547,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R Z5302 u86 86) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,(R Z6194 u28 28),Z2067,Z2067⟩,⟨(R u126 Z3204 126),(R Z7594 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,(R (R (R Z4812 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨Z1559,Z5435,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6938,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3501,(R (R Z7761 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4927 u86 86) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z5572,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7150 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4204 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1099 u54 54),(R Z5211 u86 86),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1937,(R Z5772 u106 106),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7444 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R (R Z5342 u90 90) u106 106),Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z6406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,(R Z7632 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z652,(R (R Z4832 u12 12) u76 76),Z652,Z652⟩,⟨Z1590,Z5462,Z1590,Z1590⟩,⟨Z2420,Z7022,Z2420,Z2420⟩,⟨Z3564,(R Z7815 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R Z809 u76 76),Z4955,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1759 u106 106),(R Z5615 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,Z7193,Z2613,Z2613⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5241 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1976 u110 110),Z5818,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3020 57),Z7516,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4770 u12 12) u76 76) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,(R Z5367 u90 90),Z1427,Z1427⟩,⟨Z2247,(R (R Z6562 u28 28) u52 52),Z2247,Z2247⟩,⟨Z3375,Z7708,Z3375,Z3375⟩⟩,⟨⟨Z689,(R (R Z4853 u12 12) u76 76),Z689,Z689⟩,⟨Z1637,(R Z5493 u127 127),Z1637,Z1637⟩,⟨Z2463,Z7091,Z2463,Z2463⟩,Z3615⟩,⟨⟨Z864,Z4984,Z864,Z864⟩,⟨Z1814,(R (R Z5663 u106 106) u107 107),Z1814,Z1814⟩,⟨Z2656,Z7227,Z2656,Z2656⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3995 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R (R Z5020 u106 106) u127 127),Z954,Z954⟩,⟨Z1852,(R Z5709 u106 106),Z1852,Z1852⟩,⟨(R u117 Z2758 117),(R Z7297 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4446,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5272 u86 86) u106 106),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u71 Z2022 71),Z6126,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3114,(R Z7566 u52 52),Z3114,Z3114⟩⟩,⟨⟨Z506,(R (R (R Z4792 u12 12) u76 76) u90 90),Z506,Z506⟩,⟨(R Z1496 u125 125),(R Z5403 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2304 46),Z6900,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3441,(R Z7744 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5544 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z7131 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4044 u12 12) u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1044,(R (R Z5197 u86 86) u90 90),Z1044,Z1044⟩,⟨(R u117 Z1900 117),(R (R Z5753 u106 106) u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2851 u53 53),Z7405,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4567 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5319 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R Z6310 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3231,Z7605,Z3231,Z3231⟩⟩,⟨⟨Z625,(R (R (R Z4816 u12 12) u76 76) u106 106),Z625,Z625⟩,⟨Z1564,(R Z5442 u127 127),Z1564,Z1564⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6948,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3510,Z7773,Z3510,Z3510⟩⟩,⟨⟨(R Z784 u12 12),(R Z4937 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1726,Z5592,Z1726,Z1726⟩,⟨Z2592,(R Z7156 u52 52),Z2592,Z2592⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4215 u86 86) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5216 u86 86),Z1129,Z1129⟩,⟨Z1953,(R (R Z5782 u106 106) u127 127),Z1953,Z1953⟩,⟨(R u121 Z2953 121),(R Z7466 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4739 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1379,(R Z5350 u90 90),Z1379,Z1379⟩,⟨Z2151,(R Z6494 u28 28),Z2151,Z2151⟩,⟨Z3328,Z7661,Z3328,Z3328⟩⟩,⟨⟨Z657,(R (R Z4838 u12 12) u76 76),Z657,Z657⟩,⟨(R Z1602 u127 127),(R Z5467 u106 106),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2429,Z7045,Z2429,Z2429⟩,⟨Z3572,Z7829,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),Z5632,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2635 u52 52),(R Z7205 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨Z270,(R (R Z4311 u90 90) u127 127),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5248 u86 86) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z5827 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R Z7522 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4774 u12 12) u76 76) u86 86) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5374 u90 90) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,⟨Z3382,Z7714,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4860 u12 12) u76 76) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1641,(R Z5508 u127 127),Z1641,Z1641⟩,⟨Z2472,(R Z7097 u28 28),Z2472,Z2472⟩,Z3620⟩,⟨⟨(R u20 Z877 20),(R Z4992 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1818,(R Z5670 u106 106),Z1818,Z1818⟩,⟨Z2662,Z7243,Z2662,Z2662⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3895 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z5005,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u4 Z1825 4),(R Z5678 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R Z7248 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R Z294 u86 86),(R Z4366 u127 127),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1182,(R (R Z5257 u86 86) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z5842 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R (R Z7529 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R (R (R Z4779 u12 12) u76 76) u86 86),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2267 u12 12),Z6889,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3390,(R Z7728 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R (R (R Z4867 u12 12) u76 76) u106 106) u127 127),Z705,Z705⟩,⟨Z1649,Z5516,Z1649,Z1649⟩,⟨Z2489,(R Z7105 u52 52),Z2489,Z2489⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4006 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z5034,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u68 68),(R (R Z5716 u106 106) u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7316,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4471,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5286 u86 86),Z1235,Z1235⟩,⟨(R u56 Z2044 56),Z6146,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3119,(R Z7586 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4799 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u126 Z1536 126),(R Z5421 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,Z6920,Z2339,Z2339⟩,⟨Z3449,(R Z7749 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7136 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4071,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),(R (R Z5202 u86 86) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z5761 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7416,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4618 u107 107) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z5329 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2082 u120 120),Z6366,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),Z7614,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R (R Z4824 u12 12) u76 76),Z635,Z635⟩,⟨Z1578,Z5448,Z1578,Z1578⟩,⟨Z2401,(R Z6969 u52 52),Z2401,Z2401⟩,⟨Z3524,Z7799,Z3524,Z3524⟩⟩,⟨⟨Z799,(R (R Z4942 u90 90) u106 106),Z799,Z799⟩,⟨Z1739,Z5602,Z1739,Z1739⟩,⟨Z2602,Z7167,Z2602,Z2602⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4231 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5229 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R Z5796 u107 107),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z7497,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4744 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R Z5355 u90 90),Z1387,Z1387⟩,⟨Z2207,Z6518,Z2207,Z2207⟩,⟨Z3351,(R Z7692 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4843 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1614,(R Z5479 u107 107),Z1614,Z1614⟩,⟨(R Z2451 u127 127),Z7074,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3591,(R Z7844 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),Z4971,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u3 3),(R Z5646 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2644,(R Z7217 u28 28),Z2644,Z2644⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3982 u12 12) u76 76) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5011 u127 127),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u4 Z1833 4),Z5685,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7255 u28 28) u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u86 86),Z4415,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u20 Z1193 20),(R Z5262 u86 86),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2010 71),(R Z5868 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7544 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1475,(R Z5391 u90 90),Z1475,Z1475⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6893,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3420,(R Z7734 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,Z5524,Z1653,Z1653⟩,⟨Z2499,Z7121,Z2499,Z2499⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4012 u12 12) u76 76) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z5040,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1870 u68 68),Z5726,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7360 u28 28) u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4510 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5297 u86 86) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2057,(R Z6162 u52 52),Z2057,Z2057⟩,⟨(R u126 Z3200 126),(R Z7591 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4804 u12 12) u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1554,Z5429,Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),Z6928,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,(R Z7753 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R Z4924 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z5567,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7147,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4195 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5208 u86 86),Z1082,Z1082⟩,⟨Z1928,(R (R Z5767 u106 106) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7436,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4687,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1372,(R Z5334 u90 90),Z1372,Z1372⟩,⟨(R u57 Z2095 57),Z6386,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z7628 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z647,(R (R (R Z4828 u12 12) u76 76) u106 106),Z647,Z647⟩,⟨Z1582,(R Z5455 u107 107),Z1582,Z1582⟩,⟨Z2408,(R Z6990 u52 52),Z2408,Z2408⟩,⟨Z3531,(R Z7810 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R Z806 u76 76),(R Z4947 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1751,(R Z5610 u106 106),Z1751,Z1751⟩,⟨Z2610,Z7179,Z2610,Z2610⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5237 u86 86) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1972 u110 110),(R (R Z5810 u107 107) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R (R Z5363 u90 90) u106 106),Z1391,Z1391⟩,⟨Z2243,(R Z6542 u28 28),Z2243,Z2243⟩,⟨Z3359,(R Z7703 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z683,(R (R (R Z4849 u12 12) u76 76) u106 106),Z683,Z683⟩,⟨Z1633,Z5486,Z1633,Z1633⟩,⟨(R u46 Z2456 46),(R Z7085 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3611⟩,⟨⟨(R u65 Z854 65),Z4980,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5656,Z1794,Z1794⟩,⟨Z2648,Z7223,Z2648,Z2648⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u20 Z922 20),(R Z5015 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1847,(R Z5697 u127 127),Z1847,Z1847⟩,⟨(R u117 Z2746 117),(R Z7285 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4431 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5269 u86 86) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2018 71),Z6102,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3105,Z7561,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1487,(R Z5398 u90 90),Z1487,Z1487⟩,⟨(R (R Z2294 u76 76) u106 106),Z6897,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3427,(R Z7740 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4881 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,Z5536,Z1657,Z1657⟩,⟨(R Z2504 u110 110),(R Z7128 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4026 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5194 u86 86) u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1894 u53 53),Z5736,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2832 56),Z7400,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4554 u106 106) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5315 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,Z6202,Z2069,Z2069⟩,⟨(R u126 Z3206 126),(R (R Z7595 u28 28) u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z609,(R (R Z4813 u12 12) u76 76),Z609,Z609⟩,⟨Z1560,Z5436,Z1560,Z1560⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6940,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,(R (R Z7764 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z780 u12 12),(R Z4930 u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z5576 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7153,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4208 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5212 u86 86) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1939 46),(R (R Z5773 u106 106) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2949 121),(R Z7445 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4736 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R (R Z5343 u90 90) u107 107),Z1376,Z1376⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6410 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3321,(R Z7633 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z653,(R (R Z4833 u12 12) u76 76),Z653,Z653⟩,⟨Z1591,(R (R Z5464 u106 106) u107 107),Z1591,Z1591⟩,⟨Z2422,Z7023,Z2422,Z2422⟩,⟨Z3566,Z7823,Z3566,Z3566⟩⟩,⟨⟨(R Z810 u76 76),(R Z4956 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1760 u106 106),(R (R Z5616 u106 106) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2625,Z7202,Z2625,Z2625⟩,Z3827⟩⟩,⟨⟨⟨Z247,(R (R Z4275 u90 90) u106 106),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5242 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7517,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4771 u12 12) u76 76) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5371 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2248,Z6602,Z2248,Z2248⟩,⟨Z3376,Z7709,Z3376,Z3376⟩⟩,⟨⟨Z690,(R (R Z4857 u12 12) u76 76),Z690,Z690⟩,⟨Z1638,Z5494,Z1638,Z1638⟩,⟨(R u46 Z2465 46),Z7092,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3616⟩,⟨⟨(R u20 Z866 20),Z4986,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1815 u107 107),(R Z5664 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,(R Z7238 u28 28),Z2658,Z2658⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3998 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R Z5021 u107 107),Z956,Z956⟩,⟨Z1855,(R Z5710 u106 106),Z1855,Z1855⟩,⟨(R u117 Z2761 117),Z7298,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4450,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5275 u86 86) u106 106),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u71 Z2023 71),(R Z6130 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,(R Z7568 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z512,(R (R (R Z4793 u12 12) u76 76) u90 90),Z512,Z512⟩,⟨(R Z1497 u125 125),(R Z5406 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2310,Z6903,Z2310,Z2310⟩,⟨Z3443,(R Z7745 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4889 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5545 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z7132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1046 u53 53),(R (R (R Z5198 u86 86) u90 90) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1903 117),(R (R Z5754 u106 106) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2863 117),Z7407,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4583 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5320 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2078,Z6350,Z2078,Z2078⟩,⟨(R (R Z3232 u61 61) u64 64),Z7607,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z628,(R (R (R Z4817 u12 12) u76 76) u107 107),Z628,Z628⟩,⟨Z1566,Z5443,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6955,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3512,(R Z7774 u52 52),Z3512,Z3512⟩⟩,⟨⟨Z787,(R Z4938 u90 90),Z787,Z787⟩,⟨Z1729,Z5596,Z1729,Z1729⟩,⟨Z2593,Z7158,Z2593,Z2593⟩,Z3780⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),(R (R Z4216 u86 86) u106 106),(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨(R u7 Z1132 7),(R (R Z5221 u86 86) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,(R (R Z5788 u106 106) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2955 121),Z7470,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4740 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1381,(R (R Z5351 u90 90) u127 127),Z1381,Z1381⟩,⟨(R u46 Z2154 46),Z6498,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3333,Z7674,Z3333,Z3333⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4839 u12 12) u76 76) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1603 u127 127),(R Z5468 u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2431,(R Z7058 u28 28),Z2431,Z2431⟩,⟨Z3574,(R Z7832 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u106 106),Z5633,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2637 u52 52),Z7207,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3832⟩⟩,⟨⟨⟨Z284,Z4318,Z284,Z284⟩,⟨(R u71 Z1171 71),(R (R Z5249 u86 86) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R Z7523 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5375 u90 90) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2256,Z6885,Z2256,Z2256⟩,⟨Z3384,(R Z7716 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4861 u12 12) u76 76) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1642,Z5510,Z1642,Z1642⟩,⟨Z2485,Z7100,Z2485,Z2485⟩,Z3633⟩,⟨⟨(R u20 Z879 20),(R Z4993 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1819,(R (R Z5671 u106 106) u127 127),Z1819,Z1819⟩,⟨Z2663,Z7244,Z2663,Z2663⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3974 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z5006,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u4 Z1827 4),(R (R Z5679 u107 107) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,(R Z7249 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z295,(R Z4383 u106 106),Z295,Z295⟩,⟨(R u20 Z1183 20),(R (R Z5258 u86 86) u106 106),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1996 7),(R Z5846 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z7535,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z460,(R (R (R Z4782 u12 12) u76 76) u86 86),Z460,Z460⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5384 u90 90) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2268 u12 12),Z6890,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3412,Z7729,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z5519,Z1650,Z1650⟩,⟨Z2490,(R Z7108 u28 28),Z2490,Z2490⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4007 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z5035 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1867 u68 68),(R Z5718 u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7322 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4475 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z5290 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2047 56),Z6150,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3120,(R Z7588 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z531,(R (R Z4800 u12 12) u76 76),Z531,Z531⟩,⟨(R u126 Z1542 126),(R Z5422 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3469,(R Z7750 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4921 u86 86) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z7141,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4115,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R (R Z5203 u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,(R Z5762 u106 106),Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7418,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4619 u107 107) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R Z5330 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R Z7616 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z641,(R (R (R Z4825 u12 12) u76 76) u127 127),Z641,Z641⟩,⟨Z1579,Z5452,Z1579,Z1579⟩,⟨Z2402,(R Z6980 u52 52),Z2402,Z2402⟩,⟨Z3527,(R Z7801 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z800,(R Z4944 u90 90),Z800,Z800⟩,⟨Z1741,Z5603,Z1741,Z1741⟩,⟨Z2605,(R Z7168 u52 52),Z2605,Z2605⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4247 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5234 u86 86) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1966,(R Z5797 u107 107),Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R Z7499 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4745 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5357 u90 90),Z1388,Z1388⟩,⟨Z2210,Z6522,Z2210,Z2210⟩,⟨Z3352,(R Z7693 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4844 u12 12) u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5480 u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7078,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3594,(R Z7846 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z849 65),Z4972,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u3 3),(R Z5653 u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2645,Z7219,Z2645,Z2645⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3983 u12 12) u76 76) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5012 u106 106) u107 107),Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5686 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7267,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4422,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5266 u86 86),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2012 71),Z6030,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7550 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4786 u12 12) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1478,(R Z5395 u90 90),Z1478,Z1478⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6894,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3422,(R Z7736 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,Z5530,Z1654,Z1654⟩,⟨(R Z2501 u110 110),Z7123,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z5041 u127 127),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z7375 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4515 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R Z5298 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,Z6166,Z2058,Z2058⟩,⟨(R u126 Z3201 126),(R Z7592 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4806 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1557,Z5431,Z1557,Z1557⟩,⟨(R Z2347 u125 125),Z6932,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3475,(R (R Z7757 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨Z758,(R Z4925 u86 86),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z7148,Z2560,Z2560⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4199 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5209 u86 86),Z1088,Z1088⟩,⟨Z1931,(R Z5768 u106 106),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4731 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,(R (R Z5339 u90 90) u127 127),Z1373,Z1373⟩,⟨(R u57 Z2099 57),(R Z6394 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z7629,Z3318,Z3318⟩⟩,⟨⟨Z649,(R (R (R Z4829 u12 12) u76 76) u107 107),Z649,Z649⟩,⟨Z1584,Z5457,Z1584,Z1584⟩,⟨Z2413,(R Z6994 u28 28),Z2413,Z2413⟩,⟨Z3534,Z7812,Z3534,Z3534⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4951 u90 90) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1754,(R Z5611 u106 106),Z1754,Z1754⟩,⟨Z2611,Z7189,Z2611,Z2611⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5238 u86 86) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1974 u110 110),(R (R Z5816 u107 107) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,Z7514,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R Z5365 u90 90),Z1392,Z1392⟩,⟨Z2244,(R Z6550 u28 28),Z2244,Z2244⟩,⟨Z3372,Z7705,Z3372,Z3372⟩⟩,⟨⟨Z684,(R (R Z4851 u12 12) u76 76),Z684,Z684⟩,⟨Z1634,Z5488,Z1634,Z1634⟩,⟨Z2459,Z7088,Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u65 Z856 65),(R Z4981 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5657,Z1797,Z1797⟩,⟨Z2649,Z7224,Z2649,Z2649⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3990 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R Z5016 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1849,Z5700,Z1849,Z1849⟩,⟨(R u117 Z2749 117),Z7289,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4434 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5270 u86 86) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2019 71),Z6110,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3106,Z7563,Z3106,Z3106⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,(R Z5401 u90 90),Z1490,Z1490⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,⟨Z3428,(R Z7741 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,(R (R Z5542 u106 106) u107 107),Z1658,Z1658⟩,⟨(R Z2506 u110 110),(R Z7129 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3670⟩⟩,⟨⟨⟨Z35,(R (R Z4030 u12 12) u76 76),Z35,Z35⟩,⟨Z1023,(R (R Z5195 u86 86) u90 90),Z1023,Z1023⟩,⟨(R Z1897 u53 53),(R Z5737 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2833 56),(R Z7401 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4559 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R (R Z5317 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6294,Z2071,Z2071⟩,⟨(R u126 Z3208 126),(R Z7596 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z620,(R (R Z4814 u12 12) u76 76),Z620,Z620⟩,⟨Z1562,Z5437,Z1562,Z1562⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6942,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R Z7765 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z782,(R Z4931 u86 86),Z782,Z782⟩,⟨Z1723,(R Z5588 u106 106),Z1723,Z1723⟩,⟨Z2589,Z7154,Z2589,Z2589⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4210 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5213 u86 86) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z1942 46),(R Z5777 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2951 121),(R Z7446 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4737 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,(R Z5344 u90 90),Z1377,Z1377⟩,⟨(R u46 Z2147 46),(R Z6442 u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3322,(R Z7641 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R Z4836 u12 12) u76 76),Z654,Z654⟩,⟨Z1600,(R Z5465 u106 106),Z1600,Z1600⟩,⟨Z2423,Z7039,Z2423,Z2423⟩,⟨Z3568,(R Z7825 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z811,Z4958,Z811,Z811⟩,⟨Z1761,Z5625,Z1761,Z1761⟩,⟨Z2632,Z7203,Z2632,Z2632⟩,Z3828⟩⟩,⟨⟨⟨Z268,(R Z4291 u90 90),Z268,Z268⟩,⟨(R u71 Z1165 71),(R Z5245 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z5822 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7518,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4772 u12 12) u76 76) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5372 u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2250,Z6614,Z2250,Z2250⟩,⟨Z3378,(R Z7710 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z692,(R (R (R Z4858 u12 12) u76 76) u127 127),Z692,Z692⟩,⟨Z1639,(R Z5498 u127 127),Z1639,Z1639⟩,⟨(R u46 Z2467 46),(R Z7093 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3617⟩,⟨⟨Z873,Z4989,Z873,Z873⟩,⟨(R Z1816 u107 107),(R Z5665 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2660,Z7240,Z2660,Z2660⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3999 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5029,Z958,Z958⟩,⟨Z1856,(R Z5711 u106 106),Z1856,Z1856⟩,⟨(R u117 Z2764 117),Z7299,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4462,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R (R Z5276 u86 86) u106 106) u127 127),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2030,Z6134,Z2030,Z2030⟩,⟨Z3116,(R Z7578 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1498 u125 125),(R (R Z5407 u90 90) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,Z6904,Z2332,Z2332⟩,⟨Z3445,(R (R Z7746 u28 28) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5546 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7133 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4055 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1049 u53 53),(R (R (R Z5199 u86 86) u90 90) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1905 117),(R (R Z5755 u106 106) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2864 117),Z7412,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z334,(R (R Z4587 u106 106) u127 127),Z334,Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5321 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),Z6354,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7608,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4818 u12 12) u76 76),Z629,Z629⟩,⟨Z1571,(R Z5444 u106 106),Z1571,Z1571⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6957 u52 52),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3517,(R Z7789 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z788,(R Z4939 u90 90),Z788,Z788⟩,⟨Z1734,(R Z5597 u127 127),Z1734,Z1734⟩,⟨Z2596,Z7159,Z2596,Z2596⟩,Z3783⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R (R Z4218 u86 86) u107 107),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u7 Z1135 7),(R Z5222 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R Z5790 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z7472 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4741 u12 12) u76 76) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R Z5352 u90 90),Z1384,Z1384⟩,⟨Z2194,Z6502,Z2194,Z2194⟩,⟨Z3335,(R Z7688 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1604 u127 127),(R Z5471 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7060,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3575,Z7834,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z4965 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨Z2640,Z7210,Z2640,Z2640⟩,Z3833⟩⟩,⟨⟨⟨Z286,Z4322,Z286,Z286⟩,⟨(R u71 Z1172 71),(R Z5250 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R Z5831 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7524 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4776 u12 12) u76 76) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5376 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z6886,Z2259,Z2259⟩,⟨Z3385,Z7717,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4862 u12 12) u76 76) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1643,(R Z5511 u106 106),Z1643,Z1643⟩,⟨Z2486,Z7102,Z2486,Z2486⟩,Z3635⟩,⟨⟨Z882,Z4994,Z882,Z882⟩,⟨Z1820,(R Z5673 u107 107),Z1820,Z1820⟩,⟨Z2664,Z7245,Z2664,Z2664⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33250 ok33250)
