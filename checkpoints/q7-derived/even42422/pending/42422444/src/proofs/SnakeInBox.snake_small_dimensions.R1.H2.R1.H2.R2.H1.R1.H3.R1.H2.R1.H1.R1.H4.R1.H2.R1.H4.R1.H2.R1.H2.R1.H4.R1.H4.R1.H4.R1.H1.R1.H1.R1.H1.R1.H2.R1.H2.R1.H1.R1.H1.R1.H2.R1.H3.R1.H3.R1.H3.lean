import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s23182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015860944044072) (lf 155653) (lf 155653)) (node (lf 1387172460461703204) (lf 1103473178103300116) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305037) (lf 891813891624452122) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 112161729912964) (lf 954875276826345524) (lf 112161729912964) (lf 112161729912964)) (node (lf 4765294659) (lf 1103489671985922086) (lf 4765294659) (lf 4765294659)) (lf 66527500754985) (lf 3359079)) (node (node (lf 1946378261) (lf 1035947767908483130) (lf 1946378261) (lf 1946378261)) (node (lf 14027399365) (lf 1103512763743715396) (lf 14027399365) (lf 14027399365)) (lf 811091) (lf 85765799608348)) (node (node (lf 15503646887) (lf 137998105485324) (lf 15503646887) (lf 15503646887)) (node (lf 123709085556937) (lf 8560181037701221892104) (lf 123709085556937) (lf 123709085556937)) (lf 7986733119) (lf 85769021325340))) (node (node (node (lf 106663500726404) (lf 864785690750566444) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015642841239) (lf 1130488178931875862) (lf 105015642841239) (lf 105015642841239)) (node (lf 1153045214564942032) (lf 8560226089090658467876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359035)) (node (node (lf 1204243) (lf 7114358836) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 1130507971483648042) (lf 1613893) (lf 1613893)) (lf 136355080093896) (lf 3408249)) (node (node (lf 778271) (lf 1008911876358930496) (lf 778271) (lf 778271)) (node (lf 99740291179273090748661770) (lf 1130525566220091472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859795) (lf 864776894657495068)) (node (node (lf 10994520700901422022666) (lf 1130493675550572552) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1744981) (lf 7674512144379207122956) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 105557411659816))) (node (node (node (lf 11074183301) (lf 9150566939844758159404) (lf 11074183301) (lf 11074183301)) (node (lf 34638576115739) (lf 1130493676758532122) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616135) (lf 1044936280431722544) (lf 61029942616135) (lf 61029942616135)) (lf 3162439)) (node (node (lf 5704491029) (lf 8486367065097252634678) (lf 5704491029) (lf 5704491029)) (node (lf 954875284611965060) (lf 1103492971191943216) (lf 954875284611965060) (lf 954875284611965060)) (lf 7315742821) (lf 3383707)) (node (node (lf 1335331) (lf 1008916274808094792) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 828744803935240200) (lf 44535388872717) (lf 44535388872717)) (lf 2040055) (lf 954848888547131420)) (node (node (lf 130304007577741) (lf 1103496267042521096) (lf 130304007577741) (lf 130304007577741)) (node (lf 2023575) (lf 828747003763834900) (lf 2023575) (lf 2023575)) (lf 3260685) (lf 7114014760))) (node (node (node (lf 106507) (lf 136347495383092) (lf 106507) (lf 106507)) (node (lf 12953575607) (lf 1103478676735262756) (lf 12953575607) (lf 12953575607)) (node (lf 127008828350631) (lf 999913478834339920) (lf 127008828350631) (lf 127008828350631)) (lf 3539285)) (node (node (lf 1543675913) (lf 900825483422728250) (lf 1543675913) (lf 1543675913)) (node (lf 44535120453641) (lf 138004682702958) (lf 44535120453641) (lf 44535120453641)) (lf 1958118) (lf 100059450884103)) (node (node (lf 55528357437477) (lf 981901273710936148) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 828759097586614280) (lf 5436465227) (lf 5436465227)) (lf 2056429) (lf 9150485866255372320796)) (node (node (lf 1958079) (lf 1103478675124649996) (lf 1958079) (lf 1958079)) (node (lf 52232909840411) (lf 7674728321559367811092) (lf 52232909840411) (lf 52232909840411)) (lf 3326235) (lf 954875276826345512)))) (node (node (node (node (lf 286731) (lf 1117019159478976552) (lf 286731) (lf 286731)) (node (lf 1499191) (lf 1130500273425743892) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 6494001601647080685604) (lf 14832738461) (lf 14832738461)) (lf 3211569)) (node (node (lf 647199) (lf 981901273039798324) (lf 647199) (lf 647199)) (node (lf 5570617411) (lf 1103492970520854566) (lf 5570617411) (lf 5570617411)) (lf 7047258153) (lf 3457387)) (node (node (lf 86322065875085) (lf 1117015860944044090) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495625) (lf 1130517868967493702) (lf 13490495625) (lf 13490495625)) (lf 2023669) (lf 981870486713860124)) (node (node (lf 57727112241189) (lf 138000521404464) (lf 57727112241189) (lf 57727112241189)) (node (lf 15034097868) (lf 8781695088973470040072) (lf 15034097868) (lf 15034097868)) (lf 210014640521278) (lf 94561490010152))) (node (node (node (lf 2483101701) (lf 1116987273641410604) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925158) (lf 1103478675795738646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 882806693175001126) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 3422773267) (lf 900819985864540214) (lf 3422773267) (lf 3422773267)) (node (lf 55531042086981) (lf 1130517867088445482) (lf 55531042086981) (lf 55531042086981)) (lf 59930565173291) (lf 3506553)) (node (node (lf 4228112407) (lf 1116998268758032448) (lf 4228112407) (lf 4228112407)) (node (lf 119860459299010) (lf 1130534362313244752) (lf 119860459299010) (lf 119860459299010)) (lf 991349) (lf 981870486713958428)) (node (node (lf 11544125602) (lf 1130496974085505032) (lf 11544125602) (lf 11544125602)) (node (lf 1531287650685190164) (lf 828747003226963980) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3482023) (lf 123151745187880))) (node (node (node (lf 188423) (lf 94565114347564) (lf 188423) (lf 188423)) (node (lf 1414164371814629402) (lf 138001058578458) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808136231) (lf 891817192172601406) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 117108525670533) (lf 9150485880549023481910) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217785703672605851654) (lf 1130525564072607792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 892973) (lf 864776894657298439)) (node (node (lf 3422904355) (lf 1035937872572366920) (lf 3422904355) (lf 3422904355)) (node (lf 114912724082829) (lf 8559982879317617229832) (lf 114912724082829) (lf 114912724082829)) (lf 2023607) (lf 85769020981276)) (node (node (lf 8707709976289488486540) (lf 1130531058946473992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843413) (lf 8560027921910960783380) (lf 1843413) (lf 1843413)) (lf 3244303) (lf 981890277923356712))) (node (node (node (lf 1155085) (lf 981890277923356724) (lf 1155085) (lf 1155085)) (node (lf 175926223028272) (lf 1130511269615927332) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394310) (lf 7674737355146901635140) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151)) (node (node (lf 50031738724379) (lf 105559827677242) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259970569) (lf 1103496270666399806) (lf 57729259970569) (lf 57729259970569)) (lf 7449944113) (lf 1035933474257109003)) (node (node (lf 11544076450) (lf 1008926170010091610) (lf 11544076450) (lf 11544076450)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 2105581) (lf 8265096193911231774748)) (node (node (lf 3288703017) (lf 1103490769752735756) (lf 3288703017) (lf 3288703017)) (node (lf 1558297154224209946) (lf 828753600967917590) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277089) (lf 1117004865827602472)))) (node (node (node (node (lf 548899) (lf 954857684640104492) (lf 548899) (lf 548899)) (node (lf 11437512784544503578662) (lf 1103490770289606676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087583) (lf 828759099465662500) (lf 6376087583) (lf 6376087583)) (lf 3375413)) (node (node (lf 3288473613) (lf 116555346772020) (lf 3288473613) (lf 3288473613)) (node (lf 13624713411) (lf 1130525563401519142) (lf 13624713411) (lf 13624713411)) (lf 8121032745) (lf 3441009)) (node (node (lf 990878240020267148) (lf 9150485886046581620800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035209) (lf 1103512763877933126) (lf 128107132035209) (lf 128107132035209)) (lf 2007219) (lf 1116978477548240924)) (node (node (lf 26940786647049) (lf 138003608412254) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933395) (lf 6124985642184786214924) (lf 5704933395) (lf 5704933395)) (lf 141303889002688) (lf 954857684640038952))) (node (node (node (lf 4630814725) (lf 9150449846254446313516) (lf 4630814725) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 1130507970141470742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 1044936279760633894) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 10403111059) (lf 100062269489206) (lf 10403111059) (lf 10403111059)) (node (lf 117111478853827) (lf 1130534359763107882) (lf 117111478853827) (lf 117111478853827)) (lf 61030076604459) (lf 3375485)) (node (node (lf 237585) (lf 918844282260521032) (lf 237585) (lf 237585)) (node (lf 119860459299010) (lf 1103512766159634536) (lf 119860459299010) (lf 119860459299010)) (lf 2040053) (lf 85769020932124)) (node (node (lf 24741897609229) (lf 138001058430984) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 828755799320117260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761) (lf 1008906378532012072))) (node (node (node (lf 2751602697) (lf 900819985864507444) (lf 2751602697) (lf 2751602697)) (node (lf 12953559197) (lf 1130514567479771162) (lf 12953559197) (lf 12953559197)) (node (lf 128108608643271) (lf 936856486981271620) (lf 128108608643271) (lf 128108608643271)) (lf 3342667)) (node (node (lf 116558232961156) (lf 8265123229802647207990) (lf 116558232961156) (lf 116558232961156)) (node (lf 15503794375) (lf 1130534360165761072) (lf 15503794375) (lf 15503794375)) (lf 15906480301) (lf 94560953106439)) (node (node (lf 12013838499) (lf 9150539935839179931724) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323589) (lf 7674584199774221926408) (lf 130306155323589) (lf 130306155323589)) (lf 206716307161204) (lf 8043645193033766928412)) (node (node (lf 1450151) (lf 1130484879725854732) (lf 1450151) (lf 1450151)) (node (lf 2040033) (lf 855785094202769428) (lf 2040033) (lf 2040033)) (lf 3211543) (lf 1116998268757737512))) (node (node (node (lf 81000833945388945089052676) (lf 1116998268757737524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 141300197744825) (lf 1103509463061299236) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266164902) (lf 8560226107782356140102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 85232590957989897477251082) (lf 918844280247222330) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13490512069) (lf 1130531062570352702) (lf 13490512069) (lf 13490512069)) (lf 7047094321) (lf 1035951066443415563)) (node (node (lf 11544076420) (lf 1117012562409193562) (lf 11544076420) (lf 11544076420)) (node (lf 7449731143) (lf 999900281473581064) (lf 7449731143) (lf 7449731143)) (lf 2007261) (lf 9150539909450900865052)) (node (node (lf 12953460909) (lf 1130525561656688652) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675162) (lf 936849887629803542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711) (lf 116555346772008)))) (node (node (node (node (lf 1597573) (lf 819749694074175532) (lf 1597573) (lf 1597573)) (node (lf 105015777091751) (lf 1103509461987557396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 882806693040783396) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 5435957257) (lf 1117012562409111604) (lf 5435957257) (lf 5435957257)) (node (lf 14161600707) (lf 1130534359494672422) (lf 14161600707) (lf 14161600707)) (lf 136355080093896) (lf 3359091)) (node (node (lf 990895282651824268) (lf 8265123235300205346880) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 58829979623499) (lf 1130525565817438282) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 774704904525938716)) (node (node (lf 10920940892388331913224) (lf 1130484879457419272) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14295916739) (lf 7010429357724455305228) (lf 14295916739) (lf 14295916739)) (lf 3219847) (lf 1035922479140667432))) (node (node (node (lf 13221568645) (lf 954857685714108460) (lf 13221568645) (lf 13221568645)) (node (lf 136352328261814) (lf 1130517865746268182) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678058756990325784612) (lf 855785096081817648) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522881)) (node (node (lf 14161240211) (lf 7379562420672666271798) (lf 14161240211) (lf 14161240211)) (node (lf 954875284611965122) (lf 1103489672657010736) (lf 954875284611965122) (lf 954875284611965122)) (lf 13355938164705535279146) (lf 3473789)) (node (node (lf 532497) (lf 981894676641169480) (lf 532497) (lf 532497)) (node (lf 44535388921869) (lf 6051198663690790535176) (lf 44535388921869) (lf 44535388921869)) (lf 8121147447) (lf 819740900799725596)) (node (node (lf 11068532859376786292748) (lf 1103490769484300296) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 2023647) (lf 8781695091172493295628) (lf 2023647) (lf 2023647)) (lf 3326217) (lf 119852807700520))) (node (node (node (lf 13422895236) (lf 116553870164020) (lf 13422895236) (lf 13422895236)) (node (lf 4362592315) (lf 1130534358689366042) (lf 4362592315) (lf 4362592315)) (node (lf 135805324288199) (lf 999907981276201030) (lf 135805324288199) (lf 135805324288199)) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 1008906378800791606) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120453701) (lf 134704134553680) (lf 44535120453701) (lf 44535120453701)) (lf 7449960527) (lf 1035922479140667403)) (node (node (lf 12013887651) (lf 8486511192379956658252) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 828753600028393480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445854497302812360888) (lf 864776897476165660)) (node (node (lf 1564843) (lf 1130493675819008012) (lf 1564843) (lf 1564843)) (node (lf 16711950537) (lf 936849887495585812) (lf 16711950537) (lf 16711950537)) (lf 3195163) (lf 1008916274136809512))) (node (node (node (lf 112711552835717) (lf 1008916274136809524) (lf 112711552835717) (lf 112711552835717)) (node (lf 1153027620231151800) (lf 1103478676869480486) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500755045) (lf 8781695128555888640080) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 14631010459) (lf 116554944118842) (lf 14631010459) (lf 14631010459)) (node (lf 114912455614601) (lf 1103496271069052996) (lf 114912455614601) (lf 114912455614601)) (lf 974965) (lf 1117019159478976523)) (node (node (lf 10847144904496058220550) (lf 126450951569508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436448841) (lf 7305793433487435923464) (lf 5436448841) (lf 5436448841)) (lf 1810621) (lf 9150566931048665137180)) (node (node (lf 3959873587) (lf 1130485979774369812) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 8560172038198548529174) (lf 14832853205) (lf 14832853205)) (lf 3162411) (lf 119853881704488))))) (node (node (node (node (node (lf 286725) (lf 126450683117608) (lf 286725) (lf 286725)) (node (lf 1387172460461703188) (lf 1130494775867523092) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101304989) (lf 936849887898239002) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 112161730035853) (lf 1008918473160097844) (lf 112161730035853) (lf 112161730035853)) (node (lf 5033730115) (lf 1130511269750145062) (lf 5033730115) (lf 5033730115)) (lf 57731273269289) (lf 3457383)) (node (node (lf 1946378253) (lf 119853881704506) (lf 1946378253) (lf 1946378253)) (node (lf 128107132035269) (lf 1130534361507938372) (lf 128107132035269) (lf 128107132035269)) (lf 811059) (lf 864776894657396764)) (node (node (lf 126456052375714) (lf 137999045009434) (lf 126456052375714) (lf 126456052375714)) (node (lf 123159329734856) (lf 8560199052099731406856) (lf 123159329734856) (lf 123159329734856)) (lf 7449862207) (lf 1116978477548732444))) (node (node (node (lf 1089541) (lf 981879282807029804) (lf 1089541) (lf 1089541)) (node (lf 100617327796375) (lf 1130493676490096662) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 8781695104366632828964) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 1543675923) (lf 136347495727156) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 1130511270018580522) (lf 46734412161093) (lf 46734412161093)) (lf 16644907208) (lf 3424633)) (node (node (lf 2080595991) (lf 8486511185782886891584) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385855918090) (lf 1103509466014089296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1859763) (lf 900805692213329948)) (node (node (lf 10994736873683535806474) (lf 1103473177297993736) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1531287650685304900) (lf 8191020978444014092300) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3350935) (lf 109955995041832))) (node (node (node (lf 13221666949) (lf 1008900881242652716) (lf 13221666949) (lf 13221666949)) (node (lf 34638576050203) (lf 1130494776270176282) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 8781541988576371720240) (lf 61029942616103) (lf 61029942616103)) (lf 3211591)) (node (node (lf 5704687637) (lf 864791191127326774) (lf 5704687637) (lf 5704687637)) (node (lf 1630279) (lf 1130514568956166192) (lf 1630279) (lf 1630279)) (lf 7315742765) (lf 3408255)) (node (node (lf 2617548835) (lf 9150593976835685220424) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386436) (lf 7674521149379438624776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16712130743) (lf 981870486714007580)) (node (node (lf 6936768500368374268044) (lf 1130517864806744072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967005383) (lf 7674539170375017906196) (lf 14967005383) (lf 14967005383)) (lf 3293453) (lf 136347495383080))) (node (node (node (lf 221195) (lf 900825483422728244) (lf 221195) (lf 221195)) (node (lf 12886466742) (lf 138001058660388) (lf 12886466742) (lf 12886466742)) (node (lf 135805726941351) (lf 1044949475108126800) (lf 135805726941351) (lf 135805726941351)) (lf 3359067)) (node (node (lf 188425) (lf 954868679756480570) (lf 188425) (lf 188425)) (node (lf 57729259986953) (lf 1130511271360757822) (lf 57729259986953) (lf 57729259986953)) (lf 7449976937) (lf 126450682773515)) (node (node (lf 55528894308389) (lf 1008922871475208276) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 8560081958509419560968) (lf 5436465223) (lf 5436465223)) (lf 2056413) (lf 918820093004709916)) (node (node (lf 1071961176731369638) (lf 1130500272888872972) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 50033349713947) (lf 7674737328758622568468) (lf 50033349713947) (lf 50033349713947)) (lf 3490077) (lf 1008918473160097832)))) (node (node (node (node (lf 548875) (lf 136347495776296) (lf 548875) (lf 548875)) (node (lf 34638307680295) (lf 134702523645972) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 828753601907441700) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 9961593097067841011718) (lf 1008922871206674484) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 5570650179) (lf 1130514568285077542) (lf 5570650179) (lf 5570650179)) (lf 66527500738601) (lf 3285391)) (node (node (lf 103914386137229) (lf 136347495727162) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595131529) (lf 1130525565549002822) (lf 128106595131529) (lf 128106595131529)) (lf 2056437) (lf 1008892084880736284)) (node (node (lf 26940786663433) (lf 138001460928574) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034097864) (lf 5534689831825006821388) (lf 15034097864) (lf 15034097864)) (lf 210014103650366) (lf 94561892663336))) (node (node (node (lf 4630585349) (lf 8043645201829859950636) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 1130500273559961622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 891813892429758502) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 5570256915) (lf 918834384642457654) (lf 5570256915) (lf 5570256915)) (node (lf 97926090784102505085681668) (lf 1130525563669954602) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 59930564976683) (lf 3539321)) (node (node (lf 6375596055) (lf 1116998268758081600) (lf 6375596055) (lf 6375596055)) (node (lf 119860459299010) (lf 1103509466953613406) (lf 119860459299010) (lf 119860459299010)) (lf 958565) (lf 1008892084880834588)) (node (node (lf 1417261) (lf 1103478674856214536) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 7674539165976971395084) (lf 14832804037) (lf 14832804037)) (lf 3514795) (lf 6711312424))) (node (node (node (lf 319495) (lf 1116987273641754668) (lf 319495) (lf 319495)) (node (lf 1414164371814563866) (lf 1130507970409906202) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65427854647335) (lf 936853188446388286) (lf 65427854647335) (lf 65427854647335)) (lf 3408201)) (node (node (lf 85771907383428) (lf 8265060179407863906358) (lf 85771907383428) (lf 85771907383428)) (node (lf 12027736542807803314182) (lf 1103509463866605616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7315693645) (lf 954848888546885639)) (node (node (lf 6644129827) (lf 9150620998433449492552) (lf 6644129827) (lf 6644129827)) (node (lf 130305886871749) (lf 6125057697579801018376) (lf 130305886871749) (lf 130305886871749)) (lf 2039929) (lf 1116978477548388380)) (node (node (lf 8707709974640019669132) (lf 1103512759717183496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745097) (lf 828753600833699860) (lf 1745097) (lf 1745097)) (lf 3260687) (lf 1008911876090232872))) (node (node (node (lf 24740152582149) (lf 1008911876090232884) (lf 24740152582149) (lf 24740152582149)) (node (lf 106115691421881) (lf 1103490771363348516) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394278) (lf 8560181070686570725444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 50031738740763) (lf 1035933474257109050) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729796874249) (lf 1130517868430622782) (lf 57729796874249) (lf 57729796874249)) (lf 7449747505) (lf 1116998268757737479)) (node (node (lf 94569074278532) (lf 1008926170412744794) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (lf 2105565) (lf 954848889621086236)) (node (node (lf 4362477613) (lf 1130512367516958732) (lf 4362477613) (lf 4362477613)) (node (lf 1558295504352788506) (lf 828759098526138390) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407) (lf 981901273039798312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973856812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578646) (lf 1130512368053829652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756454942) (lf 8560081973902582349860) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 5435957261) (lf 1117009263874179124) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 1103509463195516966) (lf 14161584323) (lf 14161584323)) (lf 7047028777) (lf 3457393)) (node (node (lf 990895282651873428) (lf 8265060184905422045248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15638012041) (lf 1130534361642156102) (lf 15638012041) (lf 15638012041)) (lf 2056439) (lf 774704901304713244)) (node (node (lf 57727649128485) (lf 138004682154094) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107586579) (lf 6272559594774731063308) (lf 6107586579) (lf 6107586579)) (lf 3162371) (lf 981879282806915112))) (node (node (node (lf 9463472261) (lf 900814490185564204) (lf 9463472261) (lf 9463472261)) (node (lf 136902151184567) (lf 1130512368188047382) (lf 136902151184567) (lf 136902151184567)) (node (lf 59930162274341) (lf 1071957877524906022) (lf 59930162274341) (lf 59930162274341)) (lf 3408193)) (node (node (lf 12013723795) (lf 1035927976698921014) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 134702523875376) (lf 117111747289283) (lf 117111747289283)) (lf 58830516477995) (lf 3391869)) (node (node (lf 532509) (lf 9150503904843137646664) (lf 532509) (lf 532509)) (node (lf 14631395522) (lf 1130534363923857512) (lf 14631395522) (lf 14631395522)) (lf 2007253) (lf 1116978477548339228)) (node (node (lf 26941055082509) (lf 1130507969201946632) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728711) (lf 828759097855049740) (lf 1728711) (lf 1728711)) (lf 3211529) (lf 100062672109608))) (node (node (node (lf 4899282953) (lf 100062672109620) (lf 4899282953) (lf 4899282953)) (node (lf 12684992669) (lf 1130517866014703642) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643239) (lf 1044942878038360132) (lf 128108608643239) (lf 128108608643239)) (lf 3457357)) (node (node (lf 116558702747780) (lf 981884781036519478) (lf 116558702747780) (lf 116558702747780)) (node (lf 15503777987) (lf 134702926594110) (lf 15503777987) (lf 15503777987)) (lf 1957999) (lf 94560953106443)) (node (node (lf 15235063971) (lf 981896875664425036) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 8560027915313891016712) (lf 114912724033677) (lf 114912724033677)) (lf 17249018089) (lf 8265006121918684200988)) (node (node (lf 1564849) (lf 1130485979237498892) (lf 1564849) (lf 1564849)) (node (lf 2040009) (lf 882806691967041556) (lf 2040009) (lf 2040009)) (lf 3227927) (lf 918844280247222312))) (node (node (node (lf 81000834017446539126980612) (lf 918844280247222324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 141300197744817) (lf 1103512761596231716) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 8781695123058330501190) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 85232590957989897410068490) (lf 109957874253882) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 128106595147973) (lf 1130534361105285182) (lf 128106595147973) (lf 128106595147973)) (lf 1657385143260479568) (lf 126450683117579)) (node (node (lf 1368103) (lf 1035947768177016922) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1044936277747367944) (lf 7449862223) (lf 7449862223)) (lf 2007229) (lf 8265123215508996046876)) (node (node (lf 12886352044) (lf 1103509461450686476) (lf 12886352044) (lf 12886352044)) (node (lf 9224362949183415074970) (lf 1044936278686892054) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309863) (lf 1117009263874179112)))) (node (node (node (node (lf 1335443) (lf 7084369473998944649260) (lf 1335443) (lf 1335443)) (node (lf 105015777091735) (lf 1130531059751780372) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338129) (lf 891813892295540772) (lf 6510338129) (lf 6510338129)) (lf 3359031)) (node (node (lf 401425) (lf 123152013983796) (lf 401425) (lf 401425)) (node (lf 15235342531) (lf 1103478677137915946) (lf 15235342531) (lf 15235342531)) (lf 16644907238) (lf 3391859)) (node (node (lf 253979) (lf 981890278594658368) (lf 253979) (lf 253979)) (node (lf 58829979639883) (lf 1103509465611436106) (lf 58829979639883) (lf 58829979639883)) (lf 2056419) (lf 774704904928591900)) (node (node (lf 1400875) (lf 1130485978969063432) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 7231790286609372577804) (lf 1794259) (lf 1794259)) (lf 3252619) (lf 94565113888808))) (node (node (node (lf 10000375941) (lf 981879283478380588) (lf 10000375941) (lf 10000375941)) (node (lf 16644513974) (lf 1130525562327777302) (lf 16644513974) (lf 16644513974)) (node (lf 107598678076771388835266596) (lf 882806693846089776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 8043645207327418089526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 918844288368394372) (lf 1130511270421233712) (lf 918844288368394372) (lf 918844288368394372)) (lf 13355929156955920744490) (lf 3506557)) (node (node (lf 794641) (lf 981894677043822664) (lf 794641) (lf 794641)) (node (lf 42336231399437) (lf 828743704423596040) (lf 42336231399437) (lf 42336231399437)) (lf 974903) (lf 864776894657544220)) (node (node (lf 97318390292645) (lf 1130512367248523272) (lf 97318390292645) (lf 97318390292645)) (node (lf 1826967) (lf 828744804740546580) (lf 1826967) (lf 1826967)) (lf 3178765) (lf 123151745237032))) (node (node (node (lf 13422895236) (lf 119852807700532) (lf 13422895236) (lf 13422895236)) (node (lf 4362592311) (lf 1103473179177041956) (lf 4362592311) (lf 4362592311)) (node (lf 135805324288167) (lf 1044943977549987910) (lf 135805324288167) (lf 135805324288167)) (lf 3391829)) (node (node (lf 12282159251) (lf 9150593966940080570422) (lf 12282159251) (lf 12282159251)) (node (lf 57729259987013) (lf 138002669437008) (lf 57729259987013) (lf 57729259987013)) (lf 909415) (lf 1116987273641295879)) (node (node (lf 15235113123) (lf 9150593979034708475980) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132620) (lf 7674593206973476683784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056411) (lf 9150449837458353291292)) (node (node (lf 1958059) (lf 1103473177566429196) (lf 1958059) (lf 1958059)) (node (lf 136354475966664) (lf 999900282278887444) (lf 136354475966664) (lf 136354475966664)) (lf 3244315) (lf 109957874253864))) (node (node (node (lf 112711552966797) (lf 109957874253876) (lf 112711552966797) (lf 112711552966797)) (node (lf 1153027620231151792) (lf 1130500274633703462) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121032807) (lf 8781695136252470034526) (lf 8121032807) (lf 8121032807)) (lf 3424613)) (node (node (lf 119857237680274) (lf 116555346772026) (lf 119857237680274) (lf 119857237680274)) (node (lf 15638012103) (lf 1130517868833275972) (lf 15638012103) (lf 15638012103)) (lf 974947) (lf 136347495776267)) (node (node (lf 10847144912192706764806) (lf 1117019159478976612) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510223437) (lf 7674728314962298044424) (lf 6510223437) (lf 6510223437)) (lf 9445858999802391134396) (lf 1008892085149630492)) (node (node (lf 12282388643) (lf 1130488178797658132) (lf 12282388643) (lf 12282388643)) (node (lf 14832853197) (lf 8560226081394077073430) (lf 14832853197) (lf 14832853197)) (lf 3195179) (lf 1117012562409111592))))) (node (node (node (node (node (lf 548869) (lf 7114358824) (lf 548869) (lf 548869)) (node (lf 11363716796102272647188) (lf 1130496974890811412) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832804045) (lf 1044936278955327514) (lf 14832804045) (lf 14832804045)) (lf 3522861)) (node (node (lf 918828892453707908) (lf 112157300195380) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 5570601027) (lf 1103490771497566246) (lf 5570601027) (lf 5570601027)) (lf 8121032805) (lf 3391851)) (node (node (lf 1946329101) (lf 1117012562409111610) (lf 1946329101) (lf 1946329101)) (node (lf 114912455598217) (lf 1130514570432561222) (lf 114912455598217) (lf 114912455598217)) (lf 679987) (lf 900805692213231644)) (node (node (lf 26940786663461) (lf 137999716098084) (lf 26940786663461) (lf 26940786663461)) (node (lf 123159329734856) (lf 8560226073697495678984) (lf 123159329734856) (lf 123159329734856)) (lf 210014640652382) (lf 1035913683316555804))) (node (node (node (lf 872488965) (lf 94564711350316) (lf 872488965) (lf 872488965)) (node (lf 135802505322647) (lf 1130494776001740822) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 3440955)) (node (node (lf 1812111379) (lf 126450951569460) (lf 1812111379) (lf 1812111379)) (node (lf 55530505183301) (lf 1130512369530224682) (lf 55530505183301) (lf 55530505183301)) (lf 61030211084363) (lf 3449251)) (node (node (lf 4228112411) (lf 9150593972437638709312) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 1130531063778312272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1728691) (lf 918820090991247388)) (node (node (lf 10994736881380184383498) (lf 1130494775062216712) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1531287650685304852) (lf 8559955859918876213260) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3416479) (lf 116553870114856))) (node (node (node (lf 13221798021) (lf 9150593961442522431532) (lf 13221798021) (lf 13221798021)) (node (lf 32439015923739) (lf 1130496975293464602) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273252903) (lf 8781695110963702595632) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 46732801187861) (lf 9150449851752004452406) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630151028807) (lf 1103496269726875696) (lf 56630151028807) (lf 56630151028807)) (lf 893029) (lf 3506559)) (node (node (lf 2885984291) (lf 109958277136456) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531337228) (lf 8559964864919107715080) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023655) (lf 1008892084880883740)) (node (node (lf 8707709976289488486564) (lf 1130525561388253192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966907031) (lf 6493992585651732906004) (lf 14966907031) (lf 14966907031)) (lf 3162383) (lf 900825483422728232))) (node (node (node (lf 352267) (lf 918839882200645684) (lf 352267) (lf 352267)) (node (lf 1581121) (lf 1130507971080994852) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1044957171689521246) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 172041) (lf 981890277923356730) (lf 172041) (lf 172041)) (node (lf 57729796874309) (lf 1130512370872401982) (lf 57729796874309) (lf 57729796874309)) (lf 7449976881) (lf 7114014727)) (node (node (lf 55528894341157) (lf 116555346903124) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 8781442887394336833544) (lf 6376005711) (lf 6376005711)) (lf 2056381) (lf 9150503880653881835548)) (node (node (lf 1450033) (lf 134702523580428) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 8560226080294565445652) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522845) (lf 112156897542184)))) (node (node (node (node (lf 286739) (lf 864785690750517292) (lf 286739) (lf 286739)) (node (lf 34638307581975) (lf 138001058529300) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 8560036937906308562980) (lf 6510338139) (lf 6510338139)) (lf 3260721)) (node (node (lf 1140957193) (lf 116554944118836) (lf 1140957193) (lf 1140957193)) (node (lf 6644392003) (lf 1103496269055787046) (lf 6644392003) (lf 6644392003)) (lf 57731139051561) (lf 3375473)) (node (node (lf 121506572181645) (lf 126450951569466) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638077641) (lf 1103509465343000646) (lf 15638077641) (lf 15638077641)) (lf 2007267) (lf 85768618180636)) (node (node (lf 57727649128487) (lf 138001997799494) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (lf 17249018049) (lf 864785690750451752))) (node (node (node (lf 2483134469) (lf 8265006130714777223212) (lf 2483134469) (lf 2483134469)) (node (lf 9076626847213796245654) (lf 134702523662358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 936849888703545382) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 10134659219) (lf 981884780365168694) (lf 10134659219) (lf 10134659219)) (node (lf 97926681079912863791333380) (lf 1103509463463952426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030076801099) (lf 3187075)) (node (node (lf 6375858207) (lf 8265060189303468556360) (lf 6375858207) (lf 6375858207)) (node (lf 13691871426) (lf 1130531064717836382) (lf 13691871426) (lf 13691871426)) (lf 958549) (lf 85768618278940)) (node (node (lf 26941055131685) (lf 1130500272620437512) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832803989) (lf 828752500785184780) (lf 14832803989) (lf 14832803989)) (lf 3547567) (lf 7113965608))) (node (node (node (lf 581639) (lf 1035922479409578028) (lf 581639) (lf 581639)) (node (lf 1414162721943142426) (lf 1130511268944838682) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214782563847118798886) (lf 1071961177267748926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162443)) (node (node (lf 954848892909928580) (lf 918834386655871030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12027736546106405347334) (lf 1130531061630828592) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7315693613) (lf 1035913683047514123)) (node (node (lf 11208532131) (lf 1117002666804592712) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (lf 1693419988264583272) (lf 7379562406379015110684)) (node (node (lf 8707709976289488437388) (lf 1130534357481406472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2040021) (lf 828759098391920660) (lf 2040021) (lf 2040021)) (lf 3293455) (lf 105559827677224))) (node (node (node (lf 42334217805837) (lf 105559827677236) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691421873) (lf 1130514568150859812) (lf 106115691421873) (lf 106115691421873)) (node (lf 8781695141208057757862) (lf 8560226106682844512324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375457)) (node (node (lf 85231410240267290920763402) (lf 105560230330426) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12101532530700077006856) (lf 1130525565012131902) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7315726417) (lf 1035944469373550603)) (node (node (lf 11074289796) (lf 9150593986731289870426) (lf 11074289796) (lf 11074289796)) (node (lf 7449731147) (lf 909828288926007304) (lf 7449731147) (lf 7449731147)) (lf 2105533) (lf 8486457122796149047324)) (node (node (lf 4362477609) (lf 1130514566540247052) (lf 4362477609) (lf 4362477609)) (node (lf 122610245001371) (lf 855785094336987158) (lf 122610245001371) (lf 122610245001371)) (lf 3211559) (lf 1008922871206674472)))) (node (node (node (node (lf 1204357) (lf 94565113954348) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 1130514567077117972) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321435) (lf 8781442902787499622436) (lf 15101321435) (lf 15101321435)) (lf 3424565)) (node (node (lf 139273) (lf 119853479051316) (lf 139273) (lf 139273)) (node (lf 15235326147) (lf 1130531060959739942) (lf 15235326147) (lf 15235326147)) (lf 66527500509225) (lf 3482023)) (node (node (lf 990895282651873420) (lf 954868680830386240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8560226109437932765320) (lf 1103496271471706186) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2023651) (lf 774704901707366428)) (node (node (lf 57727112224777) (lf 1103458883646619656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1745107) (lf 6493920523659648335884) (lf 1745107) (lf 1745107)) (lf 3187075) (lf 1008900880973791272))) (node (node (node (lf 10000343173) (lf 918828889097732140) (lf 10000343173) (lf 10000343173)) (node (lf 12886417590) (lf 1130514567211335702) (lf 12886417590) (lf 12886417590)) (node (lf 107598678076773038304280644) (lf 8560226090190170095654) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440961)) (node (node (lf 14161207443) (lf 100062672142390) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853765) (lf 1103486374122078256) (lf 117111478853765) (lf 117111478853765)) (lf 13355938164705535475786) (lf 3416479)) (node (node (lf 794653) (lf 954873078876897352) (lf 794653) (lf 794653)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (lf 991351) (lf 7527091322972686172188)) (node (node (lf 59926403915789) (lf 1103489669972656136) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728663) (lf 1044936278015803404) (lf 1728663) (lf 1728663)) (lf 3227913) (lf 109955995090984))) (node (node (node (lf 79791760605864921497911300) (lf 105557411708980) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564735) (lf 1130525562596212762) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 909835988728627270) (lf 131407277777095) (lf 131407277777095)) (lf 3490125)) (node (node (lf 1237015) (lf 8486484158687564480566) (lf 1237015) (lf 1237015)) (node (lf 126457260597442) (lf 138001461477438) (lf 126457260597442) (lf 126457260597442)) (lf 7449960551) (lf 6711214091)) (node (node (lf 12013854883) (lf 9150566957436944203852) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 8781388844198808289288) (lf 130306155323533) (lf 130306155323533)) (lf 17249018041) (lf 864776897073512476)) (node (node (lf 1958065) (lf 1130488178260787212) (lf 1958065) (lf 1958065)) (node (lf 16711950549) (lf 891813891221798932) (lf 16711950549) (lf 16711950549)) (lf 3277079) (lf 954873077803057192))) (node (node (node (lf 95118293049477) (lf 954873077803057204) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115557171377) (lf 1130534359360454692) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 8560226109981379395658) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 10470252690) (lf 1117002666804314170) (lf 10470252690) (lf 10470252690)) (node (lf 14027399367) (lf 1103490773510832196) (lf 14027399367) (lf 14027399367)) (lf 1657385143260479536) (lf 7114358795)) (node (node (lf 56628540153895) (lf 1117012562409242714) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 1071957875511640072) (lf 1712209) (lf 1712209)) (lf 1941725) (lf 981870487385358364)) (node (node (lf 3691421747) (lf 1103512759985618956) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956382669815962) (lf 1071957876451164182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326247) (lf 1008926169741606952)))) (node (node (node (node (lf 1597587) (lf 819749696892747820) (lf 1597587) (lf 1597587)) (node (lf 101717107859607) (lf 1103512760522489876) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556818512) (lf 1044936279626416164) (lf 193520556818512) (lf 193520556818512)) (lf 3408183)) (node (node (lf 663569) (lf 123152416636980) (lf 663569) (lf 663569)) (node (lf 15235375299) (lf 1130500274902138922) (lf 15235375299) (lf 15235375299)) (lf 15638249672) (lf 3252619)) (node (node (lf 253975) (lf 981890278997311552) (lf 253975) (lf 253975)) (node (lf 58829979607107) (lf 1103512764146368586) (lf 58829979607107) (lf 58829979607107)) (lf 2056403) (lf 9150359765465805717532)) (node (node (lf 58827831877675) (lf 1130488177992351752) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728707) (lf 7305577262904345001996) (lf 1728707) (lf 1728707)) (lf 3260675) (lf 1116987273641295912))) (node (node (node (lf 11074117765) (lf 8486484153190006341676) (lf 11074117765) (lf 11074117765)) (node (lf 136352328261814) (lf 1103509462121775126) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304034852) (lf 891813893100847152) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178821)) (node (node (lf 1220629) (lf 8265006136212335362102) (lf 1220629) (lf 1220629)) (node (lf 954873085387358340) (lf 1103490772168654896) (lf 954873085387358340) (lf 954873085387358340)) (lf 1941613) (lf 3539325)) (node (node (lf 794689) (lf 9150566955237920948296) (lf 794689) (lf 794689)) (node (lf 59928551710733) (lf 7674512142180183867400) (lf 59928551710733) (lf 59928551710733)) (lf 7986798647) (lf 900805692213379100)) (node (node (lf 95119232770189) (lf 1103492968507588616) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023623) (lf 7674521155976508391444) (lf 2023623) (lf 2023623)) (lf 3195149) (lf 6711361576))) (node (node (node (lf 13422895236) (lf 123151745237044) (lf 13422895236) (lf 13422895236)) (node (lf 4228341815) (lf 1130494776941264932) (lf 4228341815) (lf 4228341815)) (node (lf 128108608413863) (lf 936859785516154954) (lf 128108608413863) (lf 128108608413863)) (lf 3424597)) (node (node (lf 12215050386) (lf 100062672486454) (lf 12215050386) (lf 12215050386)) (node (lf 40136939708425) (lf 134705745166440) (lf 40136939708425) (lf 40136939708425)) (lf 7449960551) (lf 126450682724363)) (node (node (lf 1351717) (lf 112157300392012) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 8560036922513145774088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 25502318700) (lf 8265042150715703230492)) (node (node (lf 1564839) (lf 1130494775330652172) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 1044936278552674324) (lf 1794139) (lf 1794139)) (lf 3277083) (lf 1035937872303685672))) (node (node (node (lf 94568470126724) (lf 109958276907060) (lf 94568470126724) (lf 94568470126724)) (node (lf 1153027620096901296) (lf 138001058676774) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7047274569) (lf 3457381)) (node (node (lf 14631002258) (lf 1008926169741606970) (lf 14631002258) (lf 14631002258)) (node (lf 13490512009) (lf 1130525565414785092) (lf 13490512009) (lf 13490512009)) (lf 974931) (lf 774704900767809564)) (node (node (lf 10847144912192639614982) (lf 136347495776356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510223433) (lf 8560172030501967134728) (lf 6510223433) (lf 6510223433)) (lf 7986864223) (lf 8486511165991677591580)) (node (node (lf 12282388627) (lf 1103472078591655956) (lf 12282388627) (lf 12282388627)) (node (lf 14832853149) (lf 8781695096670051434518) (lf 14832853149) (lf 14832853149)) (lf 3244331) (lf 123152013983784))))) (node (node (node (node (node (lf 155659) (lf 136347495727144) (lf 155659) (lf 155659)) (node (lf 1387172460461588500) (lf 1103478675661520916) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832803997) (lf 8560226083593100328986) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 253969) (lf 1117004865827602484) (lf 253969) (lf 253969)) (node (lf 5033746499) (lf 1130512369261789222) (lf 5033746499) (lf 5033746499)) (lf 7047258185) (lf 3441003)) (node (node (lf 1279038238836817932) (lf 123152013983802) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15638012101) (lf 1103496271203270726) (lf 15638012101) (lf 15638012101)) (lf 13651122103079349665842) (lf 954848888546983964)) (node (node (lf 22542605918217) (lf 138000118751274) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027423944) (lf 8560289124092278980616) (lf 14027423944) (lf 14027423944)) (lf 210014640652350) (lf 1116978477548781596))) (node (node (node (lf 1409359877) (lf 94565114003500) (lf 1409359877) (lf 1409359877)) (node (lf 7010591510958326464662) (lf 1130496975025029142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 8560081975002093977638) (lf 7181475939) (lf 7181475939)) (lf 3473723)) (node (node (lf 1812127763) (lf 136347495776308) (lf 1812127763) (lf 1812127763)) (node (lf 55531042054213) (lf 1130514568553513002) (lf 55531042054213) (lf 55531042054213)) (lf 61030211084331) (lf 3473785)) (node (node (lf 6375596059) (lf 105560230625344) (lf 6375596059) (lf 6375596059)) (node (lf 120410282221763) (lf 1103512764549021776) (lf 120410282221763) (lf 120410282221763)) (lf 9224480056518695862450) (lf 954848888547082268)) (node (node (lf 10994736881380117200906) (lf 1103475376321282056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12544308434414017740820) (lf 8781316788803793485836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3449251) (lf 119852807651368))) (node (node (node (lf 73735) (lf 1035922479141126188) (lf 73735) (lf 73735)) (node (lf 1414164371814629418) (lf 1130500273828397082) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 56631493189671) (lf 882809992917844030) (lf 56631493189671) (lf 56631493189671)) (lf 3293511)) (node (node (lf 117108525670547) (lf 900819987743703094) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027628456416746422278) (lf 1130517867491098672) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 893005) (lf 3539327)) (node (node (lf 2886000675) (lf 1117002666804543560) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 828747002958528520) (lf 114912724082885) (lf 114912724082885)) (lf 16577781943) (lf 85768618328092)) (node (node (lf 8707655931444491223180) (lf 1103509461182251016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568218308758) (lf 828752501322055700) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211535) (lf 954868679756480552))) (node (node (node (lf 614411) (lf 954868679756480564) (lf 614411) (lf 614411)) (node (lf 4362592305) (lf 1103489671851704356) (lf 4362592305) (lf 4362592305)) (node (lf 135805189808295) (lf 1071984267011932264) (lf 135805189808295) (lf 135805189808295)) (lf 3490139)) (node (node (lf 1269787) (lf 1008911876090232890) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 1130514569895690302) (lf 44535120437257) (lf 44535120437257)) (lf 7449944145) (lf 7114014731)) (node (node (lf 94569074278532) (lf 1117009263874310228) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 855785093397463048) (lf 7449747535) (lf 7449747535)) (lf 2105589) (lf 8043735265026314502172)) (node (node (lf 35737416605737) (lf 1130507969470382092) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558297154224275482) (lf 828752501456273430) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785) (lf 112157300195368)))) (node (node (node (node (lf 548883) (lf 900814488306352172) (lf 548883) (lf 548883)) (node (lf 65425170161703) (lf 1130507970007253012) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087631) (lf 828755800930730020) (lf 6376087631) (lf 6376087631)) (lf 3309873)) (node (node (lf 139277) (lf 1035944469373550644) (lf 139277) (lf 139277)) (node (lf 13356277955) (lf 1130517866820010022) (lf 13356277955) (lf 13356277955)) (lf 8121032777) (lf 3408241)) (node (node (lf 846763051944411276) (lf 900825485301841984) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14027399305) (lf 1130531063107223622) (lf 14027399305) (lf 14027399305)) (lf 2007251) (lf 85769020833820)) (node (node (lf 57727112241161) (lf 138002266234954) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 6051198665889813790732) (lf 6107603027) (lf 6107603027)) (lf 17248821441) (lf 900814488306286632))) (node (node (node (lf 4630618117) (lf 864785693166534700) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651826838) (lf 138001058545686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 126459072495778) (lf 999900283486847014) (lf 126459072495778) (lf 126459072495778)) (lf 3350935)) (node (node (lf 10403094675) (lf 1008906378532044854) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115941660810297348) (lf 1130531061228175402) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 61030076801067) (lf 3219847)) (node (node (lf 253981) (lf 918844281857867848) (lf 253981) (lf 253981)) (node (lf 14631403723) (lf 1130534363252768862) (lf 14631403723) (lf 14631403723)) (lf 958517) (lf 1035913683047710748)) (node (node (lf 26941055131661) (lf 134702523547656) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295802005) (lf 828753600296828940) (lf 14295802005) (lf 14295802005)) (lf 3383707) (lf 136347495333928))) (node (node (node (lf 1122313) (lf 1116987273641803820) (lf 1122313) (lf 1122313)) (node (lf 12953559213) (lf 1130512368456482842) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777123) (lf 891820490707484740) (lf 131407277777123) (lf 131407277777123)) (lf 3195211)) (node (node (lf 116558702747794) (lf 954863183674900534) (lf 116558702747794) (lf 116558702747794)) (node (lf 12027736546106338197510) (lf 1103512762401538096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315497005) (lf 85769020735495)) (node (node (lf 11476967587) (lf 954875277900152908) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301381) (lf 828752500516749320) (lf 121510062301381) (lf 121510062301381)) (lf 1693419988264583272) (lf 7822284264148849655836)) (node (node (lf 1450155) (lf 1103463281961631756) (lf 1450155) (lf 1450155)) (node (lf 1843401) (lf 8560081965106489327636) (lf 1843401) (lf 1843401)) (lf 3326223) (lf 105560230330408))) (node (node (node (lf 80999653353768227677749252) (lf 105560230330420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106115691389105) (lf 1103496268921569316) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076843046387410583718) (lf 8781695121958818873412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 85232590831888008332066826) (lf 1116998268757737530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 114912455614661) (lf 1103509464806129726) (lf 114912455614661) (lf 114912455614661)) (lf 7315726385) (lf 1035947767908483083)) (node (node (lf 94569074278532) (lf 119853881786458) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 936849886690279432) (lf 6375989319) (lf 6375989319)) (lf 2007277) (lf 954848890023739420)) (node (node (lf 11215908654132547092496) (lf 1103496267310956556) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9224371956933029675210) (lf 882806692101259286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943) (lf 116554944118824)))) (node (node (node (node (lf 1335429) (lf 1116987273641361452) (lf 1335429) (lf 1335429)) (node (lf 101717107957911) (lf 1103496267847827476) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034212570) (lf 855785095276511268) (lf 15034212570) (lf 15034212570)) (lf 3473717)) (node (node (lf 3288473609) (lf 119853881704500) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 1103512761730449446) (lf 13624729795) (lf 13624729795)) (lf 136904835915977) (lf 3539313)) (node (node (lf 8117414155484147122316) (lf 9150539929242110165056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 1130517869235929162) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 7822194192156302082076)) (node (node (lf 57727649128457) (lf 1130480481410842632) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 828743704692031500) (lf 14698586323) (lf 14698586323)) (lf 3195139) (lf 94564711235624))) (node (node (node (lf 11074084997) (lf 9150503889449974857772) (lf 11074084997) (lf 11074084997)) (node (lf 136352328261814) (lf 1103496267982045206) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280612) (lf 828759099868315690) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473729)) (node (node (lf 12013756563) (lf 1116992771199549494) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 1130507971886301232) (lf 117111747289221) (lf 117111747289221)) (lf 13355938164705535475754) (lf 3441021)) (node (node (lf 6510092317) (lf 9150539933640156676168) (lf 6510092317) (lf 6510092317)) (node (lf 44535388921925) (lf 828739306377019400) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495) (lf 8043600157037493141532)) (node (node (lf 11068532859376786292772) (lf 1130511267736879112) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1827015) (lf 8560226075896518934540) (lf 1827015) (lf 1827015)) (lf 3293449) (lf 116553870164008))) (node (node (node (lf 1122436) (lf 109955995090996) (lf 1122436) (lf 1122436)) (node (lf 35738356244535) (lf 1130531060154433562) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777063) (lf 936857586492899398) (lf 131407277777063) (lf 131407277777063)) (lf 3178833)) (node (node (lf 3691241495) (lf 981884781439172662) (lf 3691241495) (lf 3691241495)) (node (lf 1646665) (lf 134703329247300) (lf 1646665) (lf 1646665)) (lf 909419) (lf 126450682626059)) (node (node (lf 15235080355) (lf 1008918473428697164) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 6494001586253917896712) (lf 130305886822541) (lf 130305886822541)) (lf 16712016057) (lf 8486367050803601473564)) (node (node (lf 1400999) (lf 1103472078054785036) (lf 1400999) (lf 1400999)) (node (lf 16711852233) (lf 909828289731313684) (lf 16711852233) (lf 16711852233)) (lf 3293463) (lf 981894675969933352))) (node (node (node (lf 112710479093893) (lf 981894675969933364) (lf 112710479093893) (lf 112710479093893)) (node (lf 141300197695665) (lf 1130496976098770982) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274597) (lf 8560289163674697580624) (lf 7047274597) (lf 7047274597)) (lf 3375461)) (node (node (lf 119857237680274) (lf 981901273039798330) (lf 119857237680274) (lf 119857237680274)) (node (lf 128107132035271) (lf 1130512371275055172) (lf 128107132035271) (lf 128107132035271)) (lf 1657384043480219696) (lf 126450951569419)) (node (node (lf 10846928731713944436742) (lf 123152416669792) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 53331750395977) (lf 8560145008904202862600) (lf 53331750395977) (lf 53331750395977)) (lf 1941693) (lf 981870487788011548)) (node (node (lf 3959857203) (lf 1130534357749841932) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 7674728322658879438870) (lf 15101305051) (lf 15101305051)) (lf 3457321) (lf 119853479051304)))) (node (node (node (node (lf 1597603) (lf 819749697295401004) (lf 1597603) (lf 1597603)) (node (lf 105015642841255) (lf 1130534358286712852) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321425) (lf 7674728330355460833316) (lf 15101321425) (lf 15101321425)) (lf 3522871)) (node (node (lf 5436219409) (lf 1117015860944044084) (lf 5436219409) (lf 5436219409)) (node (lf 8338874188302428700867) (lf 138001058709546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136355080093896) (lf 3375481)) (node (node (lf 516127) (lf 9150566950839874437184) (lf 516127) (lf 516127)) (node (lf 99739700883462732043010058) (lf 1130534361910591562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056371) (lf 85765799706652)) (node (node (lf 58827831861283) (lf 1103472077786349576) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728659) (lf 7453151215494289850380) (lf 1728659) (lf 1728659)) (lf 3285391) (lf 100059182432296))) (node (node (node (lf 13221601413) (lf 981879283881033772) (lf 13221601413) (lf 13221601413)) (node (lf 16644571321) (lf 1130534358420930582) (lf 16644571321) (lf 16644571321)) (node (lf 1892455) (lf 936849889374634032) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 3557007381) (lf 864791190724673590) (lf 3557007381) (lf 3557007381)) (node (lf 954875284410613892) (lf 1130512369932877872) (lf 954875284410613892) (lf 954875284410613892)) (lf 893035) (lf 3359103)) (node (node (lf 10625756967207314882576) (lf 1008916274405441608) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 59928820162629) (lf 8559955857719852957704) (lf 59928820162629) (lf 59928820162629)) (lf 16712130791) (lf 918820090991296540)) (node (node (lf 97318390243469) (lf 1130514566271811592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630359) (lf 8559964871516177481748) (lf 1630359) (lf 1630359)) (lf 3244301) (lf 126450682773544))) (node (node (node (lf 1638537) (lf 7114014772) (lf 1638537) (lf 1638537)) (node (lf 11732417495893935570974) (lf 1130496975964553252) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407143526567) (lf 1044946176573243466) (lf 131407143526567) (lf 131407143526567)) (lf 3490133)) (node (node (lf 188437) (lf 1035927976967716918) (lf 188437) (lf 188437)) (node (lf 57729796874311) (lf 138004280049768) (lf 57729796874311) (lf 57729796874311)) (lf 7449960527) (lf 136347495333899)) (node (node (lf 29140078370853) (lf 1117004865827799116) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898083468) (lf 828755799051681800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2105595) (lf 900805694092541980)) (node (node (lf 1958055) (lf 1130496974353940492) (lf 1958055) (lf 1958055)) (node (lf 52232909905947) (lf 8560145015501272629268) (lf 52232909905947) (lf 52232909905947)) (lf 3293467) (lf 1117002666804314152))) (node (node (node (lf 112160656171140) (lf 1117002666804314164) (lf 112160656171140) (lf 112160656171140)) (node (lf 1597507) (lf 1130507971215212582) (lf 1597507) (lf 1597507)) (lf 7047274537) (lf 3539301)) (node (node (lf 1286173) (lf 119853479051322) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 1103509465208782916) (lf 128106595147913) (lf 128106595147913)) (lf 974899) (lf 85765396955164)) (node (node (lf 127005875298467) (lf 1117019159479009382) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553310987325458780586000) (lf 7674737322161552801800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986864191) (lf 9150593952646429409308)) (node (node (lf 100067571941522) (lf 1130493676355878932) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305045) (lf 828753601236353050) (lf 15101305045) (lf 15101305045)) (lf 3260715) (lf 1035951066443415592))))))
set_option maxRecDepth 524288 in
private def p23182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29dc06e81711486046c6aa85650ac6156c00e80ad0666280c0898a8b020212c4367877701160f842e28a910b2a105c2f38419027d2a560ee8d591aa2289408e8a949ab301940ec8a76952b07745128049033e355404585c90b3619140248d5501c6037c4d28a03006a017417e830906262a1c5418a95050211041674d5789622a2a6aac55b06da0dc46a9ca8b19522a1a681c0491a05354604b8091134a33544ee45ab840216ac1244d4f8d821882592c4eb09d22c92587c44308922c3a6a6c1ad03b22a9a6a5c097012233dc68b899693d7156c654832f13d60d245844d49835a27626a3ca8b08922c12304c60900e516f635785bc9913156c5218a51089232a452746998a0e157464486989a8b211c2c446bf8a52211c65f45af8b5e1afc2c4467798fe19da6a1cb09078a2c826a0c9eb078a27c269fc4370da3141c36886769a7b00f403e4d3b8d5e17ea682cd050bdd34e60258d1c909b135c4264d378236040c69ac08b00e234ce2e286ad0b7534c6019807c9a5f135c4864d2d80b234ae2b28563006600d408b4cfb86da0dc458245a38c92022c2d185ce8b4317ac2f985950b4216c43238cfa9a53166c693c5c9011534962758aa89a47022c2e285c90b2a166c2d8864519f733ec02a4d2181160b242e48d1f8d3a191268ec14702f1346e55f8d198892345268bc55b0b49345614382ce9a27156c1b683711a232b0c6548abe9a1f32a45854d0d949e32a45284c9d806e3272685c4eb15b518262de86af0c11342601a80569a0f1a742e94d058d3a1722681c08b0b92166c2e980d89a0313ac4e1460f8b42183a67fc4eb14a533f667e8a550256288267ec123024e28ea67dc005059133e60318065148933de04f8097138533d652381231455177634585dc8f7f067426e87be904b1e6c26e8798833f067c0e98ad0833f20940cf85650ac207940ec81c4999333242f54cf383ba08b2676c03d19bb05340b64825904a33b44e6482599ba038c4124ced99ae33b2678c6ad0bd533be35785d899db067c0e98ceb8aca1584674c1d90391326e19a855b19520d341a48b1316062ca4026836305020b646728b2f082e106464d4ce78d5a1902672c363009a049c04585c90b3619141634ce381161764570c6af0b8d067e0cf8ae08c1b022c30685e699c315942af826319bf074c13e4cd981c628fa66bc03d00ad067e0cf81d91562074c56881ad035e29d44fb803d19b2335c66ec0e501c6287c51f8cdb815a037266cc1d91562067c0e98ad1035a29d40d789f7043628fc01e80e319af015c4e64cd38baa1a2c2f84cc98d5a16c20cfc19f03ba074c54c8ad1030a05a453a46d3866a0c7a368c6c10d3116961a4832e8b3f16842f9419f8f361e2c0ec8ab1033e169426084270da21b4c2ad8793199209542cf8263041207740e98a9915a205dc2f7859b0b92334c0458091012e27dc4e68cd58066015a669ccb30636162c25a86c319a31ad4342459f95c2099436886d3199209bc2cf8ad0999f086c06e4ccd8be6022c2d085cc82e3156c662416982d2005c0b84ccb86120172664c55b0236047452c8cc5147d331e0a38176904b209451f4cc5816203f2661c1ef0116181c306c6ad0b89167e2ad809b03de181c30685950b3e17142f4808b19662cbc20b8419027e03fc66180f914b1330e07f81010206287c4fb803b00f932ce2ad836f06d61a4e5898ca9163d16a62d48692990332042a64c858032007c0b3430580720c12423c6bf0b5e1ac6358855c8ce3156c07e466d8a6a32122d2c2550b4a19b442585350b0e1afc2d7869f0ce20864570482584362b82338c5351326146c289854f08ea11ac23d88468cdb0f4433645a58cda16941e8884a8cdb156c41d8843081a19b459745a5903a095429d85870d7e16bc0ee869f1326146c28985a5108e11ac23a854e8b4b095440e853b0b0e1b0c2d2869b104a07e42ad883b1092264c2148507071e0f2441c461f86fa123c33845ad8b5a187a354c2490c42188c2d785a50c221a7c30e82010a9e062410845ab996618820aac15502ae149a2a8c3a50cbe15442d586a88cdb19b44258529197a09542058cc18d3e16bc35f8cbf8a6a1622656c6a10c271ad430945a78d46169c31a82688cdb210c20582551092135c2c586bf0b5e19b46564cbd8a6a154265dc53b0b11186e360861a9973107465bc65b0d6a19ba65ac6bf19671b043084c9f840618562ae8c9f0c2932c62948550995f0dec20e4cad87a610741be88328cbb1a9432e46638d82198a340c6a50c290f9600d801d085d0e4e128857a850b157435886b70b5e169c33186810cf60f9421a843709fa0a14018844d02860e3c1c982ab002618f435685929957161427986bf0d821a32338c54d083a1a8c352867087870f141e180ba99530a5c1994ca78196006c0b64ca5849e15ea651c68b0ba9116622884590a4d32862ae867b193f1a9435b415382a2054c2934c9d8622016a185c30b00b5326e163837f0c821ab432b4c99937e0f844e24c938522324a177c2ef192f0a3c16a4c9585f20b52182c30500b1324e1a3832a9923157413486b30d6a18ca647c40904a615ea646c3e5191715743318c898d821ac2643c5290a9e10dc35086798d6a19e2642c54f1907161c640c69f18ff1b0435f4c7d83f2095c1234343898e0d0a2a6c5290a99256e1bc837d12b5) (ReplayFast.packedGroup 6 0x84c3b78a49047e142c4ce8187148608740708a208a1702f42b1850b0a3a276431883b107ae28be01c805c93b334ac02b476f8d52035c109885f10de292412c823f1496086452181890aae295a354c0d70426292411980e5133a1dbc45386a914ae207e189805e8edf02f410980bf0ede29040b185650ac6044c3c0476f81ca267402b80bd0aca158c285851d008a00f41d881170c62224406087308c6302fc061876e8b2b0b7452640d781ae165412e881f0c6227ec10989d91aa1207e06b86310b2a084c12e881f145e27640718998945f084c06b859501be207e12e881f0abe15946b58d7104aa2c9413d481f82e2157c2b28d6b1ae2095413d8a2310a6057c0f8881e8a9f153c4ffc55d0d421ad435945f78d2a17da4ecc5630a16147402b803700720ec446e8853119e058c06189fe91f7046407d4631952a18c2306c60d027d230e34585ca8c63336c51080e31a1226722cac5950c62288446183bb14a9230e31880d71ad635c412a858314b215942af86c183aa09ea318ca950b2a18c41e6823b145d18c647d81710b2a27e4061885e8aa314a41c785508b2b22d406b820d1ad635c412a8595149208ec071899d0c430f4c02f4595952a16542b2855f1406074413d459590be15942af80c311f60f3411d827881af35b46708595116a217c13182130c42035c2b2856313f6044c05f87488c432a5452485ab148e1884520818503ba290a310ca950b56291c0ee80411486062c02b899c8b5709bc13145958b2a16ac0ae89d910a516ae31086310b2a1b040ec88c304de084c2b28561038a214c40f852f03ee057c2d546c19aee28ba310c59510a6262c2ca821303ee092431086c10c2208040b188dc9aeb14d42a74cbd803600540b64b258ab603f407c85650ac6006c00a80af02ce06fc08c45e78bce29ea2cac1f904261654592852f0492188431486c10c761844363820102c625f465d855b12de10341e88976964b16544538cbd19762c943614cbd8ab6225c20683d11139165629d82130a521654354854f0d422c9635a862316491aa624588a08b2b14a40fc86a881af05c41378671002a078402b8cbd01ae038c2ca89ac997b35e4072899a961f2674402c03700ad18c6109880503f218c2402c21310a607dc318c2490c421b0431887f183da09a2351c6a50d4517362e6808a8c3b292c0b88a3084271f042b2855f0426095412c825d0f9e1ecc13c823310161eb4294853503ee18743f882030c3218ec355854f090a20123f8c5650ac6142c28e80bd018602fc07287f10e1e0ec40898119007e05c402b899a8c3b08cc40585290f5a32f46568d7484272c3c6b68a2f1af20394109821b144229b44cd42138f821ecc0fc853b0426187435a8623049135e66bc81710436037405689fa9af3288454a89f8945f28bc0b88a488cb71ad432d4d7781be292454a8a0c9aeb14bc06f8202961f1f0458786210d8218443d680df1ae714bc0fb82029adb292c0b88a3101c6037c4d98d09141d32f61198cbd10152c3e58787c09ad709946b68d6a9ae335b44764d6f84de29226b6c25d04b2230a6b5c25b116935a60d385fd0d3a17bc6b3cd1d1ab710fc2704d5983ee08026a4cae706da2bca685c1a91933006c3384b2583f209741244b0f849207dc3d6483f83c2067c41f8d5a95bf14a40fb82490c421b0434f854e94c729142588a50907f07840ee819f107e29f40c2818b031a298c4d88adf193a342a570cc9913391046075841114a920fe41f81e10bcd2a56057867093ab2a544e8810113a92a56082810313f5276629789d8909b037c4cc483f83c2209441f884d14db19c4534c01500ad213602b8015199e21324ecc1f70b5520fe412855b13b220fc3cd882703163564075899d0ce2006c00a816a93b3135c0cf484d823a046c510482583ca16522ccc1a301162b842fd4595833e179c02581dd0a36144c04d85991ace2134033808b0b8a16542dd8a6d08e62a540118033006e00e467581d914be20940c289d914d20cec0394a5f94be35244ef4a9580ae1662536c19f00be0bfc17c8b24909b16640cf884d09d62a52426c5e7033e156c4268a6d0666006402b4a6d89d62c5a426c1dd0a26146c239819f0ab6015c02f8019006600dc1888ceb161e21341998a6c9acf156c1b3836d06e60dc454a8b0b1ac32c24680c41f082d2a562ad8ca9162e0be402f4599833e179c54a8d610b320db41b886ce8b33067c2f38a951ac2026c02581dd03b226a4032808b0b36171c2cc85fb1a0207a40a380650ab6146c28981a3096226fc3678ca9089211cc4264d01828e01940d58ceb034612c44df8d171a0135860ec8d609ac7038c5104d619ac2358c1b683711ace038c51a4d678ab632a40718a329acb156c5538ca9154935860328d609ac7062c04d859b1ac3038c513459b8096022c2e4859b0bde136c68e4d5f828e11240be4d5d8d3a17ba6a6c0a71a0529b66a68a6c9ab7135c3cd4d59830a062c4d04a5f836606bc52f4a958436076454a80dd002a02b402b8a0501ca26a22dac69d0b692a5654a817101ba0054056805713f63546072899c952b05c42b285630ab6037400a801d015a015c1998113152a266450a818b09621f043fc80e90e1d2a562ad810101ca26fc25883bb19321dda367c55b137e32a44dd45e7833e07746a88d59152a086c131826503b2)) (q (ReplayFast.packedGroup 6 0x156c6548b1315a233942ad8dbd14fb06bc6d28d68851734dc2da8a7d0516025c04680991b1a074c6eb428b8b6a34dc0b58a7d15e6156c199829104fe32a4659812700c6011c04585c90d3a191414581d31a6a34a422485e6851716d457980471b5229fc1458ae294fb156c199829104fe32a4659812700c6011c53e808b011a02642c18dbc94fb160c2e4869d0c8a32cc0238d951625179e2f38a7c9a6b2bcc5438d35157d339602382e10ab61034163837f04fe0cd4198416b82d633940eb81dd154133962da816b15e634dc659812700c6156c67281d9039e0ccc6d48a7f156e0a442248097031637445714d7d89ae136c69780e90f092bce0cf8af299cb05ac5508da71a6e156c0e9833304fe0a446728dd282d734dc2da8cb3024e018c02385650ab615841978333066a007c00c827f052235f40eb81d11b4e2a8c54e8ce50056025c6dd808b00d217140e486ad0b7601cc0b58a5e9afb34dc6be81cf1baa376604b80991baf375c68b8ac69bab16d42ad8d3719520ccc1488cb3024e018c023808b0b8a1ab42d885831b9f011c54c8b1315a22c0c0c5802b05ba01526bec5b51af935a601280729a6f0f842da8cb3024e018c58f8d69154e373c57381dd03a6025469b4dcf87c216d42fe4d698b6a0f8458f81d90b062b9a69bca8b158634d60c5859a8bfb160c58f45b580c6011c2ad8d351a6e35a465481db06662c2c555829115fa00ac16e8dcf1642345c4f8808d03aa077c5648a91035e051c0c581a100aa16d42fe4dcf80c6011c04c836303aa077c0f08ac915222bb40c581251b8135a669b8d3500c6011c58c81d503be07840ed8ac915222bb45558097028e062c0928dcf063635a26e7c0471b9537361b08047050e0b841644d379a6e0dd40ed81df03aa0f8409380630ab6373c654832f1a2e0d1c199827f1ba6375c02384e1087e34a45438dcd157d34a6023836f1a5237526ebc097011a278a6eac0470c8a17bc16482dd15062aec0a3818b02f1374e1f0812700c6011c6dd8a9d1aca29dc551808d004a0dbc0c58dd29b9f076c0ef81d5008e2a9c5618a8b012e37360c58dcc9b33025c1b784451b3137360a384e1087e103c1464d3783be07541f0812700c6156c69b8dcd19520ccc13f82911ab6373a6e9c2dd1b8337040454dcf824e018c6e78a8f158e2c2457d818b012e0dbc6e8c2dd1a45373e0938063008e02641b28ce5150e2afc0a3818b051937360238b1715862a2c04c8365028e062c6e5cd5b051934de0ed83e11a6d37264f681c91b1706bc6c54dc7801e0b1a69bcd371ac937160d6883e9a6b34d46e281e115d9371612181db155534d66e28d3503c236a269acdc507c203a40758063008e156c1b78dc706ea07846c68ae7011a009419783351a69371e1f08dc50ac6156c2b08dc7065e0ccc13f829106be01a40f08ce51b19371e0f08ae69b8b090c6e281db1b4d37161218d3786de0f8403180470ab637141ba81db154e36ec1978095004a0cd469b4dc587c2158c2ad85611b860cbc199827f05220d7c0348ce503b636ea672c06301320b846724dc383b62a9a6e0c5c90b6a01526dfc9f11a2e2c826dec9f71a2e2ca26c6caed15d6279c1f08d8c9b772aac4ef8aa907c2345c5534db9947e2bcc053824301e536de5188a351b3636826c1c5831b0536d65508d7d1555173e2e7808a9b3b090c25883e107c6366c0d281a7064226442bf8d9c9b6728ec1f08a349b632cbc1f086929b5f038c6d6ca3f06da28d26d5cd6506da2ac2349c55b0d2536a62ad8ae515da32a41f08ae69b4f35941f08aaa9b4b0cd41974da38d52298e5318a589b4312c41924d9f8b062aaa28ec5130a3a0f1a39ec1030e7936760a58149099e1a626cdc243001e0044079831d034d36660cb82e31a47011c6914d978b460b326cac2c705ba2c0a2cac27f052216541634d4d9a9a289a6c9cca9163136460718a3099f733ec5898369163d363e2e2808a9b1b345c5734d8b84ce090c4104d8999f229140a3828c9a1b156c1b5836f1a19361e5668455157d360612188fc9a1f156c1b5836f15ce33366548ae48afb343c58c428b88923602122c4b11206068c1918325048a15f4145469b8962240a146cccd02f10a2e267828b051a1a62283c6b50d36141a6bfc5f30cd6175c06c48d784b635fa45dc55b1176097447244d989b2235a6c2c24304bd360e2588b189b030b741644cb386e632ca682cd0502f535fe2ad8259115935f62c18ab09af70dac04546018cd618026bccd7914b106ee0a781ba9af3090c5584d77829e07226bac0ad199d35c613d823e8c9318bc3244d339a66022a6b7c03d037a053c0b34d6d8b8e022a6b1ca9d04862ada0ddc1bb035135462da85be99c3090c0d04cdd80ca0682461c8c301152c962948d74949319c4057811891f715942b1855b002a010401e88fa93f7096413446a98a16035a311c6b50c45142e33880af02e2038c07289f8842701040b640d781ae084c3548a470a1626740c58a49148608746b1450b8a1634244fd4b0f80823372354c50b13f634244ce86a91ade358c52581d514b20eec3b7c58314a91aa606b821303a6358c354851f0a2608a4521818f14ae155c11f46a981ae087452445c38c0219ac2e14631837e34f2285ca490a16290458786a901ae084c11f80e1144208742ab8a43031e295a285c6a901ae) (q (ReplayFast.packedGroup 6 0x146c289869308e60d9c4f58069022a35f239ec32102d605242d1824306e20d8c39e81df0b27156c199829104fe007420b81d5083e018c0238a8f158e2bec0a3818b00560b7402a85b10d5a164c2f58013198e029c10480dd14711cf62ad816b06660a4420b832f00c6039c2b285631606326c6de8b2905ba0e0408a873c8643156c0b58149082e1064199829104fe0cbc19a8ca90b4604940318047011617142e486ad0d3a16ec32b864506422bdc01589811bb2074455f898f13d606bc039498f85ce0dfa4c0c1490ab605ac19982911952105c13f8063024a011c04585c90d3a1914190860985120eec5194321808e182416382dd083e2bea0a4c16b0292052c4c0816b0b4605240a5824306da0c6c19081df03c50c8612a851f0a26263c0ea8cfb06422a641e2820d046222d24c7c2550aca147c289855f130a0f141188d6b04f623b24c2c2550aca157c55f827b0d0b099c476414b8ab6105c1b48363029505262d1812502d6018c023808b0b8e1abc2ec85fb0c9e0524342808513030edc5824685829205ac0f181df02d6168c03181251bb2051c144832103aa166e22584e0894f350c51c444b808e10fc146818b031e361a190cb13078a28fa144c12500c6166a0f1c3b7162505262d18063024a011c04585c90d3a19142e386af0c9e17ec2ec824302d6102c2ad81e3010a263c20b81a502920b1a0d2c2e10297107c58b41498bf6018c0088289034e129c64640858486049403183e31b3612c419081a7034a0cd4267800d028a052c0a481ab0afe03b407f806d0d3226044c2803d0109078e0f1844b03be2c7a225c5a300c60494023808b0b921a7432285c70d5e17ec2ec816b0ab6366c0ef8417058e0b843a641e39506168c0318125008e022c2e4869d0bde171c35785fb048605ac20581e315162b0c0a3818b034e068468e84c3085212d422586850d6a1b0c2c241e38b46018c09280470116172434e86450b8e1abc2fd85d9033609546cd81e31ab60b3a541ca8303aa2c7a541c5a300c60494023808b0b921a7432285c70d5e17ec2ec816b0ab6366c304841703aa1d3620f8b288c13011c6e845a3824a05ac031855b19b20c5c654832f06660cd400f82910b4616d40eb81db0352073c0d5874d0d262a1c55f8af706ce062c01589eb0c12374a3a6c55b19520dc41b18b031b7a373c0158d5100e516d62ad83330522105c197831704aa039c2b285630abe3594551837106c60b745588aa91a2e0e044ef811503aa09ec0818a9d04ce1d322d1c55b06660a4413f8ca9008e168c0eb81db039e022c2e285c90d5a1a742d886451b9e16d46ea8a868b6b011c16382cf05ba112454145a38ab60ccc13f8317008e35942d185b499b305ac6c68cd919f60f146d74cd9824a05ac03180470116172434e864519b2075c5538dd7076e2a926ebc1d7050e16d6023855b082e0b1c17085b49ba30b841634cd999b205ac6ce81cf1ba205ac09280631bae37661db8a869baf011c04583b71bab172434e85ef0b8a1ab43038047157e062c6e981ab0352006c0a081770412083406e8a329ba7099c0f74dd180c60494023808b0b921a742f78645058637445458d471586062c0bc8011059d374603180470116172434e86450ab60a1c1458417058e0b846ddc41f151d0a2e14380470116172434e8645051536760318125008e022c2e4869d0c8a2a9c53b8dbb154a0f146ce4dbb808e346266cc16b1b1a2c7c6dd8cfb078a33626ddcab103ae2a640928063008e022c2e4869d0c8a36ec58983c50b3628fa6ddc55b050e36ec1708dbf9a022ca26ddc047058d369e0e78ab09b1b077c6c683b71b2a36961b48dc29b1b049403180470116172434e86451b1a36540928063078a076c53b8d9d8b36289a6cac1db154936362ad8417008e370c14382c705c2076c2dac41f1551166e0538411841a340a0b5c55b0b6a05ac2088ca9161636546ce8afd15da046c597859b06e2018c023814703a611246c6828c95fb3674031812515f9367604680991b7d2bf6597855b19522c2c1b880470116171435685bb15fa2b242758b211a2e29f44f84afd8ab632a457e8b2f16160dc4023808b0b921a7432281d1165e2c2c1b88047152211241664d958b6a05ac597855b082232a4585837100c62aac0eb8a91089236740ec8aed024a36526cec16b1556025c0e78ac89b2b075c5488afd0ab632a458581cf1a4636360c58ac895fb156c6548b0b05ba0b8457e8c931641104604a84109a6f2a44597851b0a262c2c2398d2988922432208c5b502d62cbc58c836d1a522bb40ec8aab096210442cdc1dd152110462da816b165e0764555806301ce074c564818b0b3610443e04d358236022a694c5b502d62cbc1b68063008e049404585c70d5e17642fd864f1a52075c6ce8aaa9a5316d40b58b2f06da018c09280470116171c35785fb152234a455584b10486051c0d34d2982d62a442da8b2f00c6049402381cf1592062c27584e916422cb46948b0b05ee0e1c19a836d0116171c357864f09ae136c1908011051934a61b68063024a022c2e48ce58d3a191468c428b88920b3a0b5c09502d616d469b828b19ca2bcc659812700c6011c2ad808b0b8a1ab42dd8d2903ba2adc2758a7d1b1934a60e8828a99cb049c03181d11bb207442c18cb3008e022c2e4869d0c8a171435686570b76) (ReplayFast.packedGroup 6 0x17642e286ad0b6202a40a4855b09c21cf41218afd01e6003c006837908960c7c6a9473d8652195c27081db1b2a333422a82eb155d195e0548063156e04940ed81df153a29ec2c0c1470b350ca605481490ab6146c28982c30cae0ca40ee819f08e613ac0558a7a865302a432b81490652075c2c08b0b0cae0ca40eb814901522bda194c0a90cae018c02383290116049439e8af28653172434e86450651326e55b8ad1131b160c564465783c202a40ef8657024a263232bc2e100c6011c64d808b0b8a171c2e486ad0d5e1a742d885d90bf619144c78afd048629fc0c5865700a9263e03180470152022c2e4869d0c8a171c35785d9033605246b1898e9937326c17081db199b018c53b818b1ab634ba64dc0a903b62a72585c12516052bde2c082e100c6011c04585c50b8e1ab435785b10bb217ec57b8afd04862c0e2758af295fb0524031804701e60004006805503d206822c0c55b1ac616045684af7953a13ac5584993956e160c568432186422ac23dcc2430f7102a60e880a89317160c34d437f86fe2bb234dc55b16162aac5978ca904861a6c58c474d8292018c5978aab15fa2c64304c2871b41160626b890289b304940938aec8153074c05442459a0a022a054c1490ab602a412281d51a9212cc6664245815205241228aed03aa12cc57283c51b210916054898b14fe052403180470ab6049c0ea8af30116171c35785fb0c9e12cc5728ca915ce073c5508147048912ce5798d3514fd078e0558af2815318240a4855b0a3e144c05484b303aa16043188ca9078a08c46d681e31aaa083426c46318ab635822c0c55b082e0dc43a644b38ab607546598b2f06e20db46c98af6815304943048063008e02a40ea808b0b921a743228447034a37640548609024a018c02381d50116172434e8645088e06942ad841708160a2420f84a6888f156c6df40a983aa2c0c0928063008e075404581490ab602a41618ca9088e326c1218d831205111e0928063008e022c2e386af0c9e17ec2ec81491b4e1a4c12181471b360c7c07881a1066a01b407f81ab010627da054c1490ab6146c289847315ee02a4055c4491a4902a62e386af0bf61764092814900c6156c59789931b4e090c0a3890301e606844808581015602a426184470d3112ae48180f3095612cc2c080ab01521a62304c60914fe18c40a481d515e60dfc69ac55b0a36144c161844908e6349626b897295f7190c541c6af0c9d1826304836306ce0d840ea86928c1318c41db81d500c60494023808b0b921a7432283290c122a1a194c04705c20ca24c7cdc701e518c61ba814900c6011c2ad8a8319b2263c5768a7f15ca049c6548ae703aa2bcc04585c50b8e1ab435785b10bb2193c692827f002218c416b8afa99b3156c1b283610af9263e54181d515ee018c0928047131e022a57dc2d5087e014c146498f8ab632a42e386af0c9e05240318afb1a6a263c6d08cd89a6b326c6d34d2f808e022c2e286ad0b620154001828c9a4b36840e78aa08c63156c6548ae70292018c02385630ac209fc002800f050601540778ae3031e061c07f8af114ca0bcc022863106b60aea66cc5831631326e2c181cf15552c0e548858315312bee2e386af0bb204940a48063001e03cc07782431b4e0dd42b1855b0abe108409a84d712d52bde585858316252a0e031804706c60b840ea8af715da049c5414af783aa0b841b18063008e0494541c08b0b921a743228328931f0dd42af8563084205242ad8b2f1b4e260620d8d8086530b0c16382cd04fe0a1c38a8d47163d05ae092814900c6003c14380f30486370a0a4c09502920ca42ad816b082e107c1db8b088b4707845794149865205ac0a4898115e6168c0e983b7130926060f085a3865205ac0a4837f876e2b92194c16b0ab6105c0a483290b4607741bf4657800a0b1a2d1c329029205ac03180470b462bcc1b886568bf3112469745a3865205ac2ad8417029207841bfc41f15d50ca61bf81490652077c4c08af286530b841b1837f0ab605ac20b84190292018c023898d15e6168c075808b0bf20ca22d1c5130586146c23985a2931b0b841b1804703c2076c5508a7f156e051c0c5898d058e09fc143871515cd2636323866b0be6356c0bc437f83a205240b58063008e0754579837106fe195e0d286450d3a172469a41a586e20b0c2ad8417008e195c13f82870e2a351c0d282cc8e2b156c199465786e2156c20b8047059e11246dd437f8292075457983710ab605ac20b841900c6011c17087151a6a0ca61b882c30ab617142e486ad0d3a195c322837f058e0b3419a827f0652351a38ac2e102920b0c0ea8af306e2144c28d847300c6011c14382c70c8a1a742e4871501d6022a4c2c4eb157d26060ee873d89d62ada38ac4db1a5d17e62e4869d0c8a0b840238287058d168e697844909d629ea190cd251539052604a8148850b083425888b4810b17642fd864f010905262ad85a30486052418b8ca906421cf414281d103be261426f869288530d9c0ef8692850b156c0b58333052232a457b898d04fe0cbc19a83170336102c03180e70aca158c2b08a871302134c0ea8abf050a27ac03481af039204540818714850b062c0a3802b008e0b9c02a85b10b661ab435785eb0bf218fc0bc81a703420ab421484c308ee0a124c0c55b19520c5c07385650ac6)))) (q (q (ReplayFast.packedGroup 6 0x2a40a485650ab6157c03e814b014a0bdc007814b19660bcc2ad8d4915e62bb465483710c61052e0ef800f029605ac687837e82d705ac03e80a9029215942ad855f05ef090c13d81e384ce23920a5c1e302d601f4007855b06de052c6808aec8297003c1b7836905e602a40a4824305ee164c0a542f7833615942ad85611632345c0e489f1035e208a0f1c07d001e0bcc0a4855b0a3e144c57581df04862a3c0f18b0919522c5c1b584a71a86083411888ac83c7003c0ef82f306d20dbc58b8593164105ae0ef80a9156e01f400781490aca147c289855f02d62afc2f3836b15920f1413d823111ae22ea0b5c00f05e602a41b4836f1586164c564407d801e0bcc05481490aca156c28f85130abe01f465980a501560dc41b68dab03ae0334318827b19520f141188ae701e3099c45d40cd8ab615f2055c5650ab6157c5798ab103ae2a6413d818b04ce1f22052cd1315a101f600781db154201f46b2831706d63634555407d86de36942da8aaa801f02a40a480cd001e01f40cf81dd0652020e2ad84d70ff101f60f0800f819a0bcc0a48063008e156c08d80ab03ae022c2e386af0bb217ec327816b03c60bdc03e8af315ca32a457384b11b420c8c0078011066a03bc0d180ff035606bc04189e680fb046c031855b0486240c07980f1001a029405380ff034206ac0d781ad13d601f46db858309621a6c1e28b0485ef078c0b582f30236018c02380cd0116171c357864f0b8a1ab42dd81490ab60bdc5758af30c122b9c68b8a7d13cd0bde0f1816b0236018c02380cd0116172434e86450b8e1abc2fd85d90292156c121890301e603c4007800d014a03fc0d081ab035e06b403e82ef89ba0b3a03eca1f13ee29d4020807c83c702ac0eb8a9f0156075c550811b015205242b2855f03c6095646b827b1175078e0eb8063041208746a6416b83be02ae179811b019a052403180470ab605ac04585c70b921abc34e85d90bf6193c2f780ab03c609545758ae514fe2bcc654818b15ce34746d0843f05060bbc571425582920bcc08d80630ab6090c48180f3001a06840d789eb04aa355c54c42558236018c0a4824301e60284023818b198e347410484db01ba36e20f1c0ab05e6046c031804702d6022c2e5868b0cd2171c357864f0b8a1ab42d880cd0292156c0f18aeb15ca29fc654818b15ce09541778ae300560a0c02a831f05ae0cd41c283b70832104c57642558116171c357864f0a36144c21f846b051a0bdc25541e3815605ac0f18a991bb209520f1c0ab0236018c023816b019a05240c5842903c6136c57e8b12885302ac0b581491562359418b8d9d1315078e04585c50d5a181c122828d0412050446b81a9035607ba0d2c07d13ed02ae289816b0a360b0c23981490ab602ac0f18a7e81570bcc0b5811b00c6011c04585c90d3a19140558a99034a09562c18a90815705ac08d85130a360b0c23981490ab602ac0a480a905e609541618063008e022c2e386af0c9e171435685b1019a156c2238dcf165e324c6cc8b1f16660a1c181842884ab144c28d82c308e6156c54780ab165105ae08d80a900c605ac12a85a30b0229fa2d1c063008e022c2e386af0bf6176406680a90292090c07980f1001a03fc0d081ab035e06b42cd85a284ab095408d816b019a076c6b28a77199a0b5c03180470116171c357864f01520524270844b09570e1c00886d282d705ac066814900c6011c04585c70d5e17642fd84ab14fe090c07980f1001a03fc0d081ab035e06b42d1c9dd1a7a2972255c5c90d3a17bc023818b1acd05ae066814900c6011c2ad825503b62a84092808b199a171c16b82dd0d5e2a8c2ec864f192605ac6e18429863e0cd41c3425585e6076c55440cd85e602a40a4855b158e033412a8ad103ba29ec2148abf0bce076454e84b10ff2063c56682f700a624ea214c1dd14f62b442b2855b0a36144c2b082c3089211cc4b98901155e066c258819d158620f468b81c884ab033412a84d30b45033605480cd0e7a02a455b812500c6011c066808b0b921a7432285c70d5e193c1798ac70ab610a40eb89931a021d32214cad1034a326a066c0a9156e04944c4814900c6011c2ad808b0b8e1abc2ec80cd157e179c0ed83b7153a358c2558ac8819b02a455b81250292018c0ed8a9d1ac6263c07980f105ba028405280ff1576282402183af01990bce05481490ab6147c28982f306c60d9c1b08cd90d2610a40f085e70f7232a41e28ae71516195c6c647b986ce0d8c1b0869319b205242ad8a8715ca2c140c581db0f7216d232bc231146a090c10688ac8bcf156c68842f38cae26340cf84eb05e50ca60c585e685e70ca40548657131a07740cf898500c6039c0238a7b05e6022c0938cf5078a2b22179c5c70d5e193c1798aaf83b22a72179c55b19522b0c0a480630962368419187f90506063c1bc8abb159a0bcc49d498d931a13ac32b8aaf03ae018c02381490652263458181250116171c357864f0bf617642e286ad0b62039c57b4aaf8cae2634581898d09d6195c194898d155e2a6457ec3bf051228fa57bc693156235e46cd8afd06f20c7a557c4eb16252636054865706521cf655b8abf15a20edc4c6465783c2077c1948657024a048c26c8ae5078a28c232bc3290152018c32b8a7f03b61604550465780c6011c19486570116171c357864f0bf6) (q (ReplayFast.packedGroup 6 0x2c7c0258147014e083445a84dd1afe05f2035c2430a3e144c118855b00d605ac48182550962083454c416b80d60edc1f08db3041a2a42035c2430ab61b8445688b506360954258831d014e2a640a3828901b217542e9868b0d3a16742ff85db00260684076802300d606ac07f81a4829303540ea820f0a26003c28d8473029205ec4d941498a26075428d847301aa083c28f80850462090c0a48a8b146a2c7c6a3820d1165052606a81d5041e090c28f8513010a08c428e81490ab6105c1e7805e8293003c4d2899b050a273206ac1d5041e147c289808504622a845538a77144e2ac410680d5076e367a06acab1130e156c28d8513154a11cc19188b311aa237c044c24107c615fc25684a50d31021604481d5041e05ac1e282c30292156c0428ae71b522bcc25880cd05f234b405587770206279a066caed0ac6156c2af842115d6106c4b54085878a0b0c1078cf9041602142c180cc810b090c1e282c301aa156c1b684b10dca240c1f080850d5e171c045808f013a27c425382f90155082e12183c50586156c6d8820b05f234b40558743020627da105cb2f0ac6157c105416b8a26146c239814902d605ee5738a7f15ca2bcc25984490962243407489d90f0905ae289851b08e6090c0b58a8b160a17e458f416b8776090c0b584b10b0634da0b5c5130a3611cc2b1855f16262cbc1f0817b02d6082e210820b1651083e53180d68417156c4c041bb883623f20bdc55b0486160c4808a99088a2cca0b5c31109390526007855b0a36144c4d289b3137e273412184b112062b841e284731a5226ea044caa703aa2ac41b68a770096003c4d48cf90112022c0478cd513bd02ae019805a81132ac41b68a770096172434e86451b6a0f14552828706460b3a041c41b0825003e04181dd0ab605ac0bd8083001e02240ec8a44811305240078a471486062c2ad816b1952293c18b80ab0112021c04186a9008e146c28981bb033e11cc64487bf0f32347467585a11a2e0b8452941bb83c2020a055c083012a0774285816b0292156c6548083001e011c5218a4f148e062c055819f06e211240ec8d8882d7142c04181d903c215f20a4c1d30107003c17b81bb010605240eb81df023e156c654800f0b26156c0bd800f008e291c67c8a59012e0dc404585c90d3a19142ca87148293047c2ad80831952003c0b581bb0106156c0a4817b81fa052e00e8332829302ac18b800f008e29645238a4319120dc404b818b0e2a0a4452682dd1a5e168400481788157156c654800f008e076c38a801d052219c45268a47149e290c522802b05ba025c0c580550b621ab42f58d668107052c04181d70afa156c07e80af02e20ca40a5808303ae15f42ad80fd015e05c400786a903ae0522041c11f0376052c10580830ab603f405781710652052c0dd820b010605c428f85130462003c354820f033605ec052836d063602aa0bdcd0b0ab603f4057809502e210a42cd85b500ce011c04585c90d3a17bc2e286ad0b7606ac00786a90316330c26a88d7051a05ec18c8003028608340398a23037a274a107c391041d020e0078a59148e29445278a4300ce0db4145812901060f14510428b8316025c00786a9008e0a2c510820d09aa0912145c00f078a1dba105c14b0416075c2c0857c829309540a484b106fd09562238a3e841706ec0a5850b058633ec0078a5914a2290c08f8067001e291c04b828a8297077c08f81bb04160bcc0b8855b01fa02bc2da84e10ab606ec10582f302e2025407e80af03b60284023843f0b46062c0a58d1d00ca051c2f9844b0cd6175c12a8a35041a036212ac51f0a2608c40dd800f0d5215942af831b04a9168e0dd859b9456038450442f3801e29445278a43076e003c0ed8a45028e019c523809701062954686859a8417077c1058171023e06ec04a855b01fa02bc0ed8329050e0da4033855b01fa02bc0b880470116171c2e486af0d3a165c2f782f30b4616d651280e11405168e2ad80fd015e02840b88047028e004c0138a0913f2062c1068cc685e7156c07e80af02e2052a105c00f14a2077c0dd800f148e15942ad851f0a26157c521820b082e0eec20f83cf144208c4529827b041a0b8413388b88417003c521818b03b629140a3836900ce025c02380831b9506ee007855b0376292c179861c83770744007855b0376082c65485938666293c00e80fc8417075410581cf0b03156c07e80af02e2083c19483918ab603f40578171001e1aa4258814a841f156c07e80af02e210a2105c1cf0af906ee0ea800f008e156c0dd8317065e0ccc19a801d04fe0a443388a4d14b2290c644802b05ba0dc416786410c86191c35686af0cd618f42cb85f3055a0aac0e7800f0d5213042138983008e33e452281471a3a357c009818f030e083c10583911a7d06ee0ea850b058633ec007804714b2290c528857d08920a1c0dd82cf1482191c0a181870cd617cc0bc457d801e368a255c0651a05111e2588a26885328fc1bfc0e1143d0ca651a80e114290c8e558844914ed0bde30e8a4b0ab60bce07e80af01c2283a0b5ca4f02e203f451980af01c2284a0a5ca270293038450240a999ce16c2041c129025a28ec0b88a54801f0254007407d94fe2bcc2ad851b0a2611cc572844912e5003e0a480a9001e01f40a5819f03ba02946aa818b0105052e0f0807d801e) (ReplayFast.packedGroup 6 0x14c42ac42418ab60fd2041c3170105083e00786ce8417003c4e641e3801e27120ddc00f138506a600789be834b003c4dd41a1801e26da0bdc00f135905ae00789a882cf003c4d24149801e268209fc00f133504460078998821f003c4cb40f1801e267206bc00f1365035600789c8819b06ac0b340a58d2a180a045c1110af2043a044c09b1ba50216335862c8107074c019406b8c5e1942019c03314da05c4007899b152a213202cc00f136100ce019805903ae077c107403380b2075c00785650ac201ac04189b315ce2adc55081df15e612c4042808900b600d401b80331a56071452f89d50e3502265798ab7001e26cc18880d4810b020c02c806b03be0212041c55f0aca01ac13d805903ae020c5618aa704ce090c47681df09ae2c7a041c05900d6157c2b2827b014a035c0788083019a0292041c55f0aca09ec0eb8a9d1562099c04182f90156261c2b285630ab6045404489de8107075c552808b0066020a045c36d19f2049454e809b009a022c2e4869d0c8a0a1c13385650ac604544ef810305de1d62078c05900d6157c2b2827b014a075c06b8321019b090c066805681af077c02c40cd8ac6156c2b08035006634ac01c89d506ba1d0c3a483190e7d02960eb800f135a077c0664083861e016a035c1d100b30164521804b14a2019c0358a4b148e035c2b2855f04f6047c133809b010602941078a5906da03c409f8cc3035613540d48141051903c652c8cff148d02965258a4301ae147c28980a506d20c6c527814901e1029604d811f0096019c04585c90d3a19140528a53027e05aa052c4f109c2295c21f84551a2a293a041c06b00b2292c2af856504f6290c523809b023e29546868267001e2674041813f02d6083c52c80a509d2295a0b5c04b09c2076c21f8d88827f003c4ce8185031a290464e8a5681072954007899d14a2035c2b1855b0abe158452984210836246418c891319aa0d6a02cc05900d62b9c031811b0106352409f8ab7013629fc025808b0b8e1abc2fd8af3001e26cc042816b014a2a820b5c00f1366051c25881a3035a06bc5328cd713cd04fe5798ab701ab13a457840a58aca15841888c9d00b6005c01981cd035102165798ab709d62baa041cad514fe0214041408f806e016a042c55f0aca09ec2ad851f0a26105c1e883bb046208f2041c11b0abe159413d806315da0dac1f0808303b62adc04d804b0116172434e85ef1542021402581ed1acd0216550800f13662adc02585650ab61584472891d033a20ac66181c5031a327457840838236018c55b809b00962bb41b5808b0b961a2c33483e101062baa02cc55f0aca01ac13d8059024a003c2ad8085137e2a2c5618b1f0096099c2fe8b1901aa2b0c04d80630aca158c2ad89ed022a040c3ac841709be106430640858abe1594035827b00b2023c04280a5001e156c09f80d5134904fe2ad813f01aa0494031809b00960db404585c90d3a1914007828913360f1468c89ba827f003c2ad89cd01ab00cc0b540a5881615942b1855b022a105c20c812500c6099c04d80d513ba040c36480a481ab0494031804b014a040c4fb836d0512022c4e985c919ca3502052c55b027d02160358059014a335404240a58abe159413d8563022a156c13380a50b0626444f8808982061d4439d80890eb102962ad8b2f13ee0f840818750811f29ec0528ad10b062b240bd804b024a018c4f1808f0116172434e8645051228ac1e28d1a819b003c4e689a90962090c342405983b601ac0668aa70486003c4df8ac30aca156c2af827b04ce0354019816b0ab6239400789bf1632103402c88e681ab2a9c56185650ac23722066c0cd0ab6340406a417b801e33544d64149878a08c209fc13f0eb21d442f4831b118503562af856500d609ec06a8cd50aca158c2b081c9022a0524121817b03420f846c589f08343156c0f1417b8ab6278c564810307c21d0a0a4c55b153a277c555810304ce0f843a840d5801e156c4d489ad15c2090c0f140cd829229dc121806b14f603542b2855b0abe09ec066803304ce23941f0816b1521052603580d50aca156c2af827b019a00cc0a4816b882e01661e780588293012c09280630292090c0a3817b0b8e1abc2fd81a1035605aa0bdc17b158e2c8404d8d7a82f70d8404e808a82d700cc2b185611a620204696830906b105262af85630842156c54e8aab1552099c1f0841b123103362af856500d609ec2b1851f0a2615841ad811502920eec11880cc8293158c2ad855f08420524121816b07c21d0c47e813711c905262af856308422a744ef8aab15520ce4133841b122503560928063001e26944e189a9135a012c04f83610116172c345862b0486049400780d504ce361410683bb133503362b285630ac20d6c08a817b048603340d2820d151e05244ee41a5947205244e9417b955229dc4ef8a270672040c106873482d727c4590814982060ce439f40d58abe158c210800f0ab62b844e281bb138503362ad88b5115a0c644554085801e27342c189c480d7073c035407d9a6601ca035c51b0a2601ac0ea820f024a048c26c8ae714fe2a845798a31078a12c42398ae500fa1124075890c80d733e404281d5041e03540a4806b15ce2bcc25883b7001e26cc161855b1b52033417c805b006a00cc69589d50eed01ae28f85130462090c0358a8b146a))) (q (ReplayFast.packedGroup 6 0x20f62a182330dd120ae06f8b3e9047150412a47f98d9a08023f0c0df16811b1607180e5177515662ac817c8b132d0c06f8b3c87eb16241fa86c48d8f09a422586c68f7f06145b1424d84a609323dcc0e301ca2ef23c2cbc51792065c59c477787fa15ea3b7c6991ae51dae0c581871821177600882ce8b87199c322450b8a1605e22e0c14302f103b601c8cca8003090c0d785c101da000400685c28b83177c2ee86010b82137c001806e8eb30f84079451f8246147a3a6c39d053a149a084c10901a51d2618d83b109691cf639e80bf01861daa39ec72d0182223239ac5370a991c6e1ca85490a4d1be62c78ca48def00d402e46f3884e10d234ec4fd09fe1a72334c39b050a19a41e34667898a121c153865486ff1a3c27b434586360dfc1a243ef898a135c213866709690d0e1f783428de3094c268807b03911ae629786b88ddf2d6461482dd18551a4625686908ddb0b44237453f8a7e1ba62c682548dcb06cc5d846e398fe161a367c6cf1ae51b86204835a8dbb132418e46d99782040c5cb46d78d42184c6b946d384061b3e21486ab19611b3619c86168d9307d405f82028d7b07d410146bb8a52097433646b98c2a0bba35bc6a10c260bba35ac427086d1ace248854c8d5f122421b46ad8186080c354c6990d4b0e3c1d2469d874a1a6e10186998852198234ac31b0b5213ca349c31b067210d22fdc3690bf516b62d686aa8d1707dc64f468987360a22343c10502022eaa31fc63f05ed1a161f883a28a9f14a42a7415b8fde1f8415287d482b305640ad8526864b0da414382cf15f60c92341c36d050e1124167467d865a0ccc1fd862e8cf704b46934675871e0f9a339c1eb192119ae27a86358b521a9a2f9c36305c217cc166462b87c20c7a2e1c1af0b85189e02080d08b8701bc2e18cdc8c3b35440374607808a05b2301c42b0a8e149a25dc1c101010f8e3408634849b102403d81188497092c3d784891145092e24884850f5506e62c6857a820f14d42a840d3815e03d2067c0d3002a033a052c1b907c6018405286cd00c6041c12581350de1092e05286cd0c561be41ea86070dd906e630e86f30a560c82052c0a50dde18ac37c81b90c06030c36e41b9879a1bb2052c6f3098a14ac31586f907fa0294298855b097615ec2c686e900c6019437182590646111c12540a580c6019412986d90dba1b8c0fb824d0c4e029426481b889771bcc29584ba8cd30a5c16a4667886a19962568686858314bc18d42b985720064160465f863616a427b43f187e20c8225dc4bd0c5212ea315c65f0d4218aa32fc6f3098a195e294831c8cab196c33c84350a020e8a25cc4bf0971194e1cb82668ca315241e3464f8a9208aa315c5350c561532326c6250d0235ca25cc4d709711916337841c8c83139c2c243e9881a0fa2301c06300ce180c1c786650c7f19741d2463b8a6a32c231cc0c904cd18c61cb82848c5f0e6c14541b980c2019412882530dd21b640f581b88c5b0314083462b89221b5a314c3b10635187626286f28c331ac40fb8d4f049918360fb824c89771bdc379806700ca12ea304c9ff1961181e06286dc8c0b1a8c65844bb884e12ea301c38f07d517fe02586471a3e167c693800902f117f62bb857906b117ee14382e30bf30b242f9c0a900a917c60158097032e0ba402a45ef880604622f5c0b101e917a6268835c861700e41854093812600bc1a08072845f0c3411745e7805201522f2c42f0a4d178e203857a85370c3c02f429985360a6429345d98c920b1a2eac30f071509d613a857a8ba729a466745cb880a15ea112c281058d088611282210a4d17260fb82468b2b09942ca45c7875e0af22e2c15302d916d62ab84a284e309c411f45a384e215ea2d0cd4f0d61167600f82ba8b37129c2e785b10c92015400282c68b2f0ebc16042f380aa33241794595841208d22c9c445038f0a0416441c3838e15dc0e14581898a0c722bfcca1087515f61a98080852b0a3c15e416f803605ba149c2950526149a2aec32107eb0fd420e43ef87de0c822acc5f119460362117c5570941089e1138519045d147e05380d880fb018403e428d80960a32122c04b0489147629c8ade8a1701342d044df80ca338226ec0670c1113660208ca689ab01846b444b3801e2b8202ac04700a910e62958438887714ac21d40ed80c603b20bbc04b02ed01ce0308072834701940d140ef80c603ba079c06301e50b2e02682ca85930134164406f80c201ba163c04d058d0b3e02682ce859b0134166417d809605f20bcc04b02f1036602480d8863f019c18f407180c201c21a1c37b068508162978204840714bc10142078a5e081a1d4c52d07510e9e29683a6874b14b41d242018a5e08020d3c065034d0c960338324874714b41d1443d8a5610f221ac52b086910de2958436895b1a9433d431d8d6a0c72253c6ad1b1d1296356864c889718ec31c44478c7618a2214c63b0c31106631d8604882718ec2f243f58cea19ca1f9c6750ccd0fc633a865e87df19d432a43e38cea178a1d8c6950d110e4634a868286ff1a5432943398d2a19f2009c6af00250ca6357863e86471af42ae43218d76157218ec6b30ab90c6e35c855c85ef1adc2ae40138b2e004a12fc243024a097a179c04b198d0bbe2978d588517156c1f842898ab60fca142c55b07dd099e29983b084ab) (q (ReplayFast.packedGroup 6 0x20fc0d7816a9493292408a4b098522008248ec1d91239068e25881a28a0f1c5401943df8c46141c1ef82488c5314bc3144b05805217ca462c54715e6149a45bc8b711892b9612c88a88ed72b945a7876b18152c0e0af82ee95fb08b405a852695f70b7c1758b6a95e707ec57d457d807e15f21e0c3c1076a149a1cec39b07392b965798ae495f707f40104a998a6a2a6257bc23f00b12316477825d11892bce0c8818516b12bc65b98c41031630c2576cb7301c62fca370c07b0dc12bae2a4852504511866297861895cf07b43d44ae5984a1dac5b04ae383fe0a4a570c04301a122de12d8259116d2b262a181fd0451288e5648c25031e2d822f4c4090bd10e761fe8284853f0e7414f46b78d6e2c92366c6cd14452b7e057811495a3155c6284acd898e0c8a564c18d032e2d62563c4d719552b0e2a2846a887b10f41004abf884e12d255dc2a915751e460b28790940b19e45024a8f951e1ac255dc2a7126526462948849132126b62a28527085710ac4d64ab78566099a4f6c52b13d927c629a89f088771334295816505ee12b43408207040202f4281843b04cd269624487fa8dc7148c4d244a5894a16ea346c6e30d192ac61e68890955f039c089416f808205ba555c4fd07cd284e061865d85ee213c32e8a12955307b424484f4909312fc424443b854210ea366ccb5142912de21384b68d6b058c50a86cd0d691fe63fc86b48c6f18dc13445c386fa170a553c0c314fd2a9632a864b05d92a8e1bd865e946714ac5194aa18226045454fc03b01a11a660618698953b030c34d4a99990632c231bc5a90c6d2a460f484f4951f198c1f3499985460ddc65c8998951700fc08b482d83d613d2353c6a7105a07b43ca46a783d61a9a543c0c3109d1a9e0f487ca8b17135c29d8584889b0c74361858a87231a9c1c8844c8ddb15143764a7f83ea213a33acc8b0ce929f60fa8539042129ee1bd837d10e529de1bd84f294eb14a44c5484f8a5e327a1aec33306b918d631a8b24906b12fc42746c7897e20d22c3c6c70b0d19ae3358b2494db057c50a4a3b8a7228ea427c4c9109d22b629a88ac909313242628848915b2c9464386a10a0622b2238c471164929962068d4494c705940b1879494bf05940b1879c8c1314a43044a5d80860aea52cc5291321295e0af87fc94ab0fe41cb8a53808a01041334a518a5e0c722d3c5a70a991e360b281630f19293e65086f2949b0e3c3424a4b8186278a523c5090a1a11a2522c15f0fdd1a6e34d83a88f23058c3c84a438a6a28ea520c54704591a162968684947f0f4c43e44798a6e11e250ac1f5040126264c4832292bb0594103483592ba1334265883492bb2124267895c93c71a7450a429d853a10ba23cc4790a990e9e4f183a6947714bc30443f187e20ea251cc8a109161eb251ac297065928ce21384c1194210da3a4c42709821d22518c5450a4d1d7e074875e8c7304d43aa4625880a0adc31c46058c4a14d43024a2b849e06e2513c5290a56228a306c0e70c1927b626289ec944b007400c80d08aa314d40618550944714ec12d858694431514239468b8a5e1a2a50fc0b101ed285665889e78d42184c32d89e6942714141d248b5916a2c92507c3f1074d28266688a058d1e13ca501c4270d5d11c623886a093ff02c41e349f9873e036c32849f7803205b20dcc531037127c66608cb093db12144c549eb808a0d7a314c5290a5a224a25cc4b9097e18a234cc3a90d32081a4f3c3a513c7141410149918a6a18224bec4c512f9262e4ff8b249297131425f88a08cf7012c33d45f3813217ca357c4c50d5d240e1ba894a805b00b44c547598096264238dc2e31205049e09387588cdb14cc38d44dd86d213721b0c5290cd90c7e1b0831e91ab102446a49df8162037226ac08d09a90296031855b00ce29446548a4f00ca29140eb8a4303b6296428d851301492776197832d072e0a4413349d98892000a052c44908e60292357c1630d5d27560f2827c93a705340c149cd8a4611ba4e4c0970005142e14082ca811306b404440038006142a4e2c14702f9270e25f84c7098a25724dbc487136d26fe243847d091e25ea4a5c2e1132d252626d84d712911f764a5847b09221f724a5c7df08fe252a415c82b168926ee4db894709221f6a4dbc493091e201a3e9c2a9054e1f4a4d9c397051526c62938293135b10b401049a98a6a32042c2431f85060cdc18f472d8162333a38cc9a90e5a1c4c0b187188e5b057c0b0872c93531bf438681650dfd26962a284689343132c21a499d889205e24cdc40504cd26661c783a292d7050c4b5450f8a1e14241e34997932e0b9c1748c70932f31a41758c6a93270ba457a499180ca051c009498f880a0e54133490385be240a31ac63509e526362a283c6931706cc039427584ee09d24c4c429040d261e1f08bc0930b153465682029307051c1464981899a0594103843d8d9a10f24b9ccc1164901f6016807c92d70614146493b805e06bc03e491d9b8a05aa486c0830351240e16d8b7a9203109c26084368f7f1efc5ae48fd87da105a476c0e317ed11c6309820688db11c428a846c91cb038c5f748df85ba314246bc5350b092356268807b06bd230e12c8cbe91770a1c18f48b58d4222b630982009157058c17746d78dae2c922fcc84d16d5000e00880030bf1213617082e7189d) (ReplayFast.packedGroup 6 0x2e440d3878b028e006c69d80cd819a137a0d3c18b00ae2cd205ac051174e077c5c8804b01622e340f08b9903b62e4c12181d5172a026c6668063014200742f68d5d19de33246934051834e17b405a8b9503a22e4402580b1171a073c5c98147199a018c65c8d6d07862e744ce82c900a22cd21e1c0b5172a02c40e98b9901660f0c65f41a781622e3405a8b9503a62e640e78b93048607445c88147199a028400e8d3b19de069c07984b1198d02d605a80b3003627444e785cd1722116c5ce846701b6060a22dc5cd1722026c5348b35003602cc05a845b172e02c45c680b3016a006c10e84630305116e4e889cf032e2e945cb821d0306116c5dd45cd8ba6026c1dd8ba306e617322eec09b089225ac5c784eb11622e822e6cccd009602c45c680631a4e347c2e6859f077e2e7422485dd13393336058811b1719332e04a8b34999303cc1b48cc787ba0ccc5cf4cc186660cb41fd828a997f160c5d14cb9816602c41b9837117460f0c5ce446788c2119c2934463939e27442318ba706e210fc03185450a4e114c5d282e305fe348a231c45f08c532de08f8b98996b062c5ae4cb389ce0c4c5d24cad8b3e2712655c02b1735329e16c82248b270b5c1898309174a164c5cd4c9d81c62e2a3c5cb93171e2e540e181ad0f1532561b88373173a0edc5d14c43877e2e72404c1d71725156604c8bb085f30be44048c948a1717d4324850a82fb0be45d0400d89e22e82004c2d705d20b541478b9a800f04a4024820d000e349c6818d5d001a05f2003c00700121562605c43f05ae0b445ce804d1b2d147e0e881d317222e640a3820d02fa334c28f4c0999920152555c0e31669275e071898381ba2e2a474c2e1083e2e82460c0651a4d22fe04c8054859b0dc416648b380ca260a458cc9d09d22e922e9c18d030a062c5d28b8f166a13ac64e8ba08623027c0c582e113b10c2e1a38b9a85ff046c4ef8b8c85930b245d28189100a2e3a164c05f05fe2e741858b9b00ca012c224837105022e5c2e98b9900be0b5c18882c915562e8236cc44905020dc4167464d8c9a2d0a23fc47f0db1208641088bf04ba23a2410c25b04b222c240dc8c104b6096445948199032206c12e8820917b22f412e88e6902329bc533834113ad1c5e579864e8e27204438b80c30e25204605f80c110210d66204835891cb23945b44b5788420f6a4dec9b5169626f25a6c01905a92d2e01f85330522310a578c531047e282a14ac03f05291db63b68c1d1862061c5b9476d8eda063c0c48b4e8edb302c0ca8b588e5f1db4061872e9447288c57848af84b2096c4574703969604f409a870296971f2c099870a816f02dc07a47bf8f7e2d5c6048b4b0f7e2d5c6048b4c95cb096c5724ca58f421e343e64b578f7e064c0ca818916ad2d2e0c68b4a99470b8416c8b7c9943005c00f82bc94630e5451843a5871e03041d247498a561d22647c4d1191d19ce2648672932f11d417189969813063c0cb81951811273628c89cc9557192455546b5803e00740ff448b89821ad2240c48b09010fbe1af835b05420c5c1f74c9f80fe072a64dc9c719362c8a640c2e105ce32045864c9b85c22c32645c099012e2b12644c0a90599298e3d4889b02c2204a52bca6314ae210a100c5030401321e298849a990714c425142c781520b1a1a4c349070d1b46368843499032bfc022829498d7339c31e4c43869a0afa527c4c1149d0a562998294986f121449a4c278ee2030c3994c13818a1c2a607c2d1181b14c423d4ac38a8e08c2456cac314420b4425144b783ca12da2f1c53304a6178a2d6c1611201167600b859c8903058c456421184ba14e424082110b5a2c92108c17504211efe60687bf16a53036606818b030e304a606cc0d0322309a2aac5650ac2071448e42718aaa09c25fbc36306ce310a46bc40d11ad2fbe283829100652f2612e81f9048d23ae203826688ff041423f48c191d6097446049d986e227625e2c08d00a92aae08f809d0b9d16162068c7f0cc62aac2c249a1854a26825d4c52d0639202600c805a88ff04045d4447b88f611fc4038477101125ee40387af02ca1e72401c15f02c2228a23dc491090a11ec401447f891211fc4bd4bc182a6084a077c0a701dd2ef6128811481ef0f7407b4bbb88a6149a571c28706d20b223bec4c9098a20ca124c1f904911d5e00f801d15c50a3601b816c806b1df409e8756802300d4068400b801600441464a0989ae281448044b7884e0ce41d884b7086d1b0e50484b487130d241c446418cde1b0c320841c8fcf12fc26387e6874732dc1d14bb1808e3702163c369050e0b1a5d5c12b01b126ce1fc89b296bb025c02a4b45898e0d0a5a1c1f7049108460fc821096730b746364b338a46145411644b7896e05740cd81c48cd712440f484c90cd517a603d85e8957f130455f44b7898212da379c4c10de500b6048802c96430fdc5904a278a5e289a1f8c52d07e12cbe0f68c908da707dc05f86d29653036c11648bb86d60f8445d45258a4a193a28bc5170a3202ea000c0910001118e23185268bdf09442f741b783fa03f20cec19d036d2c8620a862e8fc31b143f08b3a907f05ec41f810e962f07dc58b4b1f835a09a258cc56d02311b9661b86e5181d206612d825910312c5e12c8248923b05ec019891d02912c4e11f8228961729242bd483f83b2))))) (q (q (q (ReplayFast.packedGroup 6 0xb1e2c586770de50b161b5862a81a7034c344407f807601fa15bc9bf0fb90a3615b899a850f094c089425f80a62dca121c63709e9083605f884e83cf030431f41c7803a006406541a7834e1d9c05f8888834f03040618728833f131c262895282fb163c128827882ef07840cf4127898a11dc21284f30d2210d2079c76f075102ee21484c9064502d615083170bd1021e2968674810b1344370401b8a461454114400d819e1f82004c25104f5001e2b58b18800b00ac17388be8007021c6218005010a2e840068b350012026c0038b91031602d4001801a800b0da41b78b9f000a2e8a05ac445003500160428ba1001a2cd400282d705ba23a41858384800b02145d08009000e2e440068b350316026c4ec8ba70036076c2228b931a7217d467886490b620b2c0028cb4810f2e2c0068aaa810b00240038b91001a2cd41888ba701e6001c5c8800d166a00241888ba7010a07845cc4085800e2e440a3806506c6003459a82e10012062c04d80470b360d8c0068b3505c200240038b91031602140bb85f519e216c465a80050bb10216094817c80a305343034007801a2cd4003805113ad00265ca808700122e845ca80b506ce021205acb95017602d45c98009174202740068b35008e049c0328d271aba2714104800703a62e641068982824f049c5ca400980122e52005c38700160e2c26886f882fb082417f8b8a824f074c65b40098012006a05dc009174a02ec09382fb1739049e0e88b91087e11242708ba6819b0b1c02a40bb801210fc24e8ba48013021c0048443010902e60148c088013003459a8009031e021a004c1d5174e11d4006800903a22e4423681cf1726332c0e980651a722e646ae83b7192a19ec5d140098012021e0e88b90801307545d3800d166a073c5c98ccb1a7233c42d88009173a0dc40014009801a2cd4004800d166a01540158b9b051e0bc416a400385c6000a006c00d173a207c5d280b9172211140438ba701762e54278818d17420c145cd81db05b62e4c2858d388177021c04240b9810e097a006c087174e07545ca881f174a077c0ed81e117222e4c5cc818d028e003421f81791aba182c0448b8f09e205f4047400d810e2e9c0ea8b95103e2e9417c800c810f021c14d8ba0816b073c5ca40b1829a0a32043ccb300bd015e1b182d9038d01465cb821d1939006e5d28b97061a16d2005c38708020e2a003c01d00a22e2c0d38b9d00ae2e34003836f06d20d8c5d18b9f17420fb419588fd0702017c555400780362e440d38b9d00a22e2c005808701622e9c22480071732074c0ec8b951726174c2758d39174217d432486830db22e7c6498b9a810f006c5c881a7173a01445c580a1010e026c5ca812703aa073c06c8ba71726175c2248cac8163006c5c88051171602840f081db17322e4c094820d0955002e00d8b9100162e8c02b8b8d00a22e2c05083ed173e019c05880b5174e07845cc8129082102d60588057171a002c5d183ed173e0f7400d8b91034e2e740288b8b0892001c1928b99096207645c940b180162e8c0288b8b0142021c04d8b95024e07540e780d9174e2e4c2e88a830161006e00d81d7172601940e88b95013601445c581dd173204a400a80e3166a302c02e40b180ae2e340d38b9d07ba0fb426e8b9e803707445ca809b00a22e2c0ee8b990252075c5c980650161002e05080511716006c5d58d0700162e44095804901762304404401b80162e441048051034e102c02b8b8d0172006c4c681828017002c5ca81a7173a03345d3844900a22e2c05081cf03a62e4c5cc820d016a2eaa066c00b03aa2e52005c051171604ac0d38b9d0092005404d80cd166a002c5d381e70b9e19242c9805c83cf0194079c1db1725002e04d8051171604ac0d38b9d0892174c2ff800b059d015e0798057172903ce0f3808583aa2e9a02bc09b03ce2e9c0428b9100a22e2c09181a7173a02840f081db17322e4c106824300ae0a1c079836f06c60f745d18d011741079e0428b9100a22e2c0918063034e2e74224837105922e5404d85dd058a2cd410681e717310b260d38b9d010a2e4422480511716073c28f8b92858b069c1628b9c810b021405dc09b03a22e52042c0bb0592006c04282868593069c5ce837104bf077c5d340bb83ba10fc5cc80bb174a115c12f42c586e20a1e0288b8b00c6048c0508d0284bf069c5ce8ba706e201445c5812300c60124050801d03a22e5404d81d71ada173c5c98cef0c92090c07983dd06662e7c14382ce8177039c0d3805108ea077c28b86e308d2148405d41e783a607645ca8b930136062c45941a7802a033459a82fd00b9049e0288b8b03a62e640e8820d172103360288c9c816b334c4e240b18142006c68180858412060a02bc5df010a18042ed8d5d028e083426f817703ce097a028c0a1003a02c45c68063199a01445d381d503c2076c0ef8b9517322e4c5c8809b0486012c02b8b9d078a2e8c33e8b9f024e0dac671405780a22e9c0ef8b9103b62e4c0a3801503aa2e540d380b1171a07845cc8243199a028400d878b00ae03cc2ef86010199015e00a8051174e077c5c881d5172a069c0ed8b93016a051c0bc8057166a012c04d8ccd01622e3403183dd059216cc6b6836906c60b145cf8ba1196a324c65542c980a22e9c0ea81e10162076c5c68b991726090c00a8b9503be) (ReplayFast.packedGroup 6 0x197410682ff033235cc3088d4f162e03a409b896c882702fc0cc440f90f204dc43143eb84b22cba0ccc20d04a60664127875100fa04f43b941998cba01f4129824f07d6103c3a2872b0efe0f4c3ae870b00a61dec0b1848d05de185c2fb81ed0331103e129824f0cba04f41f5c73b0e421d6c0fb87210d5a0f343a743e78a7226121d2c37b09ed0cf61e580ce863b12fc53a430583ae07440e1423989ae0842102c4d7097e1a520d3c485137504e629a8984826313141c0412f95e61524679871681d702fc060885880fb083412981ab07a20f24314807d025e04c407587790b421dc4083874a81d714d465886a10c260c1407586310e8103ae29a8cb10d42188c30981f704b235cc30285ff048e030c0d380eb0272103c0a286cb07be290c254844282631ccc38f85350c1232c412c86ab1532112c27289fa825f04cc03e41078ede1a9203ec3c907a208341278253047206ac03e886910ce21c4060810680fb08e4314831d123e245c2d088ef0dd603a41c783a50c7e1964330812f0262198c209842907d60f9c316820506d60cf403e431d847214d405f86cf13c6238a11cc7510e9e1d6c2a88720841b197412982ff0af208341e483cf164217ac20a824f073608e42a486510cd208fc18e45a1984e030405f8892863b17ac05b862a8473033c1318239116e17ac30a428b82662492106c5a105fe093c129831d0bf215e41cd828b08160bfc12782530bbe18dc12c820d0a5e1a0a106cd4509fe04f444f820d0efd17e649281350eb50c762fc85350a5215e41cd85a10516102c2ef831d0c8229d22fcc5f90a6a093c129875311ce1b4c43545f98a5215e41cd85a10516102c12785df0d121a4442385f88d231a242bc839b0b420a2c20582530bbe1a4412c86be8d2304dc38f46898bbe290a2d0c5a10cbb177c52c45a184a6039c17f824f0bbe18dc2d0887103ee19722d0c5a10d07227c09b87328b43096429785a08c6f18dc484465d8a5e1ac46a7820d0eb62c5c3a5462b8ae61594315463791de04dc3a545a18b422d0a17fc5df04a6093c1e683d105fe18dc33b865d026a04cc435465d8e5604f439046378c6e219c09e888a8c6f1a2c05f874f027a1da217fc2ff0c6e238a17fc2ff0c6e215217fc52d05fe197233dc0bf03ce1414427467783ee2a1a33acc4b187213ac62644fb83ee058c27d466b8a5a14bc3d2466781ca2dca32fc0ab145e191614d835e8c3f127412a46058c0a2c5a2efc2530c3e093c32283d10bbd19164a584c50e7a12fc4be89e312c918de09e81330e8918c617f89e28c57119c116461f849e0f242efc4bf098a177a30acbd101be2fb2303c3cb0c030f3425145ff84b227c22fcc85d118621aa2efc927027a25da2eec3bb0bd618ba2edc25d19751766264882c8baf0b7c65145d38a6628c20cec4c3033900060928000873b0bac1ce45cf86c6329a2e6c405156d171e675883e804b00945e245b587f218c22cbc30f0ded147e289851b09c211bc2ad8ca903c200ca285c1fd15f913ee26087f889bf14b430a44dd8aca29221a6c5290a5e2262148c03f05220d3415d439d8052065445f426d84da09cc2bd43598bf2315a1a1c0c9018e10aa13bc375062e0d62108c2110a3e229a108c94b0b2e2274108886f114214ac1e9887d06fa121c26f865e8423165c44e839d114e28e4108855b0b6a225c29a840d165a187c0f1831310f90846108839d114e14a459286a104ee1b7440a4277873a229c2e6873104a20d0c59286a10cf2134403d81f10de207340ed81d702ba22b4450894b084610da108c85f0f5a084413b839d114a138426d849b18cd09de2a4839d114e165c44e88a50e6a1a7c63f83430b9a1cc412884dd0ad2159c13b84db0cd6235c40a889700f609341cd8bc1039913761ce88a7114a173439883430812094427084db0cd62054268857b09362cc2108c39d114e22941088852873b0f4c28585cd0e620d0c43e83cd11220e742e388a0873b165c44e837d081209441ce864b05da003c07281b9097a0fc21cec66711410d0e44285cf114e142c2cb889d06f60d0c20584dd083a13ec337867907a621f44d088a0868722142e788a70b2e22741a18897081a0f4c43e899915610d0e44285cf114e165c44e84c70b9a1cc41ce831707a60f3443e88910a5a0a8c1a145cf898e2962285c50b147d17362cb81351139171e1538ab08b8710341fa45b5881614d426e459b892e14fa26ec4dd114116662638a7689bb137424487ac89bb137444883cb10fa1314295831d0b2e22741be864489bb165c44e84c50b8621f41e984dc8b2f147c1e888a68b2703a4547451f9472147a2c5c0bd155d147e294894b1315079e29681e68a2f132417b450b89261eb226fc1ed0f5913762a788a68957135c26d897e88ef2fd40718b7488c714ac296893488b7131426b8a050de511261d782f8888701942cc443d8086171a208c6b505310fb60218596840b07dc10243c597d2038c5ac43c3881626ca1d4c52d0c7d0e1e29c854e8703058c1b4c52f06360c8c19c8429040210da199c52f14250cae24087b4864b006c2354311861a0e0a185c0bf01861d3a182c2ef040e0bfe05f80c30e810b2e0fb843c82b70b2c0ad87e485f3010c51282bc835f01a40d786e485e321cc154887482b7056c16582a30fb50b2e3e9815a85931cbc06080bf111d)) (q (ReplayFast.packedGroup 6 0x1792398c7f30912259a397c4c712ad1cae0f488308e1f1314387471b854e2a9230ac4bf12f9145662d851518a50a8e15186148aff14ac2bf45898f72162238bc0dd0da116762ce8293085d17f61ba85fc8e1f132442146f98992131441745f9915e22f2145c28b0bf204f43bf46eb929a24cc18c893c8da31b4441546e396ee03945ef46e18ab61dda151c6e112ce0a8c153895e8dc30a9415389508d47256c351428b826a0a2a1fbc55b07ed0f1e66d8417078d1b7625186dc8a0731cc2818b888b4f13844a48c6682e3128c2d3411b823604740788171027d1b760d380d48db30edc51a85b48da303940718bbe857b007415e46cf86fa0de43f146c396fa038c5fc46ab929211da351c93306f6250a349c40708120ae2318ca750fbd186e1c182e48bd7011415d45a785ca092229cc38307f1145e0e881dd04f513ce15c835887f30fe4279450385c231e221bc1bb03420b640d242e5886e140c17582e516d1140e5b982e718a50a26144851686b30d6428188df16dd145e5b98c6305c2316a281c84d05b22da221bcc6316de0ba462841e7898a14b40b08517086e079a265c60308562312238c5d7039e18a221cc3c30a522c94351869305ed095e21386d0830b0c740c2821104ae292c4674257863a06141e187b3164a1a8433c88dd0902058c26588b508e2233428180bd08720a844c74185830a0c742d383c30a72153434f861b0d42184c10886c90d861c3a0c2c6310b4e0f0c29c854d0d56112c34f861b0d42188c309831d042228541e185eb030a29b412b45eb8f3617ac3e04631863a18c410846cb84c62b52361c25b030918c61e185390a9a1a8430986310d7f270c53a45a7863a1f3c1e185390a9a1a8430989270422058c50a41858a7228542d3818514f91ad618684a2863b0f0c18e46b181561bdc08c408591aa2c2404246af8f1a32940b0880c8c7302b454f45158dee0b745b9435d86ba04cc31c8920864b074419243e38a2a0f8a2e6c2d70d5d13762b184dc87330e642e641cb839a073c0e541e5897e1b0a0d7c1e5035d1abe1758c808d4b13145044693898a12fc46e425784ae209a1aec755027a1dea196c01900f2010c1ae40d3865a034a348c2d308e519962ad86648d1315a42b681c48d0702a45714673818a1a6a1c3c54b070d104e268841287f3265c38d8b7905ca2dfa144cafb16de0b8c62b40b7872a0fe414480b7072d19961cd89ac8cbb19cc3c445a383ae168a1c9c4030b1e0e4a2d1c1d1038909ae13585a28a8f151c019465990ba0964435462b81b608c2304c1330069171e0ac81c487ef0fdc2bd45af872a0f1a2c5cc130fd9034e1fc80d2872f14cc2ad83970a4d151e48685c68a4301f40e5451d97e2038c5b744e5838a13940e444e3844e08a41df89cc87c7148423083c6878712141e143258a8e074c0ea832485df0bbc1f189fa878712442a581a70f7a092c24885350c120f2c3f74387834e196453a432b8b5e1842143c25300f6102408a4249870e0a1c4a384c5119221fc47a83c3127a0924308865c8493097463f8d4f1976102c1958248878723d4295825d0a7629941e489428657039c4d94287834e0a1c1c3832b13da231c43d825d0a3a25cc07383c30cc90a1e0d38387050e0cac33f8251080e231c43d825d0a3a162c36b432b91e6215c262832a850f0e1c203867f050d00262c78008870f0e1c43f88c9128e24dc2628aa6870f0e1c49a8c370cfd0e1e1c384850cfe0e1e1c388c710f60974271887b01861b5a271ca3b09c62a621c3c8f3115218ac26283868cff131453a466989ae12da332c75f1271198e57288b915ca097447046618a561a4a32ec8ab0fbd19662628653897e2512328c4c7098a24ba31fc63f0f4519063ab82ba8c7f05943c7463783ca175a314c2530c510a1e4798947121e231c143887a8c5718ac47a42ff898a21e417f87d88c631af405e824c82631224098426984d2066c0f286f0850f095c29c81f7130a14742d380bd01ce07ac14388328c5b134451544ad926a21d426282ff0fa906760ce8900886f12b428084368c571214479462989a201ec0e544b78b52131425b84f4833b067433f4619898a186230ac9371576251a155c2810555182606186ce8c0b06144d145ff96e2106c5b745f787f2194a2f5c257163e31f22efc6790c26080435743e783ea0f9a2ebc25300f613440e64425875e2b821c8c4250721172e0218a8a89e713cc5c28b3918e113ce48185d71701137e1be837b11e1080e26f82030a0a283a19fc33f09e510663798665157d040652b8a628007040c08080028003040c00040df81be2f920cec4190339069e0d389b7137612243ef4585835a2eb22c0c341005e0b64140805718d60ab22a8c7e90912257a28cc281009a0dc469044f78f3a07ac3e8417782ee00ca272c03d02d9133e20f8382804b01540128027000512d629780c5131112a617089c8867f0cfc19b84b4882714cc2e543f38ce2007438a43e98a32148c23543818702257c267884a8703133426588368643058c24482ca85ff12241c0420d8a5616020ccc52b149d01f632e82ff041a0664127887100fa04dc44f420d849e197417f841311de0664106891f01d201f44928321098a24a2190c24f11de14bc30c83210d620fcc2c283e9096224aa209c2ff0cba104c0cc807d026e2422209c41300fa) (q (ReplayFast.packedGroup 6 0xa0c06080c30dfd095e35486bc824714ac12b402f85b200ba03ac25300e903be09180ee878b326447d816c86570b5c28a42578982095a073c32b0f8a039c12c87b486571e8c27a84c30a62163412883cd0f6a1f540fb86ad01861f5c1e2884e81cf130c2a787a309ea030c2d487d707fa039c20587b51ae61a7419545a98f46030c08387b481cf1e8c31780e70f69153e1e687d489eb130c1e88705026a1f62261c48d034e1314318448d8986243c43d848d128e23cc0fb854f126a16a442781070efa13d432845a990f6153c06189348a9f0f34246894689eb1d5449c44c3898609943c644c3891a0f444a3448d8a6a0f0c329854e87631304246871a867f08442618243049e12fc44d84270bee135c27a8339076216a425b86f309a20cfc44144f5913614ac25f831a84871ea427a821109ae12fc43585ad0cb2090a2d6cae710d514f629e84db0bb1130e3d484c309eb122444d44c38472204c3d481e90422130c27a868f0cf216b444d45d984b61762306c7490d2a0cdc33045f789121ea22e7c4c50e5d039e073864c84371b4410d86e28b93155c5ec458796c2155c5b14581920e217409887ba8aab271c046cb0d05ba2bfa012c08d0c3a0092185c30b0e4114de02586b88a5b04c43fd451f817e1dfa28bc0ab177913f6258821089ef1e1c3bc83190ec9131e0258c1c816b135c20484d101691296055801088f312fc26b8634822f1024129807b022e18a21f7c88b12c604c43f643c5897a1b82157c2af07de11e433f42af8eba11e40f982af093608fc62042af8eba11e41e281f3087e08fc62084a3060e0bec186831305ae30ec61e8c3f16c200c42c0828100ae2ecc321832901ca038c1578bcd17d60e8431c43c58eba05a41e2447987860fba221c7570f050f160f983c487df07cc0b484f700960f1611f8c1086d30da43a5427d97ce038c5a7419384fa064c5c481911845064e0cb819316a909f66228b65032a305213cc5770ad209f40e9827886db131c39286b90e7d068e0a281a2805f173c01783410bed02b6056842480c301845ac836d103e30c21b6c06116b20db414d8c2c86db13c461284e703aa30ca030c04f078a0efc030804f06da03945e583c517fe13f46158c2f02420254056806307dd0186027836d09fa30bc09080e517960f1404a8109175e30ac03080ad07df011c21283ef1852349c68f822487df02b4212804f077e1bba1c8cd5101250b3668f82cc86db0eec1e2433b943628642bd40b5884e01ec1f783750169067629e825b09b6161a0cdc1e902c212240ce4117822e066c30642c582ba18da141c707017e1e92134c24d017a35cc30886131a9e18cc13485c8840714b4101422f8a760974532420b893611ec63341678e7a27b42d04147916e27b4410412590c61f14098890e80e30a0c19d82c5094a01c2087c52b0eb5035e29b839108f1020e0b48a71009725ec025880314be205a026c1f703f21e7a025c8071006212a000c01900b6016428b801900b6007400f804d0096138428f81e103b6115406b803302d619c458480f103aa10dc0bd83490002043a025c04d0a2e006402d855b0a36144c00e801f009624340418ca91612083c239843703420b6c092404b8032016c02681670416012c28b817b045e00cc0d481d906da05ac2aa809b028e12c4642811b0356110a117c20b0ab6146c2898019003a007c6548b0908e610dc2748125845e0352026c5170032016c2ad801d003e075c0e881dd02d605ec06b803303be352c18b8ca9161219c4197820b041e10dc0d080f1066a01341b88349024a24ec08745178032016c2b2855f0d22077406b85170cc51a462b2855f0d22078406b86c10cc51a4628d851304161a444a4465b89922a42103c65b0c26081c5d4476382c61d8a3aec75d0f351e76295852f10f51e6e3e681e9105d1e3e2df8d1f00ae10fc24d478d927e04f4487478b8e0612241ae4011802204623bbc101027a1abe3578ca510da057c4174719969a0172304c719026a040201ac0350c1204d4491477190722914446476f808a00fc0e5463f8d0a18fa3b4cb6d16e20f845a3476383da0bba15ec01505791d7e055801195be004227ecc2b06de30ba164c4db05910e8e27e83a28c3f0f4c30f475d83da07ac3cb468784a6134403d84091615000e0018687178504be06d812e81bf037c5fd47558ab60fec316455d8a921d5213bc38f149a157464682a104ed17f615085fc8eb714b4297888c86b72c241ad475789121c42342c16302c2203a05ac45b016a0792280c6850a0219823aac1fd16511d363a6833084fb15a42bb827c8ea7101c06485cb11d51a3615388808bb31a342ec475187061a8c15b849918ed1d3e0ac8c9e8bef31ac155407580ea17da3a5ca33042101de204807713d51d1666f82788e5b007c4fb44339aea1cb408943a789221fda03fc07f0395081e062820708660e9a364c89b0ef61b2446c44a9831612a2304c2650c1112a61b184a886431314190473b823202bc07e46bf87861afa19fc4d7067d070e13781c28c8b0f0c3224485890a12443cb473584a21b822fbc40701920462069c0d30bed1536062869d13ce1532263c4bf098e1d8a1d2c4c707491cae1bc8a7b10f1034e0e380d287ef163c1fb46458a6a1b1c2a744f78e5613da2bcc0ed0af215dc66a86448e5707b439545e582a6) (ReplayFast.packedGroup 6 0x86300803b005e0f241e68003145e01e401086bf0dba19b40d386a3007e0e0c10e8c62807f0f8c2678be5170a03845fd4021807601e40bf8601007e28bc03e802f079a0e54299840509a20a341cc802101b601fc021807b067901fe2688405000601f429980590c9e104c13681d90d1101e601d8601007e28bc1e68003005e0f242a483950a6606dc202828d00f201642ae89b080f313442a486dd04d618ac4d84043839a1b7413a403f8c0200ec1e68003005e0f241ca8533007e12f42b0857509a219b4301826706a2108c15d82a1007208fc0d38bdd18c62dcc35180e1164a2fcc35083bf0cf20a2421a848c807f0f3401783c9072a00fc475898f088500fe1d5807d0076000c1e68549072a14cc02181cd015600fc03c855f0c0626c415d85d7087901e657b857a808701f4299804301560a4403c890d0af501e601d803f0156180400183c9079a15241ca85330abe19b430189b10576036c03d807f00f20edc0e8846c80f3000c2af866d07c601e203fc45f00fd01e62a4846d077e01e45994043839e148201dc3cd093e00bc1e483cd0006152403e83950a6600ec20284d1051a0e6402d80430cda104c217815902ae0714314807f04ea09cc00d407f847e1db43814043805e0f3415b8042807700bc1e483cd056e0e0c021803b1292138463c86bf0d45010e1ca856301aa28bc133403b805e000c2a4807d072a14cc336859d11d6099c01d85750532010a01dc0030cda00bc2a4807d072a14cc475826707f215d402d8019008500be1e680030a920e54299807f0ac21344336803b005e055405b8499085e006414983c90706134437b830503be0fe425d89490326039a05bc02f0076000c03f85610cda13441e683950a66180c2298a5d07921bdc0d3838307f2123407386bf0d4621fc0b18c20805f00ec03f84d10ac2000c1ca8533005e180c52e83c90706180423686f707f2039c0ea87be805f01fc1e684d10076126401786f70f7e039c1e484490a7100be03f83cd09a2070427082b70932112435f84ab005d00ee29983950a92000c03f85610cda032c1e684d107920efc36c803b076e02dc05584bb019a11641a187bf0d7e1c4409a8800819b02ac26884990f7e1afc3fd8801081a1d42065c29902aa119c21740b7872a152400183cd00fe1584268866d079214cc14c83bf00762ccc11880b7085a0b52017c02f177102de05b8021018e110a01dc5330532005c064803b085e1afc2338b3304620a2c05bc1d9038501fe03e807f0076072a03fc003019619b403f807d0a660eb42bd80cd16661524001807d016d033603e85a28197016c1e686dc80ff0ebc06680db00fa01fc20285dd01a6032a066c6010792036c03e83cd00060e54299840701920efc1dd805b01be040c0a484cb0bc603ec06d805b029217a40848181056e316c1958c0518a62dcc62f8c650ca2123401580950dd60f84066848110ed060602d82b707060fe42708591129209d4281414980b2333c019410380b60efc00185490a66040c03d85a50e9a10dc0a481a108620352081c40700fa03ee662811481bf032420380db000615241ca85330ab60e5c332828513660a7408481590a41034e202832c816f168c03cc2710461010e21785e5002e1d3a001c3cd0796010c35f80030086034c03e84070d620f2405b40038086034c0fd81fd072a000c47580c900420f24169849f056e1afc1c186a30956138463c4043800607f40fd80790085034e35f80d3011e136400183c90bb2060410b84a3034e0e0c35180de81a707f400180d301f60f241ca86bf051e099c06581c700760cc425181a707061a8c63a8c07176e040c27b428f879201f42ba807f094606de0d385f68303128c30d407980f2263c01080cb052e17a2021c00303fa07ec2918079131e0084065829f050e0c9c0db400383fa07ec021800300420acc14782b101560f241e686bf016f0e0c25180b70d46069c10b80f5970a038c5fd40b78706128c14481810b4d000e1e48043075e000c1cc8af2800707ec0fe80431612148c2a4807d075e0eac08c80b707960f3407a82b502ba0a841c18a270d7e1a8c001862f06d90ad615081cb09a20d4435f8a270c61010e15081fd0a46152403e83c900f2010c15a803f0ede15d41e683510232289c4ee86bf016e03d4318c6a300061d94317c77f09ee2d1203cc07d072a134403c828d0082072a0c0c1811399187625182e48b4f0adc24c85a68c230e1c2ec45f78d7e017c3518383170a03945f245d9928604d43b0443d87960f3400a805d079208fc02c843d08871afc14544318862123221ec07d0b22104a19ec43d002a036c02e833d079a110a281c1930a06039a221c1a70da110f61e580db060e0c241e9833d0da20f0c12587310c2a19ec221433d867a007421e43c18782193a2d6ca0b141a15ea2d4c78f012515fe00880ce8a9f04d4391451582c61a92008ccd5002113d625f8aa6898332f4313435186a20e0a20dcd730b0105d60ba88ca86830a9c34c4201864615fc2148200855704c4073402f87420f24017838318de31e417384c0805f31bc1558c79005e0d04639892d08360edc63d44c18dee2e22155cc6f07b60e841c1898f0dee2e2426082ab18e513061ed898f0dee2e241df84c0855700ac19a82ab0c7a339c112836f18f60eec260c0e317f91136206844c8507)))) (q (q (ReplayFast.packedGroup 6 0x21e298823b010e042405a85710a1a15cc0e886b106261bb2084c9af0ae215cc2b3856f01ca038c2d68cdb1459021e2b885730ace14c4299856f019e021a081c50d0a6211d437681a681d3074c0748531046e051c56940e98a12144429881d303a22c4a05ac531093602d2073c5831655020e2988082816b14c423d80b50a6213842558b30816b0f0c2708b3109b60f0c2708b3113da135c4bc409b809627f2043c1670b5900ee08183d102060f3424682ff095a048c01d848d01ce118c43b840d071e021c1c784c510ae09642068323191a2994226844709fe13f412340878212039c43b848d08c6040c431883d10ae11d404d84c50b261c8c05a821080771234073810908c600ec081812310ea203c43b84cd081a04f4431883d10ae026c04380e904ee1c8a073c12501ce1234155840e81cf04942468109020620f423a80e7026221d404d875503ce203a092c48d01ce118c01d81030a6204c439181250b1a1cd2092c4c50271026e15c809a8213123415581248137026c188810915a104960818125067e2144262852b0b1a00ec2988857027e1cd41178876827f153c19f4125824a04fc073825b0fe218cc106848c827f039c246813110a100ee073848d007614ac09184bd0273218c1f5885682470aac24640a7884e183201dc0e7091a04c410881230076039c246819b091213ec407885109a207e4053412381ce048c244848c8247123401d84bd01ce048c4288a0306720b02091c0e70246135c2688685120219e4347865b0916203a091c0e7014e07d442b40a78a7615d425e8103091621cc09180a708162b1c19b82c68247109c26b841903ca026c1ea872a814f21cc18b831910ee0a142da838d0136048a01dc0e7027e1e7424685770206134441e8475046615a425e8139014e24c401d8940814f040c41e8475014e13ec084845b079a026a053c857014e145209fc103107a11d425e848d0c7e0da209cc3d10205043e224824c821329ec19f4103870e21fc24681310985024604881b303dd03ee36780e681e7147c19f407f8dca01fc2c28bb281e305a426340ef84a21cec5de40df922a1f1c098886681a7213c28283a8819b0fbc1218581018603ca021c0430a31032e02185588193010c5d840c7808625aa009c0430025031602184a6816f010c69340b180860912057c0431985029e26f8580814b2f3c0728b6281370bc4152868c812b25843ba80c5027101fe37281af0362304203cc16f0c4d01d609e83ee80d71fac098896080cb01ec2f74063815e1092021c0430a6a010c4f680630d661b52031c6a100c612fc32b804380ca010a033c3ef01860cfa032c3cd021e019c031c06300ca1bd437386190421019e03380650971016e313811880871b7c297806700ca12e437d403f942e281c2758a1c807b14cc1ed403b93aa2a8a017c41b067d002e005840700fa00ec089400b875e01f41e5803b072a1d4c02d803d079a000c299802f04c6002c021402f875e0f2403e83cb00760e543a9805b079a000c01f802f09a20e0c021c24904761872017c03d0076101c1d783c900fa0f2c1ca875300b6031c1e680030a66010c1c1802f085601ac13a8170805f0f2c1e483af00860f3400186bf005d01ae001807d072a14cc2a285d303fe05442e340438716235201fc3af079201f41e5803b072a1d4c02d803d079a000c299823d030a22dc6238b67007e0b9c16e8c4b18920e141de83b7082233042f4403f922204f44a1403d879a00ec20383cb00060e541e483af007a08f40c288b70d9500f62ad85130a2e0f1c0d080f10ab603fc16183bf076e32a4107813f096617a407783850bc206ec035831e80770f3401d80c701920f2c0018533007a00fc2a2842b00b601642e981ff02a211c4124864100ea187201fc03b07961bdc03a803d0006277c1e5803f008501d61e4807187960e2a01fc3cb007e128401e82e480871384355403f875e00ea01ec003047500ee1ca88eb00760e6400c801d0796000c299803d0a8a19c4320403d879600ec00c805b079a000c4ef8499056e1b4201dc24d072a23ac1e58075057500de11d8c62805f12ac270823b041500866bb81cc80070f2c29983950a92000c010802f079a00dc15b849f011e035201bc72d0bc900be01083cd0006152403e83950a6600bc336803b0086008c1e480450082295401b8a53007a0a34475874d0aea00fc1c184a30c220b941fc83bf046209bc674403f847e2ccc1dd8a1f08fe128c0d3803f18a5010e1ca8533005e15242e2802080770e540018533005e180c010803b080a17ac1ca8549004200bc00185330cda114c01d8405080e0ffc06580b1079a0e0c1fc8610807f2dcc5da8c6518be301404a8070807700bc299854900420e540a98a5302d900be01083950ac6023c02c802f161e08645f78266805f00841ca8563005e00ec00e808f003e156c28d85610a9201f423981d503b6084c0e483c904ce0a4420b81490b5d00ee1e4855b0a921c5420b89f90b5e023c0a4402f8ac6156c0108209072a0b0c1698ca9005e0f241338417152a0efc052808f19fa04fc10781e301e20dac053890d02f6026c681402f872a00842b18a530576156c65482c304120f2420b8449077e023c09f820f0222078c051806702560dac2a3890d06a605ec67b8d0280430f2c1e6802f07921804010898f036d) (q (ReplayFast.packedGroup 6 0x11c22a864905ae0734016c9b915c6015c4de4029808614c4015805100d210fc03780870ae615bc6458029151a13c42758a93152e128c023845505ae073454285e70b62339c6e6805715122d2c5404029808614c4015805100d200a421f806f0b8217b467885bd0b6232d416b89b70122128c591802d000a0a5457f4069887e00ac037899f14b629bc25484f109d629ac538845514e501460288069133e062c52d406983221812028c087135629840c38a78808f010c21f853109460b5c028802b00de021c03489ab14c229e4645804680d311d421f84eb00d2267c52d8a73095211545354069813e14c4025836113520d9409680c7134600a40654051805601bc04389c1151a2b145378c8b0316011e05c85c0808701bc298847b09362c8c0438acb09d61384598402b80de021c2b985310ade05cc015849b08f6075c4e38acb1646010c0238a71038a064402587990f2e13ac06b4047810e15cc2b7814d0141010e0d58169010e2b2c53881ad155900ae023808900de01440448069012200ac023806f00e6010a048c06f0a620b5c2518c9a80e705a421f807308ae2c8c5868a7103222c12039c531055e09940b4843f00e613ac5398191005217cc5884073960e29bc0c88029012e16c42db8ce70c1e2b8c0488b15169627ba021c53100d200ac0b48047011210fc037809908ae128c03982d700862c1a04ccc9b062a00ea039c0ff087e1434284853108d2128c16b84eb16222c0453980570152025a034c047011201bc22e8465164613ac598402b808e0224037802b00a3271c22b89cb09d62702015c047011201bc0158b07161a115c2758b108057011c044843f00de021c2b9856f0056115c5918c9b00760c5402881cd14e22d2c014809700d22c6a015c1ab008e10fc037850d0a1214c423484a305ae01cc0218099160200ac02b86430c9216f42dc8093012e27d46768a72813313ac0234043810e322c2988b2715f2010c56c823b043208745748129146d01ce04385730ade01440e68b4b00e629bc58a80290d06025a039c4eb14e62c74014809700d302a46e64047811201bc04385730ade2b2c562845d157a02c402381d70389011e043806f087e02244d58acb08ba2af422b8acf158a01a44f080b114c22fdc298804b0d7e2acc19a8073008e2ae45a58ac11b9a075c3218a9b1a76068a023c0470132021c29880571a3e08ec10c821d156a28a409480b680e7021c4d5802900de2b1455e82e10076026421f830715720a0402b86430c920ca42dc82ad02c20152034c08715962b1404c80b114c200a417085730a6215bc03481cd00961afc19a8073036a29d2039c073059a16fa058c0870a6201446768169157227840d585a88113021c04489ab00de2b14175803b08ea10fc2738acf08ca2af418a82eb010e0144530839d06c63222044c475087e01bc04484e909e22c9c2328b0705c600ec18a8051032e021c64585730a6215bc53780290bf62c545a589ef039a06cc242804a811301bc27889c080df01bc29881a705ea02240ef82f500de11d4046c50d0a1214c4234847a811301bc23a850d0a1202c2037c06f010e022404682d705ea0c0418680ff15fe271c5658a71161a025c2d88ce7044a0dc40f08b30812f06445ae402d94e2021c56585730a6215bc0e689f30096191419a802c811b00ec298809709460494070808c812f14c425189c6811302244e3830d1905022606480870a1a142407180e705ae0bd4186846f1596064404b85e70b6e183c04440e799062b7404385730ace14c46b840e380de14c435a8a7081c30efc0718a3c8193032429884e109362bbc0738b308193321c4e3806f14e22bbc07080ff076e0322044c08715962bbc04481d71559032608f80871596064404b8b0d011a015406485b706e2183c598808903b62ab207fc147136a00c44cf40e18a620494181849880df05240374079810e063c0c689aa80df01bc23a850d0a1201e407080ff08dd0386606806e816311bc606407980de303c058406f81620bd405882d7010e15c42b985670ade04e409f8acb15fe2c34015828100de0cec0708a3d01fe2a4c03c85b3196903fe04385730ade05340eb80a189ca05a203cc0871596025c58685710ae614c42998a930316276459881db155a0bcc3ac82090142277c550816680df021c56580970a662c3c03c80cf1526189c0d580ff196a02842d987590b7a2ab403781bd13e504fe18680b0827302c418689c6816300ec641813f0272320c04385730ade05444e38acb008e025c0b4872d03560b5421f83b7077e2cac51e812b02a61194549818b01620dac58d834903b60722058c0b10b2a02ba0a9c5710a1a14242b985670ade11ac58780e10675054629881a6827304e456b8149808a021c2b985330ade05a4396816d057e0d4c010413982ba14c40b489af02721ad456e4139810e2acc0d585310a66065c2f8824b0b6613bc2de83c3100e1fcc15484b50fd21354388807b13c9023602781390119051e015802914cd04fe2aa81398272264c4dc413985b60b8c4da4039807615c4299856f1646271c16c8aff05720af4650803906b504962b885730ace15bc4e380e501c60cec0568a3c816b14c42a8408783a2143405a8087077e075451040e981ca2802043c1d1010e03a405a85090a2208b41378ac2824714c4084c3130945) (ReplayFast.packedGroup 6 0x2c1ed4047995e04ec09080ae8047008c35f8043800a100c2c7824f09a20194647807b050e0fdc1968c9902da072a011c3c30086011c0118438808f0f0c4f687390f0207d459286a10d3e31fc35f80050c4614d4127852909a20fdc3a380110d76176c12e8bc9095e0f7a021c9ed0f56152c251803b092a152c11d805f04bd00f62a18254804f316c0c78b6a8023009c1e88047007a004401d80430f4e222419f821100a60df41d8401180222254469896f09ea2582012c359007500460088027004a08cc025c58d04a21d12016c0050b1a1a1a012c025005900f61e98026804b00f401287a7098a07b40258aa90d2e112c4fd885a8097009411c40178912005c0f6837e808f0f340134025827a0092022c47d0075009601e8045008e009c012816507b200ec1a0806a808f0f540134045804a05940f582ef0b01009601e80250022002c021c06b098a0cca01fc55701a900f601383d1027a25a2013c02713da23fc44a87f7004e00f441d815f09221ada01ec7f7004e12440138011164a1b5c35b86a1017a05743118117033e294201cc379007500a6153803a802300e40148011007a04cc434403d805200f4008803f0266247a020c4bf01a500fe01485350c761b4c350803f040e23da01fc029078615344b04039879200e201ec3d10073004401c802d805a21a201cc03d0e5204dc01c403d82661d0c38487630ee900e60088919067e16044b487630fe900b63e48131123500a6384872902621dd2012c83b02621e4a00bc1630bbd00460148011004a005c31d86a10786296410684c911fe20ec00181f7012900a600880250c761a8410688948023005c11983d3079a033c0168029007203e4008403980761c24029805f1675004601d801100a62cec055847e802304d4008402d8e520f44015c135067d00a605f80c30ecd00964828025049e1de444c834d017e35cc30b8429159a2554268897112ea269433440258ff62104264834d05ee1a0444c8b031209005e0128017004f25c42968898804b27b446983a7112a1dd4011c0bf07cd005e1e883d300760f3400b833f0ee623441f781f50ce60a9c4b44017879a005c1e9803b026a1cdc3b381f5153a0a9c3ba4017826a1ca2008c3d10fe9001629880050946008c002c017000a0c3c00880270022001417e808c802f005c0088005009e15c42b985670a6214cc2b780ab077e291c15b8b31161a00e42cb833b02320b2200bc0170022001429880250052291c015847b0022009e04380268057107c2ea402982460012012c3b7002f001414d80050a62005c08485710ace14c4299802516ad009e5988acb09d62c8a012c011000a14c417e8b0d148e11ea00bc2c30a1d00460028805002e004400280870ae215cc298856f061e0c241898cd5039a0d7c041804b102202d200bc011000a021c2b885730a6214cc2b7808f015612940e685a1004a026a008c0110816134c1e189a88023005c29980050ae215cc0084017800a005c1878025002e001404385710ae6159c2b78313004e281c50b84f10675009e298853302cd009629980ce802f005c00285710ace0a6c21040238626001200bc53100790016015806f010e14c4021843f000a009400b89ab153629e46458d3919e216c401182d7136e128c5654023810e14cc2f3805514c2008c0138cbd01a2281a00bc531004a0014021843f005601bc04385730ade00a40b48cbd0356139400b8141005a322c01f8a8d02f23574678860b0b6207bc132804105ae26dc2518b22807f021c645856f0ae605a42728017035632f421f85710ace14cc2788045008e09940288055004e0344500833b007e12a422a8a1080a316dc30781ee808f0114298856f010e15cc0b484e50282005c65e843f008216c46788179047e0182022c53105ae128c2e640418a66015401380d115e100b6002856f010e15cc014816909ca05040e48531004a010c21f802b00de27044d184f109d605e44e389cb0bea128c22a864905ae00b2012c005008600ac03780870ae614c42b7805102d2072401280411382268c4d789a700f2271c25182d7087e14c411d8209138a17d432484eb1396115401640418a66062c26080e8804b0014043802b008601bc2988ac5153629e455980791596128c01283071571009621f80870a620b4455e80570c8e167c11d820913890016015806f010e14c40238169029e35bc0d5816d008a00140128ac5135629e44f08ab900f2024c1738acb0f1e00ec17d8abc804b0014023814f02da01140b481ab1ade00ac0378531004a065c0c58a8d13b62a04549809309461e3c17d8a84804b01bc0238d6f000a053c0b6804502d206ac021802b0a6227044d18995136a01e40124005808e35bc037814f02da0114020802302d206ac021802b0a6201a400289c1132a26d4278802589d6024c4e389cb0f1e11544dc40058ade15c41af8533000a27bc57c8a1702b60b5c0828024800b10fc27884eb000a2bfc5408b010952115457a4005887e00142d885b319ce16f402b809313e627d422a89e880d3021c56289ab13c22ae41c88004808f010c01580870052011c0818aca808f021c0148a61005629e40a189ab00de322c2988051008610fc25182d70bce16c46788178805314c40158051008610fc03780870ae615bc03480291382268c27884eb0b82271c4e585f50946))) (q (ReplayFast.packedGroup 6 0xcfc081801c80cb2cec0908bd4805f0e2c56d401d803a1eac01f83d3000600743d28029005e03aa00ec03f005e02141dd83bf07a20f4c0018053015e20f431089df17022e145c38b4907060dbc19a80dd003a0af45be828100ca10fc1678643150622ec33e8b8280cb00fc04280af107a02a406e8541076a02cc1f28064815f00fc2ab83d300a60f44040838b16dd00ee01d86550c9502a601f80010aae020402c4085810a00be01f83d3005d02361e8838a810b00fc1e9805f007e0f4c1e8838b007e14742ab80f48103188401f406b80a603fc5c2402f81d203fc3d54015807e0004001858d011a01ac010802f002a03fc0404015807e00040358003019e28ac00a802e809b014c07f8b3e805f00fc00180011456008441e8283010a013401787070dfe1a6c014870c805f000c33581350f2a02ec01740858b0204d4380402187a600fa00ac1690c121e12000c03f07a6017c06a80150042000404281a5021206842be84dc802b000c0678014814f000c00ac0150221000601f883d0ac6144c37482c30002159401086b102d2083c18b85070b562472052cc2116a2041460f40a1820a04245bf409f98e2048c5c2408582720352011c02316d6008c0428c5a813700fc04d858d0b02041c34580ef097a01b204dc9210b021a2c12c85cf04d21c3a04cc03f07a603fa04bcb67182e064461c40898046316a042c11f18ad009e03080270716008a03ac07501bd01ee19f870b02621dea01fc00300f600fc07c407b807e029a02dc41d07460fd201fc03f00b6021433b809e80e300a4074850080db09440798068808702943b4812118b230041f08c54806f11042228b7503be0182011c023023604945b74023825a2dca005c08917a5000e1e683cb034e0f241e680430016029c01b80230796000c262810301ae29fc0544043879a0f2c00184a301c100de1e480710c0e0f34001803680572cf45f2811b17c5003e081803912ad000e1e6800f080a000c0688a270046000c1ff806d005604d4057402b80da101c17b8681080a0ffc03d8043005501ee05c80bf12b900ae1ff807b005501b62038003080a026404b80b480870594036833f00860d141e580e2812f02dc0b2807b808604ba007c3cd0006003c011839500f610ec04b407b817a026c05080cb0d15003e1e6800e80870f2c073400f8792000c06580230a920e541e5826701d20a84089809b019202bc081813b01420b2c190807b0c9619bc347803b0086003c063862507322bcc03284230cc101ee33c86f300f504ee09a80b48227000c07c83950876008a07cc0970135038611d80e0814b04ec62e40899676048c5ea403f8262008a004c3c9001200fa040c0bd04f6093c38981e9014900fe1e88166802b059c141805901fe00fa004c0bd01f200242c7840304a2044c2f78421079e0f441a4813f01120d540408015028d04fe2f780ab0db903e605e840304a2044c2f780f907a20f3c00482510806163c0558149027e098411d41499a160fcc0bb816b035212c403d40f987a2163c128827b017a100c08981d102fa0eec11d83b901f208c40fe80fc828f03f4094414180a62d3a05fc0b9017e02da09fc27900d104ee63083e1180504e60d28125037504be2958200825b0484631412981e200ca01dc2ed0075049616f803a82470b7401d412185c200ea08fc2eb0075046e171803a80a7014c01d4117890600ea084c2db00750416174803a82070df401d40ff892600ea07ec3dd01f90046120801081f3105400840f387fa0042078c39b002103be2ad801081d7131428040b18a82187a053c239004601ec513805b016202e412580a6816308e4011807b00b6289c18d824b09a21d2418b8199040a17f425b409780f602c404b819b004503a6243803a81cf0a9401d40c78172059406340e386ee00ea03ec4f30075008e011807c81c3008c07840d7804603ca068c0230701032e01188348193008c36d40c7804620da05cc023110d02de0118764816b008c38e40b180462182057c023108902a601188da8143008c414409f80461f0a04dc023102d02660118732812f008c3d7408580461fca03dc023042201ec098807c80f7008c405405b80461852023c015003a04ba011c3c314ea212418e802313da259452582108047000c1e58022808704f40234033850a0042010c0210ac209440f881cd19aa00842b0825103e207142af817b00b2046c13d81db1049008601085630ab63354077402180b2156c1288043006632a402d803b004216941488436804301ec12885630ac20084109811880f7158c12881bf078a045202dc55b065e158c2ad83cb00f6052c02d404384de046c0bd81e1104900261e7800b07a2010c12884030d7e0ae435881a709460a8c3618c53086607c4004407d9216228c042807d1146242c41a8536810b1e0c05f86150d1501f648588a30c2a07dc42780c30016259a03bc07b00fa134401081cd00ee32f4042409589a2197a023ccaf0b320e941b98046800b00141e04091800a1a1a046c00504d502260028392810f00141104083800a119a03cc005178101ce0028c8e80df0014285406b800a09d2034c0050af50196002852680af03ac3a080c30e3d01563c8877080a30fec0084023830a264402889ed004600ec31d80550d42184c364405593da123c1be8479026a1e02028c0230a96) (q (ReplayFast.packedGroup 6 0xc39e80670592040c09380290001004e00583b7077e00840218c97001a082402682d5003209fc02e8b6916822dc459d8031009204ac05180d90ba2004c0a1814500c2075c5af40438e322d3a005c00b00420b540018a25077e1b12005c04f0042000c02181230242012c07280710142002c05380cf0706000c04880cd027a034408883f080e30084006838306a60d1c1a780770776036c056807102522f5c5ed80f7130d01de027802108921f82038c00d01c20eec05681290152022a021c04f004200e4012844901ca2f5201cc021071500be07285ff00cd00360068081000600841df802f004a0af406e402f80420232008c0430021007e1c1807c801b0084006401d816e05a408081251821003604a802f067e00343d881f5003a1ff2006c05f011a007c0068039016e01b408788d480db02dc12981ab00b2012c029806d005a1f845a083ed0092047404e802516d2115423b8367018a16ec0498071166d00e6046804b012a00bc006808900ee014c5b08039013d0076001801c811305a4080814080ff05a4080827c805f04f4017407599aa01d4003402f805e000c068402f80420e84017406d8ad615b405386b1005900be00680950206012c017829b070601b4053802d15da03a406a406d8fc201cc26080eb04f9007e0108095003e0e0c025806d00c207740e881df01f1007e04a800d00fe007c19f87b10ffe011405a84db0a7a067436682c50f2901fe04a802782060e2c025401f801a102404a80ed00b2031c01381d703a2274c0c186f1012e007c1c582d501ea03bc012811700fe0d5c04480a700d2042c3f0402780b2043403980a70eda009c39682d4821b02dc24e8a2281f3012c081810d0ce901b601c806d020605d44ac40ed81da0c4c24e40ed99aa0034684800701f10036001800c8197037c02f400d8042003202ac05517b9003604a800c814b00a42628202801b0294033810300960a6c00640a5819e041c000802917a603b400640a198a6313c08d8b68813f1f8c0f680ca80db03ec1c1804a8057008401582f90042012c058802b0dee01b404f812c80db012c03580210162028401586f703760ecc1df813109820294036812e82630854041412f809602c4010802b0dee130405280cf012a04bc0ad88d5023d04be01580210dee23b45bd40a180560084026804b0dee02c404f84490259027e050809e825b2dec636811b18d101d62b5856d0afd00060008074824b0004353403f80020c2a01ec03d007d047e0008776819b00040664035800200d2089c587007d044600086f8821b00042fc410780020d7207cc823007d03d6000881a81df000440c40eb80021aba073c0010e05038e564803e81c3150c01f40df87ae00fa06bc001124d035600087cc81a3000406f40cb8002244a064c00110c9031e0008262817f00043d040bb800221b205cc497007d02de00081f2816b00043e540b18aae00fa057c0011019029e2a9803e80e304340e0806880ab00043c5402b804200fc02a8071005628bc1df8588805711d45f1802b021203b45f0407197c2041402f8b3c80d7000411a4015807e0004025855707a601ac00a87a080d704f4035406d80da30d40ca8d0916b501b60c481871a122e12035c095067d01562e48be48013002439340518ebe001a026c2d500062892025c02101022dbc072851d17b202b4053402d80a602645b9401d87de00a41f7833f00ce1a6a007c03f00a601342ab8b3a8013002404a83ee8013000409b80de800300fc025800f0002000c1e9801d00121dc401680cf0e7a01c200ec03f001e0f4c00e8163001300fc00780ff0002000c04a83ef020600242ab805300a2308414d8b5280a300fc00780ff000600241198557098232f40478716809700fc0078001000602541f780090aae0074025894f02c612241e98103070601ac0478c20809700fc0008003012a0fbc1bd800f0012155c1e98383002b017c035400f807e000400180950fde003c1e9804a801f000c00a828300021fbc262801d005a1edc00786b8802b000400187ef098a007434587b6801f0074001805480030074061803f001208cc05784c9098a0254007881d007e12f40048557000200742c6825700da1b1c02881b90af20052007c03f0012155c00084bd1456007425f84c50162095c0288095007e13143f383d3001d02c601f800904662372057c0d3003901c601f80090aae017c026404b807e00242ab800307060ae407d815b01d231b2007c383001e00fc004855701fe01ac37b8be4801300fc004858d0161002601f859b0096000c05780b5001201c4042c1350e0d002601f80af001202d4262853f08ea166c025801d0006033c05b80290cf62f4c4c086fd0e16021415c40b7807e000c1e883ee816b00fc05780b507a21ff205ac04b015e04d438640af816e00fc057803f0b36023400e8163016a02e405d810307a200740208976817700fc29f804b0006033c2e440b9803a000c47c81f7109e12fc4b240b5803a058c02580b4815f166c0258003019e2f1c04780ae816f012c00e8131016b000c39e40098012012c00e80030b150236046803e8167306c60c8123169d02be0298b3a815303f41cf89fe814f0efc012404b809600fa04ac3d1007d00b6016803e810b10040424071898a01c2042c03f0006033c3168095014d007601f83d107a6) (ReplayFast.packedGroup 5 0x11012a000c00b80010186034409e80668003025419f8017017a000409e8021020600541c1805f049a0012000c0030002005c0078008800b02dc00c40018006005c04a833f00020024060813d007d0006000800700420012003c0030cd6197405f400184a6005c04a833f017a000400385c307ea005407980f1081600cc1c48118800f0254009833e8003002c27c8095067e102c20680f30252094c00b8095000e0cfc05e824d023233541c48001002a13c4276800c8017000c00b8095067e02f409e824d01a2002c064805b055202ea002c0b700a603fc02f8019000a2d8a00bc021002e0254001833f02060e2c0154019815e02fc0f48018802f000c00b80d101a6010426280d68033014c07f8112802f000c04a813d07de034c262813300f6000c04a809b07dd004e01081028003086c000401181620002007c0570182096401f400d9922002e1bd80c8800f01ac000400583d607b43c44001812a001400580070002037c05c80cf01ce015404c866680030014005800d08ea000c06780e7020e003c02984c500ce040c0098000801b0014005802d01cd001600b800b000e004401080190716003402c801b04460014229846100450016002800c80370034070801b077e11ca00cc0210022005c0058007001a038411581fd0a4a089c23b87e1084a239400c8aed020a13a41928b608033003402c80e1014e117403c802501660e0c039811e802300e4003800d009600442b68253007a02e4081801c8023005c005800d01c2007c00c822704522bac07183bb03f600841df802500221a4c2e58b088033001c00584570031007e003800d0016016400b80e1004e029c05c844f08ae1154037822715d6009407e83bb0d26000c01980690696007a013c017000e009c00680e109c5009e003800b003311940108022802f00841c5800d0016016400380170046006401383bf148207841f44027843e020a00cc01700160ecc01140178096005c00580030fc20efc1dd802f00c9005e003800b089200941d98449004a114422e80a70096003402c80e100f2021c00b807301f601b43b54017820601fa005c0070016017c00680df017201d401e400b8042041c00583750196013c07484c50026131406883ef0012005c0424013805200ea005c04b0006040c19f83ef00ce029408340078042001c047800b0042000c00980271675004e00680070006011c313400780160084006801300322dac018803d16e6008c2b5856d02120e0c01b8b69006a0d4c00380630229009e013806680330064018c0210939006601080ab0006003401e856b0ada01440108003019e00d40228bdd0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23182 : (runProg 6 (evenMask 217) (s23182,get4 s23182 0) p23182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5176 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6118,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),(R Z7355 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5363 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u1 Z1663 1),Z6418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2675,Z3784⟩,⟨⟨(R u16 Z653 16),(R Z5561 u93 93),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u108 Z1855 108),Z6626,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2945 57),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u87 Z961 87),Z5878,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2067,Z6867,Z2067,Z2067⟩,(R u63 Z3230 63),(R (R Z5043 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5222 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1379,Z6172,Z1379,Z1379⟩,⟨(R Z2504 u80 80),Z7559,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3589⟩,⟨⟨Z387,(R (R (R Z5404 u90 90) u114 114) u117 117),Z387,Z387⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,(R (R Z2717 u84 84) u120 120),Z3859⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5632 u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1894,Z6680,Z1894,Z1894⟩,(R u121 Z2961 121),(R Z4939 u90 90)⟩,⟨⟨(R Z1044 u23 23),Z5976,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2136,Z6896,Z2136,Z2136⟩,Z3326,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5290,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1459,Z6240,Z1459,Z1459⟩,⟨Z2619,(R Z7695 u28 28),Z2619,Z2619⟩,Z3642⟩,⟨⟨(R u12 Z453 12),Z5438,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1764 u114 114),Z6510,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u62 Z2777 62),Z3881⟩,⟨⟨Z811,(R Z5689 u117 117),Z811,Z811⟩,⟨Z1937,(R Z6754 u28 28),Z1937,Z1937⟩,(R u121 (R u107 Z3047 107) 121),(R Z4969 u93 93)⟩,⟨⟨Z1118,Z6010,Z1118,Z1118⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7058 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3376,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5338 u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 Z1584 87),Z6358,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2655,(R Z7760 u28 28),Z2655,Z2655⟩,Z3715⟩,⟨⟨(R u12 Z548 12),(R Z5509 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1825,(R Z6568 u28 28),Z1825,Z1825⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z4313 u93 93)⟩,⟨⟨Z877,(R Z5762 u114 114),Z877,Z877⟩,⟨(R u7 Z1981 7),(R Z6829 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3197 126),Z5000⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6058,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2310,Z7147,Z2310,Z2310⟩,Z3449,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5185 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1341,Z6128,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z7490,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3546⟩,⟨⟨(R u7 Z315 7),(R Z5374 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1674 1),Z6426,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u56 Z2679 56),Z3806⟩,⟨⟨Z683,(R Z5570 u93 93),Z683,Z683⟩,⟨(R u108 Z1859 108),Z6636,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2949 121),(R Z4913 u84 84)⟩,⟨⟨Z974,Z5910,Z974,Z974⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6883,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5233 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1389,Z6190,Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R Z7589 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R u1 Z404 1),(R Z5419 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1729,Z6476,Z1729,Z1729⟩,Z2726,Z3863⟩,⟨⟨(R u7 Z722 7),(R Z5641 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1918 u103 103) u117 117),Z6688,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4944 u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5984,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6922 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3335,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5299 u114 114) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6256 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2632,(R Z7734 u28 28),Z2632,Z2632⟩,Z3651⟩,⟨⟨Z484,Z5452,Z484,Z484⟩,⟨Z1788,Z6524,Z1788,Z1788⟩,(R u62 (R u56 Z2787 56) 62),Z4069⟩,⟨⟨(R u1 Z828 1),(R Z5698 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1954,Z6777,Z1954,Z1954⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1126,Z6024,Z1126,Z1126⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7093,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3385,(R Z5119 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5344 u90 90),Z247,Z247⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6372,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2660,Z7798,Z2660,Z2660⟩,Z3754⟩,⟨⟨Z609,(R (R Z5515 u93 93) u114 114),Z609,Z609⟩,⟨Z1834,Z6582,Z1834,Z1834⟩,(R u56 Z2885 56),Z4451⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5817 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3201 126),Z5014⟩,⟨⟨(R u56 Z1195 56),Z6074,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7217 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3472,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5198 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1363 u28 28),Z6142,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2417 63),(R Z7512 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3563⟩,⟨⟨(R u7 Z337 7),(R (R Z5378 u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1692 65),Z6440,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2684 56),Z3828⟩,⟨⟨(R Z700 u80 80),Z5596,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1863,Z6650,Z1863,Z1863⟩,(R u121 Z2953 121),(R Z4919 u84 84)⟩,⟨⟨Z982,Z5942,Z982,Z982⟩,⟨(R u57 Z2093 57),Z6888,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3315 u120 120) u127 127),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5245,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,Z6200,Z1393,Z1393⟩,⟨Z2576,(R Z7595 u28 28),Z2576,Z2576⟩,Z3614⟩,⟨⟨(R u65 Z424 65),(R (R Z5425 u93 93) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1740,Z6492,Z1740,Z1740⟩,Z2735,Z3873⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z5659 u117 117),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6710,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z1082,(R Z5992 u28 28),Z1082,Z1082⟩,⟨Z2187,(R Z6972 u28 28),Z2187,Z2187⟩,Z3351,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5315 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u126 Z1542 126),Z6272,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2642,(R Z7743 u28 28),Z2642,Z2642⟩,Z3670⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5481,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u107 Z1799 107),Z6532,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 Z2818 126),(R Z4121 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5715,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1962,Z6801,Z1962,Z1962⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4983⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6032,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7128 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3424,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5350 u90 90),Z269,Z269⟩,⟨Z1639,Z6394,Z1639,Z1639⟩,⟨Z2664,Z7825,Z2664,Z2664⟩,Z3760⟩,⟨⟨Z623,(R Z5521 u93 93),Z623,Z623⟩,⟨(R u108 Z1846 108),Z6596,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 Z2897 56),Z4655⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5826 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1996 7),(R Z6845 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126),Z5019⟩,⟨⟨(R u87 Z1210 87),Z6092,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2344,(R Z7252 u28 28),Z2344,Z2344⟩,Z3503,(R (R Z5153 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5208 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1372,Z6162,Z1372,Z1372⟩,⟨Z2454,(R Z7523 u28 28),Z2454,Z2454⟩,Z3570⟩,⟨⟨(R u7 Z341 7),(R Z5395 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1700 65),Z6448,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2713 u114 114) u120 120),Z3833⟩,⟨⟨(R Z704 u80 80),Z5625,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1879,Z6664,Z1879,Z1879⟩,(R u121 Z2957 121),(R Z4931 u114 114)⟩,⟨⟨(R Z996 u28 28),Z5960,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2117 121),Z6892,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3320,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5271 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6216,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2584,(R Z7688 u28 28),Z2584,Z2584⟩,Z3619⟩,⟨⟨(R u65 Z431 65),Z5431,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1759 u114 114),Z6502,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R Z2743 u61 61),Z3877⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5681 u114 114),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1928,Z6734,Z1928,Z1928⟩,(R u57 Z3022 57),(R Z4960 u114 114)⟩,⟨⟨(R Z1100 u30 30),Z6002,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7036,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3359,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5330 u90 90) u93 93),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u63 Z1557 63),Z6292,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2647,(R Z7751 u28 28),Z2647,Z2647⟩,Z3707⟩,⟨⟨(R Z519 u43 43),(R Z5488 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1819,(R Z6550 u28 28),Z1819,Z1819⟩,(R u56 Z2828 56),Z4235⟩,⟨⟨(R u65 Z854 65),Z5733,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,(R Z6808 u28 28),Z1971,Z1971⟩,Z3119,(R Z4987 u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6048,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u108 Z2285 108),(R Z7132 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3443,(R Z5131 u84 84)⟩⟩,⟨⟨⟨Z292,(R Z5356 u90 90),Z292,Z292⟩,⟨(R Z1655 u80 80),Z6406,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2668,Z7848,Z2668,Z2668⟩,Z3776⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5545 u93 93) u114 114),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1851,Z6610,Z1851,Z1851⟩,(R u57 Z2933 57),Z4703⟩,⟨⟨(R Z940 u23 23),(R (R Z5853 u114 114) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u56 Z2042 56),Z6856,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3209 126),Z5034⟩,⟨⟨(R u57 Z1248 57),Z6104,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),Z7270,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3517,(R (R Z5168 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5178 u84 84) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6120,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),(R Z7357 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5366 u90 90),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u1 Z1666 1),Z6420,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2676,Z3789⟩,⟨⟨(R u16 Z654 16),(R (R Z5562 u93 93) u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1856,Z6628,Z1856,Z1856⟩,(R u57 Z2946 57),(R Z4908 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5890,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6872,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u63 Z3231 63),(R Z5045 u114 114)⟩⟩,⟨⟨⟨Z35,(R Z5227 u93 93),Z35,Z35⟩,⟨Z1381,Z6180,Z1381,Z1381⟩,⟨Z2507,Z7566,Z2507,Z2507⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R Z5406 u90 90) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1723,Z6464,Z1723,Z1723⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z3860⟩,⟨⟨(R u7 Z716 7),Z5633,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1895,Z6682,Z1895,Z1895⟩,(R u121 Z2962 121),(R Z4940 u90 90)⟩,⟨⟨(R Z1046 u23 23),Z5978,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6898,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3328,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5292 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1461,Z6244,Z1461,Z1461⟩,⟨Z2620,Z7717,Z2620,Z2620⟩,Z3644⟩,⟨⟨(R u12 Z456 12),(R Z5439 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,(R u62 Z2781 62),Z3882⟩,⟨⟨(R u1 Z814 1),Z5691,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1945 u46 46),Z6759,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z3048 121),(R Z4971 u93 93)⟩,⟨⟨Z1123,Z6012,Z1123,Z1123⟩,⟨(R u107 Z2226 107),Z7063,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3378,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5340 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6364 u28 28),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2657,(R Z7761 u28 28),Z2657,Z2657⟩,Z3733⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z5511 u93 93),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1828,Z6572,Z1828,Z1828⟩,(R u56 Z2879 56),(R Z4403 u93 93)⟩,⟨⟨Z879,(R Z5768 u114 114),Z879,Z879⟩,⟨(R u7 Z1984 7),Z6837,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3198 126),(R Z5008 u117 117)⟩,⟨⟨(R u87 Z1177 87),Z6060,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2313,Z7153,Z2313,Z2313⟩,Z3456,(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5188 u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1352,(R Z6130 u28 28),Z1352,Z1352⟩,⟨Z2401,(R Z7491 u28 28),Z2401,Z2401⟩,Z3547⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5375 u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u1 Z1677 1),Z6428,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2681,Z3823⟩,⟨⟨Z695,(R (R Z5575 u93 93) u114 114),Z695,Z695⟩,⟨Z1860,Z6644,Z1860,Z1860⟩,(R u121 Z2950 121),(R Z4914 u84 84)⟩,⟨⟨Z976,Z5918,Z976,Z976⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6884,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5239,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,Z6192,Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R Z7590 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨(R u1 Z405 1),(R Z5420 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1734,Z6484,Z1734,Z1734⟩,Z2729,Z3864⟩,⟨⟨(R u7 Z723 7),(R Z5648 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6702,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4945 u90 90)⟩,⟨⟨Z1076,Z5986,Z1076,Z1076⟩,⟨(R u108 Z2173 108),Z6927,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3337,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5301 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6260,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2633,(R Z7736 u28 28),Z2633,Z2633⟩,Z3653⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5457,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1789 u43 43),Z6526,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u62 Z2789 62),Z4081⟩,⟨⟨(R u1 Z830 1),Z5700,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1956,Z6793,Z1956,Z1956⟩,Z3071,(R Z4977 u93 93)⟩,⟨⟨Z1127,Z6026,Z1127,Z1127⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7097 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3386,(R Z5120 u84 84)⟩⟩,⟨⟨⟨Z259,(R Z5345 u90 90),Z259,Z259⟩,⟨Z1633,Z6374,Z1633,Z1633⟩,⟨Z2661,Z7801,Z2661,Z2661⟩,Z3756⟩,⟨⟨Z615,(R Z5516 u93 93),Z615,Z615⟩,⟨Z1837,Z6584,Z1837,Z1837⟩,(R u56 Z2888 56),Z4461⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5819 u117 117),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3202 126),(R Z5015 u114 114)⟩,⟨⟨(R u56 Z1197 56),Z6076,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7238 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498,(R Z5149 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5201 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1364 u28 28),Z6144,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u43 43),Z7520,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3564⟩,⟨⟨(R u7 Z338 7),(R Z5380 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1694 65),Z6442,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2685 56),Z3829⟩,⟨⟨(R Z701 u80 80),Z5601,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u108 Z1864 108),Z6652,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u121 Z2954 121),(R Z4921 u90 90)⟩,⟨⟨Z983,Z5950,Z983,Z983⟩,⟨(R u57 Z2102 57),Z6889,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3317,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5252 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1427,Z6208,Z1427,Z1427⟩,⟨Z2579,(R Z7596 u28 28),Z2579,Z2579⟩,Z3615⟩,⟨⟨(R u65 Z427 65),(R Z5426 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,(R Z6494 u28 28),Z1743,Z1743⟩,Z2738,Z3874⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z5661,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6712,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4950 u90 90)⟩,⟨⟨Z1088,Z5996,Z1088,Z1088⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6982 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3352,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5323 u90 90) u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u126 Z1546 126),Z6276,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2643,(R Z7746 u28 28),Z2643,Z2643⟩,Z3675⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5482 u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u107 Z1805 107),(R Z6534 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2825,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5726 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z6804,Z1963,Z1963⟩,(R u108 Z3114 108),Z4984⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6036,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7129 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3425,(R Z5127 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5352 u90 90),Z270,Z270⟩,⟨Z1641,Z6398,Z1641,Z1641⟩,⟨Z2665,Z7832,Z2665,Z2665⟩,Z3762⟩,⟨⟨Z625,(R (R Z5526 u93 93) u114 114),Z625,Z625⟩,⟨Z1847,Z6600,Z1847,Z1847⟩,(R (R u56 Z2899 56) u64 64),(R Z4675 u114 114)⟩,⟨⟨Z917,(R Z5828 u117 117),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6846 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3206 126),Z5029⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6094,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2346,(R Z7255 u28 28),Z2346,Z2346⟩,Z3505,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5209,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1373,Z6164,Z1373,Z1373⟩,⟨(R u16 Z2463 16),(R Z7524 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3572⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5397 u90 90) u114 114),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u65 Z1701 65),Z6450,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3835⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5626 u114 114),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1885,Z6666,Z1885,Z1885⟩,(R u121 Z2958 121),(R Z4933 u117 117)⟩,⟨⟨Z1023,Z5964,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6893,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3322,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5286 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6224,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2585,(R Z7689 u28 28),Z2585,Z2585⟩,Z3620⟩,⟨⟨Z436,Z5435,Z436,Z436⟩,⟨(R Z1761 u114 114),Z6504,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R Z2744 u61 61),Z3878⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z5683 u117 117),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1931,(R Z6738 u28 28),Z1931,Z1931⟩,(R u63 (R u57 Z3031 57) 63),(R Z4966 u93 93)⟩,⟨⟨Z1103,Z6004,Z1103,Z1103⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7043 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3372,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5332 u90 90) u93 93),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u63 Z1560 63),Z6350,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2648,(R Z7752 u28 28),Z2648,Z2648⟩,Z3708⟩,⟨⟨(R u107 Z535 107),Z5492,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1821,(R Z6552 u28 28),Z1821,Z1821⟩,(R u63 (R u56 Z2830 56) 63),Z4245⟩,⟨⟨(R u65 Z856 65),Z5736,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,(R u126 (R u121 Z3156 121) 126),Z4989⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6050,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7134 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3445,(R (R Z5132 u84 84) u114 114)⟩⟩,⟨⟨⟨Z293,(R (R Z5357 u90 90) u114 114),Z293,Z293⟩,⟨(R Z1656 u80 80),Z6408,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2671 56),Z7852,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3778⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5547 u93 93) u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u108 Z1852 108),Z6612,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u57 Z2939 57),(R Z4715 u117 117)⟩,⟨⟨(R Z942 u23 23),(R Z5855 u114 114),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u56 Z2044 56),Z6858,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3210 126),(R Z5036 u114 114)⟩,⟨⟨(R u121 Z1276 121),Z6108,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2382 126),Z7285,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519,(R Z5170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1312 u28 28),Z6124,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2391 126),(R Z7360 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩,⟨⟨(R Z298 u69 69),(R (R Z5369 u90 90) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u1 Z1668 1),Z6422,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u56 Z2677 56),Z3803⟩,⟨⟨(R u16 Z663 16),(R Z5564 u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1857,Z6632,Z1857,Z1857⟩,(R u57 Z2947 57),(R Z4909 u84 84)⟩,⟨⟨Z971,Z5898,Z971,Z971⟩,⟨(R (R Z2078 u72 72) u103 103),Z6876,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5229 u93 93) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1386,Z6184,Z1386,Z1386⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R (R Z5408 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1724,Z6468,Z1724,Z1724⟩,Z2722,Z3861⟩,⟨⟨(R u7 Z719 7),Z5636,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,Z6684,Z1897,Z1897⟩,(R u121 Z2963 121),(R Z4941 u90 90)⟩,⟨⟨(R Z1047 u23 23),Z5980,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6899,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3331,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5296,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1464,Z6248,Z1464,Z1464⟩,⟨Z2623,Z7732,Z2623,Z2623⟩,Z3645⟩,⟨⟨Z459,Z5441,Z459,Z459⟩,⟨Z1771,Z6514,Z1771,Z1771⟩,(R u62 (R u56 Z2783 56) 62),Z3885⟩,⟨⟨(R u1 Z817 1),(R (R Z5694 u114 114) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1950 u46 46),Z6762,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4972 u93 93)⟩,⟨⟨Z1124,Z6020,Z1124,Z1124⟩,⟨(R u107 Z2233 107),Z7084,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5341 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1606,Z6368,Z1606,Z1606⟩,⟨Z2658,(R Z7766 u28 28),Z2658,Z2658⟩,Z3737⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z5513 u93 93),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1830,Z6576,Z1830,Z1830⟩,(R u56 Z2882 56),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z882,(R (R Z5775 u114 114) u117 117),Z882,Z882⟩,⟨(R u7 Z1986 7),Z6838,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3199 126),Z5010⟩,⟨⟨Z1182,(R Z6062 u28 28),Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z7165,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3458,(R (R Z5142 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5195 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1358,(R Z6132 u28 28),Z1358,Z1358⟩,⟨(R u63 Z2404 63),Z7499,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3548⟩,⟨⟨(R u7 Z335 7),(R (R Z5376 u90 90) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1678 1),Z6430,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2682,Z3826⟩,⟨⟨Z696,(R (R Z5577 u93 93) u117 117),Z696,Z696⟩,⟨(R u108 Z1861 108),Z6646,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u121 Z2951 121),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨Z977,Z5926,Z977,Z977⟩,⟨Z2083,Z6885,Z2083,Z2083⟩,(R u126 Z3303 126),(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1391,(R Z6194 u28 28),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z7592 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨(R u65 Z415 65),(R Z5423 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1735,Z6486,Z1735,Z1735⟩,Z2731,Z3866⟩,⟨⟨(R u7 Z725 7),Z5656,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6704,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨Z1077,Z5988,Z1077,Z1077⟩,⟨(R u108 Z2175 108),(R Z6949 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3339,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5303 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6264,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2635,(R Z7740 u28 28),Z2635,Z2635⟩,Z3661⟩,⟨⟨(R Z488 u76 76),(R Z5460 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1790 u43 43),Z6528,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 Z2790 62),Z4103⟩,⟨⟨(R u65 Z840 65),(R Z5703 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,(R (R Z3092 u44 44) u64 64),Z4979⟩,⟨⟨Z1128,Z6028,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7118 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3388,(R (R Z5121 u84 84) u114 114)⟩⟩,⟨⟨⟨Z267,(R (R Z5346 u90 90) u114 114),Z267,Z267⟩,⟨Z1634,Z6380,Z1634,Z1634⟩,⟨Z2662,Z7810,Z2662,Z2662⟩,Z3758⟩,⟨⟨Z620,(R (R Z5517 u93 93) u117 117),Z620,Z620⟩,⟨(R Z1844 u44 44),Z6592,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u56 Z2890 56),Z4571⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5821,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1993 7),(R Z6842 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3203 126),Z5016⟩,⟨⟨(R u56 Z1200 56),Z6080,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2336,(R Z7248 u28 28),Z2336,Z2336⟩,Z3500,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5204 u90 90) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,Z6148,Z1369,Z1369⟩,⟨(R u107 Z2428 107),Z7521,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3566⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5391 u90 90) u114 114),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u65 Z1695 65),Z6444,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2686,Z3830⟩,⟨⟨(R Z702 u80 80),(R Z5611 u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1867,Z6654,Z1867,Z1867⟩,(R u121 Z2955 121),(R Z4923 u93 93)⟩,⟨⟨Z986,Z5954,Z986,Z986⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6890,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3318,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5264 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6212,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2581,Z7625,Z2581,Z2581⟩,Z3616⟩,⟨⟨(R u65 Z428 65),(R (R Z5427 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1753,Z6498,Z1753,Z1753⟩,(R Z2740 u61 61),Z3875⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5666 u114 114),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,(R u63 (R u57 Z3019 57) 63),Z4955⟩,⟨⟨Z1095,Z5998,Z1095,Z1095⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6999 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3353,(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z5327 u90 90) u93 93),Z164,Z164⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨Z2645,(R Z7748 u28 28),Z2645,Z2645⟩,Z3677⟩,⟨⟨Z493,Z5483,Z493,Z493⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6536 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u56 Z2826 56),(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R u65 Z851 65),Z5730,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,Z6805,Z1966,Z1966⟩,(R u108 Z3116 108),(R Z4985 u114 114)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6040,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u108 Z2280 108),(R Z7130 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3427,(R Z5128 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5353 u90 90),Z290,Z290⟩,⟨Z1643,Z6400,Z1643,Z1643⟩,⟨Z2666,Z7835,Z2666,Z2666⟩,Z3763⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5530 u93 93),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u108 Z1849 108),Z6602,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R u56 Z2900 56) u64 64),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z926,(R Z5833 u117 117),Z926,Z926⟩,⟨Z2030,(R Z6847 u28 28),Z2030,Z2030⟩,(R u126 Z3207 126),(R Z5030 u114 114)⟩,⟨⟨(R u57 Z1239 57),Z6098,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2347,(R Z7256 u28 28),Z2347,Z2347⟩,Z3506,(R Z5165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5216 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1375,Z6166,Z1375,Z1375⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7529 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3574⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z5399 u90 90) u117 117),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u65 Z1704 65),Z6452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z3854⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5628 u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1888,Z6670,Z1888,Z1888⟩,(R u121 Z2959 121),Z4935⟩,⟨⟨Z1032,Z5968,Z1032,Z1032⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6894,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3323,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5287,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6226,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2586,(R Z7690 u28 28),Z2586,Z2586⟩,Z3632⟩,⟨⟨Z440,Z5436,Z440,Z440⟩,⟨(R Z1762 u114 114),Z6506,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2772,Z3879⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5685,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1934,Z6743,Z1934,Z1934⟩,(R u57 Z3033 57),(R Z4967 u93 93)⟩,⟨⟨Z1108,Z6006,Z1108,Z1108⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7048,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3373,(R (R (R Z5109 u84 84) u93 93) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5333 u90 90) u93 93),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u63 Z1566 63),Z6352,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2649,(R Z7754 u28 28),Z2649,Z2649⟩,Z3710⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z5495 u114 114) u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1822,(R Z6562 u28 28),Z1822,Z1822⟩,(R u63 Z2836 63),(R Z4295 u90 90)⟩,⟨⟨Z864,(R (R Z5739 u114 114) u117 117),Z864,Z864⟩,⟨Z1975,Z6816,Z1975,Z1975⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z4995⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6052,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2295,(R Z7135 u28 28),Z2295,Z2295⟩,Z3446,(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5359 u90 90) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1658 u80 80),(R Z6412 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u56 Z2672 56),Z3780⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5559 u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u108 Z1853 108),Z6620,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2940 57),(R Z4904 u84 84)⟩,⟨⟨(R Z943 u23 23),(R (R Z5858 u114 114) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u56 Z2047 56),Z6861,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u63 Z3228 63),Z5037⟩,⟨⟨(R u121 Z1277 121),Z6114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2384 126),Z7292,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3521,(R (R Z5172 u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5181 u84 84) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6126,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2393 126),Z7390,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨(R u7 Z304 7),(R Z5371 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1672 1),Z6424,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2678 56),Z3805⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5566 u93 93) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u108 Z1858 108),Z6634,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R u57 Z2948 57) u61 61),(R Z4911 u84 84)⟩,⟨⟨Z973,Z5906,Z973,Z973⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6881,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5231 u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,Z6188,Z1388,Z1388⟩,⟨(R u57 Z2512 57),Z7586,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R (R Z5413 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1726,Z6472,Z1726,Z1726⟩,Z2723,Z3862⟩,⟨⟨(R u7 Z720 7),(R (R Z5639 u114 114) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1902,Z6686,Z1902,Z1902⟩,(R u121 Z2964 121),(R Z4942 u90 90)⟩,⟨⟨(R Z1049 u23 23),Z5982,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2161 u46 46),Z6900,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3333,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5298 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6252,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2629,(R Z7733 u28 28),Z2629,Z2629⟩,Z3649⟩,⟨⟨Z473,(R Z5448 u114 114),Z473,Z473⟩,⟨(R Z1787 u43 43),Z6516,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 (R u56 Z2786 56) 62),Z3886⟩,⟨⟨(R u1 Z823 1),(R Z5696 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R Z6769 u28 28),Z1951,Z1951⟩,(R u121 Z3059 121),(R (R Z4973 u93 93) u114 114)⟩,⟨⟨Z1125,Z6022,Z1125,Z1125⟩,⟨(R u107 Z2241 107),(R Z7085 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3384,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5342 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u16 Z1614 16),Z6370,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2659,(R Z7768 u28 28),Z2659,Z2659⟩,Z3739⟩,⟨⟨Z599,(R Z5514 u93 93),Z599,Z599⟩,⟨Z1831,Z6580,Z1831,Z1831⟩,(R u56 Z2884 56),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5777 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6839 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3200 126),Z5013⟩,⟨⟨Z1193,Z6068,Z1193,Z1193⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7205 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469,(R (R Z5144 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5196 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1359,Z6136,Z1359,Z1359⟩,⟨(R u63 Z2415 63),(R Z7502 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3550⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5377 u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u65 Z1689 65),Z6432,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 Z2683 56),Z3827⟩,⟨⟨(R Z699 u80 80),(R Z5592 u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u108 Z1862 108),Z6648,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2952 121),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z980,Z5930,Z980,Z980⟩,⟨(R u57 Z2089 57),Z6887,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3306 126),(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5241 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1392,(R Z6196 u28 28),Z1392,Z1392⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z7594 u28 28),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3613⟩,⟨⟨(R u65 Z418 65),(R Z5424 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1736,Z6488,Z1736,Z1736⟩,Z2732,Z3868⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z5657 u114 114),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6708,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4947 u90 90)⟩,⟨⟨Z1079,(R Z5990 u28 28),Z1079,Z1079⟩,⟨(R u108 Z2177 108),(R Z6961 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3341,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5308 u117 117),Z141,Z141⟩,⟨(R u126 Z1541 126),Z6268,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2640,(R Z7741 u28 28),Z2640,Z2640⟩,Z3663⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5469 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1791 u43 43),Z6530,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 Z2792 62),(R Z4105 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5711 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1961,(R Z6796 u28 28),Z1961,Z1961⟩,(R (R Z3093 u28 28) u64 64),Z4981⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6030,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7126,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3390,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5348 u90 90) u117 117),Z268,Z268⟩,⟨Z1637,Z6382,Z1637,Z1637⟩,⟨Z2663,Z7817,Z2663,Z2663⟩,Z3759⟩,⟨⟨Z621,(R Z5519 u93 93),Z621,Z621⟩,⟨Z1845,Z6594,Z1845,Z1845⟩,(R u56 Z2891 56),Z4631⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5824 u114 114) u117 117),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1995 7),(R Z6843 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3204 126),(R Z5017 u117 117)⟩,⟨⟨(R Z1203 u23 23),Z6082,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2342,(R Z7249 u28 28),Z2342,Z2342⟩,Z3501,(R (R Z5151 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5206 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1370,Z6150,Z1370,Z1370⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z7522 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3568⟩,⟨⟨(R u7 Z340 7),(R (R Z5393 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),Z6446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2700,Z3832⟩,⟨⟨Z703,Z5615,Z703,Z703⟩,⟨Z1871,Z6656,Z1871,Z1871⟩,(R u121 Z2956 121),Z4927⟩,⟨⟨Z989,Z5956,Z989,Z989⟩,⟨(R u121 Z2115 121),(R Z6891 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319,(R (R Z5067 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6214,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2582,(R Z7633 u28 28),Z2582,Z2582⟩,Z3617⟩,⟨⟨(R u65 Z430 65),(R Z5429 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,Z6500,Z1756,Z1756⟩,(R Z2741 u61 61),Z3876⟩,⟨⟨(R u16 Z774 16),Z5670,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1925,(R Z6721 u28 28),Z1925,Z1925⟩,(R u57 Z3020 57),Z4958⟩,⟨⟨(R Z1098 u30 30),Z6000,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7029,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3357,(R (R Z5105 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5328 u90 90) u93 93),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1554,Z6288,Z1554,Z1554⟩,⟨Z2646,(R Z7749 u28 28),Z2646,Z2646⟩,Z3689⟩,⟨⟨(R u12 Z499 12),(R Z5484 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1818,(R Z6538 u28 28),Z1818,Z1818⟩,(R u63 (R u56 Z2827 56) 63),(R Z4171 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5732 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,Z6807,Z1969,Z1969⟩,(R u108 Z3117 108),Z4986⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6046,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u108 Z2282 108),(R Z7131 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3428,(R Z5130 u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5355 u90 90),Z291,Z291⟩,⟨Z1650,Z6404,Z1650,Z1650⟩,⟨(R u56 Z2667 56),Z7846,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3775⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5543 u93 93),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1850,Z6604,Z1850,Z1850⟩,(R (R u56 Z2904 56) u64 64),(R Z4695 u117 117)⟩,⟨⟨(R Z938 u23 23),(R (R Z5839 u114 114) u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2041,Z6854,Z2041,Z2041⟩,(R u126 Z3208 126),(R Z5032 u117 117)⟩,⟨⟨(R u57 Z1242 57),Z6100,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),Z7267,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3512,(R (R Z5166 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5218 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1378,Z6168,Z1378,Z1378⟩,⟨(R u108 Z2485 108),Z7541,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3579⟩,⟨⟨(R u7 Z344 7),(R Z5401 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1706,(R Z6456 u28 28),Z1706,Z1706⟩,(R (R Z2716 u84 84) u114 114),Z3858⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5630,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1893,Z6672,Z1893,Z1893⟩,(R u121 Z2960 121),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z1041,Z5974,Z1041,Z1041⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6895,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3324,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5288 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6232,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2613,(R Z7692 u28 28),Z2613,Z2613⟩,Z3633⟩,⟨⟨(R u12 Z452 12),(R Z5437 u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1763 u114 114),Z6508,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u62 (R u56 Z2774 56) 62),Z3880⟩,⟨⟨(R u16 Z782 16),(R Z5687 u114 114),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1936,Z6746,Z1936,Z1936⟩,(R u121 Z3046 121),(R Z4968 u93 93)⟩,⟨⟨Z1114,Z6008,Z1114,Z1114⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7051,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3375,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1574 u23 23),Z6356,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2652,(R Z7757 u28 28),Z2652,Z2652⟩,Z3713⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z5499 u117 117),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1824,(R Z6564 u28 28),Z1824,Z1824⟩,(R u63 Z2839 63),(R Z4307 u90 90)⟩,⟨⟨Z875,(R Z5741 u114 114),Z875,Z875⟩,⟨Z1976,(R Z6819 u28 28),Z1976,Z1976⟩,(R u126 Z3195 126),(R Z4996 u114 114)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6056,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2308,Z7143,Z2308,Z2308⟩,Z3447,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5361 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,(R u56 Z2673 56),Z3783⟩,⟨⟨Z652,(R (R Z5560 u93 93) u114 114),Z652,Z652⟩,⟨Z1854,Z6622,Z1854,Z1854⟩,(R u57 Z2941 57),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z958,(R Z5864 u117 117),Z958,Z958⟩,⟨Z2052,Z6864,Z2052,Z2052⟩,(R u63 Z3229 63),Z5040⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z6116,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2386 126),(R Z7322 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522,(R Z5173 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23182 ok23182)
