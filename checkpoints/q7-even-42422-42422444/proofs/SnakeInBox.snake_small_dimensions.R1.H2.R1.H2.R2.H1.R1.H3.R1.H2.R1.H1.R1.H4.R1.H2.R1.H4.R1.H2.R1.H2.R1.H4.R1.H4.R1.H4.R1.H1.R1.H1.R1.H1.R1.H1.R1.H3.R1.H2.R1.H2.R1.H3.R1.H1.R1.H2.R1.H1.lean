import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s19944 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7453205256490795139080) (lf 548869) (lf 548869)) (lf 1433647) (lf 8523604059) (lf 3359079)) (node (node (lf 9731940489) (lf 972865490508840982) (lf 9731940489) (lf 9731940489)) (lf 175926223028256) (lf 1892553) (lf 139649520484396)) (node (node (lf 1270064574955216914) (lf 909834889216999492) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 14564270277) (lf 1859795) (lf 139654620758136)) (node (lf 12953329809) (lf 1531274456545771540) (lf 3326223) (lf 1103489671851704356))) (node (node (node (lf 4630618117) (lf 7453376393276635529224) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 53332689952801) (lf 3391859)) (node (node (lf 10403094675) (lf 828753601639006240) (lf 10403094675) (lf 10403094675)) (lf 13624713411) (lf 1062978719843958954) (lf 1736788)) (node (node (lf 121506572230805) (lf 972891881472655422) (lf 121506572230805) (lf 121506572230805)) (lf 128657491845314) (lf 1121531563521802424) (lf 1103478674856214536)) (node (lf 15235113123) (lf 188022797254678) (lf 3326251) (lf 1103478677137915946))) (node (node (node (lf 1155085) (lf 7305577262904345001996) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 1013431976446263456) (lf 3473789)) (node (node (lf 117108525670533) (lf 1071957877390688292) (lf 117108525670533) (lf 117108525670533)) (lf 116561454579844) (lf 110621361574202983892762670) (lf 139653412798566)) (node (lf 4228112411) (lf 16040730831) (lf 140204310388927) (lf 1103492968776024076)) (node (lf 126455515504802) (lf 122610379350219) (lf 3195211) (lf 134704134553680))) (node (node (node (lf 1695889) (lf 936849886958714892) (lf 1695889) (lf 1695889)) (lf 11946770586) (lf 61029808136231) (lf 105563585773596)) (node (node (lf 12416360585) (lf 972885282792177702) (lf 12416360585) (lf 12416360585)) (lf 44535120437257) (lf 1958065) (lf 128657088397396)) (node (lf 53330676293661) (lf 15101206729) (lf 3178761) (lf 134704671146006)) (node (lf 26941055131685) (lf 6510321749) (lf 3424599) (lf 1103512764146368586)))) (node (node (node (node (lf 1597573) (lf 972868788104249352) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 123710025195679) (lf 3539303)) (node (node (lf 10805715081) (lf 936849887629803542) (lf 10805715081) (lf 10805715081)) (lf 106115288670369) (lf 1925227) (lf 126455380754476)) (node (node (lf 10671579283) (lf 909835988728627270) (lf 10671579283) (lf 10671579283)) (lf 119311039013001) (lf 2040053) (lf 9150639022727563657306)) (node (lf 1335331) (lf 117112149942421) (lf 3244315) (lf 134704671260708))) (node (node (node (lf 11074084997) (lf 8191291192222633558024) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 123710025212113) (lf 3408249)) (node (node (lf 14161207443) (lf 972874287273082912) (lf 14161207443) (lf 14161207443)) (lf 14161600707) (lf 7315742765) (lf 1917034)) (node (node (lf 121506572181645) (lf 8191291225207982391364) (lf 121506572181645) (lf 121506572181645)) (lf 5436465223) (lf 1007725) (lf 1103496267042521096)) (node (lf 94569074278532) (lf 14564368585) (lf 3408193) (lf 1103512761998884906))) (node (node (node (lf 1206988891270283277) (lf 8191020978444014092300) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 1466531) (lf 7181492323) (lf 3408255)) (node (node (lf 253975) (lf 828755801064947750) (lf 253975) (lf 253975)) (lf 5302198343) (lf 16040943791) (lf 123158187999296)) (node (lf 6375858207) (lf 14966972615) (lf 140204243271870) (lf 1103512759985618956)) (node (lf 3288637449) (lf 122610245066907) (lf 3178833) (lf 134704671473726))) (node (node (node (lf 113261375897744) (lf 972859992816402452) (lf 113261375897744) (lf 113261375897744)) (lf 11732696719620923834398) (lf 16040911075) (lf 128653330300956)) (node (node (lf 14563942537) (lf 936849888971980842) (lf 14563942537) (lf 14563942537)) (lf 119310502125765) (lf 1712305) (lf 126458467762266)) (node (lf 10625756967207516225552) (lf 1008921229322158224) (lf 3326217) (lf 1103473178908606496)) (node (lf 59926403915789) (lf 14832853205) (lf 3440987) (lf 134705074339934)))) (node (node (node (node (lf 106663500726404) (lf 891813890416492552) (lf 106663500726404) (lf 106663500726404)) (lf 4228243495) (lf 140202699612319) (lf 3457387)) (node (node (lf 14027071633) (lf 8191246163922941165590) (lf 14027071633) (lf 14027071633)) (lf 869299194036617376) (lf 109412288167125515646877738) (lf 8486457131592242069548)) (node (node (lf 18143888236565) (lf 936859785516154954) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 17114783975) (lf 9371999954911015813216)) (node (lf 11208532131) (lf 121510330671253) (lf 3211553) (lf 134702523793446))) (node (node (node (lf 13221601413) (lf 5903624713299868942348) (lf 13221601413) (lf 13221601413)) (lf 4362477615) (lf 123710025113761) (lf 3506553)) (node (node (lf 1220629) (lf 828753601907441700) (lf 1220629) (lf 1220629)) (lf 8338874188302428700867) (lf 1941677) (lf 128657088397396)) (node (node (lf 990878240020267148) (lf 1071975471858434118) (lf 990878240020267148) (lf 990878240020267148)) (lf 6375989323) (lf 2007261) (lf 1103466580496564236)) (node (lf 11544076420) (lf 16711885001) (lf 3195205) (lf 1103496269726875696))) (node (node (node (lf 774704907479523460) (lf 7231817308207136849932) (lf 774704907479523460) (lf 774704907479523460)) (lf 16644571321) (lf 15772442819) (lf 3539327)) (node (node (lf 12416376981) (lf 855785095410728998) (lf 12416376981) (lf 12416376981)) (lf 1035941177416278210) (lf 17114718383) (lf 9150639008433912496192)) (node (lf 14966595743) (lf 1712209) (lf 3162371) (lf 1103490770289606676)) (node (lf 10994736874783114616866) (lf 999920078253867162) (lf 3293521) (lf 134704671522884))) (node (node (node (lf 3288473613) (lf 828750302298767380) (lf 3288473613) (lf 3288473613)) (lf 140200686117039) (lf 16040911047) (lf 109962706092076)) (node (node (lf 972865490509791368) (lf 999900284157935664) (lf 972865490509791368) (lf 972865490509791368)) (lf 14027399367) (lf 1666398938913718322) (lf 126458870415456)) (node (lf 12953329823) (lf 679955) (lf 3260685) (lf 1103490771094913056)) (node (lf 97318390243469) (lf 14832803997) (lf 3490145) (lf 5682272789415183171592)))) (node (node (node (node (lf 2483101701) (lf 999900281473581064) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 9371954918371161129118) (lf 3309935)) (node (node (lf 1543675923) (lf 828753601236353050) (lf 1543675923) (lf 1543675923)) (lf 5033730115) (lf 131407411765419) (lf 136352327729216)) (node (node (lf 88521223397525) (lf 1071971072872398928) (lf 88521223397525) (lf 88521223397525)) (lf 129207314768067) (lf 3080313) (lf 1103464381204840456)) (node (lf 11476983971) (lf 9003002017000365523092) (lf 3457321) (lf 1103496269055787046))) (node (node (node (lf 1122313) (lf 6493920523659648335884) (lf 1122313) (lf 1122313)) (lf 11879702701) (lf 123709622460577) (lf 3375485)) (node (node (lf 14295408787) (lf 882806693040783396) (lf 14295408787) (lf 14295408787)) (lf 116561655931074) (lf 13503584176538450182222) (lf 136354072559706)) (node (lf 2214846487) (lf 7449862223) (lf 69826438225983) (lf 1103478675124649996)) (node (lf 11678310562) (lf 104576584825608357357961290) (lf 3342663) (lf 134702926594110))) (node (node (node (lf 647215) (lf 972865489837752332) (lf 647215) (lf 647215)) (lf 12013887643) (lf 195720318304292) (lf 123155772080156)) (node (node (lf 12416376969) (lf 936849888703545382) (lf 12416376969) (lf 12416376969)) (lf 1646665) (lf 9372022478413690945710) (lf 139651399532616)) (node (lf 12819095703) (lf 1513262256791076880) (lf 3318163) (lf 134702523662358)) (node (lf 15772016811) (lf 1810525) (lf 3473749) (lf 134704671539270))) (node (node (node (lf 5435957257) (lf 972868788909555732) (lf 5435957257) (lf 5435957257)) (lf 1144019871287591070) (lf 15503777959) (lf 123156845821996)) (node (node (lf 972878685320413320) (lf 882809992917844030) (lf 972878685320413320) (lf 972878685320413320)) (lf 13490512009) (lf 2007219) (lf 128658296356966)) (node (lf 15100813469) (lf 14698569875) (lf 3211535) (lf 1103475378200330276)) (node (lf 1062946280693907620) (lf 69825498701915) (lf 3424613) (lf 828747002958528520))))) (node (node (node (node (node (lf 1161964990027153412) (lf 828752500516749320) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 3288719403) (lf 69825364451359) (lf 3408231)) (node (node (lf 10805715085) (lf 828752501456273430) (lf 10805715085) (lf 10805715085)) (lf 106115691389105) (lf 16711999689) (lf 105564659515436)) (node (node (lf 10671595675) (lf 936856486981271620) (lf 10671595675) (lf 10671595675)) (lf 119310502109321) (lf 1859763) (lf 9371981933915436531796)) (node (lf 15100813457) (lf 1531274456545656852) (lf 3227925) (lf 1103490771363348516))) (node (node (node (lf 4630683653) (lf 972886380290555912) (lf 4630683653) (lf 4630683653)) (lf 16040452267) (lf 1585320401457348688) (lf 3424627)) (node (node (lf 12013707411) (lf 7674593220167616217120) (lf 12013707411) (lf 12013707411)) (lf 14161584323) (lf 1071985919098699946) (lf 1785946)) (node (node (lf 121506572230797) (lf 972886384317087812) (lf 121506572230797) (lf 121506572230797)) (lf 1053962173398212802) (lf 1040507) (lf 134702523547656)) (node (lf 8338730055520019054755) (lf 136904298930389) (lf 3309873) (lf 134702523826218))) (node (node (node (lf 9887652997286160605188) (lf 7453151215494289850380) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12953460881) (lf 1013430876934635680) (lf 3506557)) (node (node (lf 954848892909928580) (lf 972885282657959972) (lf 954848892909928580) (lf 954848892909928580)) (lf 116561655931012) (lf 16040943847) (lf 109964048269376)) (node (lf 6375596059) (lf 13893198023) (lf 140204310257855) (lf 1103496267310956556)) (node (lf 3288653861) (lf 122610379350171) (lf 3244363) (lf 16443441336))) (node (node (node (lf 1433759) (lf 118759604977676) (lf 1433759) (lf 1433759)) (lf 1564735) (lf 1612349146651181126) (lf 116558702215196)) (node (node (lf 14563844233) (lf 972886382303821862) (lf 14563844233) (lf 14563844233)) (lf 1477224663142154248) (lf 1941713) (lf 136353669906516)) (node (lf 10625612834976808796176) (lf 123709085524113) (lf 3211529) (lf 1103472078994309146)) (node (lf 26941055131661) (lf 6510321693) (lf 3490135) (lf 134704671621200)))) (node (node (node (node (lf 1335443) (lf 828759097586614280) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 140202833862863) (lf 3359083)) (node (node (lf 11879456905) (lf 118759605059606) (lf 11879456905) (lf 11879456905)) (lf 106115624272048) (lf 61030076604459) (lf 128654404042796)) (node (node (lf 14698143899) (lf 936857586492899398) (lf 14698143899) (lf 14698143899)) (lf 14027399305) (lf 2007253) (lf 9371999951612480929882)) (node (lf 2617548835) (lf 121510599237829) (lf 3277083) (lf 1103503965503078436))) (node (node (node (lf 13221568645) (lf 1071975467697684488) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715651750) (lf 123710025212065) (lf 3424633)) (node (node (lf 12013756563) (lf 936849888300892192) (lf 12013756563) (lf 12013756563)) (lf 15235342531) (lf 892973) (lf 2031736)) (node (node (lf 720662262378037388) (lf 1071975471724216388) (lf 720662262378037388) (lf 720662262378037388)) (lf 6376005711) (lf 893021) (lf 134704671031304)) (node (lf 11544076450) (lf 16711885013) (lf 3440961) (lf 134702523875376))) (node (node (node (lf 95117487743109) (lf 8781316788803793485836) (lf 95117487743109) (lf 95117487743109)) (lf 1466515) (lf 15772475619) (lf 3441023)) (node (node (lf 10671546515) (lf 828759099599880230) (lf 10671546515) (lf 10671546515)) (lf 6912811079) (lf 17114718439) (lf 126456722931776)) (node (lf 10805829787) (lf 16040714439) (lf 140204243140798) (lf 1103472078591655956)) (node (lf 162730942447652) (lf 122610245001371) (lf 3211601) (lf 1103490773510832196))) (node (node (node (lf 1187857) (lf 828747003763834900) (lf 1187857) (lf 1187857)) (lf 12953575599) (lf 15504007367) (lf 136349911810076)) (node (node (lf 14564139169) (lf 891813893100847152) (lf 14564139169) (lf 14564139169)) (lf 13490512069) (lf 130857723101360) (lf 128657491050586)) (node (lf 10805829789) (lf 696403) (lf 3178765) (lf 1103478676466827296)) (node (lf 97318390292645) (lf 14832853149) (lf 3490139) (lf 5460866824533992112136)))) (node (node (node (node (lf 1089541) (lf 909828288926007304) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 1144037465621479630) (lf 3162479)) (node (node (lf 14027202705) (lf 828750302701420570) (lf 14027202705) (lf 14027202705)) (lf 106115221553312) (lf 109412288176132714901618730) (lf 8634031084182186917932)) (node (node (lf 18143888236557) (lf 1071967774337515594) (lf 18143888236557) (lf 18143888236557)) (lf 1486237360290619458) (lf 2039929) (lf 9372063005305799114848)) (node (lf 11476967587) (lf 9003002018649834406084) (lf 3244321) (lf 1103489671985922086))) (node (node (node (lf 11074183301) (lf 6051198665889813790732) (lf 11074183301) (lf 11074183301)) (lf 4362477613) (lf 123709890961617) (lf 3539321)) (node (node (lf 1243008891726479364) (lf 972868789983297572) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1613893) (lf 1957999) (lf 123159932829786)) (node (lf 990879889489035404) (lf 7449731147) (lf 1941725) (lf 1103469879031496716)) (node (lf 385063) (lf 1117015867454554312) (lf 3162439) (lf 134704671359024))) (node (node (node (lf 85771571798148) (lf 972862191302819852) (lf 85771571798148) (lf 85771571798148)) (lf 12819259563) (lf 15772442787) (lf 94568469331996)) (node (node (lf 14563860629) (lf 882806693175001126) (lf 14563860629) (lf 14563860629)) (lf 126457260597442) (lf 140203773485263) (lf 119860189937736)) (node (lf 10671579287) (lf 53331750412361) (lf 3187075) (lf 1103496267847827476)) (node (lf 11745468587) (lf 999920078253801626) (lf 3342673) (lf 1103503967650562116))) (node (node (node (lf 5435957261) (lf 7231844334202947633172) (lf 5435957261) (lf 5435957261)) (lf 140200686117023) (lf 16040911015) (lf 1409068)) (node (node (lf 972878685320429716) (lf 972885283463266352) (lf 972878685320429716) (lf 972878685320429716)) (lf 114912455614601) (lf 2023669) (lf 128657893703776)) (node (lf 15100813471) (lf 14698586323) (lf 3293453) (lf 1103496268653133856)) (node (lf 130304007577741) (lf 1008927827197329564) (lf 3514795) (lf 5903633718300100444168)))) (node (node (node (node (lf 4630585349) (lf 972881982243979272) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 1144037465621381278) (lf 3342703)) (node (node (lf 1812111379) (lf 882806692369694746) (lf 1812111379) (lf 1812111379)) (lf 5033746499) (lf 1071986469458690250) (lf 1638472)) (node (node (lf 88521223397517) (lf 130856380727406) (lf 88521223397517) (lf 88521223397517)) (lf 119860593516738) (lf 16712130777) (lf 1103469878763061256)) (node (lf 12013854883) (lf 9003002018649834291348) (lf 3522857) (lf 134704671277094))) (node (node (node (lf 1188989885118226436) (lf 828743704692031500) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12953460911) (lf 1013431976714764496) (lf 3391869)) (node (node (lf 10537312389) (lf 891813892295540772) (lf 10537312389) (lf 10537312389)) (lf 954873085387358340) (lf 13503516619794991923246) (lf 126458870415456)) (node (lf 4228128799) (lf 14027448523) (lf 1720444884832075870) (lf 134702523580428)) (node (lf 126455515504802) (lf 104576584825608357357961242) (lf 3457353) (lf 134703329247300))) (node (node (node (lf 1216014783430770704) (lf 828753600296828940) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12752142506) (lf 195719646969892) (lf 126454307012636)) (node (node (lf 14563860617) (lf 118759605190694) (lf 14563860617) (lf 14563860617)) (lf 44535120453701) (lf 1958125) (lf 9150539933640156676168)) (node (lf 14966579351) (lf 12396644407632502259728) (lf 3350935) (lf 1103489670912180246)) (node (lf 15771984035) (lf 6510321755) (lf 3490133) (lf 1103503967784779846))) (node (node (node (lf 3288604689) (lf 936849887495585812) (lf 3288604689) (lf 3288604689)) (lf 1581121) (lf 131407143297191) (lf 126455380754476)) (node (node (lf 1269787) (lf 891817192172601406) (lf 1269787) (lf 1269787)) (lf 119311039013061) (lf 2023651) (lf 136354877866086)) (node (lf 106113677893777) (lf 981901281160872082) (lf 3244303) (lf 1103478676735262756)) (node (lf 1062946280693907596) (lf 8523620447) (lf 3457381) (lf 7305604282303086018568))))) (node (node (node (node (node (lf 1204357) (lf 972867688592605192) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 123710025195727) (lf 3424615)) (node (node (lf 11879456909) (lf 828753600967917590) (lf 11879456909) (lf 11879456909)) (lf 106115691389089) (lf 2040009) (lf 109962706092076)) (node (node (lf 10537361555) (lf 118760410644548) (lf 10537361555) (lf 10537361555)) (lf 13490495625) (lf 1728691) (lf 8634085152666482901082)) (node (lf 15101075617) (lf 119311307530437) (lf 3162395) (lf 1103492970386636836))) (node (node (node (lf 9463472261) (lf 8191246156226359771144) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 1585320401457348640) (lf 3252619)) (node (node (lf 10403111059) (lf 972868789714862112) (lf 10403111059) (lf 10403111059)) (lf 15235326147) (lf 1941613) (lf 1835104)) (node (node (lf 88521223348365) (lf 8191246189211708604484) (lf 88521223348365) (lf 88521223348365)) (lf 1695823) (lf 1007723) (lf 1103489669972656136)) (node (lf 1351717) (lf 15101272277) (lf 3277119) (lf 1103489672254357546))) (node (node (node (lf 1206980094371930116) (lf 7674512144379207122956) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 864788446912544912) (lf 843875) (lf 3359103)) (node (node (lf 2080563219) (lf 972886382169604132) (lf 2080563219) (lf 2080563219)) (lf 1630279) (lf 17114718443) (lf 116561118134336)) (node (lf 4228112407) (lf 14966972619) (lf 140203773386943) (lf 134704671064076)) (node (lf 2617548809) (lf 121510733373595) (lf 3293515) (lf 134705074077790))) (node (node (node (lf 1695903) (lf 972885281047347212) (lf 1695903) (lf 1695903)) (lf 4362592303) (lf 1612349146651181094) (lf 123155772080156)) (node (node (lf 14564139157) (lf 972891879862042662) (lf 14564139157) (lf 14564139157)) (lf 1477224663142137864) (lf 1941681) (lf 139652204838996)) (node (lf 10625756950164884652048) (lf 14027399313) (lf 3227913) (lf 134702523695130)) (node (lf 24741897609229) (lf 6241820701) (lf 3359067) (lf 1103503968455868496)))) (node (node (node (node (lf 1597587) (lf 972874285662470152) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 140202833862815) (lf 3391851)) (node (node (lf 14026940553) (lf 8191237156723686408214) (lf 14026940553) (lf 14026940553)) (lf 106115624272032) (lf 109412288176133265261609034) (lf 136350985551916)) (node (node (lf 981871590655615122) (lf 118760544862278) (lf 981871590655615122) (lf 981871590655615122)) (lf 14564270217) (lf 17114800375) (lf 9372063002007264231514)) (node (lf 2885984291) (lf 121510599237781) (lf 3326235) (lf 1103512761596231716))) (node (node (node (lf 10000375941) (lf 5534689831825006821388) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 123710025179345) (lf 3449251)) (node (node (lf 14161240211) (lf 999900283084193824) (lf 14161240211) (lf 14161240211)) (lf 14161633475) (lf 1941739) (lf 2080894)) (node (node (lf 990879889489084564) (lf 972891882009526342) (lf 990879889489084564) (lf 990879889489084564)) (lf 7449747535) (lf 208915397443676) (lf 1103503963624030216)) (node (lf 11074289796) (lf 15101272265) (lf 3522881) (lf 1103489672657010736))) (node (node (node (lf 95118293082253) (lf 972859992279531532) (lf 95118293082253) (lf 95118293082253)) (lf 4228177943) (lf 15504007363) (lf 3473791)) (node (node (lf 10604437650) (lf 7305703377987562766374) (lf 10604437650) (lf 10604437650)) (lf 12027736546106405347394) (lf 16040911055) (lf 8634058116775067467840)) (node (lf 10805829783) (lf 16040845519) (lf 140203706269886) (lf 134702523645972)) (node (lf 1400875) (lf 120410684874907) (lf 3244369) (lf 1103492972534120516))) (node (node (node (lf 1140957193) (lf 7231817312605183361044) (lf 1140957193) (lf 1140957193)) (lf 12953575583) (lf 15504007335) (lf 139648446742556)) (node (node (lf 14564139145) (lf 936849889374634032) (lf 14564139145) (lf 14564139145)) (lf 110514274869385) (lf 1007715) (lf 136354072559706)) (node (lf 106113677910173) (lf 6107603027) (lf 3195149) (lf 134702523744288)) (node (lf 97318390292621) (lf 15101305045) (lf 3318163) (lf 5903588682303826657288)))) (node (node (node (node (lf 872488965) (lf 936849886690279432) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 1008928926708908190) (lf 3244399)) (node (node (lf 7674638256168252833928) (lf 7231844337501482516506) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1597507) (lf 131407411962059) (lf 1572928)) (node (node (lf 15944730714125) (lf 118761215950928) (lf 15944730714125) (lf 15944730714125)) (lf 1486246156383641666) (lf 3080313) (lf 9372063010803357253738)) (node (lf 12013838499) (lf 9003002018649834406036) (lf 3277089) (lf 1103490771497566246))) (node (node (node (lf 13221666949) (lf 6124985642184786214924) (lf 13221666949) (lf 13221666949)) (lf 3288702993) (lf 123709890961569) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 828759099465662500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 5704851525) (lf 69826438324327) (lf 126458467762266)) (node (lf 1302559) (lf 6375989319) (lf 16376496348) (lf 1103472078054785036)) (node (lf 843815) (lf 1794139) (lf 3211591) (lf 1103503966308384816))) (node (node (node (lf 94567664820356) (lf 828750301761896460) (lf 94567664820356) (lf 94567664820356)) (lf 12819259547) (lf 1053968771877191842) (lf 1277980)) (node (node (lf 12416458903) (lf 891813892429758502) (lf 12416458903) (lf 12416458903)) (lf 126457663258823) (lf 140203773485231) (lf 128656283091016)) (node (lf 12819095707) (lf 12396644407632502259728) (lf 3195139) (lf 134704671129620)) (node (lf 11611234467) (lf 990912328639266970) (lf 3375445) (lf 1103512763743715396))) (node (node (node (lf 2214731785) (lf 972865490374623252) (lf 2214731785) (lf 2214731785)) (lf 17114325167) (lf 16577781959) (lf 116559775957036)) (node (node (lf 972878684649324680) (lf 972886382974910512) (lf 972878684649324680) (lf 972878684649324680)) (lf 14564270279) (lf 2007267) (lf 136354475212896)) (node (lf 10805813393) (lf 14295916739) (lf 3326221) (lf 134704671227936)) (node (lf 130303739076749) (lf 1826911) (lf 3375461) (lf 8191029983444245594120)))) (node (node (node (node (lf 1409392645) (lf 972885280778911752) (lf 1409392645) (lf 1409392645)) (lf 16040468655) (lf 1144036915530023070) (lf 3482023)) (node (node (lf 1812127763) (lf 891813891624452122) (lf 1812127763) (lf 1812127763)) (lf 6644392003) (lf 1071986469458690218) (lf 123158724870216)) (node (node (lf 121506840682651) (lf 972885284402790462) (lf 121506840682651) (lf 121506840682651)) (lf 128656686538946) (lf 16712130745) (lf 1103472077786349576)) (node (lf 15235080355) (lf 6375923735) (lf 3162411) (lf 1103503965637296166))) (node (node (node (lf 13490069641) (lf 7010429357724455305228) (lf 13490069641) (lf 13490069641)) (lf 106114751766673) (lf 1013431976714764448) (lf 3416479)) (node (node (lf 14295474325) (lf 936849888569327652) (lf 14295474325) (lf 14295474325)) (lf 109964384813188) (lf 13503584176538449985582) (lf 128657893703776)) (node (lf 6375612447) (lf 14027448519) (lf 1720444884832075838) (lf 1103489670241091596)) (node (lf 15436406946) (lf 104576584816600607743361050) (lf 3490121) (lf 134703463465030))) (node (node (node (lf 1302673) (lf 972868788372684812) (lf 1302673) (lf 1302673)) (lf 12752142490) (lf 195720318058532) (lf 139648446742556)) (node (node (lf 14564139159) (lf 999900283486847014) (lf 14564139159) (lf 14564139159)) (lf 40136939708425) (lf 16040960209) (lf 119860995244116)) (node (lf 14966841503) (lf 14027448521) (lf 3449251) (lf 1103490770423824406)) (node (lf 1053937981860438178) (lf 6241869909) (lf 3359063) (lf 1103512763877933126))) (node (node (node (lf 5436088337) (lf 8191237155624174780436) (lf 5436088337) (lf 5436088337)) (lf 35738356162593) (lf 9076870067985174806694) (lf 128654404042796)) (node (node (lf 1270031589472165906) (lf 118760007991358) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 14027399365) (lf 2023635) (lf 136355146301546)) (node (lf 123705863938193) (lf 1744981) (lf 3260687) (lf 134702523777060)) (node (lf 1062944631225090188) (lf 6510338079) (lf 3506533) (lf 6272613635771236352008))))) (node (node (node (node (node (lf 1335429) (lf 828753600028393480) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 140202833862875) (lf 3457383)) (node (node (lf 14026940557) (lf 972874286601994262) (lf 14026940557) (lf 14026940557)) (lf 106115691323553) (lf 16644882632) (lf 116559775957036)) (node (node (lf 14698127515) (lf 999906881764573252) (lf 14698127515) (lf 14698127515)) (lf 14564335817) (lf 1108019663920054450) (lf 9150593986731289870426)) (node (lf 8265006124671624773776) (lf 121510330785989) (lf 3195163) (lf 1103496268921569316))) (node (node (node (lf 10000343173) (lf 972891877848776712) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 123710025212121) (lf 3375481)) (node (node (lf 12013723795) (lf 828759099197227040) (lf 12013723795) (lf 12013723795)) (lf 13624729795) (lf 893035) (lf 1884262)) (node (node (lf 121506840682637) (lf 972891881875308612) (lf 121506840682637) (lf 121506840682637)) (lf 5436465227) (lf 1007707) (lf 1103490769484300296)) (node (lf 368677) (lf 136903762026697) (lf 3350935) (lf 1103496269324222506))) (node (node (node (lf 1206988890464952324) (lf 972858892767887372) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 1466419) (lf 876643) (lf 3383707)) (node (node (lf 188435) (lf 972891879727824932) (lf 188435) (lf 188435)) (lf 4899528771) (lf 16040943823) (lf 119859653066816)) (node (lf 6375596055) (lf 16040714443) (lf 140204243271902) (lf 1103503963892465676)) (node (lf 3288653833) (lf 122610245066955) (lf 3342667) (lf 134706147819630))) (node (node (node (lf 1695919) (lf 972891878117212172) (lf 1695919) (lf 1695919)) (lf 8523358271) (lf 1612345298024710182) (lf 126454307012636)) (node (node (lf 12416458889) (lf 999917875672891430) (lf 12416458889) (lf 12416458889)) (lf 114912455614661) (lf 15906513073) (lf 123159932829786)) (node (lf 87046201075363972919820304) (lf 15101206673) (lf 3260681) (lf 1103472079396962336)) (node (lf 26941055082509) (lf 15101305051) (lf 3391835) (lf 1103512764549021776)))) (node (node (node (node (lf 1597603) (lf 882806691161735176) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 140202699612367) (lf 3441003)) (node (node (lf 11879587985) (lf 972886381230080022) (lf 11879587985) (lf 11879587985)) (lf 106115624206496) (lf 109412288176133265261609002) (lf 139649520484396)) (node (node (lf 1286173) (lf 999907981276201030) (lf 1286173) (lf 1286173)) (lf 7969930299079227113608) (lf 16712130791) (lf 9150639026026098540640)) (node (lf 2886000675) (lf 119311307415701) (lf 3178785) (lf 1103478676869480486))) (node (node (node (lf 11074117765) (lf 5682263784414951669772) (lf 11074117765) (lf 11074117765)) (lf 3288719405) (lf 123710025179297) (lf 3473785)) (node (node (lf 7748434236364146507923) (lf 972891879459389472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15235375299) (lf 15906726061) (lf 119860995244116)) (node (node (lf 990879889489084556) (lf 8191291226307494019142) (lf 990879889489084556) (lf 990879889489084556)) (lf 5302214727) (lf 2007277) (lf 1103463281961631756)) (node (lf 94569074278532) (lf 16711950553) (lf 3547567) (lf 1103490772168654896))) (node (node (node (lf 95118293049477) (lf 828747003226963980) (lf 95118293049477) (lf 95118293049477)) (lf 16711688377) (lf 15504007331) (lf 3506559)) (node (node (lf 10805764245) (lf 972874287675736102) (lf 10805764245) (lf 10805764245)) (lf 113263121064130) (lf 17114718415) (lf 8634085138372831739968)) (node (lf 12819112095) (lf 8781650092566125297862) (lf 1148553160883421374) (lf 1103489670777962516)) (node (lf 1342097980676988962) (lf 999920078253867210) (lf 3260753) (lf 1103496271069052996))) (node (node (node (lf 2214731789) (lf 972862191839690772) (lf 2214731789) (lf 2214731789)) (lf 17114341567) (lf 16577847527) (lf 105564659515436)) (node (node (lf 828750302433935496) (lf 118759605272624) (lf 828750302433935496) (lf 828750302433935496)) (lf 119311039013063) (lf 811091) (lf 139652607492186)) (node (lf 123705863954589) (lf 745555) (lf 3244301) (lf 1103489671583268896)) (node (lf 95119232770189) (lf 15101304989) (lf 3440993) (lf 7305541231908302716936)))) (node (node (node (node (lf 1409359877) (lf 118759604944904) (lf 1409359877) (lf 1409359877)) (lf 11879702699) (lf 1144037465621479582) (lf 3285391)) (node (node (lf 1204243) (lf 972865490777276442) (lf 1204243) (lf 1204243)) (lf 4765294659) (lf 131407411962027) (lf 126456722931776)) (node (node (lf 18143888187405) (lf 999913478834339920) (lf 18143888187405) (lf 18143888187405)) (lf 12175328519692063694914) (lf 3080313) (lf 16443441275)) (node (lf 15235063971) (lf 9002984002601856041108) (lf 3326241) (lf 1103492970520854566))) (node (node (node (lf 13221798021) (lf 6272559594774731063308) (lf 13221798021) (lf 13221798021)) (lf 11215908654132681342992) (lf 123709890896033) (lf 3219847)) (node (node (lf 10537312403) (lf 972874287541518372) (lf 10537312403) (lf 10537312403)) (lf 11953868501719538221060) (lf 61030076833839) (lf 128657491050586)) (node (lf 2214846491) (lf 7449731143) (lf 2089087) (lf 1103475376589717516)) (node (lf 127005338427555) (lf 52232909840411) (lf 3227975) (lf 1103512762401538096))) (node (node (node (lf 94568470151309) (lf 7231844329804901122060) (lf 94568470151309) (lf 94568470151309)) (lf 12819194011) (lf 195720318304324) (lf 119857237147676)) (node (node (lf 14563942551) (lf 909828290939273254) (lf 14563942551) (lf 14563942551)) (lf 126457663250626) (lf 140203773452495) (lf 136352864600136)) (node (lf 14966579355) (lf 1513254010252492816) (lf 3227907) (lf 1103472078725873686)) (node (lf 15772000427) (lf 999919527894007962) (lf 3391829) (lf 1103496271203270726))) (node (node (node (lf 3288473609) (lf 828753600833699860) (lf 3288473609) (lf 3288473609)) (lf 17114325151) (lf 16577781927) (lf 119858310889516)) (node (node (lf 972878685320429704) (lf 972891880533131312) (lf 972878685320429704) (lf 972878685320429704)) (lf 119310502125705) (lf 2007251) (lf 139653010145376)) (node (lf 12953329821) (lf 14698569923) (lf 3162383) (lf 1103473179177041956)) (node (lf 792728653582860428) (lf 6510338139) (lf 3391845) (lf 5903651732698609958920)))) (node (node (node (node (lf 2483134469) (lf 8191237149027105013768) (lf 2483134469) (lf 2483134469)) (lf 11745452199) (lf 1843297) (lf 3359091)) (node (node (lf 10134659219) (lf 936849887898239002) (lf 10134659219) (lf 10134659219)) (lf 13356277955) (lf 1071986469458493610) (lf 139651399532616)) (node (node (lf 86322065875085) (lf 972886383914434622) (lf 86322065875085) (lf 86322065875085)) (lf 128657491869899) (lf 16711884985) (lf 1103473177297993736)) (node (lf 12013887651) (lf 188022797254726) (lf 3195179) (lf 1103512761730449446))) (node (node (node (lf 109960827576452) (lf 7231790286609372577804) (lf 109960827576452) (lf 109960827576452)) (lf 12953460909) (lf 1013431976714698912) (lf 3441021)) (node (node (lf 14295408773) (lf 118759605174308) (lf 14295408773) (lf 14295408773)) (lf 954873085387358340) (lf 13503584176538181550126) (lf 136354475212896)) (node (lf 2080595991) (lf 14966989007) (lf 1720444884831944766) (lf 1103490769752735756)) (node (lf 15436464295) (lf 122610379350227) (lf 3162443) (lf 134703731900490))) (node (node (node (lf 1433745) (lf 972874285930905612) (lf 1433745) (lf 1433745)) (lf 12752076954) (lf 1892455) (lf 7379562406379015110684)) (node (node (lf 14563942549) (lf 1071957877524906022) (lf 14563942549) (lf 14563942549)) (lf 44535120453641) (lf 1958097) (lf 123159530176596)) (node (lf 1318945) (lf 15101206735) (lf 3383707) (lf 1103496267982045206)) (node (lf 1417261) (lf 6241869853) (lf 3408215) (lf 1103496271471706186))) (node (node (node (lf 5436219409) (lf 972891878654083092) (lf 5436219409) (lf 5436219409)) (lf 175926223028272) (lf 2040039) (lf 136350985551916)) (node (node (lf 10404368998033204142098) (lf 891820490707484740) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 114912455598217) (lf 2023603) (lf 139653681234026)) (node (lf 123708011454621) (lf 1531274456545771588) (lf 3293455) (lf 1103486373316771876)) (node (lf 1062946280693858444) (lf 69825498701855) (lf 3539301) (lf 7305631303900850290696))))))
set_option maxRecDepth 524288 in
private def p19944 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2416b4a658452255a531c34905a929862c1856e94bf12b42504a5d853e296e1a482ce94b3158c2b68044929f02344a749e1806a278252bc2f1059d295619e82ce94a70bac1674a5188e20b5a527c33d06d12936271853483eb07d429a4a4b801e0af2524c5090a69266e2f9899a948f043c06144bd8bda12f2522c29f05ad290e0178052835f25740d74a3b824a014a50bc02500a5280e14f82eb057d27ce2a2822904f12776017898f810e014a323c09d026e15ac2c280fc8c87021c02a4641853e0afa31ec4af03f518ee15282a30a0d18de0a185f28c6b0cb41ab462d81220da2312c02d024a28ea311c07f142d156e197855a8c4301e4501461d865627722afc5230abd186e19489f28c33148c4c744938a4a124a248c5250921123e292848e891b149424643b98a4e0ee229dc5230a750ef629383bc8777149c1dd453d8a4614f230bc62d0c45181631686048bc318b42f045f98c5a17e2309c63d0c75000e31280028b0718942c145f38c6a18822a8c6350aa116fe31a86128b5f18d42df45ad8b5e16b22cdc5af0b3517c62f985f08bd717cc2f545e38be6178a2edc5f30bb516f62f985bc8c23187430846078c3a181a2ddc61d0b7517ee30e85fa8c17191c30546018c8e18022d3c5a70c35174e2d385d28bdb17b430c45958c2e16522aac6370aa916c631b85b08a5b190c296463b8c7614b231fc6410a59155e31f852c8007155c00145558aaa000a2a8c551000526061f88980947f04dc51f49ef867a27ba4e7c527139d14fe291853e872b142c1ca439b8a160e6a1cbc50b072d0e4e28583928733142c1cc45218a1214824adc2a712b525260148948935302344d449b7845226da520c59302c528fe04d811101f928f6228801092ab10c44aa4a3b8106014a51cc5c906b108de1038236946f054420e4a35885e28ce0a8841a946313142a645c78b4e171a2c2c6350b0928be00682c0945b02840084a158322089c50a4a2b829a01a2514c00f058116ce02e80610839154e2a985b2944f088c26c4a25805200fa2bec33f09d5016e2be805a935f01bc4d74a2381260cf40344a218126287e19f8068943b26b40234a1b88420d6250cc27d02c5285e16f8356942b11cc0dd4a13934215822adc55b13e927be17889ee93d30a6c4f44a118e160fec3824a0f8126282a506c5c906b5170631b85c09417085c0344a09848201a2503c0370579281610c806894070b841aa465f84fa197a500c33f083927fe1a6841c93fb0cec18f49fb802a011a4fcc461097d15fe02d857f13ef17b430c84be93eb0c9c14d89f385be0b322bbc05b0aa615da4f8c347063d27be23c82d493db000401d49eb85de0da22c0c58100b527a6245831693cf10844a249e58aca1732310c57700b513c631e862109e1278e20f835a93c30a7c1c782ba93bf08fc14749dd88420d6a2d2c6170b49266602d899902d12676001805b133a15524edc19303f516e62d385b8935b26b402d49d9805e07be0f781a9832606a22bcc57900b5267e02d899f01f9251602d835b128a15da4ebc08504892756036804313a700ec4e8c5650add273e1ed836f07ee0eea4e6c5d30b4e15d24e5c33d13930a7c16749c7810a07c412249b1810a07c44d849c58c5616aa4e1c2190371270628b852d0c5218f431d45998c3a16624cac05b132a00ea4dfc2191321179e31e85e68c5718b431549bd8afe016a4ddc361088526e620e833f0885175e31e85d68a7f0fec29f46458c8e19144bf49b7868201a22cfc05b133a167a2cec6350b3926d62c985658c4a15924d9c02500a915b631b856c8abf157c4bf461f89e2187c2fa49b1805e01424d7c1370226016c02289ad8aee18d42b5455b8b72016c2ad85808af715ec02d49ab852e016c166857b0b6f18942db49a98052253a4d3c33b00d1168e02d857f046e15662ac85a2934b016c4cac9950ac1268e11281b88b17185c2c545878c6e161a4d0c6350b65267e2c3899d8c6e15e24cdc58f02c926664ca858e932f0174122461f8c8e187a306c649036318f430641ab8356001c0d849958c6a15da4c9c225132306440dc498f8a7a24de49b8514931b0a7c16946398012003c0d442ff80560bfa2afc6450abe18e4296498b899615220cec19b033a141a4c4c509049e14822aec62b0aba16ac13f45538aa617241ab4987895a14d24c2c161050126060ba8980930710940af8981817a04b24bfc5230a7d188e31184f092fb14342a445e58c8e17924bdc08f0489177632385dc92f3097412f824903b925de121823b00d125d6005800d08a925ce0d0822303b925c628a842312df18ac31685ee92db0dac1bf486590ca079c479496b832a064c130496984ba09840c98967844207724b2c26f04b92506153894092c70d0c153832292c30174030841492bf11ac23a850692bb06540cb850692b70d0c1674959868a0c8a4abc34d00d1255619f895382a210524a8c32706b1253e185803e929b142428685209297018c0c34949811600fa4a3c305007d251631a85c892830d0c18d441785422502209c41700ca104a17fc08d05fe00fa4a1c33d05e60b424a0c33b063524fe296827f0c7618f42d4493d8a5a179432386389277145c22c89398c5217de31e85f6926f189c49ac6470c8902b6056810c8383066410f81c092670f6c29383f706de0ee20e5c1b50395) (ReplayFast.packedGroup 6 0x2f7629189c097b71dd421087e897b309443e14b5d86662d7211ac20304692a8e01b8aa294d301bc5344bd782b603324cfc141133d29ae0378a6a97ab14bc59b4bd380ea0592553c157154d188e19686228ab701e42ad4b99895e2e625c2c01f17092d6e0a18b5a969b129c5a64b09810e2c2257cc17915f12f460398044824f05440934b2384362c8a556c01d155929f60398a7c839f08340e7461d80fa18724f4c32f13d1275600a89d4978b0fac5e24bb587d22ed25e7c19b03792e9e01b8ba697470c9c5d14b9f82ae2e7a5e6c157171d2e5e0428b96971300745c447ed80ee1fb25e4c26712fd27ce0ae89f296a70f8458049fb80da27ea4b9c02516a50f260ab83c8892f125c4b94bbf977e2f2402a4bcb863e0c741b982a107312b6618f831d055a2b625e4c00700120774033831c978f14cc2a3854d09fa095c1e84bc5820e0f4a5e1c5331783041c1e8850504c12efe02f806103ba003c18e4bbd869a088c0344bbb86922aca5dcc0bd07312ede0bf8b48976b041c5d24bb3834e12ac5814bb1843206fa5d7c00b000a06b25d6c19103792b065608514975729b407c4897810e015a20cc34d02ba151420c48598066030a429c85310b2225a5d4c093011e11024b4c26103d625a2532c08114c9285e0408a16974f07ac0d44ba586e60f425d1c29906252e862388b64973f0d141e584188ca7069c3294b9d87de0b0a5cdc15904f12e660eb81f8972f07b4028c03100a12e5616d882897270f741b6837e926f24dc29d4a6b803a29aa2aec55d0a312e460b28b839706165a5c7c3cb02192e36285850907652e1e25f8283170d214e08b811110a52b5e1cf85e315ad2e2608b8b889717063c2aa4b8980de01125c3c53704f129ae08b8a6a816b007403780b4970b079c0234b838ba60d625c0c2cb11c52dfe3eb82e10f95191632285168b7716ec1724a398be628e25bec1c511792dee22384a708b12de62de863096ef0b7448140b5822e02d25bac29b062529862858534816b011453080b4902323fc408445d895611725b9c23f052523fe16f82e111fd284e14b8a128b63070c0e2880c856f16c415b46518b5a19425b8c3eb020e04b25b7c1eb04892db6137828e96d70fac29a4b69838e071445a4b67878a0c6a5b2c34b05a12d8e030805f0a8a13625b0c2a106352d7e10480710af52d7618a84bb0bda17125adc3b702012d660a389bc96af0abc2834b5587962502054c0a901992d4e040803e846b1184245818f046a16860e885a10b4e12ea11ac23516732ce425d49c5938a146224ac347092a0abc18e4b518c7e184424644db89b625f25a7c4cb0a22151a5a6c2b51697111c22b4b4987de10fa5a3c14f161513be15a84ee950714cc0978a8302592d161ed83f9077128be0028a2e9687099c1404b41900e234c16e88d4967f232446b848b11bd262e288898a88bb069c22e4b3d875e148259dc5db06fd21c620a854c90d721c4435811310752ce62f689bc88d311a42834b37835a07f259ac4b103f52cce14580d5051d274600a803b13a227ea598c179025d2ba6574837e965b13142754859822a21620d0c2191659067e0cf81a10a0d2cbe28381a104c12cb60c881ba9657062c2a84b29811e0a241224b27866217ca3f6c07100f61fb2592c08503da0152591c08f1643053c0344b1f811e2c760a8806896370d2c16a46458c8a189a58cc447127524e649c8514962f0c6c2514b158122020c4224b13802a0112588c3b706252c3e09f809d01f92c364f28356961708840344b0989620152093c42b024e061a583c03703592c160a980a501992bbe1a18aee9607111422c4b0186d60e0257fc6010be92bf61fd853f084a2bee2f8864e95f30ebc1f7843c95ef0fb429a4af587da0e4a579c22104f11016202831c95e30dcc1c94aef854e0b42576c509058712c429a42b9857200241614aeb806e0b0a574c5db0a592b9e1fc8ae587b61092571c3e906e60e52277c5d70bee115c277837e95c30dcc1cc44918c7e18442484adf83ae098256ec4f90a692b6e1f58ad9820e0f4256bc6310a292b561b983ce941308e450443bd87ba0ef2569c4d1099e01a40b78367087d2b462688068938b2714140416f82fa05bc0344acf874a10ea566c0bd07292b2e0eb849c959303940964ac7847e13aa562c4c50a912b0e0c981dc958318ac3074abf8a86097255ec9cf0bd317a4315851495770cfc55cc36700d12ade2238490877b0db41de4ab5810601a2559c29f05d20b3a558c03100a52abe01981ac955b045c0214aab8896126a554c07100422872509c01b05ba0b34509803a91e723d416e88f2954f102c03443c9879202b2534c04314d20592552c08b128f00ac4a34aa3857a0b0418083e907292a860398021008d2a7e0188054947b114c51e4a9d867e106a54dc53708392a6622a8506952f0fc429a4a9585560aa4283499f841a267a549c63b05752a4619e82d0951f133c2a34a8d8436023c1438244951725ac0d64a8987ee0592489c32d0652244c484847105d60b42543c32b0be529f600a82e114f92a162b485d306b52a0e01680549503134c2a34a7f895a131424f4a7d94b200ea53dc4e70a6929e6033836894ef00b40294a7584da01a2539c21b02ba2882538c15d14c929be263806894db027c06649b782b226da535c165008a29a62b6859094cf)) (q (ReplayFast.packedGroup 6 0x179622785068b57021427543218bca0dfc18f85ab06420a84156862b094e149430789c08c570fc45dc461784c2259c12e460f8c1e19641ef86b28c1f0f6c1f186568b570fb42d5448d8a06096a231c447096a1234165860f0c0a118a306c3e906e60e4c57182a10bd300d415e45e58d56307c1bf837307d20f445da852b0b560c740078009074a28b22d5c33b159d16a61f48a608a571a941f18654892b12c45634493896608b427543c5894e24e45a5437f86fe1a821dec48d0c1a2fca1bfc37f078a12541de44498956184a1dec37f092611241e2831f151e13fc27983470a9a098c2958321001e019c0ee831104c203ec37e85150c52179c1de86ea8a570c7c0328321001a0c44258853517d20f64295822d0b521b4436786cd0a2916a613f85a90b56179c31585150e1e24cc384444986fe11241e284948a7b0ad45a58b3b0bf911261e2837f063e0c84033800f089207742538525151e13fc188838104c203ec29686130bd618a41de85150d7111261bf83c5063e0c8454784f309fe11240068065062212c429a83d90a570fbc0868c1104c112565fa831e89270f1413789f10a9911261bf83c5063e2a3c5fa84ff09e61122091c12303f911261908009001e0c7c0338bc30a4a0c44253844903ba14b42f5826101f60ef43514449862212c429a83f3035a11243078ab7039a07f40918260889318ac28a86aa86ff0f141bf84b1063e0c84033800f03ba0cec2998449087e01940c2800d02f21ad2224c37f078a129418884490dfe148c5e186f311e21baa224c3c506fe0c8418f85e908fe12c4033800f03ba129418886ad178617942248525178623c43784491837211f21bfc37f0d51100e15a86d486ff0dfc59b83c50622124420189fd0a562edc253847f0ca6111c22c85f50c16199a201c31108fe1214201444986da149422484b5091a124c30786490c2e2f1c29e449186fe14241e283110a6a0f6418f832100ce019419d8347001a2b1c24a83ef0d6a073424844958a1214d41ec8311063e019c032833b068e2b1c23f84950bca198c5a28b510de1198e2538525127917965a886e8892b12543774403894e1ab420185f51581100e2f2860b0cc50ee60bc8b4886ff0f141bf838187ba1a8a1bfcbc1166e0f1418886ab0d460db428b86290bae179c1c0837f07720ef404d8023080603f42c4858301652f061e28bc1184b0f743774bc1983e1c0224ac4a70a4a124429681cd0bd60ef407d8494895312a4296449388920db429285e7036213c41de8bc109252fce25a853a978f098c123825a8bd31ab41e283110bd21aaa5e1c3dd07c21b9a2f4c6a50bd21a8a59bcb370d5114ae295831e9783073407d824704c12cde253852507ca2cda35ac10d0929198e24686b5168a1aea24ac27904bd0f1635086a9078a198c5e0849495b314cc5e18ad9068e2f1a24ac5330a5e125418886ab0caa14545e18629039a2fca24ac50d17c22fd42a3831d092a0ab41e882550a0d2f061e2866306220f9429284a50c2618a428a8bc08cc7198c3544b31800e270a331c3c50962198c188865507ca2cc2610c3fb0a75198e29986631785042e085827707a213f42a54c0b888a24ea466c1b5059623325f9c1b1156d2efe2868546878b1a841e28bbf0caa0fac5f98ad8977f0f143548311177e0f945e0c6ab0a1a302c2a34bbf894e14941f289c0878b2efc1e286a117820f9432a4bbf977e1a8260dc351182712cc27546678cda12343334bc187d62f025dfcbbf0d512d5e1568b568a57019c030852a891b112425a848c9663129c2928b30977f14942538b3786222cc63568c1b0aae17e42408ac1969a1a6a1e2c3c50d41198e5df8ad9020e04bc033806512f205dc13c43c5878a2efc60983d907c20f9432a86630d4919a6255868a8ccb061421e4663820e2cc2295c24517d10f1660683c507b229241888ac1184a199437086e30d8a198c29583e3166e1b7a332c3d9149214ac1f083e50cca19a43358661166f306427c825b04c6111c28a86290c6606c42d6848d04fe12cc11684eb03f207ec1b38a42958330341e28311039a0f645248b370dc22b043714b3787b229241f286690cd62b065608ab6878b30346098c2114920f1412f826104922cdc6138bf5063a002450481ad03f1309e6138c2504f12cde02e8065063a00240298b36984f017c0338239063a07ec0048052984b08fc5f481f903f60c74017800f0359308e29289c098431aa43558c1f8a4a307625389c098371a9c5a8c4b516a130661f3853497d30cec5f44c1789fe259260ac33b0639304e1888c11839a12443544c0f854e0d0c18e4c0d87d62f960838be4981712cc5a84c0984b605540864c0784a203ba5a8c525088e129c5a8455f8802157a602c06504f11b3631485e70d9925be212896f0a2928b61c98395054228b2366c9330d99300e30785f916953006046803e956f129c55b4bff84ce14f20b5c16b00d12ff61598b4a97f702440974bf9941213aa052c153014a04325fbc0fb04b923c649e8b44914f23b4453842111e12d161b68b448bd30db42f48b4497eb14345474bf397d62a3a5f8c2630c892fbe03f857697db00240d64beb89e614d25f4c34709d52eae5d580f68927112425a849297cf0ad44b64be587a213dc29a4be3807e03ba5f0c50d0a952f7e05080c28923149425384470921) (ReplayFast.packedGroup 6 0x119a0d8c4a70bee06c45818ad3891e06940e681f8891b2b2c0eb848c959712bc5654ad188f619da405c4ad101510161f58404891f129c2474acd894e2d2a532c15d14c901c60388b84824f020c0934aad80de2ab2563c3e915e1244e193891295730b8400d803a94eb13742ab4a6188462bec4bf499787ce265a2fcc549044617e412f80ab021926ee2678ad09373102c54749b3843a2c7a332c3a50cc9265e203843e884b05841f184249313020402a46e98dd21a924c1c5870ac5219619d836890c7004408286d49017130c24e470782ba097236ec0670db91bce02e8ac68dd722fc43181e711dd1b9603189968dbb018412246d780422f42369c05f00ce19d2368c4e109391b3611f81fe8d6f122c0e846b5855a0c6a358c40107f61c1a26cc22909b11abe00b803a8d3b122c5ae452d8a5a200c5b488b08d270e9422146858062190a32cc15b01ed14b632c852c8cfb0cfc1b44677844e06ea33ac36909d519660e481c3100d14b64658b69101505ae0ba816a89bb0fbc29a438984d629d211ec04d047a07ea190ca9f0641067e0cf855707de19641c485051599101608383d487130e240cf8557080a19640bc855707de10f4221852d06be1072202c55706e6041c30b800f07de2ed420283d4877b017c02e82788713067c32c855707de142c29a8389077a13f456643bd8aae0fbc1dd854b0a92102c26e869c8713155c1f783890a0a09543798392871309dc13a855707de142c1c48395077a046421e8abb08850ef613b82750aae0fbc59785430c7e10ea1c4c3bd0aae0fbc13b86d1019a0e240bc80f10d9a26cc099466982f2110a1dec55707de0ef20b7c43b0886102c0b746598aae0e940cf463f86be2ae2315c21516b9183635f8672833f1aa433986bf033d17fe10d82788abf099c13f419f833e157c35545eb875a26ea2afc55707de05e41d784f9149a110a1eec9cd06b10e0643288c2833f067c3558557070205fc1ee8103020e0fbc57c83af13710f762ab817f07de292412e8a8304da018412785ea870319a42af81070c560e0437586e107ba1bfa1c0c55f020e19a41c0855f020e18ac2ff83dd0d4117fe1b7855f020e1b9461284850a7a1b621c0c62b0cd21b741b584850cee0e04574455f8aae0fbc5248a6104b914b6081865887bb0f7429644db875e26220cfc55f033e136c37683dd0dc5136e26d85570a1a0fbc1dd85ff08162aec0b783af0885136e13b810304b912a615a86d6877709d42688548833f19a40cf850d0d1a157c28686b50a221bec31f85fb1765067e26d86ab090a067c33e836f0cd219d429e8684833f067c1b784850a4e19a430686b0833f0dbc2ab855f0a12067c08180fb07760fd42ff43bb89520eea26dc55f0dda157c284819f0206155c1f78a490bfe102c34984db149a09d434ec16f08851a4e1d785568cef0ad436945ff87de2b4c2a345f984ea1a7412d455f8aae0fbc2038bc515b22f92296c4010a59155e2ab855f0d5117ae4bb82928abf17ac2af86930bfe1ba42fc45ff930619da2fcc55f0d6e1a4a2f5c55f0d2614943578c1c8abf2edc2ff8505020e2cec56d840f07d617e2296c36f0a5a157c2f5826317ee0eea5dbcbb70d492f062e98596976f2edc3498bc30cfa12ac5e04bc3976e2f0c349498387e20f6c1fb8519157a18c407d85f113052f0e2538bc187b6149c4e04bb989562f725dbc5ff0d262edc33b86e90d6d2ede083825d0a160dcc5da8b3b0a862cba58cc4a716312e4e4e6835496a301fc1ab46b789561adc4e049818b5e15aa35ecc03091d155e2ab86bd0cf21afe25381a7163117fe2ff86a48aaf155c35f45ff8cd217fc34983e118461aa2349c5570d5517fe2ab86e30bfe259c4c045ff8956129c349459b8bfe166c0e546d180161b425a2cbe115c610522abc5570d49123e223848e965f2cbc30b4b3b87d6041c56d83d50cb21bc2357c3e107b61aba59bc2b517252bce111897c88cb06d423244a98bd612a2571c97d069a2f82567c345082918362018ae88aaf155c1ec83db090a1a8c4b3810706e618341ea45578aae1aa22fcc3d5017a2f2a2abcacf0cd214942ab85f90d422ff432b4acf890a19a435483e10d360ad4292836b15d12b2615a869a8cd3129c334419f8c2e0984005800f06f6067a254c52509512b1e03283689583019c1118870956f14442a44a9f868a0c7a098c03102612986516805d029e2a0a516c26115e609724fec00b001e0dea4f8c0eb1591260661186b092cf0f84350493d80c2106a359c26f0d6524be1a2831c8577001c00782ba9253133c20a462b8a4a18aa478c24904b520a6119827e8e131b3c12d46f387e202f44c08a9f02611ade29385250d6d1bc61a2841a8dd30f6c35146d58d9e0972368c1050c2d1b3e124824b00211b360ba8133010203c2359c25d09fe1aca35dcc170ccd1ae6137828c8d6b149c29287088d6709bc4bc825f0d3b088c2a4449784b6125c283466784de152a331c2a10639195e1f8865682f705ec147465980c605744bc465787560ef2315c5230a4e1c2a231c929125e0b7441443bd817a0e6a1bfc6a906430dfc19083bd07da0e8c21d833b13fa0c741b982a115e90ef6190862b063e11fc2428bf50622129c35686a308c60fe41de86a68c570dfc19084850c1b0eac30644638d3a118c35d460f84ce14fa190c3210d55))) (q (q (ReplayFast.packedGroup 6 0x2c7a3a9cbc509161d3e2e585c106290d3e3c5874f0efe2c8c1bf834e8e9f05244ca473383e208b461b469d83e208b403c8c368c6b08e411f863500ea01b43b389c70e6518d628484b109d218d434e82d909c2121c3a781f10f021e1c3208c3c8e9f0b6428586b70e830ae43c046b785b213d40ef81eb18aa12743e787a50faa0b7c10787cb18a611e4607856b0f261f342ce818f0d6d1a7631a809f0a16077c34e87410e921dbc39e89d5021e045c42c874e8e9307ac5ea850b058300dc16047418a161d9c3c0873513aa043c08b874b0e6300d406146d185420b0234ec63503e21e04285878906020ae231ac4e9047208fc0ef801b0eca18d40f8878705c200ec2b285690b9a1a745e287848d3b07c43c381ed013e12c42e9861d0f160d1434e84f50da20c7a34ec3b507961d8c09b850b0076260c2b0874b0b0a00b4061810f01fe1e2404e80d30ead18d60ef823f047213a43b2801b013e14c4285869d0e861cd417081eb17aa00ec2b485d30c3a1d1c31a834d178a1d0418d83b507961cc409781371306216439746358c6a1d2234ec09f0a12077c34e82d905c20b7424384e10f0e1f9c3eb845f03d61e9c405820f0297303c0a587de8d3b006c3a9869d0f0d1d4e00d850b007627542b1810f022e15b442c8aa10ea51d9600d87670ee6271c17087330d3b274c550414b85321a72057c50b000e28a204fc23f0a1209440578c5f000a090404f807500da1db451d873a813f02bc04f8c5f175e1df40a58a090eca0c9401c800d000a142428580f718d61f0463982bf0f761e5c1708c748ecb037c3e1414b80ca02bc04f80a1175e1df4005853109ee08e4065815d0f8a0f443b287bb0296062c4e187908ecb142c517414b98be08e400580af013e2ebc3be80a10eca032c591876d00ea1d6400c8097001a1e5c2b085670aa2052c1ce829902261ef43df873b05ae258c0f6880a8f2f2ae427487c0829704fc2c58595151203fa065c7590f7206e41268790815f1e5c27c84f7019602bc11f850918be00e40a58c068f2f31a462f8baf001608e43cb80dd03721f963be81c50f211e5e5d78c5f18d228246358c6d064a003400287970f0e1d2c00b8c71064a142428582bf0f020b8463a8ab88f2f317c6348239141231ac636800d000a002c28587e518e60afc3cb4c758ad2174c4f183b28f2f142427084870f2e158460b81c515720b7c3c984790f951e5e284848709e616bc0e28c7506860d2423c8797151e1e743c98ba305c2100436c4c7589ea13cc2484c7398be00641928c7185b231be586803a8fcb317c00c809718d208e45048c6b18da0034002800b0ebe31bc2b08c7105ea1f5c1ce87e5068a12043ef81bb05362cac3cc4c71864a142428582bf0f9e138424387e708be284c3eb8343069211e43ef87e50f32051c1098b2698df317c00680050a12142c60b81c505b21e6415f848708f21f3c16e87d698db01e403a877301d61f02635c5090a160d741af83b298d308fc5ec4c5f800a090411f8c5f18cf00fc1868bd898cb14241284bd98a122f62631c34b05ad3186075872a98bf08fc62ec50904a21c8a62dc9cd06ad316615c87ce97ab003c0048bd498af0ae439e46418062190262ac50b0571314e4fd873c98a309840aa825a989f05cc2204c4d82e610f2625c08b189300ac01f43c18782272a436c3ef02f217aa429c85310d919463288bc8988f01b44e84883910609344584c458836310e1f383d49883044c0b245e58a22179261fc1d7173207f404280528c270f8c3094c3d85be1e0a61dc2df0fb130e61e589528f6301e403b87b0986f1e1c274877a856f0adc2b14679834e19e23b4c1c70ed130d608b8652986700a40d68193035614bc4b9894903f530c601b8a29035930be24a85568c3f05fc21e44578c3e115a616c213040a1eda615c079157130a628586a0984b0d9c61246418a161902613c2b90e490d8e2988363184b060c2214c238b820c4a35dc15102961aea54bc50b152d0ab615683c70645067623e819d1345292e0038a4a93670d344d9470782ae1c1a3f9c13f026e1fca0b3c42102cd307603b820300b514ee1fc853a969b0fdc4b84b43874a0e6a4c4c3e707de043249cc53303f5224e012898890e724e45a6480b8896202a427c8731126213a44ac3f1073121d62618aaa90e7045c4274857867a0b52328c6511685214642881150222215a428c851022e2252437c009007d21b6423886f022621d242ac86d022621ca427c8550222213a449c1151125305e00c803a96c3027407f49cb868a2d824ccc20713310b9e17389ca98230a6c19782cc9807005401d46638676198a349c3ed0d252ff6002800d05792fde17f844297d3066410f81b897cb0d0c15382d697a30a844974bcb896207e25e3c227037d2b961fb8ae4978b0c9c1ab4ad3868a0c6a308cbe9098e126a22cc4470bf618445698458978711e45224983802e026c088807501fe260c01d4bb7811a287e0ae8a1e976b02242214ba5813604dc07f4b85861202345b4c42d0cf92d76043833b00a6002418d4b4b898a127259dc3e917492cbe1f58a4891fb236c12688fc9607112c5654aff8a0a097255fc4ff09fa041c55f8ada86e302641b883a095f7041c12e45a589320c72134c5a504d12be61b5839e95e301d40b189b500752ba61d488da92df0f844b74ad995fe) (ReplayFast.packedGroup 6 0x174c30e4135826a212c1568835038e213a09ac733108a15dc2378841055a20d409a8065042615ec2b28ab9107e0a7c52947678ece20e22bbc07900fa15da237c733108a0ab441a813512c620b40ac815b029a20f44248831042201f423787eb05be1f52237c46f12c70ab441a839d109205743a3c24d10791cce39987468fcf071c41c4773873a2102399c7bf055a071c41a45e5849a20d22dac2ef10ad01de03d80770aef15dc41842ad8e82018c0df806303720644419883b055a11fc12842ad8fd620ec0e4883905120a0c156883088f70fb41cc444f85de256a156c7eb00ea20f409a806313222fa40df8833106e11e423981c91082212c41c83370f2e159460b82df033313a442240c5832220cc416847b044a0e74424815d0312117c39780390ee616d40cc8843018a211404981c91071066603081990336113c00782ad0bca16cc1e58260855b0f1c58b82ac8b6b20cc4168847073a21240c48069067e0d144228843018a155639987ea818b0a6c00c89f50ab616d406285548ee711cc0cc8837032220cc0078c6310820e744248847069a29c42a2815d0fce28d43b9809488f7066441b81911066003c107884b128629c4424839d108211ec6314943841e212c101883908e61f9a497c1590199249e5f4883690df023c515486b864e0a6418a42f385e621bc4a1484f89c220e2413c27d02d1207620f81688fcf024c42287e701161fac0e2883500be209c420881d0375209e047883101161fac09c8093108a01ac030805d05be0e7460b88490ac215a42b285f30ba61e5c107883d109615144f1841a903b003c03082d68fcf0c9c194884317ca21023efc28313e51f5619589e68f9b05742a28499188a10723dfc4e910711e9e04580688f4704ec10385f28f2f08342bd479386521e36193832d1082210c425847117c91e16102820b1072283c41b477386821514216841a8edf0bc452a476789c2212a237c46f105916760a381430b391d96141883a8e9703344164615859e018401f45bf80fe0d6a2bbc74b0fd50ff63a48835032201fc2df85c90c2a16dc19b82df06b60ff422f81bc87fb0b7c4fa857710860ff435b88488ec72cc401f45a1841e16823acc34505591d4e1768c488b3b1674416474b81ce20ea3a4c1c70e8f1fac3a0c8470e6703b441d471b849a20b235bc3290e3618542db82cd052e1adc41f471b868a04d4104807f065212ec25f84890a6e1c6c16685b70b9a0d6c20f8b9f105e050409b813f107a20c4416822500d206045cd471b852a24ba35bc9cb079620bc09f882d0b3e20ea2bbc20900fe0ca42bb469d90760374423459f81aa20c409b859d960a20ba237c0d9107511a623784688afb0bac5d0435780d226ec2be8a8e83db07b440e82df124d07b616d82dd104d0746427886a82971114233409f813e052c0e8871b18c2027c39181d18296074407380ed0ee907460a5876d01d21f0a0a5c09f047e31740a580e317b1073e60782a709860b5a0a5c4e9047e1424128874d03be052c39d809f18ba1f040e7875901b62f620e7caad0aea174c08b801d00de1424128850b027229a420f8bd907660bdc16c87bd031b0ca41ab414b847e027c62e8241004a319a092c34b15a211ec00782d68237037439140cb861a1f0a04fc509047e094404f40af98761f8a04fc14b03a207b427c809f0236098204fc1d1013e035c3e1409f8a16027c0a581d1024a07b43d180af0072090411c823f01ea063421c8187029e032c0038052831b1d6401c80f5031a077c3e08c6d0b3a061c09a8151029e1f143dc832b041a167c0e7459d885e1f14195859d0ac21ada2cec7c5028e17cc1ce820d041e1ef43dc87c706962c8a092c125069d07463b68075015e052c0f687a3031a13a427087c10f8e0cb40e88561182e2ae416c82df0d3a1eea0e8c20f03be16742f981d1026a04f42458a090f8a0d143df46b78a16305c55c82d905721eea34ec6410f79052e11f814b18ca1cea0a5c69d00f2052c3a0469d8d3a052e05785090a160b642748487029607143cc84790c6b1f5c0f8c2dd18b1052e16c80af047e0b8416f8509090e142c0e2814b08f20ae43e5414b8a1209443c840af8a1212c405781f102960d4431a82d905c2138435b84868c6b052c03c80af0c6a08e439987490e7a2ae42b485d306ae0c941958b1f0e8d1d26057874903e11cce0a581df00f227420a5c14b0e651d060ef89d0829707c40f580af0a1212c416c848709d2138422f880b0d6e1e9c3f382dd041e052c3eb4733815e1a7634e84e90e851a760ef8c4683e302bc0ef873500da2744285822d05b230dc1708740815f07c439980af0d3a0b6417086410f011a7605787330d3a07c40f6850b09621d2c02784e114061d4c3c0474b815e1ccc34e81f103da1de431a809f0a1608e4258834f0e96005c3b1800700621e043a9834b13662b4455a878b0eee00ec09a832b041626923a9c77909ea12743c68c0f065a1e1414c87528ec7090402940af89c202ba1a7c02d018502be39981f10f060b7c34e81ed0ef218d41208239069e1b443c2829b015d1d3e3a78356815f142c15c80af1562120408d812503761d8c3a58777002e026c01d8b8b0ac51b46018850b0da10d3e0f881ed0ef21e3410784b109ea1274399878305be0ca41a8869d0c6a08e43c0801b052e1d4c3c2834f068a)) (q (ReplayFast.packedGroup 6 0x20b2080c0030e8204043f540039072063c001883504320872001c8390332000c09a806904360de441e4199878220dc105883b0f7e21142bb8839031e0664192834906860d2c42488431096154c2cf81471059154e2458b3887831d043f5883b038a20cc3df88450aee20e40c78135141609a45d3834906960a24141883f1092212c418883d05c2084c09d87d4831f13a442081990e821fac422857705be0ca40c788430aa627d21bcc24d0e95063e0c78135140a20d4420897709c2212c42284e50e5e14d43a087eb038a20cc13488370b722124194857703320f04509883e84d3085c5b7418f908206641bc85330ab61384274884b108a063c2d08834831f077c19287410fd6071441981eb106e16e40c782688b432fa44df81fc8ab70664270884b0e821fac274884505be15dc36e83250ab620d40d5883310760a241418831107a04ec5f48837182e15943cb455b8e821fac16f8325042620ec1448283106220f409d855b10860d14424861d0a7227dc2e8437989ca1cbc29a42698b4221242458378833306641348615106a1d043f5871b042e09140f581c510651c6e2bb84e11096185441a84611082117c38d8aef10861d043f58837062a263441f431586660c5238dc615106a1384425821305e20bac422883f0e3604d4505883708be2f94422832d0aee1d043f58843062b0a642458315138e170a134c615106a1384274823b10962114109846104d2210238dc3490b3a2122134c577026a258c13d8069069221243b2883d0a720524134805a8b3b0bac41f87410fd616744e5461588be2ec2179c08d05e5169e104857a8b1b15dc1128227107a212c0a2878c8afb211c17a8a6286470a7c2be421d88f226940dd4097827a2c9a02cc13500b2087451040599072025c41a87eb00b204064c880c9839220ca04bc059026a093441e8abb0a8a0c9420d4059844e08a43a388348007003430a8841012e20bc0018325066a0cbc424858d1085000e0808849000615dc03b8323108a20e403387a680071a7441680c900b220d43f3883d0006086c3c2400380b220d441d87e7107a211c0808849000604d42c085a7036a1c6c41c87df05062654425471b838e1c6a3f3c69d105a179402cc1011092016410f8837044e212c0018219107201dc34e882d044a20f40a285810b8e254c2f9858f00ce04d43f3883104fa051440e841492a7025c417861510820ed41e589e910851f9e02c821f106e000c10c883900ee1a744168225107a05142c085c7044e212c03381011092025c41786151082211c21787cd12a6210c1da89e88f9b0d1461c4773868a16361e5831a864704d4035857700d20cfc42241018d3a20b430a8772812f1854420869d105a1f342c6884b0c2a210404b832909be211204bc58d10960c8c41e854513a220e43f3813500ee25a4034869d105a04fc00180970af2161c08083b50b651c6e07687ea86470c8c41a869d0e3527462c6884b064620d434e882d0c2a210441d839d109209343ef883c92d31634425869d105a1854420834d0f991f9e2c6884b064620d434e882d04521d1a2c6c323106a1e142c68323106a1a74416821b0e8d163630a88410d3a20b409a858d00d615dc0348845067e1f361ce88488b1b0c8c41a858d0f0b1d2441c458d8d3a20b419188351076093441e861510820cdc09f8003137a17b42308135170d0c8e191800b0379130619f842d082911b62a285b28647117c23684730c2a210442583370d3a20b409f8003012e003400581350b1a20e403b81b917d215e44de8067106e161c2f68101076a2c5c191884309162d6c2608a9b1091185630a87eb0d3a20b44b48835049a20f43c2814702722124418834916461f9a3c2c69d105a25a441a883b049a20f430a87eb0f9a1e1422f8003026a27444e9883914460a0c42282790aee14dc238857f1095274e30a81c70fd5274610d87e692d311e43c2461585f2003400286148f9b1e143e68845065a11c442547cd801a0c9452b47a78d3a20b409a87a68f0b00343c282d68f4f29cc049883d140a17923c2c33d108a15dc34e882d064a0d244248147000617cc2b0800d05a6211c17482f7107e2ae43f5458d843201621bcc3451085000e001820100b3002c0dc40038402002c09a8835040a082c41c88370006016450481dc80b320d41058837042220f412b80030426212c09a8059109215143e683790839016641a820b106e084c425849910861224108883d04ae20bc1028839026a080400187a70fd62c8c4188059012e00341db8b5b0b1216342b285c7062e000414d884117420b643994003906a084c425834710860d2c420829b069a21243c28845041620dc1028839042220f402c8097001a00143678257105e0edc5ad85890b1a171c18b8ba3091220fc4b488330316000c00c8aa50fd51e16109884b026a0d043c249cb865615dc2bd89c78aca2ae24d2c00f134a0b4a4d5c13d0fa9269617a8846932b09e429b84be92c70cb419b884514462102427c5770e5e2ae441f863b00760b6416f884108f20b4a3c6c32d042a15ea399c075007516e62ce8337041e1e342dc8461176220d22dcc20f066e15dc2c085b90be6158416f87328f1b15dc2c085b90be6158416f845f0e6727b430d455585b626aa237c2f712b504d63998845026a11bc3c64135908e04d42aa42ad8ad2) (q (ReplayFast.packedGroup 6 0x18ae3f987f702721fc22f7c1d70c7916961a385a48bc70c9c03e809714191786137825a8bbf069c34040b7816e04aa2a7c34d09d514fe2a489b30a9513c6101857a894715dc23e4457898a151a223c0f1007e022c04688f6873f02245124399917e23bc0e188da86df0944079429d801a00240614247806e280a108c06f008d0836108820d11910506053892e817f09241d4895b05a61cbc25183a507520eac05c80bf02820dbc14e8527048e141416286e7071a0e6415984a7088e115a14ec2d308be091c162836f053a1c442008ad6853b0dbc29383f7073e177c2f185e709e2193c499829d0dfe25fc3158c2082830b4c22f82cf064a0b142a7870f0e2a0dbc1ed83f7073e177c2f185e10bce193c2f789cf0a7e30845738423042a050403e8b388a9f1bd41fb836f0a4e091c162854e8dcf10041b78ad68a9f0e7c2ef844709e1128e05f83a9059e256c1a483a509461d0437344a38752256c16783490e820eac52a8ba10172128c169854f0dda019403387410e5e0e9412586ef092a155c0868bf112f11bbe28b8627126a183c36346ed8e821bb22a7c70d0a0a1cbc385838d07320acc1e244a387520b3c4ad83490e822e841d284ff0946153c3c986ee8d631ac438644a3875202e45d0895b0a061c1412984a28e0b0ea44ad82cf06921d041d583a50a0a02fc3828399071a1e4e1fd86e68e0b0acc50887930e0902fe1d482cf06922d3c16940b9817202fc008479387f60f14386470587fa0f1438246d9826e1b62336c0910cd90e361f8838c8f1b04dc4c14785865a2d42308c4ad0c211c4e03187128ecf0cbc5ba470185de1c023b1c08b0ec51d960368c028e9708fc5e54363875a0d8a3a4c11117491d1e2568b4a8d9b12c4366474187d22b52397c4ad10e917e60438ab08a7b09d42fc43e187c214f238dc32512251c4e1388ac0846b0cdc11a46bd894e1af2085c41102151c0619e86148de306ac0d681931271073e1e581ce8db301bc620457f80620a8415e453982aa2c2a111c22309322b0a0f6c1490a7215fa0dbc1ed036e248a35bc81112151a7611281be8b4f169c0ff45d787f629822c1c4b1152d0e861fd83a286e3103c547436b87f22982059c36b07c214544b786290c4e18c42eb85dd0be22c044b683a106e2108c0118139016601f42c18a408ca3013404a43a382c219421cac3ed074602a60548a6d0729187e1f7861e88cb1114232466d868201da25dc5ed097519961f686648cc7142c57b41b7836e24b2316c44305fe03c230ac4390c59068e0ed81a28bcb0cb45f745b9844a06ea2d3c1ab035a12c44ed45a1947a297a2cfc303057116360ae85450b1a04bc1a681070839167609c81648b1b0fac1f784188afb11cc5e344d78a22102c26b85468aef2a54167455b81122d1a2aac3311621154e51384d904b513b62578a48899302840864477805a263a1c6c38d07561c02202ca9505a50e3633683ed07d21bdc1ec838d07161bbc1d486d908260fdc1b78b4d0a2a18a431386310bce17742f889cf073e2b9408882db10f90ff63588712878312c45414379882605744c54315895e075c0fe42cd89862c0a114c4c914dd087e276893a843b0fb4221420b85ea11e45774205868a2c720e7c157159d06e611f828a836f07b41708822833726e46128068828b2b6c0a28404833312c42d441458e0e1bc209ac15d0835032625781d70941031619581490be501de1148b20803301ec2d3400380fa2a1a000c019106a1a744168001000601dc4df88331286249a03bc741033200040018839012a082403b405984a2147c07840198002081410987668003000c00080190f262c5200cc0010e82031400180950032210c02c80c880331a74416874106660cc400c40c580020164420800300c2017c09a809312c62114193884b039e210a02cc69d105a1d041948337066a211400cc84b00b22122000c019000220d434e800300be1d043f581b9037e11e4062884080031a74416800300d601843a087eb038e20e4049808f108a20c409c85f30af615842db8ab9033620fc00081b50c3605120cdc00300d601843a087eb157200ec41f82df028b211c559884080331a74416883d0bca06dc41c883d0e821fac4df88330032000c5d8869d105a024c422814500d6270c5f4819b106e11dc3cb8565109d06de3a087eb0392071c0db8833032220d20dbc00300be1d043f581c7037220d20c7c42f0f99040616c895a81932104178895a80ef137c4254003800601dc3a4883480ef000c03b87410fd604041008227043e08944258837107a0324422832d036e210416f81c9106606441fe818f08be12fc25d8539091621244218b070d6e155441f418f831e20ec423851f090d06de0c780c9108a040410f8837044e212c033800300ee1d043f58bc308f220fc57783151085063e001810104020324422820b1082063c0db420b88f216742be8848836f20fc3a087eb000620ec08081c91066032442282c5052e0c3c5d687410fd6117c30d80dd0b6e163441640c9819227bc420418f8e821fac0e4883303222c1a064c7410fd6063c0018bad0191066641d80eb108d063e08082271096087c112883d0402000c0db81991086082c41f8297031d082e40586628333212c14d818f88be0cdc03b87410fd60724419883b160e20fc16e82cd108e16dc06e857b028a) (ReplayFast.packedGroup 6 0x144c25684c504de202c5188ab70d6a102c20681d912ee1b6a20dc50b107d05ce0eb884702e622d400280090fbe0c6c2818c0915bd0c6e06483470635088635f89de816702cc356421d8a16187a0bfc707083502ce10e822102fe043c13d85830d4202cc35243f98a76306c1fc4221844218fc32286a90a2e18bc258823f0332116425984eb06a21a941fc86a28d7f05c441a463f8442145c31785130c8a1aa4258823f0e961b3422c8be9142e12d4353848111c108863a5823f0962145c31786450d52116425984eb030a0a3c110826d0c7d191611f8b988c3f12bc57b417f87de05fc3a589df16e6098c12b89f10c3d184e10f89c0843b1ab410e86450a16148c28b862911de19cc35f86a90d4a184c32a883f87e2261a322c6ad11fa0876356821d0c891ba640182dd1175191628b86290bee1914339845d0cca0fbc41f466595921a82322c8ef07ca2f72273c6e917b908761f6850b043a19941fa864504c6061429a84e7051d244e1048a3891ff05dc14748fd908223bc5ee48f797821872477c4ab0ce51866131826d04d6186441a8c1291d3002c08645b38b662ea20c1c069030603c2382c0730e090f1e1e3849a91cb310c5e883d08a9f106c54e854e9117038c44548e1876604c21cbc26f0fe50c56039839682e7211c0188314829b055c03440f982e6060c11440f581f203d40a680cc918301345fd48bf89be06da45bc0e717ed21561a0833f0a991fc622587f08db713142758835090d123e2478b7a8a8712c42a185450db516ae0eb88b70b5513564ae8a9889a7135426980688ceb132c240867490a312b459645b9836a2b645d944a9903612a2000c85110aa0002113c1bb0b72089a45bc4fb0e8d189631284770885127624e849f08a20c6a45ac847005a0c52448c229093919265f984b503621922446c06303ba31423fac88d0fea0b7444846b18d62247232cc65917550c6608383eb06ee0c641ea489780ce3012158c4fd09f60ac2445c89301d204ca40dc2b50dc51ac640d82dd123d0ff61fe83f70d6121f615a86de90eb1dbc23e4825904a201a438c8e311c20b6c472482591aa0b7c46c481f903e2e54412480584760a0c0ee825a8b63270c4d1828e826304c42d88805038e22da098c8cf026222ca422c2b9036d0d5e138835690132114404486d88ea15da427c8f3038e211647082dd11c5203e03a81688d6f1adc4078b771029122e48c8911091623a241cca6316362efa300c6010ba9203e47f82db101d089e1138548874b0e9435443c592e6201a1d2c3a5078a0f9460f43c5878a0e9443688450d350f161d28525094e21044e043a5878a02f41d243c5878a155c29284a7163220e44e043c58a160f14425c3ed05850f162c1884a874b0e9429284a7078a27041598ac707bd212e2958c1e9093001406646ef97622f1c27546d3976206fc5e386d28cd3069c337407f80fe1bba0b3c07d02cd17961f786688a7b08242f2452980c614f210fc529043d1e8e03d87a2800704f40014847895e30fa0b3c13d02cd0f8625383e0908b21cc35043df8caa0f7c351417b89fa05ea331c4b10cc5210e13b827500d10f9632a83e50d411b560b889de82b3056c0ac854a83d728240f58c508213003400287090daa074c08480689083259c35241ed867207b20b6c23f02d91a1634281f88e17020c0fd43c982ae0f22342ca4303f502f61f6850b017a05e41d2870b08860b0c34281328df3129c37c483f830a17aa41ec0f301ee009c600421d874a061410e483b80ba24f241cc65307c619e241bc50b0a0d20d61ae836500d120ce14f8ba09063106c0ab83d48dcf07e437381fa8dcb027c372482f8a66110a1fcc3db07f225c22afc0d7087d02ce1fd80b280ef060c03b449397fe124c2af4459894e116230fc61f0c891fc63f88aaa905b07ec4ae86e6904714342628ac5177e057425884c5158a1ad411086da8fe7131425687f28fd7160c3f5460b8bea182a3f5c50b07e21faa305c3bb033517d62068c4c891f17d4305848e8cdb19b42a3461180be252a251c50d0cda2efa0bdc5010a0a128a0b6c26f051e05ec308816d157e20764dd85488c2309bc147817b02da26ec24b88710a9a13ec19f8611185d125e137881d0ccd0f261e4810d0496125a0b7c3ef02dd166e0d38bb30466166a2d5c4c503ae16aa130c4c51596075c28184fb14fe09840e78546903b24a42a445ab8d6a151a02bc8970b56015a3f8c95b08f919a61d786688db726e455d8bf8825f021409746b594fe1fc43a343c789fa1ad41e38a80895312a436d4811898a151c279898690170f9c26284ad17d61fda212c985084a098c1fa8a308fef101c2a347f3958a28c427f84fb04ba073c24d47f188a22b4a082c4af0a6902de08280b68c3f0fd430f471f83861c7a3f5c9870aad1f9e5ce80548fbf0fa457047cd813a1f323eac3b506351f361da80fe8f7f06d445947a791fa222a287c50f0a411e4e45d88b108c223023a0c3ed087504c60e48808806b00d40984715895e2b7456f471186e602b2387c2590a0d1c3645a851f116d1c2e1f8839a872f0e5c1ac43c7878e0d1435a45e38842178a382c32706aa0e5e4e68046817302e41cb46ff8a9210722d1c27d0b451bbe196835a8ddb00a40d6466d8a9610f4336843a868f03241a38aca8dcf00bc0d6464f8306025231ec36709d5))))) (q (q (q (ReplayFast.packedGroup 6 0xf7406285cd0b9615942e083231196021404586ff10b50c8e26088d9040e082410188d111be23242e4832311a517265d183b70b7f095c44c40c587ba130446c806b06a9011e26088d911ba0cac023885b010a020c46580c51142130446c800380061722062c3dd098216fc46c40478982236446e832b07ba01ac0238885028e2512023c4c111b22374195806b00c2017c3a088a1011221bc38a8637018a22644688807002a232c1ee806b0eca158c2b680468e8f201c00a88cb0982236419583dd00d61c141aa81e30b92232431b80c51132095c46847418982236446e832b00061c561ee84c111b201ac50643dd87ba236a384c8770142235a1eec70905b217d4384806111be0f7455988d287bb1c5446e84c111b20cb403582e1100e0204044885b11421ba421083dc8e2b130446c832d0e1201ac5dd88d305c2201c074808b0102036c45088cb10b622143748209027226b2384c4c111b201ac41288d50116020404483291196216c45086e90ada1c2446f82090e291c2604588cb0982236419480891142020442d86e90ad61e8c46885750ba616bc2b6806b0e1223743a088d70ece0ed420c841f12a11d0604588cb011222843d188d100d61e4423488c904061c562bc81390e17036c44247098102216c26088d90112228437485750ba60ca40358a1a88d31264129875908d22d8a374cb8901c621da260c4c109be237a050c10f022622640508b8e8db7088c4644639873a034c44244c1811a201c043885b002a01ac36d84c1168200ec26088d5066e18e446e80931196082404888a100d6158437485f3026e2262260c8db0c722374216809311960824030805d05de298c16784c112b620ec22f8295076a235c29b8333062617164fb85c48c730244450813d010e216c04683390126232c10486db11a62d7c2b286ff168214b43b78aa903be18e237fc765100d1ba62b1856d0ac2024c465808d100e021c42d80150122228403586e90f462344023c04703c6095c46446e9866e0ccc46a8b5511ad1b6e46d82e711aa0cdc04988cb04120234043885b0122228403582fb0db615e42b6852d006e0af431c81df155a21dc1c782b88db70244450813702721afe44c867f960a221233bc1070e2919c65858bbd0dfd0f6e1f68b4284bf140c3f982530e8d04260848069021a074c12f436b87b60daa322c2030485129603a899a8877211434d439f8c8a1a6c322874105721914220843b07de12940b9839f0ce1129632284a508821d041cf869b057219c62fa88be894b1aac32284e1094a11fc5e38130894b10ec1f383ef0a6611040448a17007e07fc62780e7000e0014114852109fe1292322c43b07de19140b984850d551916270843b07de14cc3a08441043e06ac24082c107ca064c0d6802918c60c3a31fc2990aaa2604022462f94ca16322f7c3b5082516860d3867e832f12b40eb823f0e9617bc3738baf043e00bc0cb896b0b420d1c5b3431b843e0c6a30fc9a9129213aa30cc3e513bd1666197857a8837174c2cc40bd883602f42c185568c2f204c40c83b70ff1130e261848681932b7c28180c88c1b292c58345f588e22c6a2dcc3270c41166616d818c8a3b006c01d8c2b00ea228a28ac9fd12b9144e0a7815117c113be47181c31189131e4b0867c894f02345da44a5911a043430b449380be29e2202c1b70a3a1012231c69d178e25f222dca631636151a22cc2d31219112637488b8884b2ad40ff43f988c6207c16f82e112490f963858684834306440d040c1834e19c201ac3f1018200d444a43df895a2242166c1d511e1068633b81a109d508f601582be802302ec00841d983b21f6210fc00f17d9087611e83888397072c43141db83b602cc0d285170c5217dc5bd86a883b705840ed823f0a2602cc47f821f043a121c16684c707110b3624a835d0711087625881d70479076e0d580b28397076c3844161839608740b041cb843a0e940b981cb043f0b340d541cb8d2a145431985ad0c4e24d431785990c5217dc1d28173034a1a9c2128445094a23bc22d821f06c2124c35681cb045a214210fc69b056a1a84614884a843b08742958173034a087c28a86290bee11245bd86730d520b3410e852b02e6069410f85150c52112433985f716f61aa431389350c5e181c353844508b608fc1ef86ad10a227742f743df895e0f7c11f86a7095e1194259861909190f7e11f86a50d360ad41fc86a103321a8a10ec459043a05cc28b862909020f7c34d83e509de1a8222cc425043b05cc0d284a711de1aa410e82cd0d4d087628a8445094e1aa4477821d0d4218a431785f70c0e116c15a869b06c212542598464884b05cc0d28c0b0d4d0f7e33181aa849314ac4e041a38492068a1e3c501078d05ce21285b9074a0f9429583df0a2a18cc2d6817310161ab20b9c267105205cc33944258b720e9428a86330b5a11645cc822d09c2109413f44598ce623bc22c45b981661a52212c263091905861d286950d4a19540b08515138a18c431982670be216b421286ac88a711142dc41a388a6068a0cdc5f5033507b610a81ec848701f44d541d985ba1f42059c0b303b21b343a5826f03a6277c35d8ab5099e215424a41d983b2090c0594459834e184a121c26f0fe6183435441d98166076413786b308b208ec1218aa70a7713842a6445984de061414741d98166) (ReplayFast.packedGroup 6 0x27600c88dd098223641ee88f680ff130446c801911ba0cac02480850106232c450807f0282234413e81670f46163a03fc4c111b2006446e80831142108404288cb0102201c1ee806b00c222142ce85930b2e15941ce85d30a3a235403f88d3148a11c446f401980920f7426088d900d606a445081ef01ee234c14888070a3a006c2b085630ace16142b685950646226400c86d715e2059442d841f010a258446583b504fa03fc468809d035d006607b88d307ba13040d48291100e14742b485d30ace165402488a103de236403580a110b60214465801912c2107c03f816911be09f423688d08033028442d81a911420c8c44c811110ee012405180f711a60a4400c83dd0982201c28e85610b5e08dc46c83b51746235c153834f017e2b1a191c0f711a60f7426081a90522201c28e85610b5e08dc02488d900ba02ac0868bcd0645028607b88d307ba13040d48291100e14742b085af046e228402488d900ba044c050889911ae02ac08683b517450a4611b80f703522284024805d0102216c1488113022e226443b80ab021a009c06180e3158d0a4607b88d309822364040885b0116232c02481a9114207bc1ee86d70ad615d42c285d30f0a237c148814104aa11b444287cd11310a46045823703520f7401e8468846f03dc46981a911420f7426088d9021e08dc44c841b01160204465885b00421b5c2ba85d30f0a237c31788d1052209f410386c3135e0ca446d82f711a9106e11b8899021e03dc4698049035222840f783dd0982236403588070a3a006c53e85610ace2bc442d85850b2a02140b288cb083e09f44b088d1076a050407f809d110908de08780f711a601240d488a103de140c27f850507ba130446c806b0f2208dc403851d14fa159442d80850032232c3878b551192235c19384f0846f043c07b88d3035222841ee84c111b201ac04580811196216c36b82950ae615d42ac85d30f0a237c31788d104fa08da07bc049035222840f784c111b201ac07b88070116020401588cb10b6236c5dd88d50652106c24480e310ee04ac00e8295008615ac3d185f311a208242c688de891306a445080f7100e00ac040885b11b6106c181808b00920f74234814104aa221444c86470dd111a646588a111a20a4432f441b821e044c08b889910ee0e3c5ef41ef827604e446881af8282221207bc1a9007206bc0f780f68143045c05041ef807206a44508bbb11aa07bc04280310072012429683ff832a06b20d7c04900ba029c06641a9835e234c030805f163e232c02e8ab510b602240d441af80c2017c58f88cb00ba2ad442d8089100e012427f850507ba130446c879107fe226453e8c47022a077c0f38877116200cc0d743ff80ba017c0308ab510b62c7c4658089100e0f7414a8c4686470ed419142958092140c27f85050f22078c14a43239746235a14ac70f1191012602488da8353201c1ee8c4703be079c0f188b1119200dc0d440a1814221da121c4c911310126024830d07ba1a6a024c04710b6012446a88070982236419483dd00d62c343b2422390a228d20f7c85b100e005426088d906520f74035831d0ade170c2e68355083e25841da806b00ba2e2402287670e11011e02380490032234c1ee83010d350066040880711aa0f74035801b007615842b485650ba6130446c808311420214465832907ba01ac3c88bc506b6235c20f81cf113204dc3d1801909e2234446f84691191033e20d85688093011c0308791009103165e288d680930bd44368a62808f01843c8804711b6012446a82f50bea0b540bd895e8093237402488d700ba017c03084c111b210844508ab510b60224403808f11960cac1ee80c503be079c0f188b11192088c56188df0912082429e862307fe12f42e840c580ba017c03084c111b210844508ab510b60224403832b07ba01ac62d89fa8093130446c84211142023c465805d00be018455a885b0112201c195829b009227ec2b585af07ee0c4a024c4c111b20f74035805f03be079c0f188b111922b0c244874e808f130446c88dd07ba011c46a81ef10b601244508089011e201c4658015018a235c3a3822f0e0903160448807011e232c14a84c111b20cac1ee806b06aa172c296856d13f6077c0f186da80e3033c4424049898223641ee8243052a130446c832b0b92201c04588cb040e080c46888c9018a172c2e0856d0092235c14d85550b7d0126035805f093201c44588ac303be095c31b8048863b0f7418e429591be0a54465808b100e023c45083dd0982236430e85cd063b15943b24295898223641ee820900fe090c2e688a10aca022437f41ef808e235446e83dd0982236404280831196228414a81ef11be082412141ef91ae020c45080851196020440384c111b223741ee84b3063a07bc469431d8b72172c2f181c90b82080c247886a83df020c45080851196130446c83dd03de191446441ef8062021404081ef0a590a5626088d906560f74035835b0106228426088d90b9a16dc00180851196020440384c111b201843c882070412080c46888df1192126418e829516ae186c2a0845f0aa5011e46e80470646235c153871510b602142d2471591ba011c19188d7054e1724403808b0b4b232c104820311be169446445c98982236419583dd00d62a142e44637822622622e4c3dd0ec90c8e26088d90656)) (q (ReplayFast.packedGroup 6 0x312205fc01510ee007440380bf01f903de174895a817f23644038a7d11a601cc3c882d9104a040414f871b162615d42e98359083e263423a846b08fe0a7c1d98385017e141a06fc08f0c2a228204ec33b060e1852047c8d5067600643c8808f01be201c1848b8506d2237404e885b004a01545ce8a1681bf023c46a801510ee01d406f85670b2a03dc087811710b62d741e588dd073a19fa07bc33b003203dc183836881ef107c2168165027a237206fc075002a21dc00b803900762d041508417079a2a8c07b408f82be005443b88990136044409b808f100e005c03a81190b2616442b28587007603fc06f8b408233057c047880700ea005443b8017113204dc088833b0032059420f836905b200ec2b28118811f226419d801500320c241b48433011e216c012812d00a5046600a88770b1228fa06fc3b5082d028603d8a18813b107c04e88a10872236a04ec335002a21dc00c813d00de045c4cd8201134e054c1ce8884811f005443b841f11b610e445086d90b22161c51f4071873a1c2c46d402d803200b43a988d9005a0a7c175895b11ae0b3c1a488dd1742237c192898d08be201c03c801510ee005c20f824703da254446885cb0ada14b4038885b00620afa038c01510ee0c545c481df151a2282036c01510ee056c0a88157110a228444c81110b3900b646d88d3083e2364016842f11ba0cac04e80e9100d00b646d88d3083e2364450802d100e008446b83ad12b500b617b895b0e16236446b832700fa107c00a8877027229ac42d8a17021e2e0c2ce4021985627942dc401b95ea0a7200ac8db011e01c400a89e111a5005600d80e3100e037c42d801500da107c01688d9087210cc21688a111ba04f405088d706620a6408c88990286203c01085c70aea04a42c0402191ae00843c88313076a13240aa88d104fa29ec465414380da005409e85910b1e15b45938129842208bc08fc4e911950466089863e8143023c038895a805b01c404780e3100e00b419380a081bf00640108a76811f038c40388d5011e23644128329005a234c03c80210036107c00c8ab110b62a143b2408f803610b446e863911a901c61d6801a805b006c20f809c80431e4400d802110b6006401687e68043006c087802111a6023c40380711142047c46c811901bd047e01088d311b60e3c17d82b882330fbc2218b4917762092038c08f021e046444c8071023e201c036856b1625047e2c28b0e811f038c46d407f91be082446540218036236c047888501c60084087841f100e29f446c8439114204e453484e900fe232a07ec76500da296207bc4e90a59023e06988da8037023c00d830711b5023e04788da81bf01f43b285630ada2c4a062c8070007187409e807d0b9a173c00185650b2a1d9460b880f10b608c445889b11195027661585690ba61882047c01b011e0bd446a408f80360c0406f88a111b2038c403807d00360b644698c2b0ad2174c0c6401b91b6006c06f88a08037006c00c88db011e0a740698885013a295446a839d0cfa237204ec8db01c6201c07b88d311b2027446988d9185615a42e98075031a23544ad80c48037236c071880701fa03dc469810f0036236408f8a7d10b5047e0af8019023e04a200dc15f01fa236c00c80e3100e01d40a1801b025304a41e08a48803703dc46988db01c6201c00d810f0032216c022856f0aca1d945278b4082871e440908a4c81fb236c04783b281ef0ae4047c08f11b502864ad88d6813b0b840718806811f0ea41c788d3011e23641be809d11aa038c4ad880711ae0b8400d8c2b05320ada04ec38f11a6023c46c837d05b60a5c071880700360adc615408f80322ba4527867d11aa237431c88da80ff077c0f381ab116101ae17388d4809301cc62d80448087035c44240198086216c04288cb0032237403f88a1098223641ee86451192010c42d80851196006446e807f114204f426088d908420cac024806b04a6234413e89988087006446e807f114204f426088d908420cac1ee806b06aa173c2ca8165011e21dc03f88a10086017408781130485023e26088d90032237403f88a108420cac1ee806b003a045c5c9804480ff006446e806100ba017c55a808f10b6232c03f8877013a162405082951132050c08a809b01f9028604e856f00ba017c0308ab510b602244fd8806813b017402f8061156a216c044831d100d01fe024807f07fe0224047852c80ff023c04480f680870ed4021807f1132027442d8113022a228443b8089011e028407bc0330a59028602483b5008601fc44c809d10b6045443b80a300322cec523409d803201241da807f16762264021810f01062284088887701460d3a03fc4c111b2006446e832b0092095446882590292232403f885b0102021404188071196228460e842104fa1654407407f8092095446882591192006446e814909822364195806b00fe232c0458807063a1e5a03fc04904b2232412a88d1041a006446e81490982236403581e300fe201c04488a108420274413407f8982236400c88dd065601ac00a8a1c8087130446c801911ba0cac035807f10b602844508089011e201c46588db01ee035c442804316c2051c44c4043802a162c2b8805b045e010a0a3c08f1196022440383dd052a275207bc01911ba050c0a386be8143006446e813d09822364210806b02ca) (q (ReplayFast.packedGroup 6 0x761f5867680330bac4c6401587de05ca001c8db003a0b6400c8807002a000c46b82ef05d2236401288d2803b00b446c8015003a228438088da805b00b44698019100e00ee170869a805b236c00a829f059e2e844c6801d1142035c00a834911ba006440382e711b201e446f832508be221401d802d03da23442968257006e2a2a01dc019100e01e446f800311922cfc10784bb16b100b646f80150692237400c880700f2117c00e88a1005a07b4468402d850e2d3c44b4015803a228400a80d711b5005600a8019803a03f44504017869a151426c4015900e221400188d711aa0cbc00e88a1073a237446d8151085e005441282cb12aa2a741da853709be01ac3b385c511bd005600a8877002e000c46b88d5065e006446c807918dd0096615807900d9006600e88a100320c1c010c4310cf90076016802511b2108403e800311ae0cc409e8a39004a007442d802111a600ec01688d9084201f400188d7066204f40388885013601fc41988df0412083c46588c9172e043c5c8407f804a235404b807f1049025e2b2802511b201f400a8877012e1abc403409b804a00b446c842100fa000c46b85cd12a101c603888cb0042234c01d8025003a216c01688d9084201f400188d7066204f41ac85d10b9e17b42ca839d02ca05a446d88d5021e09ec1328ab3131a2e5c468834b112e117c46f8b3f0a6e12e2038c02111a600ec016802511b2108403e800311ae0cc409e891311be0e7441988d4804300ec012801d10b600b446c84210006235c01083c4807700b401288d90842000c46b803b11aa01c44698021100e0bdc46d40718076235416c8025003a216c01688d9084204f400a887700320bb4403809b019d00ee01d88d30602236a01dc00311ae00b401288d90842008407b4025805a04f400188d7002a21dc01288d3004601ac46d807105b20c24177880711aa01d401d85650b3101c6016813d002a21dc04e807110b60fdc5354071804a00b406f88d5018a01c45a040c580d6005443b802511a6008c016813d0006235c06285990aca03fa04ec00311ae00944698299005a0cc4611809c81ff00ec07bc097100d037e00c879114aa00245848a4f09ba014a04ec06b0006235c0168331027a03142bc409780e200b203fc0db11b501ae27484df00fd00960af8015004a0bfc0774025804a0bfc403806b113201d404e800311ae00b4198813d05ce23541658097094a26f41fd85ed09be12fc46f409782a6006410080690682237c104811e80d7201c03a801510ee027400188d7005a0cc409e83b70e92162c2c2805b0b1e058c118811e804b027446d80df113201ac0a980250006235c0168331027a005443b8019002e01d401d85610ace26842d780970b2a08040b2806906820cf446f88d5053630441fb84b7062d01ae035802c81bf236c016800311ae005443b83b70f1a201c06d806b910a0e7403540cf802e1ccc4da8bd2813b005443b810f022e17e442d409b821e2ac2016c8db11ba00b404d809d01be0074067882481bf237404d801916d1033e4b9885a813b027446e401d802a21dc08b801c818b01bc03a83c510b5027634d809b86020c1c469802d11aa236403e830d100e010e0678c2a805b057c00188d700322eec469804311b201f401682d905ee201c615806d8ad2174c5e2402d803200540218bbb06920b3c154806d08f600b2036ca6308fe01b2047c831082501b61a482cf0552002400c801500862eec1d987df112a1054029815710b6074400e4043869210b44f54003802a21dc46d80431142000c42d8117003a113c001885b0086228400a8877022e007404788da804b036c40340038086228406f88d3013a236403e800306860d1446a88dd01fe0b6c09e842102ca043c50b80c48007000c04e88d90086228446d801510ee03dc01288d51282256c5aa83b505ee22643c68806804b000c02188db002a1e440368807142e224c0128427025a04141e58a9e804b01b4403889303be285c0878025013a236419480030086228403e801510ee073c44c812d013604dc1f58415063e0574468899f1192126459288df119608542d1406d813a236406f88d30006010c450801510ee30ac2b0858500da107c0e78a3f113101b604e88d901be234c61585670b2a0ca40018043114201f400a8877003201b40348201020222641e58773083a0c7c00482af09a62b2c02a4101826e044425240038086228404e88d900fa037c46988dd027a108407f8165021e285c40382e1000503fe06f88d311b6164c2b28c2b100e03fc23788d481ff037c46985930aca30ac403807111b903de06f88d305b20b6c4ad88d4813b010c45088db089e023a021c8db013a236c46c80f711b6010c19488db01be234c07e88071856159403c8019073a237421781cf040a2264100813f0af503f607488da81ef235417a895a81bf236c00a887701fa216c07b88d501be007408b81151142226406b8885073a063c46e40df91b603dc19d82fb01bd03f646d83010afd02fe1b4804987da0ae200ec8db017e2364039801510ee007402488d505ee256c46b8327008a15ac2ba85af0ba60d6407e80e91776228421088dc81fb107c17b895b11ae23644698ba3076a03f446e842101d2228207eca6306920de420a404991b2005443b801d065203f446982db009103f605f80190606) (ReplayFast.packedGroup 6 0x4f4407405580aa015c38e81c70eed015e0e4871e80ab00c4390877b038a1e3a028c031031a1ce439a81e10e6d01160488b468083087c167403189c202cc2848487016613cc297809f00821fc40184041816613a423c8763008202cc34d850b0e521c9c16d8c26808302cc020895b0a12121c04f872f006300c4059869b0a12142c343868d10e61a2a020c0b30d36142c274804105722dfa020c4e901661a6c28582df03e100c60ef81ab0082077c05985310a12142c0188aa512e61cf4254817311161d12018c1df008213a4018871d03be14242d0850b0a2e18a40598204806302cc34d850b00621d0c1708c56806302cc28484e1090e00c43c3804508f207143cc404581661a6c285863480630214059869b09ea13cc284850b05be0b840228b7f08fa1f64028803104320ecc0bc82bf13ae003c2d84045810a02cc284850b0a5e19043e8805500ae0ecc0048a5b0771010627481450082077c039817d008a1f02039c1df028a085c29885090a161f0c594844310821c5c3c481e913821682022c0730166142427081df028a010428583b3083e05f403c877d0f8e007c19683590b9615b40bd804482fb02cc284850b042e14c459480e502660ae40b985a109521e020a2c0b30a160ae40a280b30a12142c2548519040a18a20a2c78103ca1e92059c0b3043a12040df40b3845e027c0d580b30fca1c8a059c17d045e051404f81ab0506037405981ab0a1216843bb877f049a1d5a0a2c09f028908be18687c302fa0a0c06c830d0ec21e6c12687c8843b08ec0be421b8a12077210ac4f90e0e1f120eec03507f901e628481ab00f105f604f86e50a1209440d5877d0b4219a409785ff0bbe099c3dc414583561e243cd81c50e5500765ce84f5013e2e6400e831a80db01b42258346825f00d40ee814513720fbc03b83a5098a2b142568547093a103412b867102fa04bc31e41dd82e606ac03b8145074a2b144dc84c50a8e103407f86b500be2c2a0a2c1dd095a06140a284f309ba0582108c3ad061d077628683a50d55061601a814482ef050435c41458a1a1aaa0a0c26f0d76060440e826f028a09bc0c08177030a1aec0a0821509fe17844b28713021a01a400588550422077210ac26f0cce15242948152828308541378141158908561428289158a2144518814512a908464dd849482271fec08987ee840f17d4275413b92e61b32050c13b040e02842ca805a806f0e9401b420d850a03c2102c5f70cca1172100c1ab02e507be1a685450269079e205867083c70eac01241db8a2609cc4ef41d18a3e1ada0d7c513081a147c22041a992e60302029c2d900a61bcc206819480a70b6402984c7032b137c5df40538962143428489b9075e2cf426d8b9d06ce13a426f897d177e2c2c0108429032a07dc4b9862500a6212402c4195975e187c42c892f01e1063e0e188ea831b06340f281e70f4106363bc81e30ef505a62808874829b05943764145828a0a3c29d840f082225da0a2c4ff04ba14340a0818102e214444dd854d01d613cc1e182c3035602cc37d85a1019e1efa0a0c5110282000c28681b9035602cc0da86fa81f70cfc0a640c98676021c2428368817b0ebc012406d895e075c10e403583b602f401a85190c52032434185e7074a05840ed801d00da1b1a064c0bd03b61b22036cabd00da24ca05ec0bd006a19cc13083a4817b1ab428c8627126a183c352406d81f60c440644035806a01b40b4865d017a063201ac523095609240ef84ab031a01b42ab84e706e60c640838145006a1b3a0c6c06d0d5a21045dc406d80da063405e8840831b12ac4e085270d46076c34a84ab0d4a146403689c10a4a1aa41f586330b5a18c42f8881107ea108c1a88851045a09fc13187f280db12ac295806c82d305a40d2817b821e05ca0b4c4ab0c260f8c3524167905a07e20b2c9db03fd00de12880370df5058e258823f0c31056e166855682ab1d3429a415382a2255a0a3c195032630244b5414394b6120c53340f7918a230c16d88c6819f07045e78142804b093c01240c183fe00a43784025819e121407b850f004a1a941fd8147035605040da88e71166298c5c080c0828f0fec11f84b1028e192435440cf890a03dc287894d0d3e0b2c0da8453019e1a020a4c93112560b744154147832e13b207bc50f0d4d00960c281470cb203dc4a68024828f061422084e90525050e34e825a82831a740a0402587ce0a3414985b3004905065d8828a827f2c8c29f413794e20a3a096c9bb00d2152410d84ea825311c452d8bbe82472df440a411f8b76176208cc4b1035504562998122822323cc406407f886a01fa036c06d02e5042e1cb8556820b13dc0bd40a182760282080c07710450086048802081ff10342a140fd87ce239207bc3af088610f432c830b129e20f40028bd681bf137c2638546819f06e434e8002818b0e2c15c409b90f6147c43f407787ce042c06280770136265a03bc0c5019e133c03b40c59016101c1f380c50fed033e405840707ce152c062c4fd06fe0f3a04ec54b0282141a04dc3671375025e4ff8a0109d501fe21b842b073e13aa03ec68b096a1a2203cc5a10ef901c6258810707d60b0c55f84f9013e0dc46068afb108627cc46084ea80db0694309406b8966123a01bc1b5000500b601b82bd074e0b02012c485007e0014013892f01e5)))) (q (q (ReplayFast.packedGroup 6 0x334053825c80eb04941f783ed142e0ebc23f8025129a04bc041804b00ea03c2051c0ff088101d6220894d035e285c286834f053a028c53380fd0d3601d407d413380d22c2c579412f87de285c2868437010e11dc214854b177e26dc02c4125875e032c03b850d094610342058529156a01a404384428237121434d41098a6607fa082c39f177d01260248442812f0dd4226809680372efc2058839025211e44e48105003503f6012830f145e03343988058802f005c0b3409d802e027207dc017080903b600b851481cb005c26a40dd802e306206ac01716d5034600b83c88197005c5ce40b3802e15da057c017130d025e00b819c811f005c53a4079802e137203ac017152501ce00b8a9480b7005c0fa4057802e18ea02ac0170a69014600b8506808f001c0048454808706040b88389021101065b886a2807b1adc34d4037802e065c16140318586005e00b8037011a0c2c4d48017006214c42978973007e07fc013804301da039c02087890e8a00f43ba40438a5e00c40ff80170a621f0c3be81550e7603a43b6803d826630d201bc037006214bc2754037802e00dc02180d901da00f417c87d90ec20e743f4403d802e00dc07080e70086005c01e803701b203b40188509026e0dba021c037002e00c428480ed0f66121c61984730f12070c3cd4041802e03b43aa80e1002d00de01b80cb002d00de26f80370bea1ef201bc7c10d36315416d87ba802f13e400b825d0082010c01b836106ca0cfc00b80310a6213d427985090a5e13dc0ae813506ae2c2c20a83df025e0f5460a800f04a21b9c03c4037802e010401885310a5e13dc275804707aa00da023c041006214bc275834d00aa016c268841100d2011c01880510a12060403940478062010c02d852f09d601042a2834d00aa1044268806900a2015c27c8509012a0a3c368830f18ba09443d581c7008d016e018852f09d6010c020805b03de0d8c538405b80b60104018852f09d60d341fa85091466153c14782510429016e02183630082015420480310a5e13ac0218057002e13dc11480fd0421015602080310a5e13ac01bc34d008614c401b8413146e17aa01bc041006214bc275801709f2151412e40178082005c1e5834502ae010c018852f039e025c1b08851063d005e02880550086005c02d804102ae13cc01b833f06ca0d8426f85390a922a7201bc9d900ae010c02080310a5e13ac187834d177a02541118041008600c429784eb069a01442408509144e050401b405b8a1630c40288054802f010402184f5090213e429784a100b6005c12d405b8082055c02180510062142429784eb06ca03ec115805b04e201ce62e825101a21eaa02dc043006214bc2758361153a0102028c04300b60d841b28041067e00c427985090a5e01cc0978675044e0704003819103f2190c028868c80e7016c021836100820cfc27c817e80b7010c29784810ddd015e02182f1006214bc275809f024a087c02a404380ae1cac020850b0a1201cc393869b18aa1c9416d80430e51015e020805700b601cc52e87d080e70104018852f171a10b4103405b80ae010401885090a1601cc02d80430f65016e02b805b00e700c4297820680b7142c284869b103604bc020805700b60d2429884f712b610b404740578d3601041fa85090a160ae40ec805705c20b7440d87d7085a21044b8887c80af1a6c28582b903b2010428480b3008710b41d940418a1601cc08d869b0082010c15c81d88087015c02080730086016e4f781c70f35015e02080310f65010608d850b0572010c06a811b01d602bc03980dd028a010434d80310ed60b743b88509090e11e43b4404189be1a6c16e85090a16206c02b813d06be0d9c20f80410fba082419c80e5039212943a88783021e045c521873e8083142434d850b1036010419c83310fc2082c0e3879e8083071c020820904061e7c0bc87a8808304f420f84a5021e01040b94057827a01d420f80310a121ebc26f87b7067205ec02d859500ae121c2ae845f03d905ee01887b7185a083c3c787a102f311e40e0414582362e3206ec5090a160ecc06e835f00621eb40e480410f0103763e580dd073a1d6a057c11b00e600c43da8509038e121c3ce8479015e1f6a08dc043060e13cc08d804306c2137c2a387e90fb205141ce8760828b14c427b8b0507a2086a08dc2f10085035602180d5060e1f0a06ac0310f5601cc021850b0d360ae43dd82dd0f7a27bc068c1c7000502be285869b05ba0ae43e940738e561cb408d8719008601cc17780ae80e71c6403980af873a1c9a039c50b0a120ae439284a90d360d44162851916f20b8a021c073006202bc0a287b101a21d7c3b082f506021d74021875a81a3051405782d901a20c0406e80d70f761f143e0876d055a30aa068c031028a1ec405782d90fc61f0c3f4832b01aa03445ed875506b62794357414580e61c6408dc11b0e5502be03980310a5e13ac29885090a1617d405787190e56157c1d940af8d3614c4284850b015e0ecc21f80d70ebe0b7c3ae40b38f961f3c16f8724810b11c42434073806214bc2758073043e027c50a80850e5a1ed40e3879c810b0e74042409f86962942042c0310f5e1c9c0e3879480e700c429784eb0966142402a8473038204940fc80730b4204bc2ef8937073a1ebc0e4872680e71e2c1ce878280af) (ReplayFast.packedGroup 6 0x1fcc33484c508ae0ae441c80450d9500be021802f006e012e34a86a70b3619ca022c7930a3e01145db80f6808b112428f8149101211844624043805e006c1cb826f0d6605dc0a08b6d09c2139402a85490a9a0f0c27f815711d22012017c02f00360982017c01b030a0eec01884b10036015c1f9837100ee00bc02185490a96137c2708411078601a412e80c1012a092c02580cd0186016407740438062006c02b83f306e20eec258803704ee02940348a09090a030434d8839057201b41b8827714120eec0348031096200dc26f80870a8e2cd40ff83bf04a6087c072402f8062006c02b83f306e200dc1dd84b1027e0f9401780a500f201142ad8485043e0b0441c869b03a210ea017c4b10062006c02b83f306e204fc1f281cd00ee0eec01b85490a96137c0a98127018207fc0d2821f058200bc16b80430235015e258801b0b52029402b81db092d015e00d84b10b52029424280df0d3600dc41c86a30a4e0eec0df803107b2015c11684e1048215241318277030e01fc04b806b142e00fc1d5802710e2214c04f81b50df1027e49f8660812f2ff406283911892033404b4057803612c42d480a5090a037c34d8037107200c40d484eb013e01745a28043010a015c12986e680af0e1c02b8455106d027e00d84b10b52121406f84eb099e00c40d4869b006e20e41dd808300d205440ac8043018a0e4404bc0590a4102162428a4a8107151c2a58277137501fe08680ad015625d402840758d3600fc035406d808613aa035c1d10145010e0e888be806f11fc052401b80360292017c083096201ac27540158962169a000c001047e12c400a89df00fe015200ac015008602cc00080cb0962037411f803700da1d2c0fd802f035a2ebc0a3406d847e12c427584b3002a073435e84c3010500de000835f06ce0e22000c001002a08fc47f8043016601d4351869b090e00dc0368082806f2b342fe85db166e02ba000c015012e010c11f84b1057200041d980848003010c00a80b3006e020c56685fd0b7a0d4415c869b047e00044ef81b902c606040758a4f17d2213c172400189be00542438043096201541f9823f00021a1433e886517d2095c1eb84fd06ee05a2000c043002a02cc15c823f0962021c04881fb0d9a059412b8aaf0002027a04bc4b1006a04ea042c4eb010a028a021c6630332005411f84b10086025c2758487099611c40188419035209b434d81dd07f20e2c07640978086098c0cc86a3002a08fc258835101a200c413680a10352025c04380910d9a05945d78aaf019a029c0784097847e005425881990b06010c01b80d1006206a40508083064209ac136835104c61a8c1b48a4f0d0a0d0424381d5014e03b404b84fd0a021242076c39117fa033410680f4812f02e4158809681a3066400a84c7169e121a053c36b0719010e36a81b913be160c0cc80150d3608fc25880310282058c0ea81a917d2121c0c08043166603ac26684950cfa293c0ee80d1043e2ebc053810d15fe02e2068c6cd15622024358824d0fe9005600a80370105030604080c0802b005411f849506ba0d941c480d111fe058a068c36506ba0e240e98220802b12cc2588481002a08fc0d8860308c9005600a86fa8167005425440af802a1b8a052c0150d55028600a86f4813f0054335409d802a1a62041c0150df901ee03d80a0806b25cc4a4814c803b09043284015802a0e9401a801d02c1005610081ab0106005401a4083815e067a03cc14f1646109203bc26f0282277a03ac4b101a9016e25680790fe501264838901076e226a00dc3af0a1a00944a6801b00b6003415182a500920bfc03a807707de0fb42148731013a016203bc50d0c1501d6041804980921434082842b0c15012602d800d129a009400d81af019a1794349873100b20c14024405b8036121403b804900b625342be84e100ea039c098407789be016e242801b0572006c23f84630bd2016c00d894d07da22dc5df840d072a25f403a862d151a04c200dc485003601dc26f897c80ef01dc0ca801a80ef006c2868429033601dc00d84e900ea089409840838862065200dc077129a06bc08285e50146102c0a185f5001a25f400d80cd04ea060a03bc94d0a1a01dc17c897301c2039c2fa845b12fa135c09480b3001209d412a894f02de214c32a4077929a039c2868077011a137c4be8bbf0776287a03bc44307de110403b80830816016c449882f129a06bc286812d01c2022c429863d0a8a0342041c05b0ca601d407b811a80eb06ac02dc075075e00944a6809f010604bc02d4083820202945df897d02ba01d41d78baf019a087c0a18077013e25542748993010614dc4ac80a7090a1a6c08880ed006603c2076c69b101205245d7841f035a064c065810d038e1fb4109862b01da03ec4de899b0bda27e408940fb86660cdc41040ed8ffa200411a87fe814f0bf450340a589be027e0528075043e050c04f8bbe814b020c03a83af0146046c16c860c814706dc187869a810701d41d7894d00ee143407380291352110c1f680ed035901d603a850d075e253427481af1372282203ac50d00ea07dc084808301460ebc33640a380ee10340f3408380ea04241d784a706ce193c03ac3af129a0094092853303f204bc0d780750266102c0824075875e00944a68125025e06bc1f7807700be020c0518075014a)) (q (ReplayFast.packedGroup 6 0x2d4c300814a800f006c01b80130162001c014c003000206d435286c101060e8432d4007802606fc0de805f0142001c5f1401b80aa002a00cc8f9008a23ea009c071001700dc0258025006e006400d800b013e00ac009400b944a00a400581ac8057001425884eb073e0d344b9810903ee110c07c8a26803300dc00c801f10ae016c27484b109be004c31e835f017e00c2009c037004a006c00984df0bea15f400f890d0032011448289470056002c0d6839880370094274801f0032022c625803f120a002402284588027009400d8019003e215c02d84e3013e1b4c24982b90de6004c05480870f4d006e48d8025013e25cc00284eb0962046437584ad00d100461fa8401002210f200cc035003600644864035920a00ec40b401b806a205a005c00f00be01840448053011a022c0408001006e0b4404d81bf0016038406c801b047a0244023809300a1006e029800b01c2004c042839a801701f427e800b0026292c1c9400b8112002c02e80cd01e6002c02e808900a6023400780070d9e006c06180770136008a00dc01b0886262404c4023801e001c0114093814621a4426888f0126221a051c24d119e21e442e809311c50146440824d1149011e029808d011222bc0298081011a219c029808d00a2001c0448117125a111c023807a81270ca408b807a8123247c4908045123901de070809e80a7014c007803700be001c0488077035606fc09840918002026a029c061001e00dc168809300a502260078061059e024404480539496028a025c0530095021604280a4815b0324052402d805a0292055c0530bfd029e02988968143014c308409f929a029204ec0530db9026e02983bc8133014c51640978a36029204ac0530d29021e02982788107014c34b407f8a3e029203ec521014901e6029866e80ab0ec4052405181360292027c0750571008e0e5815a803f0294242801f009e242a00fc053014a24544ad80550006007c1d5802300c20d2c5128815048e240c0e388ed04d21394245849f08061b82027c0a5003e008c0308a25122a0eac1628aeb009d008e052801f122a0eac575821f0356240c16781df121600f414b80db01c625cc0748029111221ec43088ab035a02640118aad0312014202ac0a5003e11fc08c81a0803f029402988bd003e015440a8915075e19e409181c9000623b410c8245000220ec03c85de80ab029448a83ab01b6038c4b980e9111221ec45580990b3e240c4308ac90169007e45e801f11da01540fb8be90386000a02ac9730392205200fc0a5122a007c430897303e6048c001821900aa11fc0dd80c5001e018a00fc0a503be22f448a801f08fe090411c807d01b6038c0748c4b007e222443d88ab1206001c0048099155a06ec169856b0006242c14b8b2a80fb029448a83ab0246000c0dd800f0576018a03cc3fb122d01de36781d504b501d61d580a480e30ebc052406f805e2be201cc8b90566200c01c803b0b6a22f2002c005014900e645d88b90072200a036c2d1007901ae1fb84010ded014e052848500a61a8403680a5000202f435280531082093c4b685d90bf61174356806b0ce501b6029866480d72dcc0dc815f04c62bf2034c07d0d1d014e0f180a48093014c024406385a600f202bc1bf037a018c00580cc80a7185c01c8056804b1214052401387da0fc400980010d4a0fdc052802500a5016e40b89050072243202cc0490076185a013c0270c2e00d402bc90f113a0edc48440538caa1a541d186ac809f240c40a80391215009e0278910803b007400a802680a315442b5404f922e0edc44f404d86761f52023c2c90d35011616d869a80870d4c34d403985ba1a6a01ac2df0d3500be165869a804f0f4c351401d820e1a8a00ac3eb0d45004e1f486a280230f9c351400586a2000417f800508fe0bcc26f84e90616253c4d480070012009c008802500260f6c32b80b90de614143888a2c80270d4417f800508fe0bcc26f84e9061626a44a78007002206f400989730d3600541cc80d901ce007438688a911ea233c42f8887031601bc16482c7036604e4063899c803b009400e867b056a0e0200ec6c504661a4200ac2cb09de2332008c1bd0d3600e428f80db07560ebc00180110f260b2c0c740118002210400886910e061b7c0d388830bad00465f382b5023d0016274830b135225cc08480308003000413d802f002201c40528aed096214341dd801b0fd6121434d8053000a2efc5fa808309c205ac060801c800b00bc00d87eb014a121434d8011000209ec03880530a1a098425882b9077600dc021801502ea05ac571834900ea0014004804706f6014412981fd006a01aa021c02f0022029400d84850fd60ae401b804f009a20e403a4015805e006c3f580a5090a1a6c008800104f601c402982610a1a00dc05b8015001202ec023812b02060dec5a2825500a1005601780a50022006c3f58485057200dc34d8015048200fc41c806a8023029428683bb005e00dc231800104f6006c0d58557095a131402d845704be068c59783c700a21ad42288257008621444eb897b016e00440954043814a1434242801b01bd0006021809d005e006c000810a808700bc00d804302da010c258802f01aa1a8c2c184850d36006c36285ab06da1a941f086a8808706ac242869b0a1a00bc01b801b019e042c2ab87eb0776) (q (ReplayFast.packedGroup 4 0x1c0028078800f00bc2294003888a06d40018267004a00bc23386090c0e16b432682811792183c0af80110d490016256848d1596075c00280a70a02140c27d81eb002d00165cc848d1596075c055850318a1000e03f800b00aa00dc001800b00ae035c0698071000a01040144005806e000c0058057160a035c06980db00e201d400280010bde001c0958028800f0024003803c801302b415c8048800f15fc013400585a60b5400680650199000e01b800b00aa004c00380050016000c0d5821f096200c40168009001e00f45b284ea801f0054005802d0002004c24986f315220134043802310c600cc0778021023a0122004c015001600b412080631522219433e8049023a048407740038016013c0098007000a002429684e9003e002c04b84e109ca000c01e800f013a00c416980150016298c57780730072071430b82590229003e5318aef05a20aac00e849b011e28240818058801306fc0de80670926003c525806c800b002c03a8013000e015407180e905721a940028001003200fc00482d3000a007c00080410bde01ac4878045120d006600f8043021e0184045809b10760b544538019008201ac03d88ac800f002c03a8013108200dc00d800700021a84352802b15920e0c2ea89350bba183c1fd806f010500ae36081b5005e) (ReplayFast.packedGroup 1 0x86ad0006025401b8bff0c96181423286a6800700dc3538025000612d435484b30a6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19944 : (runProg 6 (evenMask 217) (s19944,get4 s19944 0) p19944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h94 h102 h107 h114 h116 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u50 := (R (R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102) u114 114)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19944 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z6787,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1129,(R u43 Z2413 43),Z3784⟩,⟨⟨(R u71 Z361 71),(R Z7198 u44 44),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 (R u116 Z2698 116) 120),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z7742 u28 28),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R u116 Z1858 116),(R u121 Z2961 121),(R (R Z5752 u38 38) u102 102)⟩,⟨(R u76 Z801 76),(R (R Z2159 u44 44) u58 58),Z3390,Z6370⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6863,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),Z2463,Z3835⟩,⟨⟨(R u65 Z418 65),(R Z7413 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1692 65),(R Z2770 u125 125),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z685,(R Z7787 u44 44),Z685,Z685⟩,(R (R Z1922 u69 69) u102 102),(R Z3120 u128 128),Z5986⟩,⟨(R u65 Z856 65),(R (R (R u43 Z2212 43) u44 44) u59 59),Z3525,Z6450⟩⟩,⟨⟨⟨Z247,Z6894,Z247,Z247⟩,(R u120 Z1224 120),(R Z2505 u128 128),Z3877⟩,⟨⟨Z484,(R Z7530 u28 28),Z484,Z484⟩,(R (R Z1763 u102 102) u114 114),Z2851,(R (R Z5411 u26 26) u90 90)⟩,⟨(R u7 Z719 7),(R u71 Z2013 71),Z3255,Z6078⟩,⟨(R (R Z969 u67 67) u91 91),Z2323,Z3663,(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6996 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2632,(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u76 Z586 76),(R Z7608 u44 44),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1831,(R u120 (R u116 Z2911 116) 120),(R (R Z5713 u38 38) u102 102)⟩,⟨Z774,(R u120 Z2073 120),Z3351,(R Z6218 u44 44)⟩,⟨Z1077,(R u62 Z2360 62),Z3719,Z6670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6814 u44 44),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1139 7),Z2431,Z3792⟩,⟨⟨(R u71 Z365 71),(R Z7252 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1649,Z2719,(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R u93 Z637 93),(R Z7748 u28 28),(R u93 Z637 93),(R u93 Z637 93)⟩,Z1862,(R u126 (R u121 Z2992 121) 126),Z5833⟩,⟨Z811,Z2171,Z3445,(R Z6386 u44 44)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6875,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1175 71),Z2482,Z3859⟩,⟨⟨(R u65 Z428 65),(R Z7440 u44 44),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1700 65),(R u62 Z2781 62),(R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z696,Z7809,Z696,Z696⟩,(R u7 Z1984 7),(R u62 Z3181 62),Z6010⟩,⟨(R (R Z911 u84 84) u90 90),(R u76 Z2283 76),Z3615,Z6490⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z6898,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,(R u121 (R u93 Z1279 93) 121),(R u57 Z2518 57),Z3882⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z7568 u28 28),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R u43 Z1770 43),(R u120 Z2855 120),(R (R Z5601 u38 38) u102 102)⟩,⟨(R u7 Z725 7),(R u71 Z2021 71),(R (R Z3259 u125 125) u128 128),Z6098⟩,⟨(R u20 Z982 20),Z2334,Z3689,(R Z6586 u44 44)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7049 u44 44),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1577 u29 29),(R u116 Z2640 116),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨(R u76 Z590 76),(R Z7647 u28 28),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1846,(R u120 (R u116 Z2923 116) 120),(R (R Z5727 u38 38) u102 102)⟩,⟨(R Z783 u12 12),(R Z2078 u102 102),Z3359,Z6298⟩,⟨Z1095,(R u126 Z2380 126),Z3737,(R Z6690 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6841 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1146 7),Z2443,Z3806⟩,⟨⟨(R u71 Z369 71),Z7275,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1657 u128 128),Z2744,Z5272⟩,⟨⟨Z653,(R Z7754 u28 28),Z653,Z653⟩,Z1871,(R u121 Z3055 121),Z5849⟩,⟨(R u65 Z840 65),Z2180,Z3470,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6886,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z1187 20),Z2489,Z3863⟩,⟨⟨Z440,(R Z7491 u28 28),Z440,Z440⟩,Z1706,(R u126 (R u120 Z2813 120) 126),(R (R Z5378 u26 26) u90 90)⟩,⟨⟨(R Z703 u94 94),(R Z7829 u44 44),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u7 Z1992 7),(R u126 Z3205 126),Z6038⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u76 Z2288 76),Z3633,Z6514⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6924,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2550 121),Z3886⟩,⟨⟨(R u76 Z575 76),(R Z7588 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1814 u67 67),(R u120 Z2860 120),Z5648⟩,⟨(R u71 Z740 71),Z2030,Z3317,Z6142⟩,⟨(R Z1046 u5 5),(R Z2344 u125 125),Z3694,(R Z6614 u44 44)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7072 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1588,(R u116 Z2645 116),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R u76 Z594 76),(R Z7694 u28 28),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u116 Z1850 116),(R (R (R u57 Z2948 57) u58 58) u59 59),(R (R Z5733 u38 38) u102 102)⟩,⟨(R u76 Z790 76),(R u57 (R u43 Z2099 43) 57),Z3376,Z6322⟩,⟨Z1114,(R u126 Z2393 126),Z3762,Z6748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6845 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1161 71),Z2451,Z3824⟩,⟨⟨(R u1 Z389 1),(R Z7322 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1666 1),Z2761,(R (R Z5350 u26 26) u90 90)⟩,⟨⟨Z679,(R Z7762 u28 28),Z679,Z679⟩,Z1914,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z5962⟩,⟨(R u65 Z849 65),Z2187,Z3512,Z6430⟩⟩,⟨⟨⟨Z141,Z6890,Z141,Z141⟩,(R u120 Z1212 120),Z2498,Z3873⟩,⟨⟨(R u76 Z470 76),(R Z7523 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1759 u102 102) u114 114),(R Z2846 u56 56),(R (R Z5395 u26 26) u90 90)⟩,⟨(R u7 Z710 7),(R u7 Z1997 7),Z3231,Z6058⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2316,Z3651,(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6942 u44 44),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1490 93),(R (R (R u50 Z2582 50) u52 52) u58 58),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u76 Z580 76),(R Z7592 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1818,Z2877,(R (R Z5662 u38 38) u102 102)⟩,⟨(R u71 Z748 71),(R (R Z2054 u38 38) u56 56),Z3326,(R Z6194 u28 28)⟩,⟨(R u93 Z1064 93),Z2348,Z3712,(R Z6638 u44 44)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7103 u44 44),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1604 u91 91),(R u116 Z2649 116),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R u76 Z598 76),(R Z7733 u28 28),(R u76 Z598 76),(R u76 Z598 76)⟩,(R u116 Z1854 116),(R u121 Z2953 121),(R (R Z5743 u38 38) u102 102)⟩,⟨(R u76 Z797 76),(R u121 Z2128 121),Z3384,Z6354⟩,⟨(R Z1124 u94 94),Z2404,Z3778,(R Z6769 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6796 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1132 7),Z2417,Z3786⟩,⟨⟨(R u71 Z362 71),(R Z7205 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1637,(R u116 Z2700 116),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u93 Z628 93),(R Z7743 u28 28),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1859,(R u121 Z2962 121),Z5782⟩,⟨(R u76 Z802 76),(R (R Z2162 u44 44) u58 58),Z3415,Z6374⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6865 u44 44),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1171 71),(R (R Z2475 u44 44) u64 64),Z3837⟩,⟨⟨(R u65 Z421 65),Z7418,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1694 65),(R Z2771 u125 125),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z687,(R Z7799 u44 44),Z687,Z687⟩,(R Z1923 u69 69),(R u62 (R u57 Z3125 57) 62),(R Z5990 u28 28)⟩,⟨Z859,Z2280,Z3550,(R Z6454 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6895,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u120 Z1228 120),(R Z2506 u128 128),Z3878⟩,⟨⟨(R Z491 u90 90),(R Z7542 u44 44),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1764 u102 102) u114 114),(R u120 Z2852 120),(R (R Z5587 u38 38) u102 102)⟩,⟨(R u7 Z720 7),(R u71 Z2016 71),Z3256,Z6082⟩,⟨(R u20 Z971 20),Z2325,Z3665,(R (R Z6554 u28 28) u44 44)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z6997 u28 28) u44 44),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1553,(R (R Z2634 u52 52) u59 59),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u76 Z587 76),(R Z7614 u44 44),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z1843 u44 44) u52 52),(R u120 (R u116 Z2916 116) 120),(R (R Z5715 u38 38) u102 102)⟩,⟨(R Z779 u12 12),Z2074,Z3352,Z6238⟩,⟨Z1079,(R u62 Z2364 62),Z3722,(R Z6674 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6829 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),Z2435,Z3801⟩,⟨⟨(R u71 Z366 71),(R (R Z7253 u28 28) u44 44),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1654 u94 94) u128 128),Z2735,(R (R Z5264 u38 38) u102 102)⟩,⟨⟨(R u93 Z641 93),(R Z7749 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u116 Z1863 116),(R u126 (R u121 Z2997 121) 126),Z5834⟩,⟨(R u1 Z814 1),Z2173,Z3446,Z6390⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6880 u44 44),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1177,Z2484,Z3860⟩,⟨⟨(R u65 Z430 65),(R Z7448 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1701 65),(R u62 (R u50 Z2790 50) 62),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z699 u94 94),(R Z7814 u44 44),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u7 Z1986 7),(R u62 Z3191 62),(R Z6014 u44 44)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u76 Z2284 76),Z3616,(R Z6494 u28 28)⟩⟩,⟨⟨⟨Z285,Z6900,Z285,Z285⟩,(R u121 (R u93 Z1280 93) 121),(R u121 Z2544 121),Z3883⟩,⟨⟨(R u76 Z520 76),(R Z7578 u28 28),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u43 Z1773 43),(R u120 Z2856 120),(R (R Z5603 u38 38) u102 102)⟩,⟨(R u71 Z733 71),(R u71 Z2022 71),(R (R Z3260 u125 125) u128 128),Z6114⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z2336,Z3690,Z6602⟩⟩,⟨⟨⟨Z334,(R Z7058 u28 28),Z334,Z334⟩,(R u93 Z1581 93),(R u116 Z2642 116),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u76 Z591 76),(R Z7690 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u116 Z1847 116),(R (R u120 Z2928 120) u128 128),(R (R Z5728 u38 38) u102 102)⟩,⟨(R u76 Z785 76),(R u57 (R u43 Z2086 43) 57),Z3372,Z6306⟩,⟨Z1103,(R u126 Z2384 126),Z3739,Z6713⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6842 u28 28),Z35,Z35⟩,(R u7 Z1148 7),(R Z2448 u107 107),Z3818⟩,⟨⟨(R u71 Z370 71),(R Z7297 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1658 u94 94) u128 128),Z2745,Z5273⟩,⟨⟨Z654,(R Z7758 u28 28),Z654,Z654⟩,(R (R Z1893 u5 5) u38 38),Z3071,Z5852⟩,⟨(R u65 Z843 65),Z2183,Z3471,Z6418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6887,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1193 20),Z2491,Z3864⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z7497 u44 44),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1712,Z2825,(R (R Z5390 u26 26) u90 90)⟩,⟨(R Z704 u94 94),(R u7 Z1993 7),(R u126 Z3207 126),Z6042⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z2289 u107 107),Z3642,(R Z6518 u44 44)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6928 u44 44),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u93 Z1484 93),(R u121 Z2551 121),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u76 Z576 76),(R Z7589 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1815 u67 67) u107 107),Z2865,(R (R Z5655 u38 38) u102 102)⟩,⟨(R u71 Z742 71),Z2035,Z3318,Z6150⟩,⟨(R u93 Z1051 93),(R Z2345 u125 125),Z3696,Z6618⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7074,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1589,(R u116 Z2646 116),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u76 Z595 76),(R Z7708 u44 44),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1851,(R u121 Z2949 121),(R (R Z5734 u38 38) u102 102)⟩,⟨(R u76 Z791 76),(R u121 Z2115 121),Z3378,Z6330⟩,⟨Z1118,(R Z2396 u102 102),Z3763,Z6749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6852 u44 44),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1163 71),(R Z2452 u107 107),Z3825⟩,⟨⟨(R u1 Z392 1),(R Z7354 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1672 1),(R Z2766 u125 125),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z680,(R (R Z7765 u28 28) u44 44),Z680,Z680⟩,(R (R Z1919 u69 69) u102 102),(R u116 Z3105 116),Z5970⟩,⟨(R u65 Z851 65),Z2188,Z3515,(R Z6434 u44 44)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6891 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u120 Z1217 120),(R Z2501 u128 128),Z3874⟩,⟨⟨(R u76 Z477 76),(R Z7524 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1760 u102 102),(R Z2848 u56 56),(R (R Z5398 u26 26) u90 90)⟩,⟨(R u7 Z713 7),(R u71 Z2007 71),(R (R Z3232 u59 59) u64 64),(R Z6062 u28 28)⟩,⟨(R (R Z966 u67 67) u84 84),Z2318,Z3656,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6961 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u76 Z581 76),(R (R Z7593 u28 28) u44 44),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1819,(R u120 (R u116 Z2905 116) 120),Z5670⟩,⟨(R u71 Z749 71),(R Z2055 u56 56),Z3328,Z6202⟩,⟨(R u93 Z1067 93),(R u62 Z2351 62),Z3713,Z6642⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7132 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1606,Z2658,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨Z599,(R Z7734 u28 28),Z599,Z599⟩,Z1855,(R u121 Z2955 121),(R (R Z5745 u38 38) u102 102)⟩,⟨Z798,(R Z2131 u107 107),Z3385,Z6358⟩,⟨(R Z1126 u94 94),(R u43 Z2407 43),Z3780,Z6772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6802 u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1135 7),Z2429,Z3787⟩,⟨⟨(R u71 Z363 71),(R Z7217 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1638,(R u120 (R u116 Z2709 116) 120),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u93 Z631 93),(R (R Z7744 u28 28) u44 44),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u116 Z1860 116),(R u121 Z2963 121),Z5819⟩,⟨(R u76 Z803 76),Z2164,Z3441,Z6378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6866,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1172 71),(R (R Z2477 u44 44) u64 64),Z3854⟩,⟨⟨(R u65 Z424 65),(R Z7419 u44 44),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1695 65),Z2772,(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z689,Z7800,Z689,Z689⟩,Z1977,(R u62 (R u57 Z3129 57) 62),Z5998⟩,⟨Z864,(R u76 Z2281 76),Z3610,Z6462⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6896,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R Z1229 u84 84),(R u57 (R u50 Z2509 50) 57),Z3880⟩,⟨⟨(R u43 Z506 43),(R Z7548 u44 44),(R u43 Z506 43),(R u43 Z506 43)⟩,Z1765,(R u120 Z2853 120),(R (R Z5598 u38 38) u102 102)⟩,⟨(R u7 Z722 7),(R u71 Z2018 71),Z3257,(R Z6086 u44 44)⟩,⟨(R u20 Z973 20),Z2330,Z3668,(R Z6558 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7012 u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u27 Z1558 27),(R (R Z2635 u52 52) u59 59),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u76 Z588 76),(R Z7623 u44 44),(R u76 Z588 76),(R u76 Z588 76)⟩,(R (R Z1844 u44 44) u52 52),(R u120 (R u116 Z2917 116) 120),(R (R Z5716 u38 38) u102 102)⟩,⟨(R Z780 u12 12),(R u120 Z2075 120),Z3353,(R Z6254 u28 28)⟩,⟨Z1082,(R u62 Z2367 62),Z3733,Z6678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6835 u44 44),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1143 7),Z2437,Z3803⟩,⟨⟨(R u71 Z367 71),Z7269,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1655 u94 94) u128 128),Z2740,(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R Z647 u69 69),(R (R Z7750 u28 28) u44 44),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u116 Z1864 116),(R u121 Z3045 121),Z5837⟩,⟨(R u1 Z817 1),Z2175,Z3449,Z6398⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6884,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1182,Z2485,Z3861⟩,⟨⟨(R u65 Z431 65),(R Z7450 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1703 65),(R u126 (R u120 Z2800 120) 126),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z701 u94 94),(R Z7823 u44 44),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u7 Z1987 7),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6018⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u76 Z2286 76),Z3619,Z6502⟩⟩,⟨⟨⟨Z287,(R Z6913 u44 44),Z287,Z287⟩,(R u27 Z1358 27),(R u121 Z2547 121),Z3884⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z7581,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,(R Z1788 u3 3),(R u120 Z2857 120),Z5628⟩,⟨(R u71 Z736 71),(R u71 Z2023 71),(R (R Z3261 u125 125) u128 128),(R Z6130 u28 28)⟩,⟨Z1023,Z2339,Z3691,Z6606⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7060,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u93 Z1582 93),(R u116 Z2643 116),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u76 Z592 76),(R Z7692 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1848,(R u57 Z2942 57),(R (R Z5730 u38 38) u102 102)⟩,⟨Z787,(R u57 Z2089 57),Z3373,(R Z6310 u28 28)⟩,⟨Z1105,(R u126 Z2386 126),Z3756,Z6716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6843 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1149 7),(R Z2449 u107 107),Z3821⟩,⟨⟨Z386,Z7299,Z386,Z386⟩,Z1659,Z2757,(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z657,(R (R Z7759 u28 28) u44 44),Z657,Z657⟩,(R (R Z1894 u5 5) u38 38),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z5871⟩,⟨(R u65 Z845 65),Z2185,Z3472,Z6422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6888,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z1194 20),Z2493,Z3866⟩,⟨⟨(R Z462 u12 12),(R Z7512 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u50 Z1726 50),Z2836,(R (R Z5392 u26 26) u90 90)⟩,⟨Z705,(R u7 Z1995 7),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6046⟩,⟨(R u27 (R u20 Z926 20) 27),Z2295,Z3644,Z6522⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6936 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u93 Z1485 93),(R Z2556 u114 114),(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u76 Z578 76),(R Z7590 u28 28),(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R Z1816 u67 67) u107 107),Z2866,(R (R Z5659 u38 38) u102 102)⟩,⟨(R u71 Z745 71),(R Z2052 u38 38),Z3319,(R Z6154 u44 44)⟩,⟨(R u93 Z1054 93),(R Z2346 u125 125),Z3707,Z6626⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7078 u44 44),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u93 Z1594 93),(R u116 Z2647 116),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R u76 Z596 76),(R Z7714 u44 44),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u116 Z1852 116),(R u121 Z2951 121),(R (R Z5736 u38 38) u102 102)⟩,⟨(R u76 Z795 76),(R u121 Z2117 121),Z3380,(R Z6334 u44 44)⟩,⟨Z1121,Z2401,Z3775,Z6761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6859 u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1165 71),(R Z2453 u107 107),Z3830⟩,⟨⟨(R u1 Z398 1),(R Z7355 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1678 1),(R Z2767 u125 125),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨Z682,(R Z7772 u44 44),Z682,Z682⟩,(R (R Z1920 u69 69) u102 102),(R u116 Z3106 116),Z5974⟩,⟨(R u65 Z853 65),(R u43 Z2207 43),Z3517,Z6438⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6892,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1222,(R Z2503 u128 128),Z3875⟩,⟨⟨(R u76 Z479 76),(R Z7526 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z1761 u102 102) u114 114),(R Z2849 u56 56),(R (R Z5399 u26 26) u90 90)⟩,⟨(R u7 Z714 7),(R u71 Z2010 71),(R (R Z3233 u59 59) u64 64),Z6070⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2320,Z3658,(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6967 u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u50 Z2586 50) u52 52) u58 58),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u76 Z582 76),(R Z7594 u28 28),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1822,(R u120 Z2907 120),(R (R Z5709 u38 38) u102 102)⟩,⟨(R u71 Z751 71),(R u120 Z2062 120),Z3333,Z6206⟩,⟨(R Z1072 u69 69),(R u62 Z2354 62),Z3716,Z6650⟩⟩,⟨⟨⟨(R u7 Z343 7),Z7149,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1614,Z2665,(R (R Z5204 u26 26) u90 90)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z7737 u28 28) u44 44),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u116 Z1856 116),(R u121 Z2956 121),(R (R Z5748 u38 38) u102 102)⟩,⟨Z799,Z2136,Z3386,(R Z6362 u28 28)⟩,⟨(R Z1127 u94 94),(R u43 Z2408 43),Z3782,Z6781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6808 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1137 7),Z2430,Z3789⟩,⟨⟨(R u71 Z364 71),(R Z7244 u44 44),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1640,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u93 Z635 93),(R Z7745 u28 28),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u116 Z1861 116),(R (R u121 Z2964 121) u125 125),Z5821⟩,⟨Z808,Z2167,Z3443,Z6382⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6874 u44 44),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1174 71),Z2481,Z3858⟩,⟨⟨(R u65 Z427 65),(R Z7434 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1698 65),(R u62 (R u50 Z2777 50) 62),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z693,(R Z7808 u44 44),Z693,Z693⟩,(R u7 Z1981 7),(R u62 (R u57 Z3130 57) 62),Z6002⟩,⟨(R u50 (R u20 Z877 20) 50),Z2282,Z3613,Z6474⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6897 u44 44),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1235,(R u57 (R u50 Z2512 50) 57),Z3881⟩,⟨⟨(R u43 (R u27 Z509 27) 43),(R Z7557 u44 44),(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R u43 Z1767 43),(R u120 Z2854 120),(R (R Z5600 u38 38) u102 102)⟩,⟨(R u7 Z723 7),(R u71 Z2019 71),(R (R Z3258 u125 125) u128 128),Z6090⟩,⟨(R u20 Z976 20),Z2332,Z3670,(R Z6566 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7027 u44 44),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u27 Z1560 27),(R (R Z2637 u52 52) u59 59),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u76 Z589 76),(R Z7627 u44 44),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1845,(R u120 Z2920 120),(R (R Z5725 u38 38) u102 102)⟩,⟨Z782,(R u120 Z2076 120),Z3355,Z6294⟩,⟨Z1088,(R u126 Z2377 126),Z3735,Z6686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6840 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),Z2441,Z3805⟩,⟨⟨(R u71 Z368 71),(R Z7274 u44 44),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1656 u94 94) u128 128),Z2741,(R (R Z5267 u38 38) u102 102)⟩,⟨⟨Z652,(R Z7751 u28 28),Z652,Z652⟩,Z1866,(R u121 Z3046 121),Z5848⟩,⟨(R u1 Z823 1),Z2177,Z3469,Z6406⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6885,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1183 20),Z2487,Z3862⟩,⟨⟨Z436,(R Z7479 u44 44),Z436,Z436⟩,(R u65 Z1704 65),(R u126 Z2807 126),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R Z702 u94 94),Z7824,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u7 Z1990 7),(R u126 Z3204 126),Z6030⟩,⟨(R (R Z915 u90 90) u114 114),(R u76 Z2287 76),Z3620,Z6506⟩⟩,⟨⟨⟨Z290,(R Z6922 u28 28),Z290,Z290⟩,(R u76 Z1439 76),(R u121 Z2548 121),Z3885⟩,⟨⟨(R u76 Z573 76),(R Z7584 u44 44),(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R Z1813 u67 67) u107 107),(R u120 Z2859 120),Z5634⟩,⟨(R u71 Z739 71),Z2024,(R Z3263 u125 125),Z6138⟩,⟨(R (R Z1044 u5 5) u29 29),(R Z2342 u125 125),Z3692,Z6610⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7064 u44 44),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u93 Z1583 93),(R u116 Z2644 116),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u76 Z593 76),(R (R Z7693 u28 28) u44 44),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1849,(R u57 Z2945 57),(R (R Z5731 u38 38) u102 102)⟩,⟨Z788,(R u57 (R u43 Z2095 43) 57),Z3375,Z6318⟩,⟨Z1108,(R u126 Z2390 126),Z3760,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6844 u28 28) u44 44),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1158 71),(R Z2450 u107 107),Z3823⟩,⟨⟨Z387,(R Z7303 u44 44),Z387,Z387⟩,(R u1 Z1663 1),Z2758,(R (R Z5347 u26 26) u90 90)⟩,⟨⟨Z663,(R Z7760 u28 28),Z663,Z663⟩,(R Z1897 u5 5),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z5939 u44 44)⟩,⟨(R u65 Z847 65),Z2186,Z3475,Z6426⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6889,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1206 u56 56),Z2495,Z3868⟩,⟨⟨(R u76 Z467 76),(R Z7518 u44 44),(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1734 u38 38),Z2838,(R (R Z5393 u26 26) u90 90)⟩,⟨(R u7 Z707 7),(R u7 Z1996 7),Z3211,Z6054⟩,⟨Z956,Z2310,Z3645,Z6530⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6938,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u93 Z1487 93),(R (R (R u50 Z2581 50) u52 52) u58 58),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R u76 Z579 76),(R Z7591 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,(R (R Z1817 u67 67) u107 107),Z2868,(R (R Z5661 u38 38) u102 102)⟩,⟨(R u71 Z746 71),(R (R Z2053 u38 38) u56 56),Z3321,Z6178⟩,⟨(R u93 Z1058 93),(R Z2347 u125 125),Z3708,Z6634⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7097 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1595 93),(R u116 Z2648 116),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R u76 Z597 76),(R Z7723 u44 44),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1853,(R u121 Z2952 121),(R (R Z5737 u38 38) u102 102)⟩,⟨(R u76 Z796 76),(R u121 Z2126 121),Z3382,Z6350⟩,⟨(R Z1123 u94 94),(R u43 Z2402 43),Z3776,Z6764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6860,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1167 71),Z2454,Z3833⟩,⟨⟨(R u65 Z415 65),(R Z7357 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1689 65),(R Z2769 u125 125),(R (R Z5362 u26 26) u90 90)⟩,⟨⟨Z683,(R Z7778 u44 44),Z683,Z683⟩,(R (R Z1921 u69 69) u102 102),(R u116 Z3117 116),Z5978⟩,⟨(R u65 Z854 65),(R (R (R u43 Z2210 43) u44 44) u59 59),Z3519,Z6446⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6893,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u120 Z1223 120),(R Z2504 u128 128),Z3876⟩,⟨⟨(R u76 Z481 76),(R (R Z7527 u28 28) u44 44),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1762 u114 114),(R Z2850 u56 56),(R (R Z5401 u26 26) u90 90)⟩,⟨(R u7 Z716 7),(R u71 Z2012 71),(R (R Z3234 u59 59) u64 64),Z6074⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2322,Z3661,(R Z6546 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6988 u44 44),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2613,Z4979⟩,⟨⟨(R u76 Z585 76),(R Z7596 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1825,(R u120 (R u116 Z2910 116) 120),(R (R Z5710 u38 38) u102 102)⟩,⟨Z758,(R u120 Z2064 120),Z3341,Z6214⟩,⟨Z1076,(R u62 Z2358 62),Z3718,Z6654⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7163 u44 44),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 (R u116 Z2697 116) 120),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R Z621 u5 5),(R Z7741 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1857,(R u121 Z2957 121),(R (R Z5749 u38 38) u102 102)⟩,⟨Z800,(R (R Z2157 u44 44) u58 58),Z3388,Z6366⟩,⟨(R Z1128 u94 94),Z2411,Z3783,Z6786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19944 ok19944)
