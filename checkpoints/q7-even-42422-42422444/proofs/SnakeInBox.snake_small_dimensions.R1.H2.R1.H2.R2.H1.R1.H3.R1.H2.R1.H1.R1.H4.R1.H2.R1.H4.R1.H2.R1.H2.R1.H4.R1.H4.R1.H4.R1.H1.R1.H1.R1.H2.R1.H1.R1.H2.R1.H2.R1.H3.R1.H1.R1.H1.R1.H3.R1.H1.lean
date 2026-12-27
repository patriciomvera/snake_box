import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s36740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 675621313871790100) (lf 57349)) (node (lf 11476983971) (lf 954868679756480536) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 1035933474257109050) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194667) (lf 1130514567479771162) (lf 7584194667) (lf 7584194667))) (node (node (lf 24740957888517) (lf 864785690750451719) (lf 909809594007109654) (lf 24740957888517)) (node (lf 3288719403) (lf 900805692213379100) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8265096213702441074752) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 138004280164422) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1026926277217255488) (lf 127557308121124) (lf 14161240211)) (node (lf 16711622839) (lf 819749697295401004) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 119854284357708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 765699900402040840) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 1117018060974129252) (lf 936857586492899398) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 981884780365168694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 137998641561608) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 130857453862920) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597573) (lf 3441021) (lf 765693306419363860) (lf 1597573)) (node (lf 127005338427555) (lf 116553870311448) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465227) (lf 126450682921018) (lf 5436465227) (lf 5436465227)) (node (lf 7584211047) (lf 1130534359092019232) (lf 7584211047) (lf 7584211047))) (node (node (lf 647215) (lf 100064618446902) (lf 7231871359099246788634) (lf 647215)) (node (lf 1071953480082866342) (lf 8486367050803601473564) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 117112149942421) (lf 9150593972437638709312) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 675616911396012040) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 109960223342664) (lf 909828290939273254) (lf 1237015)) (node (lf 11658630518499585654812) (lf 7822284272944942678060) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14832853149) (lf 8412697198885266473044) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 5905874952) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 819740897712504856) (lf 1044949475913236548) (lf 990878240020267148)) (node (lf 12027628456416746422278) (lf 9150449851752004452406) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129757741859012) (lf 138004682096648) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342673) (lf 8781316788803793485836) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 3892510727) (lf 6493974572352735019030) (lf 1409392645)) (node (lf 1400875) (lf 1035951066443415576) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1117012562409111610) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 1130517866820010022) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7600842271574581133446) (lf 100064887177270) (lf 1044926383752790048) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 85769021128732) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254024700054) (lf 109958679593032) (lf 135254024700054) (lf 135254024700054)) (node (lf 17249018081) (lf 101165002031112) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346057) (lf 1008922871206674439) (lf 1044957170481479718) (lf 48929945346057)) (node (lf 141300197695665) (lf 1008900880974053420) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 1008926170412744794) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 882798990016725000) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 900814488306286616) (lf 127557308186704) (lf 10671579287)) (node (lf 48933703852103) (lf 8043735279319965663286) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 1130488178797658132) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162463) (lf 720652908609404940) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1630343) (lf 819740903148535836) (lf 8191102048734865047574) (lf 1630343)) (node (lf 59926672416811) (lf 8486276978811053899804) (lf 59926672416811) (lf 59926672416811)) (node (lf 101553901283135817486237712) (lf 900825483691229248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 936845487368699952) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 125353654517818) (lf 101166478606372) (lf 14027071633)) (node (lf 1507476) (lf 1008892085954936860) (lf 1507476) (lf 1507476)) (node (lf 1794139) (lf 1035937872572366920) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 909809593067159560) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957988797898440714) (lf 1117012562409111559) (lf 882802289893998640) (lf 85232590957988797898440714)) (node (lf 15235326147) (lf 8412724198492798189612) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 125351842627684) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195197) (lf 909834881834975240) (lf 3195197) (lf 3195197))) (node (node (lf 106113677893777) (lf 100062672109592) (lf 106113677893777) (lf 106113677893777)) (node (lf 50033081294923) (lf 1008906379606097974) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425608) (lf 138001058545686) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359079) (lf 792710506137124876) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548869) (lf 3375481) (lf 6125012668180596998164) (lf 548869)) (node (lf 15235113123) (lf 1035933474257109016) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 109956263641146) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 138004279803930) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667399) (lf 720660605190799386) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1008892084880883740) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 954868681635692608) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 105562176880704) (lf 130857453862948) (lf 46731190542357)) (node (lf 4094124075) (lf 900814488306401324) (lf 4094124075) (lf 4094124075)) (node (lf 6510321755) (lf 123152416637004) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 936836688792256520) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280084) (lf 126452897808486) (lf 127556906319946) (lf 85837127663781805736280084)) (node (lf 125908377215173) (lf 100062672142390) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 16844619784) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 666609713080860684) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 3359103) (lf 7674737328758622568468) (lf 1597575)) (node (lf 1035923583015338118) (lf 7516815384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 981901273039798330) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 16845832228) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302673) (lf 981884783385329718) (lf 999900282681540634) (lf 1302673)) (node (lf 62126769446959) (lf 900805692481929244) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112082825364) (lf 9150611986836148224064) (lf 117112082825364) (lf 117112082825364)) (node (lf 1711431637323710524) (lf 747674506507681800) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10256524826167014998022) (lf 116557561364556) (lf 127555698212902) (lf 10256524826167014998022)) (node (lf 532535) (lf 8486367059599694495788) (lf 532535) (lf 532535)) (node (lf 1008927827197329564) (lf 9150566961834990714964) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178785) (lf 765703198936973320) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 85767007469592) (lf 1071964470836396100) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 8265042165009354391606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 1130491476795719692) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 6493929530858903093260) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 109960491499544) (lf 8191075027137100775446) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 125351439925272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 123152819290170) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 105557411708939) (lf 127555698163744) (lf 3288473613)) (node (lf 3959873587) (lf 8265096193911231774748) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 8412670170690432434248) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 81369766199304) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233353) (lf 1026937272333533268) (lf 1044931881982099498) (lf 48930482233353)) (node (lf 140750441873568) (lf 94565516804140) (lf 140750441873568) (lf 140750441873568)) (node (lf 53332690051153) (lf 1026940569324912730) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309867) (lf 891809487940616200) (lf 3309867) (lf 3309867))) (node (node (lf 53328528793625) (lf 1026915279751708696) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120437257) (lf 954863183674900534) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 1130500273425743892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 7453205258689818394636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 900805696441352220) (lf 765694405930991638) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 819740897981153308) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 900825485704495168) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 138004279984176) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 7114014731) (lf 891809487940616228) (lf 1812111379)) (node (lf 101717107957927) (lf 1035913683316555804) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1117002666804641864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 127553415331848) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 1026943867054456839) (lf 1044943977012838448) (lf 711654513434574986)) (node (lf 14161633475) (lf 1026915280154820652) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 1117019159479058534) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309887) (lf 1071964470836232200) (lf 3309887) (lf 3309887))) (node (node (lf 864779649745649808) (lf 109955995090968) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979639883) (lf 9150611981338590085174) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093896) (lf 137998776336406) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359083) (lf 909828289194442764) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 720657306655916052) (lf 286739)) (node (lf 6778298373) (lf 109956263641112) (lf 6778298373) (lf 6778298373)) (node (lf 51132458639373) (lf 1026930672914726970) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 1130496975696117792) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 94567328989228) (lf 7305631313796454940698) (lf 774698310208405636)) (node (lf 7449468967) (lf 85769423634460) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8486484164185122619456) (lf 1744981) (lf 1744981)) (node (lf 206716307144792) (lf 138004280246352) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10537312403) (lf 1116998270033264704) (lf 828759099599880230) (lf 10537312403)) (node (lf 3959775259) (lf 1008900880973905964) (lf 3959775259) (lf 3959775259)) (node (lf 6510321749) (lf 125351439925324) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 91262015537160) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397525) (lf 1117019159478976523) (lf 15570763864) (lf 88521223397525)) (node (lf 1026937276696404162) (lf 864791189114060854) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13134604257418382426148) (lf 16845832200) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375437) (lf 828743704692031500) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 3473791) (lf 8781559987581718446100) (lf 1335443)) (node (lf 3288653861) (lf 1026937269984591896) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 116555346772026) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 138003608223780) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 792721498568949792) (lf 1433739)) (node (lf 4362477585) (lf 8412616103305648078876) (lf 4362477585) (lf 4362477585)) (node (lf 14967005335) (lf 105560633327680) (lf 14967005335) (lf 14967005335)) (node (lf 2105581) (lf 891789696731021320) (lf 2105581) (lf 2105581))) (node (node (lf 12282159251) (lf 125353386082380) (lf 7674737338654227218470) (lf 12282159251)) (node (lf 450607) (lf 900814488574951468) (lf 450607) (lf 450607)) (node (lf 6510338127) (lf 1008922872280514644) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 891803990382395400) (lf 3309861) (lf 3309861))) (node (node (lf 253979) (lf 1026906483658555416) (lf 1044949476047454278) (lf 253979)) (node (lf 15503794375) (lf 9150485880549023481910) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777123) (lf 792710508083281932) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277145) (lf 7674521151578461880332) (lf 3277145) (lf 3277145)))) (node (node (node (lf 107762072780933) (lf 116557561364504) (lf 792716001010810902) (lf 107762072780933)) (node (lf 783720904639398026) (lf 774704901707366428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 125351842578490) (lf 53331750395977) (lf 53331750395977)) (node (lf 13651122103079349665842) (lf 1130514568553513002) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957257) (lf 9328754746) (lf 1071984265401319456) (lf 5435957257)) (node (lf 1466531) (lf 954848890426392604) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 9150539933640156676168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 720658405899026440) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 116557561593940) (lf 127555698245674) (lf 1269787)) (node (lf 4765294659) (lf 8486457131592242069548) (lf 4765294659) (lf 4765294659)) (node (lf 53332555735073) (lf 119854284488794) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522861) (lf 127555160375304) (lf 3522861) (lf 3522861))) (node (node (lf 53328528744465) (lf 100059450884120) (lf 53328528744465) (lf 53328528744465)) (node (lf 128106595147973) (lf 8412697182392592056374) (lf 128106595147973) (lf 128106595147973)) (node (lf 8781695141208057757862) (lf 1130525562193559572) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490145) (lf 76971719819276) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 1035913683047514123) (lf 101165136805910) (lf 352267)) (node (lf 130304007577771) (lf 7822239228152575868956) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912791167120) (lf 981890277923455040) (lf 114912791167120) (lf 114912791167120)) (node (lf 991351) (lf 138004682702958) (lf 991351) (lf 991351))) (node (node (lf 10134659219) (lf 136348502523962) (lf 111063023042596) (lf 10134659219)) (node (lf 135802102669463) (lf 7084369473998944649260) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955624935450) (lf 1035944469373550668) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293453) (lf 747682203089190920) (lf 3293453) (lf 3293453))) (node (node (lf 981871590588432522) (lf 123154362876000) (lf 127555160703024) (lf 981871590588432522)) (node (lf 55531042021443) (lf 1035922479812231212) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 16845283364) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 111056580591624) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079184) (lf 123151745237016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291233317385855918090) (lf 1116992771199942710) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 137999044345882) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506539) (lf 5682272796012252938260) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 7674566191972782178324) (lf 1106053)) (node (lf 6912598055) (lf 1026930672914726936) (lf 6912598055) (lf 6912598055)) (node (lf 100344827939109294114947084) (lf 116553870311482) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929895) (lf 1130514567882424352) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 100059450884107) (lf 792718200034066458) (lf 385041)) (node (lf 16040468655) (lf 7822284264148849655836) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 8412724209487914467392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477928) (lf 138004280361054) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 117108525670533) (lf 1008916276754251848) (lf 1044931881713664038) (lf 117108525670533)) (node (lf 4094124061) (lf 94565516656684) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 7517061196) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 107756703219720) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 136348770959466) (lf 1044943978355015748) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 8412580088802280210486) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132933) (lf 138002668584968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490125) (lf 7674512144379207122956) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 109960223064075) (lf 5903651740395191353366) (lf 872488965)) (node (lf 162730942447652) (lf 1117009263874179096) (lf 162730942447652) (lf 162730942447652)) (node (lf 14966989007) (lf 1026940568519524410) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 138001058676774) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 100064618692662) (lf 6494001599448057430048) (lf 1695879)) (node (lf 106114751783085) (lf 981870486714155036) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577519767) (lf 981894675969966152) (lf 16577519767) (lf 16577519767)) (node (lf 974959) (lf 720657306387382280) (lf 974959) (lf 974959))) (node (node (lf 13745439023113) (lf 9329049676) (lf 936839987864404006) (lf 13745439023113)) (node (lf 4362575921) (lf 900814490990870572) (lf 4362575921) (lf 4362575921)) (node (lf 15101321435) (lf 9150611997831264501844) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 127554489204744) (lf 3309863) (lf 3309863))) (node (node (lf 778271) (lf 1116978477548142616) (lf 936859779073704010) (lf 778271)) (node (lf 1646665) (lf 1026920777310109750) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1130517865075179532) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 6493947545257412608012) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 126452897726488) (lf 6494001593950499291158) (lf 319495)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1117019159478976570) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 138004279935018) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 119856096297018) (lf 936839987327189028) (lf 10805715085)) (node (lf 12416606357) (lf 9150566931048665137180) (lf 12416606357) (lf 12416606357)) (node (lf 66526426767385) (lf 9150593976835685220424) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 792716001010696200) (lf 3449251) (lf 3449251))) (node (node (lf 50031738707987) (lf 1035947770123173978) (lf 101166881636400) (lf 50031738707987)) (node (lf 5570617411) (lf 8486484153190006341676) (lf 5570617411) (lf 5570617411)) (node (lf 12986944727638820388896) (lf 9150612004428334268512) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 114361557975048) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919787536) (lf 954863182198259736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127556839325892) (lf 9150566945342316298294) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835916005) (lf 137998775910422) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424613) (lf 7453250294686092181516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1400971) (lf 1116978478823964700) (lf 882787996242837526) (lf 1400971)) (node (lf 1062946280693907596) (lf 819740901202378780) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 105560230428736) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 1130534361507938372) (lf 974903) (lf 974903))) (node (node (lf 10403111059) (lf 954868683447631936) (lf 909835981346619428) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8043600165833586163756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1008926169741606988) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 891797393312530440) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477275) (lf 1117015860944044043) (lf 909834889216999492) (lf 33537319477275)) (node (lf 55531042086981) (lf 864791188308705334) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 138002668888144) (lf 6778806307) (lf 6778806307)) (node (lf 3227973) (lf 122052099637256) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 7516667928) (lf 2885984291) (lf 2885984291)) (node (lf 119860593516682) (lf 954868679756480570) (lf 119860593516682) (lf 119860593516682)) (node (lf 13355938164705535279146) (lf 1130500273828397082) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408241) (lf 6272568606372032331796) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90117) (lf 3359091) (lf 8191029990041315360788) (lf 90117)) (node (lf 12013854883) (lf 981890277923356696) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 105560230330426) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 1130517866014703642) (lf 7315742821) (lf 7315742821))) (node (node (lf 42334217805837) (lf 864785690750451723) (lf 936831191771381782) (lf 42334217805837)) (node (lf 3288719399) (lf 85767007715356) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8412670166292385923136) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 1130534361642156102) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 15569977380) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 819749697698054188) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224362949183415074970) (lf 1117012562409111628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 792721498568917000) (lf 3195157) (lf 3195157))) (node (node (lf 33537050976269) (lf 1117018059967332363) (lf 108863999901766) (lf 33537050976269)) (node (lf 117111478853827) (lf 1008906378532044854) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 137998775795720) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 5534689831825006821388) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138823) (lf 3473789) (lf 101165002588180) (lf 1138823)) (node (lf 127005875298467) (lf 119852807847960) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 7114162234) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 137999849668644) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81605370723245044590002182) (lf 100064886882358) (lf 7453232287984164061210) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 864776897476165660) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 8486529200181396406336) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 693631310173929480) (lf 893021) (lf 893021))) (node (node (lf 30238247673875) (lf 109960223391816) (lf 936849888703545382) (lf 30238247673875)) (node (lf 4362559543) (lf 8043645201829859950636) (lf 4362559543) (lf 4362559543)) (node (lf 15101305045) (lf 8486484175180238897236) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 122052099211272) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489035404) (lf 85765799510040) (lf 8781587035567761784900) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 900819986133090358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757943210180) (lf 1130484879725854732) (lf 129757943210180) (lf 129757943210180)) (node (lf 3375445) (lf 5682272791614206427148) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 9060171800) (lf 828750302432985110) (lf 2483134469)) (node (lf 58827026571307) (lf 123152416636952) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 1026943867054456890) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792527724592) (lf 137999850078246) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1187857) (lf 1116992772206690358) (lf 6494019613846566944800) (lf 1187857)) (node (lf 105564995960976) (lf 85769423781916) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254830006422) (lf 1117002666804346952) (lf 135254830006422) (lf 135254830006422)) (node (lf 17249018049) (lf 882786895388639240) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619751945) (lf 1008922873824018516) (lf 1071984265803972646) (lf 18143619751945)) (node (lf 141300197695649) (lf 1026915279751970860) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070879) (lf 1008926170815397978) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 93464394285064) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 94563100622872) (lf 1071984268622544976) (lf 14966579355)) (node (lf 44535120453641) (lf 8265096208204882935862) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 1130491477332590612) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 6125039685380314759180) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1677860873) (lf 819740903416971292) (lf 6494019608349008805910) (lf 1677860873)) (node (lf 24741897609229) (lf 774704904928591900) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 7822320312737077985344) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 1130517867491098672) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 126450682773515) (lf 93464394285092) (lf 14027202705)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 1035937872975020104) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 936831191234035720) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 1117012563415990362) (lf 7674737344151785357360) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 1117018059967381604) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309885) (lf 936856480001851400) (lf 3309885) (lf 3309885))) (node (node (lf 123705863938193) (lf 100063074762776) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829174317131) (lf 9150593966940080570422) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093924) (lf 1130512368188047382) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408231) (lf 1044931879968833548) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 6272586620770541846548) (lf 155659)) (node (lf 1017911383730471075) (lf 105560230330392) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 51132727140421) (lf 954873077803057210) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 1130534358689366042) (lf 7584194637) (lf 7584194637))) (node (node (lf 95118293049477) (lf 1035922479140667403) (lf 6125039693076896153626) (lf 95118293049477)) (node (lf 385067) (lf 1026906483658801180) (lf 385067) (lf 385067)) (node (lf 1728659) (lf 9150539929242110165056) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 138004280197194) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46730922074117) (lf 105560632983563) (lf 6494019617145101828134) (lf 46730922074117)) (node (lf 4094124059) (lf 94563100737580) (lf 4094124059) (lf 4094124059)) (node (lf 6241869909) (lf 123152819290188) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 87966836064264) (lf 3227927) (lf 3227927))) (node (node (lf 85837127663781805736280076) (lf 126451354222603) (lf 114361558040656) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 100063074795574) (lf 117111478853765) (lf 117111478853765)) (node (lf 1035953273856082082) (lf 137999849668616) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 6124985642184786214924) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 3383707) (lf 891794095985967124) (lf 1204363)) (node (lf 1035927981061849222) (lf 136347495530520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 1008922871206674490) (lf 6375989323) (lf 6375989323)) (node (lf 7449927759) (lf 138001997414436) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433745) (lf 981884783653765174) (lf 127553684307994) (lf 1433745)) (node (lf 4362477613) (lf 7822320292945868685340) (lf 4362477613) (lf 4362477613)) (node (lf 990909030104334484) (lf 1035933474525855808) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105595) (lf 765688905285599240) (lf 2105595) (lf 2105595))) (node (node (lf 10256632912558071889926) (lf 119856096297036) (lf 1071957877524906022) (lf 10256632912558071889926)) (node (lf 483383) (lf 864785693569187884) (lf 483383) (lf 483383)) (node (lf 1826911) (lf 8412724220483030745172) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 792724797103849480) (lf 3211553) (lf 3211553))) (node (node (lf 270367) (lf 954848888546885656) (lf 1071984267817238596) (lf 270367)) (node (lf 13490512067) (lf 8412616117599299239990) (lf 13490512067) (lf 13490512067)) (node (lf 65427854647335) (lf 137998104821772) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539285) (lf 828744804203675660) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 9060319256) (lf 1044923084546768918) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 125351842578456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 1117015860944044090) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1130500274902138922) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 105562444922938) (lf 7453367399271520305184) (lf 5435957261)) (node (lf 3959840803) (lf 8412670146501176623132) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332377) (lf 8486457146985404858440) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 999880487445102600) (lf 3227907) (lf 3227907))) (node (node (lf 10330573015638421454868) (lf 1035944471588290644) (lf 882806693443436586) (lf 10330573015638421454868)) (node (lf 140750441808032) (lf 1116987273641558060) (lf 140750441808032) (lf 140750441808032)) (node (lf 53332690018385) (lf 9150612001129799385178) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 909823886718533640) (lf 3375405) (lf 3375405))) (node (node (lf 35736342732825) (lf 94565113888792) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166948361) (lf 954863184077553718) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 138001058529300) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 7674566187574735667212) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 85771235721244) (lf 7674638250666331865110) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 7084369465202851627036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085524113) (lf 900825486107148352) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 1130534360165761072) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 9329000506) (lf 909823886718533668) (lf 1812127763)) (node (lf 101717107957911) (lf 85769424027676) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 981901273039798348) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 1071939182068416520) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 1026943869403299936) (lf 8781541988576371720240) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1026915280557473836) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 136347495825514) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 936857579513495560) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821505680) (lf 5100748824) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979607107) (lf 1035927976967716918) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080077512) (lf 1130525562327777302) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391851) (lf 936849886958714892) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 6125039689778361270292) (lf 548883)) (node (lf 10773348923200854310916) (lf 954873077803057176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947140) (lf 109958276907066) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 1130500274231050272) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907479523466) (lf 94567329038380) (lf 7674566195271317061658) (lf 774704907479523466)) (node (lf 909359) (lf 1116978477548388380) (lf 909359) (lf 909359)) (node (lf 51132995625029) (lf 981890278997311552) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956299961) (lf 1130534362313244752) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117108525670547) (lf 109960223096904) (lf 7305703377987562766374) (lf 117108525670547)) (node (lf 11584825526706189451290) (lf 1026915279751823404) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321741) (lf 125351842578508) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 93461307228168) (lf 3424537) (lf 3424537))) (node (node (lf 88521223397517) (lf 9329049706) (lf 130857454469230) (lf 88521223397517)) (node (lf 954873085387358340) (lf 7822284278442500816950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13134604257418382180388) (lf 138001863180296) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391821) (lf 7231790286609372577804) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 3506559) (lf 936830092259754004) (lf 1597587)) (node (lf 2617548809) (lf 1035944469373550616) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 116555749425210) (lf 7449862223) (lf 7449862223)) (node (lf 16040706222) (lf 138004682096676) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695883) (lf 1026920779927552054) (lf 891800691847495712) (lf 1695883)) (node (lf 7583834161) (lf 900805694495195164) (lf 7583834161) (lf 7583834161)) (node (lf 14161600663) (lf 1116998268758081600) (lf 14161600663) (lf 14161600663)) (node (lf 2105565) (lf 76971719622664) (lf 2105565) (lf 2105565))) (node (node (lf 12282224791) (lf 126450682920971) (lf 891803991590617126) (lf 12282224791)) (node (lf 450591) (lf 7822320301741961707564) (lf 450591) (lf 450591)) (node (lf 6376087631) (lf 9150593983432754987092) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 936839987327189000) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 1035913683047514136) (lf 127556637098054) (lf 6375596059)) (node (lf 15503777987) (lf 954863182198439990) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643271) (lf 1130500272888872972) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342681) (lf 693631310845132812) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1105927) (lf 119856096296984) (lf 101165136379926) (lf 1105927)) (node (lf 95669055742090) (lf 7084324429206577840156) (lf 95669055742090) (lf 95669055742090)) (node (lf 62127843418185) (lf 1117018059967332410) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 1130517867088445482) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 116557292929082) (lf 765703198936973348) (lf 3288604689)) (node (lf 1466515) (lf 9150539909450900865052) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 981894677043822664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 82465788182536) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 1117009264881107028) (lf 7674728333653995716650) (lf 50029725442067)) (node (lf 5033730115) (lf 954857686116761644) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 1117012562409242714) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 1071953475719790600) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 864791188308672536) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035271) (lf 8486484158687564480566) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 1130534358286712852) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 127552744357900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 85771235967004) (lf 999900282413105174) (lf 614411)) (node (lf 130304007577741) (lf 8043600157037493141532) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751184) (lf 1008911876090331200) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147495) (lf 1130512371275055172) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 136347495383051) (lf 12348751908) (lf 10403094675)) (node (lf 828762948696850582) (lf 7379517379178834346028) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765561280206010400794) (lf 116555346772044) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326221) (lf 765696601867108360) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 123154631311456) (lf 1071953475720118320) (lf 1286173)) (node (lf 46734412161093) (lf 94565517049900) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 138000521404464) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 114355115524104) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 125351036928024) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 1116992771199991862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 1130494776270176282) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539307) (lf 5903633724897170210836) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 720657310145576980) (lf 1138821)) (node (lf 6912663591) (lf 109958276907032) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939107644646129676) (lf 119852807847994) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211051) (lf 1130517866417356832) (lf 7584211051) (lf 7584211051))) (node (node (lf 647185) (lf 100064886734902) (lf 891797393312612378) (lf 647185)) (node (lf 11745452199) (lf 8043645193033766928412) (lf 11745452199) (lf 11745452199)) (node (lf 102762974708232082422267924) (lf 8486511185782886891584) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153058410315186360) (lf 1130534363252768862) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295474325) (lf 1008916274136809483) (lf 8781442903887011250214) (lf 14295474325)) (node (lf 4362575917) (lf 1116987273641410604) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 136347495776332) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 108856349065224) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 136348502524016) (lf 7674755369545411149892) (lf 720662262378037388)) (node (lf 1026937276696404100) (lf 8486367065097252634678) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1062977070778040516) (lf 16845045768) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178833) (lf 666609716570521612) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 94567328481304) (lf 693636808403271702) (lf 1409359877)) (node (lf 162730271342600) (lf 1008926169741606936) (lf 162730271342600) (lf 162730271342600)) (node (lf 16040730831) (lf 1035947767908483130) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662171728) (lf 1130511269750145062) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1433759) (lf 100062672109579) (lf 828753601639006240) (lf 1433759)) (node (lf 106114751766673) (lf 1008892084881031196) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830104774) (lf 1026930672914759752) (lf 135254830104774) (lf 135254830104774)) (node (lf 974943) (lf 81366276538376) (lf 974943) (lf 974943))) (node (node (lf 48929945346069) (lf 136348502523980) (lf 1044949473899970598) (lf 48929945346069)) (node (lf 4362477601) (lf 9150485875051465343020) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195727) (lf 1035944469642133588) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408169) (lf 1071947978161569800) (lf 3408169) (lf 3408169))) (node (node (lf 10805829787) (lf 819749693805658136) (lf 1071967769371279434) (lf 10805829787)) (node (lf 44535120453701) (lf 100062672289846) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 1130525561656688652) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 7305604284502109274124) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 126450682494987) (lf 828753600967917590) (lf 581639)) (node (lf 26941055131685) (lf 8043555121041219354652) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 7517061178) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 123154631229498) (lf 91265370996772) (lf 11879456909)) (node (lf 1507506) (lf 8412724189696705167388) (lf 1507506) (lf 1507506)) (node (lf 12691792317210304249880) (lf 1026930673317609544) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3482023) (lf 101165136265224) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1035947767908483083) (lf 127555698294832) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 981879283881033772) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 123152819372128) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 12348751880) (lf 3391803) (lf 3391803))) (node (node (lf 106113677910173) (lf 981884780365135896) (lf 106113677910173) (lf 106113677910173)) (node (lf 127557309112518) (lf 8412724203990356328502) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608659657) (lf 1130494776001740822) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457381) (lf 765688908372852748) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1663115) (lf 819749699241558060) (lf 7674737329858134196246) (lf 1663115)) (node (lf 129753983303820) (lf 819740901605031964) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107603027) (lf 105560633081920) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1130514570432561222) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 981890281211904064) (lf 936857579513495588) (lf 12013723795)) (node (lf 1107986675685179542) (lf 8264961094718503436332) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245001371) (lf 1026940568519524428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 84668301131784) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 1035953265466703883) (lf 936856486981271620) (lf 15944730714125)) (node (lf 55531042021381) (lf 900819985864540214) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 138003608412254) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 15569977352) (lf 3342661) (lf 3342661))) (node (node (lf 2886000675) (lf 136347495383064) (lf 2886000675) (lf 2886000675)) (node (lf 119860392116362) (lf 981890277923356730) (lf 119860392116362) (lf 119860392116362)) (node (lf 13355929156955920744490) (lf 138001058578458) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441009) (lf 828744804740546580) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 8781325800401094754324) (lf 155653)) (node (lf 15235080355) (lf 1008911876090232856) (lf 15235080355) (lf 15235080355)) (node (lf 51132458688581) (lf 105560632983610) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742797) (lf 137999044771866) (lf 7315742797) (lf 7315742797))) (node (node (lf 80999653353768227677749252) (lf 864785695783780396) (lf 127553415872534) (lf 80999653353768227677749252)) (node (lf 401455) (lf 954848888547131420) (lf 401455) (lf 401455)) (node (lf 14295916691) (lf 8486457142587358347328) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130517869235929162) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1035933474257109003) (lf 130849266401316) (lf 1220629)) (node (lf 16711688377) (lf 9150404810258172526636) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956382669815962) (lf 1026943867054456908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 101165807435784) (lf 3227925) (lf 3227925))) (node (node (lf 51129237020685) (lf 126450951569419) (lf 127556637884486) (lf 51129237020685)) (node (lf 125907571876035) (lf 1026920777309962294) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 137999044263944) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 5682263784414951669772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 3506557) (lf 7305793440084505690132) (lf 1204359)) (node (lf 127005875364007) (lf 123151745384472) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 7516815418) (lf 6376005711) (lf 6376005711)) (node (lf 7584211023) (lf 138000118136868) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187979) (lf 954863185621057590) (lf 6494019610548032061466) (lf 1187979)) (node (lf 4362477615) (lf 864776897878818844) (lf 4362477615) (lf 4362477615)) (node (lf 120960574963908) (lf 1026926275271098432) (lf 120960574963908) (lf 120960574963908)) (node (lf 892989) (lf 720652908340805640) (lf 892989) (lf 892989))) (node (node (lf 30238650343447) (lf 1117002667811340360) (lf 101166210547750) (lf 30238650343447)) (node (lf 532539) (lf 8265006130714777223212) (lf 532539) (lf 532539)) (node (lf 15101304989) (lf 981901274113589332) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 15569551368) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 864776894657298456) (lf 999906875724726340) (lf 1302559)) (node (lf 12027736542807803314182) (lf 7822320307239519846454) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 675616912335618060) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 9328607256) (lf 7674566193072293806102) (lf 4630618117)) (node (lf 58827831877675) (lf 123152819290136) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1035951066443415610) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 1130525563401519142) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 1116992771199516683) (lf 792721501253402656) (lf 1140957193)) (node (lf 105564995944592) (lf 1116978477548535836) (lf 105564995944592) (lf 105564995944592)) (node (lf 1108007568218308758) (lf 8043735289215570313288) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17248821441) (lf 891794094777597960) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233365) (lf 1008922871206674443) (lf 828759099868315690) (lf 48930482233365)) (node (lf 106115221553312) (lf 1035922479140929580) (lf 106115221553312) (lf 106115221553312)) (node (lf 1008928926708908190) (lf 8486529214475047567450) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 101166881308680) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 954857684640038936) (lf 130857453863000) (lf 14966579351)) (node (lf 48933166964745) (lf 8412670160794827784246) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 1130494775867523092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 6272613637970259607564) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4899086345) (lf 85770967138332) (lf 828755799991205910) (lf 4899086345)) (node (lf 33538124898317) (lf 774704905331245084) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553901350691461298454544) (lf 8265042170506912530496) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 138000521166896) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 7114014727) (lf 127554757672996) (lf 1204243)) (node (lf 3691307031) (lf 1026906484061798428) (lf 3691307031) (lf 3691307031)) (node (lf 51133398212635) (lf 109958679838792) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 82469277843464) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 1117012562409111563) (lf 891809489148756016) (lf 120407194837147)) (node (lf 14161600707) (lf 1008900881645305900) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564942032) (lf 1117018059967430756) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244351) (lf 107758045659144) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454621) (lf 1116992771199516696) (lf 123708011454621) (lf 123708011454621)) (node (lf 50032947060803) (lf 1026920777712959542) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108541542600) (lf 1130514567211335702) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424615) (lf 8781442889593360089100) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 7674539170375017906196) (lf 286731)) (node (lf 6778298403) (lf 105560632983576) (lf 6778298403) (lf 6778298403)) (node (lf 59928820162629) (lf 981894675969933370) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194605) (lf 137999446999072) (lf 7584194605) (lf 7584194605))) (node (node (lf 6346382602072256233604) (lf 94565113888775) (lf 6272613645666841002010) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1035913683047759900) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8265123235300205346880) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 1130534361910591562) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10182728842672787832836) (lf 1116998269764829248) (lf 828755801064947750) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 954857684640153644) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869901) (lf 1117015860944044108) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 999887084514967560) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663780156267462668) (lf 126453166243942) (lf 127557308973136) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 1116992771199549494) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 138000118136840) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 6272559594774731063308) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 3408255) (lf 7674755343157132083220) (lf 1335435)) (node (lf 1035927981531652230) (lf 981901273039798296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1026937269984591930) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 138002265882660) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 1008906381149601846) (lf 747685501624156192) (lf 1695889)) (node (lf 7583703085) (lf 8043681221830785957916) (lf 7583703085) (lf 7583703085)) (node (lf 120960574849172) (lf 1035933474928508992) (lf 120960574849172) (lf 120960574849172)) (node (lf 2056429) (lf 792710503452475400) (lf 2056429) (lf 2056429))) (node (node (lf 10256632915856673923078) (lf 123154631229516) (lf 7674728331454972461094) (lf 10256632915856673923078)) (node (lf 483375) (lf 864785693971841068) (lf 483375) (lf 483375)) (node (lf 53332690034767) (lf 8486511196778003169364) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 101166210138120) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 981870486713761816) (lf 1044946177512521798) (lf 6375612447)) (node (lf 127007083520195) (lf 900819988146356278) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400242012121219142) (lf 1130494775330652172) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178841) (lf 7231799293808627335180) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 9328754712) (lf 747680004066017302) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 7517061144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 1035953265466703930) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 138001058709546) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 5100748807) (lf 936836689329520672) (lf 2214731785)) (node (lf 3959840787) (lf 8486457122796149047324) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 954873079279550536) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 127553281097736) (lf 3252619) (lf 3252619))) (node (node (lf 10330573011789929414664) (lf 1035944469373550603) (lf 909828291207708714) (lf 10330573011789929414664)) (node (lf 1153027619828400288) (lf 8265096202707324796972) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690018337) (lf 1035947768177016922) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 936845484885409800) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777241) (lf 94565516541976) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852041) (lf 9150539923744552026166) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394310) (lf 1130512368053829652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 720652912099065868) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 1008892087766876188) (lf 792716003695263766) (lf 106507)) (node (lf 90673421238059478307602444) (lf 7379517370382741323804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123159329751240) (lf 9150485886046581620800) (lf 123159329751240) (lf 123159329751240)) (node (lf 958549) (lf 138002266783818) (lf 958549) (lf 958549))) (node (node (lf 3422773267) (lf 7516667915) (lf 96762929217572) (lf 3422773267)) (node (lf 101717107859607) (lf 1116978477548830748) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 1008922871206674508) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244301) (lf 720660604922314760) (lf 3244301) (lf 3244301))) (node (node (lf 981871590655615114) (lf 1035951068658057312) (lf 936845485422542896) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 9150611975841031946284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564843680) (lf 16845283336) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 108857557303304) (lf 3408193) (lf 3408193))) (node (node (lf 1008911880453079196) (lf 116553870163992) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99739700883462732043010058) (lf 9150620988537844842550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 1130534358420930582) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 1044946173620207628) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 6272613642368306118676) (lf 548899)) (node (lf 1368103) (lf 981894675969933336) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 109958679560250) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 1130511269347491872) (lf 15906676909) (lf 15906676909))) (node (node (lf 774704907278172292) (lf 1116987273641295883) (lf 720660608680460314) (lf 774704907278172292)) (node (lf 11879702699) (lf 7379562406379015110684) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 981890279399964736) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 138003608223832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295408787) (lf 954873081225707592) (lf 7674638259462424887334) (lf 14295408787)) (node (lf 4362575931) (lf 1035922479140782124) (lf 4362575931) (lf 4362575931)) (node (lf 6510321693) (lf 1117018059967332428) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 96760244764680) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 136348502524010) (lf 7674737355146901635140) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 8043645207327418089526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 138001997414408) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440973) (lf 7305577262904345001996) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597603) (lf 9059893259) (lf 127553281654804) (lf 1597603)) (node (lf 3288653833) (lf 116555346771992) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 1117009263874179130) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 1130496976098770982) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 1035927978913873974) (lf 87966836097056) (lf 1302663)) (node (lf 7583703057) (lf 9150485866255372320796) (lf 7583703057) (lf 7583703057)) (node (lf 16577716423) (lf 1116998268758130752) (lf 16577716423) (lf 16577716423)) (node (lf 1941725) (lf 675621309442588680) (lf 1941725) (lf 1941725))) (node (node (lf 819742003734659206) (lf 9329000524) (lf 8191246172719034187814) (lf 819742003734659206)) (node (lf 11732417493144888000542) (lf 8043681230626878980140) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 6376087583) (lf 1026937270387376212) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 91265370996744) (lf 3227943) (lf 3227943))) (node (node (lf 253975) (lf 85769020735512) (lf 1071965570348023878) (lf 253975)) (node (lf 15503843527) (lf 981884780365316150) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643239) (lf 1130512367516958732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 6125012663782550487052) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 123154362794008) (lf 936831191234150422) (lf 73735)) (node (lf 94569476931722) (lf 7379472334386467536924) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 126450951569466) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 138000118513706) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 116557561364538) (lf 101166210138148) (lf 5436088337)) (node (lf 12282388643) (lf 8265123215508996046876) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 9150566955237920948296) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326211) (lf 747680004065902600) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 1117009263874179083) (lf 882798991359115306) (lf 50031738724379)) (node (lf 5570601027) (lf 954857686519414828) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600517712) (lf 1117012562409291866) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 107764488110088) (lf 3359031) (lf 3359031))) (node (node (lf 87045020344130017658339344) (lf 900819985864507416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035269) (lf 981884781439172662) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1130488178931875862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375461) (lf 828753600296828940) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155211) (lf 85771236016156) (lf 7453367393773962166294) (lf 1155211)) (node (lf 96768634470540) (lf 8264961085922410414108) (lf 96768634470540) (lf 96768634470540)) (node (lf 1008921229322158224) (lf 1026926274868248640) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 1130514570298343492) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 136348770959418) (lf 15570763812) (lf 12013707411)) (node (lf 1107986675685277862) (lf 819749695282135084) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610379350219) (lf 116555749425228) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 792718200033984520) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 123154362925152) (lf 1071984266475061296) (lf 18143888236565)) (node (lf 55530505183301) (lf 1116987273641803820) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 138001997799494) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 127557308121096) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 126450682773528) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 900825483422728250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164705535475786) (lf 765696606900404250) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3285391) (lf 675621310382129172) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 8191075026037589147668) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 109958679560216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 123151745384506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929871) (lf 137999447425056) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253963) (lf 864791188308672523) (lf 6272640667264605274138) (lf 253963)) (node (lf 16040452267) (lf 8265006121918684200988) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 1008911876761583680) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754200477880) (lf 138004683096174) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295408773) (lf 1026930675263766600) (lf 882806693175001126) (lf 14295408773)) (node (lf 4362575901) (lf 7379562415175108132908) (lf 4362575901) (lf 4362575901)) (node (lf 15101305051) (lf 136347495825484) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 111055640756232) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084564) (lf 136347495825419) (lf 909834882774548548) (lf 990879889489084564)) (node (lf 1630279) (lf 864791191127326774) (lf 1630279) (lf 1630279)) (node (lf 129757943210210) (lf 138003608223752) (lf 129757943210210) (lf 129757943210210)) (node (lf 3211601) (lf 8191020978444014092300) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 100064618266648) (lf 6272586621870053474326) (lf 2483101701)) (node (lf 162730942447624) (lf 119853881704472) (lf 162730942447624) (lf 162730942447624)) (node (lf 13893198023) (lf 119853881704506) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171696) (lf 1130512369261789222) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695903) (lf 100064887128118) (lf 7305658338692754096160) (lf 1695903)) (node (lf 864788446912544912) (lf 1026906483658948636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122059885166742) (lf 1035937872303718472) (lf 122059885166742) (lf 122059885166742)) (node (lf 909407) (lf 747678904554258440) (lf 909407) (lf 909407))) (node (node (lf 18143619768329) (lf 136347495530507) (lf 999890383050309670) (lf 18143619768329)) (node (lf 1441187618913386528) (lf 954857684640301100) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321423) (lf 1035944470044786772) (lf 15101321423) (lf 15101321423)) (node (lf 3424553) (lf 792726996127137800) (lf 3424553) (lf 3424553))) (node (node (lf 10805829783) (lf 94561892663320) (lf 1071984268219891786) (lf 10805829783)) (node (lf 48933166964805) (lf 100063074943030) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 1130534357749841932) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 7674539165976971395084) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 9060614168) (lf 7674593214670058078230) (lf 1237127)) (node (lf 33538393350187) (lf 8264916049926136627228) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192721) (lf 136347495776314) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 125351036928007) (lf 127554489204772) (lf 14026940557)) (node (lf 12349489300) (lf 8486511165991677591580) (lf 12349489300) (lf 12349489300)) (node (lf 12691900403601361141784) (lf 1026930673720262728) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3514795) (lf 882787994900283400) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 119856096428122) (lf 7305793455477668479024) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 981879284283686956) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 1117015860944126048) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522875) (lf 15570763784) (lf 3522875) (lf 3522875))) (node (node (lf 123705863954589) (lf 1008906378532012056) (lf 123705863954589) (lf 123705863954589)) (node (lf 127557309112516) (lf 8486511180285328752694) (lf 127557309112516) (lf 127557309112516)) (node (lf 136904835915977) (lf 1130496975025029142) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506533) (lf 1044928581433901068) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155085) (lf 819749699509993516) (lf 891795195497594902) (lf 1155085)) (node (lf 129754184654988) (lf 9150404801462079504412) (lf 129754184654988) (lf 129754184654988)) (node (lf 5704933395) (lf 1116998268757835840) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 1130517868967493702) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1008911878707740736) (lf 108857557303332) (lf 14161207443)) (node (lf 1107986125593821334) (lf 8412535047308448284716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 1035947767908483148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 87963346403336) (lf 3293455) (lf 3293455))) (node (node (lf 33537051025421) (lf 125351439925259) (lf 107764488273988) (lf 33537051025421)) (node (lf 97926090784102505085681668) (lf 100060658876470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181459523) (lf 138004682154094) (lf 7181459523) (lf 7181459523)) (node (lf 3162439) (lf 130849266401288) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 900825483422728216) (lf 3422904355) (lf 3422904355)) (node (lf 981897982089117834) (lf 1008911876090232890) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164155175485482) (lf 1130511268944838682) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457393) (lf 7453160227091591118868) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 693635708891643924) (lf 286725)) (node (lf 12013887651) (lf 1026926274868150296) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710789) (lf 1116998268757737530) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742765) (lf 1130525562596212762) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000833945388945089052676) (lf 900814492534374444) (lf 1071939182068957206) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 981870486714007580) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 954868681233039424) (lf 1794259) (lf 1794259)) (node (lf 2023607) (lf 138002265997386) (lf 2023607) (lf 2023607))) (node (node (lf 46730922074131) (lf 105560230330379) (lf 127558247759908) (lf 46730922074131)) (node (lf 136352328261814) (lf 864785690750566444) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 1035951066443415628) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 882793492458504200) (lf 3162391) (lf 3162391))) (node (node (lf 85837127537679366701088780) (lf 126453166194790) (lf 936859785516154954) (lf 85837127537679366701088780)) (node (lf 125908377182403) (lf 1035927976698921014) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 137999446966280) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 5903624713299868942348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 3539325) (lf 882786896731209748) (lf 1335431)) (node (lf 819750800901554310) (lf 125351037075480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 136347495530554) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 138000520839204) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187975) (lf 954863185889493046) (lf 828755800259641370) (lf 1187975)) (node (lf 7583703087) (lf 9150449837458353291292) (lf 7583703087) (lf 7583703087)) (node (lf 120960574963860) (lf 1026926275673751616) (lf 120960574963860) (lf 120960574963860)) (node (lf 761917) (lf 76968229961736) (lf 761917) (lf 761917))) (node (node (lf 84022336846697872777953286) (lf 116557292929100) (lf 999900283486847014) (lf 84022336846697872777953286)) (node (lf 4362526767) (lf 8412580083304722071596) (lf 4362526767) (lf 4362526767)) (node (lf 14832803997) (lf 981901274516242516) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 130849265975304) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 900805692213133336) (lf 127556502880324) (lf 2214846491)) (node (lf 12027736546106405347334) (lf 8043681236124437119030) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 56631493189671) (lf 1130488178260787212) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 6272568601973985820684) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 109960223064088) (lf 720658409657204758) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1117015860944044056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 123152416636986) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 138004279902246) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1116992772475125814) (lf 101165807894560) (lf 2214731789)) (node (lf 1466419) (lf 8043735265026314502172) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 8265096218100487585864) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303889002688) (lf 936830091722391560) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 48929945329673) (lf 1008922874092453972) (lf 792726998811541546) (lf 48929945329673)) (node (lf 140750441873584) (lf 94565114150956) (lf 140750441873584) (lf 140750441873584)) (node (lf 1843297) (lf 1026940568922259546) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 882802288551657480) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 1008900880973791256) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 8486457137089800208438) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 1130496974890811412) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 7305631306099873546252) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899151881) (lf 85771235573788) (lf 7453250300183650320406) (lf 4899151881)) (node (lf 33538393350181) (lf 9150359765465805717532) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461164236816) (lf 8412616123096857378880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1126035161941164210) (lf 1130525564072607792) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1543675923) (lf 9060565050) (lf 101166881308708) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1026906484464451612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 1117002666804592712) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 999881586956746760) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 8191246178216592326704) (lf 120407060603027)) (node (lf 15235342531) (lf 9150593961442522431532) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 1117019159479009382) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277119) (lf 127556502716424) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454609) (lf 105557411708952) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 1026920778115612726) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425608) (lf 1130517865746268182) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457383) (lf 882806691430170636) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 693635712381304852) (lf 548875)) (node (lf 6778363941) (lf 1116998268757737496) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 1008916274136809530) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1130494776672829472) (lf 7315693645) (lf 7315693645))) (node (node (lf 702640716170477700) (lf 94565113888779) (lf 828750302701420570) (lf 702640716170477700)) (node (lf 385063) (lf 85769020981276) (lf 385063) (lf 385063)) (node (lf 14698569875) (lf 8412697187890150195264) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 1130525566220091472) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 83418980732527781374738436) (lf 1116998268757737483) (lf 7453250308979743342630) (lf 83418980732527781374738436)) (node (lf 3959840811) (lf 981879282807029804) (lf 3959840811) (lf 3959840811)) (node (lf 6241869853) (lf 1035953265466703948) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 127554086502408) (lf 3293463) (lf 3293463))) (node (node (lf 85837127663781805736230924) (lf 1117019160485757030) (lf 1071971072872398928) (lf 85837127663781805736230924)) (node (lf 125908377182341) (lf 7379562420672666271798) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382426180) (lf 138000520839176) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342667) (lf 6493920523659648335884) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 3441023) (lf 909808494495481876) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1008922871206674456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1035944469373550650) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 138002668584996) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302667) (lf 1008906381418037302) (lf 765699900402073632) (lf 1302667)) (node (lf 62126769446957) (lf 8265042150715703230492) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967005383) (lf 9150620994035402981440) (lf 14967005383) (lf 14967005383)) (node (lf 2056413) (lf 101164465094664) (lf 2056413) (lf 2056413))) (node (node (lf 10256632915856606773254) (lf 125351037075463) (lf 882796792335859750) (lf 10256632915856606773254)) (node (lf 483359) (lf 9150449846254446313516) (lf 483359) (lf 483359)) (node (lf 6510338139) (lf 1008922871877861460) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 882796790993436680) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 1008892084880637976) (lf 936857580050448454) (lf 2080595991)) (node (lf 13893181639) (lf 900819988549009462) (lf 13893181639) (lf 13893181639)) (node (lf 13208400242012121219110) (lf 1130496974353940492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227993) (lf 7453160222693544607756) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 116557292929048) (lf 765694402843934742) (lf 13221666949)) (node (lf 96218878664867) (lf 6715389547731715719196) (lf 96218878664867) (lf 96218878664867)) (node (lf 62127843434569) (lf 125351439925306) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 1130512369530224682) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 5100748811) (lf 127554086961184) (lf 3288473609)) (node (lf 1499315) (lf 954848890023739420) (lf 1499315) (lf 1499315)) (node (lf 48933972287513) (lf 954873079682203720) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 693636807732150280) (lf 3260675) (lf 3260675))) (node (node (lf 10330573015638421438472) (lf 116557293158484) (lf 936849888971980842) (lf 10330573015638421438472)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1035947768579670106) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 96762929217544) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293661) (lf 1116987273641295896) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 8265123229802647207990) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266394278) (lf 1130514567077117972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440993) (lf 765688905285795852) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 1026906486276390940) (lf 8781442895090918227990) (lf 221195)) (node (lf 97318390292621) (lf 819740899189112860) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 954868679756578880) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 138003608961118) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 9329049658) (lf 127555160375332) (lf 5570256915)) (node (lf 135802102669479) (lf 819749694074175532) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625000986) (lf 1026937269984591948) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260685) (lf 84664811470856) (lf 3260685) (lf 3260685))) (node (node (lf 981870491076804746) (lf 1035951066443415563) (lf 999895880608448560) (lf 981870491076804746)) (node (lf 1613893) (lf 1035922479409578028) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 137998105485324) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440961) (lf 127556636950536) (lf 3440961) (lf 3440961))) (node (node (lf 8265006124671624773776) (lf 119852807700504) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99740291179273090748661770) (lf 100063075188790) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 1130491477735243802) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 936825694213242892) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7453205263087864905748) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 1008916274136809496) (lf 3691372583) (lf 3691372583)) (node (lf 100344827885064449117683724) (lf 1117002666804314170) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1130512368859136032) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 1116987274916986924) (lf 765696601867190298) (lf 253969)) (node (lf 11879702695) (lf 864776895462899740) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 9150566950839874437184) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956185273) (lf 138004682096728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 981894678989979720) (lf 792724799788285990) (lf 10537312389)) (node (lf 4094124077) (lf 94565114003500) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 126451354222668) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 12348325896) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 136347495776267) (lf 891820484265033796) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 8265006136212335362102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681093) (lf 138002265882632) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457357) (lf 7453151215494289850380) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 100064886702087) (lf 1071938082557329428) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 116555749425176) (lf 3288637449) (lf 3288637449)) (node (lf 14027448519) (lf 1008926169741606970) (lf 14027448519) (lf 14027448519)) (node (lf 131407076245678) (lf 1130500274633703462) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 1035927976698888203) (lf 127554086535200) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 954848888547278876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966907031) (lf 954873077803089992) (lf 14966907031) (lf 14966907031)) (node (lf 140754267504860) (lf 693635708220506120) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 18143619768341) (lf 9060614220) (lf 1044946175365038118) (lf 18143619768341)) (node (lf 1581121) (lf 900814490588217388) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 1026937270790029396) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 999890383049900040) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 85769423388696) (lf 1071984267951456326) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 1008906378532192310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 1130514566540247052) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 6272586616372495335436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 123154631229464) (lf 82469277958166) (lf 188423)) (node (lf 95668988559498) (lf 774704902915325980) (lf 95668988559498) (lf 95668988559498)) (node (lf 62127843418129) (lf 126451354222650) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023635) (lf 1130525563669954602) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 119855827861562) (lf 891803990382395428) (lf 5436219409)) (node (lf 12282388627) (lf 8412697168098940895260) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1008916274808094792) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 765694402843820040) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 1008926172627337306) (lf 127554758049834) (lf 50031738740763)) (node (lf 5033746499) (lf 9150539918246993887276) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 1026943867859796064) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 108863999754248) (lf 3424567) (lf 3424567))) (node (node (lf 87046200935750735069642768) (lf 100060658843672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114362699792580) (lf 981884781841825846) (lf 114362699792580) (lf 114362699792580)) (node (lf 9076870067985174806694) (lf 1130491477466808342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1269899) (lf 1116978477548142603) (lf 7674728322658879438870) (lf 1269899)) (node (lf 129754184655018) (lf 8412535038512355262492) (lf 129754184655018) (lf 129754184655018)) (node (lf 123159329702032) (lf 1035933474257207360) (lf 123159329702032) (lf 123159329702032)) (node (lf 974951) (lf 1130525565414785092) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 900825487650652224) (lf 130854232637476) (lf 14161191059)) (node (lf 1107986675685277846) (lf 7822239236948668891180) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610379350171) (lf 1117009263874179148) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 101165404733448) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 891820490707484740) (lf 18143888236557)) (node (lf 55531042054213) (lf 1116987273641852972) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806339) (lf 138002266234954) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 1071971067906097160) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 7114014744) (lf 2617548835) (lf 2617548835)) (node (lf 113263322349706) (lf 105558217064506) (lf 113263322349706) (lf 113263322349706)) (node (lf 13355938164705535475754) (lf 1130496975293464602) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375473) (lf 6124994653782087483412) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 828753600833699860) (lf 1335429)) (node (lf 100617059360931) (lf 1117002666804314136) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 125351037075514) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 1130525562998865952) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647199) (lf 900819990092513334) (lf 828753601236353050) (lf 647199)) (node (lf 16040452263) (lf 8412580074508629049372) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 1008911877164236864) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905708339384) (lf 666609712007053320) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 954848892909928580) (lf 1035937872303685643) (lf 891813892429758502) (lf 954848892909928580)) (node (lf 4094009373) (lf 864785691555921964) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 8265123246295321624660) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 114354578292744) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084556) (lf 774704900767711256) (lf 936856480538820676) (lf 990879889489084556)) (node (lf 56630151028807) (lf 864791191529979958) (lf 56630151028807) (lf 56630151028807)) (node (lf 127558718603460) (lf 16846225416) (lf 127558718603460) (lf 127558718603460)) (node (lf 3244369) (lf 1044916486805815308) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 100064886702104) (lf 828747003898052630) (lf 4630585349)) (node (lf 162730942431240) (lf 1026943867054456856) (lf 162730942431240) (lf 162730942431240)) (node (lf 14966972619) (lf 119854284357690) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510795824) (lf 1130514568285077542) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1695919) (lf 100064618741814) (lf 747685504979615776) (lf 1695919)) (node (lf 105564995961004) (lf 1035913683047907356) (lf 105564995961004) (lf 105564995961004)) (node (lf 135254830104726) (lf 109958276939848) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640652382) (lf 792714901499052040) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48930482233367) (lf 136348770959436) (lf 127554489614374) (lf 48930482233367)) (node (lf 106115288670369) (lf 981879282807177260) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 116555749605460) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 101166478606344) (lf 3457321) (lf 3457321))) (node (node (lf 14966595743) (lf 864785690750451736) (lf 999913472794493008) (lf 14966595743)) (node (lf 40136939708425) (lf 1116992771199696950) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288167) (lf 1130485979774369812) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 693631314334793740) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 136348502523928) (lf 747680007421476886) (lf 1368199)) (node (lf 26941055131661) (lf 8412490002516081475612) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 136347495825466) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 1130514568956166192) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 125351036928011) (lf 792726996127137828) (lf 11879587985)) (node (lf 1458324) (lf 1008892085552283676) (lf 1458324) (lf 1458324)) (node (lf 12691900407449987383320) (lf 9150611991234194735176) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 891795194289242120) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 119856096477274) (lf 7674728336952530599984) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 9150566939844758159404) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 1117015860944175200) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178813) (lf 891820483057057800) (lf 3178813) (lf 3178813))) (node (node (lf 123708011454623) (lf 1026920777309929496) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 1008906379203444790) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1130500273559961622) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 828759097855049740) (lf 3539301) (lf 3539301)))) (node (node (node (lf 24740957921293) (lf 94567328596012) (lf 7674755344256643710998) (lf 24740957921293)) (node (lf 1433647) (lf 864776894657544220) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 8043735284817523802176) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 1130525565549002822) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 1026926274868150279) (lf 114355115524132) (lf 12013756563)) (node (lf 12953526455) (lf 8486322023603420708908) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 119853881704524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 747685501624123400) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069837) (lf 125353654616164) (lf 127556503666756) (lf 51129237069837)) (node (lf 97926681079912863791333380) (lf 954863182198292534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459491) (lf 137998104625160) (lf 7181459491) (lf 7181459491)) (node (lf 3211591) (lf 127558247759880) (lf 3211591) (lf 3211591))) (node (node (lf 6644129827) (lf 105558217064472) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 1026926274868150330) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1130512368456482842) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 7674521155976508391444) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p36740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x375499c80f1026a06f40e28e070d7a14bc7059337188d4ce6993931126421abc32e8dc12672311c2538e051862132c4fb5339a6764ce4618533b8d5e4cf40ce933aa67b079499dc9f702122a3a99cc6af0cba129a99bc6af0d560d2c2b5933585324bfa993d25526124c9c079924701764cce05e81c31bd61af43198deca64f1abc32e84a71862495498493112642197c16e830513ee31742688de8a6132e2433c88eb0d4230f498893210d5627dc9938349060a317499981050d1e30c408d811502de4c22347c66908f61344285868ea667197c16f5327971227dc47586a1187a4c44990865f038e4c9c0dd817102da03cc0f282dd188e0c14297850918ba19a426b91eb08ee155a993cb8905ca048447393112642194c32e8dfb1be60cfc993829f045a1724998d2f909894cbe338868c8f6f207c3db532d87a611c2995c1431b054ca60a18d84a6134c246f753138ca6197425f480d901e203237ec6fd014537866f092551bf51e9640f87a4a6230cdc9899310a64f382c6fc86a10d7a381c8f88e03264b18e462d5323962e0c945955321a626300a98fd315162d4c76705931b8d7a381a98ccdf30cbe194c6ea82fd05ca4c5e9898b88a62b0cac580531386560c945ce531186522e22987c45518454c360f2834aa61716943165309827a3612983c07704aa094c01880bb248d4c160dd9282a4ab070492a530380ee1a84079819502dd4a4606c9290a60304f409c8dc32506368a97fc43b0c651c0e38188190dc14bf66fb85f11c0147de8fb8d84a5f7197432984c4a5f3111c31952f78876030296bc42f08564b5a97ac2371c45493e05480af249d4bce20f86328da71b4c02c86fb0e6e028c315821ca5e30924051927d0e854bbe3508e512442393a976c8070e694bae07586cca5d337746e38d8d25cf04e409352e5819e03246bf52e3846208d46c452e18e5a1b8e40386e2a5bf015c09452dd8be238fa96dc13d03a94b66350842d08624b5e71f92211c791b3602b86cca5ab035c051475990561d62969c6a125a301ec1fc52cf81a6033c6c352cd9c7e16a473d52cb90321baa8f3c6510d52479c40152c99cfa12dc74747338e664b1e40c8742a58b069c0bb80a3010e4b0e37a88170dd14b0630d8c54a56310d495852bf885a10c473d52bd8f0e1b5e05186d70dfd4aee37c80a2a573201c3c052b780b2016c71e52b583ea095a959c5a925554ac603a92af8d420fe2956c19703d14aae1ab83a8a55300c412b52a7a506384a952c6a1085a10c4951ce5f2442397292ac07724a94a869108e7ea53f1c2c09342b7856e028a94ec07b086a030294dd29701451d4e3a980a2a533201c38552978e16201c37c47538df61b4e90a81268d9b028c37c86cd0e1604ba15bc6fd056e1b4c3a952958be23792949c06f00e237da948c075032e493a947c8170e0d49ce02b9272a51b028c929d2530dbd4a2e3fa871ea51318845b752878402095a942c33703a94a0e0c99276a50308d4735527f90321c6a3bec8170ef949f640c86f6a4f71ca40eb527981a6075405192530e5149de350927580ee05b2928d25102ee01d46de527381d649c6051926f8df249b6366870b025149ae11a8e48a4d303c409a52678e1a1fd439b52658e0e205c36f5263821a4986395925f90321c0a905c07b241549763698738a4b748842625259903e1faa92ac6a124a9495e03b925581f205c2929c8170de949460b9817502ee374c6de924f80960232926c6a1085e10ac925ce8324423a323fec63d0db71b6c3fe52498d5e19741c484a4a48f1a84922c07702e1490e10182050ccd1b762ee86988d1f12643d4868f0dba204a920c515039a155a0c4c155031148fe16782dca47b1a04180869ca4771a0436183030d3948e61598b6aa46f11fc293811b094d1d564158754a46b15543b7c7a5103e1f3236cc6d90edd48ce39187a7901e1e9a38ac6dd0e291ed641587b4a46307942b7522f8cce48b601880330b1548ae14d825090531b0434c47f78d7e18ec414882b0fed48a6345855508ef203440787ce88db11b40568476a44f166c35a84a4a44b00740198392a44712dc2578102a44301ec21e836307f9487e2d98666a43b02a40568544a43702b405e81eaa4330f047b7400180120014000842307820e8409492178f0648563fa870ca4270edc2dec5b30b7a199a908c1bf0a89483e05980b9006d483635487d9101e208225ec683097a018421e83b6a41710fc1fe52098cfe1a62903c4470181481632a8661097d480e33e869e8f83205c3e041f381e2047a0f6c1f3015207b2900c56123ff10e423a51fd81be47ee19f82c2a3f30a6431a44c38986195c25e51f79b2e13a46ce51f5837e07a40f586c50aba1ada8f9c4bf097a1a0c8f943f580f60d741fa51f3886e01841e7835b076d47c60df856123df10e42a243f5886a0fd28f6c66505b547ae33a84d70d1d47a627686a90f6a479e415881aa3cb0a7412951e38c0a0f9c2fc51e18cd21a342c891df90161f5e40f87d68e9f1aa43a787ff1045477628683e709e5476e28484eea3b311a423580c0a3af20ac41451d5820205aa8e9c6690cea1a3a8e8d1d1062a0c7454851d1954a0c6460251cf863a0c7c5964a65954a0c6c53244858906121401b51cd8c1a0abc32151cb84020a6c11751c98c16144c20951c7843608e2345c6690d15) (ReplayFast.packedGroup 6 0x4d2c0a88dc10376069402a807d018a1bb4121826301461bd440b872925091bb606283272656069402a80850dda4e66403870b02594d9e9a58327265606ec0e181a5015202ec05780550d42387c72b80cd027a01c4145939901461bd437c8817100e1ba4394870b26ce049c19b833b01ca00140738e6702de374415e8173260609640428dbaa733070c05e80bb0d424e5c74492211cfe10c43198e9aa72f02f405d8429085a39fc74d8e998b9218da193c32703860b8c9b98e452696395c0a88dc1017a02ec05a80af0d42089c74c8035270a0ff474d938d8be23a22193d32b26e606ec0d280bd017602bc02a86a1271a4c14707813d25ae4e4471d8e35260e095c12c8031006a05bc1fe8e2302e638fc039832710321bac0428dad26b208dc71b43278dee1cac051832703a938ee9b992d7260a05446e081a5017a02ec02a80710516028c37c88070f0238ec71f85f1272b18cc7245391807200ec6d693031b8938ee9b992d7017a02bc02a86a124420ff471e834f06ba0e841df8e3aa5af1a8496b538d817a02ec9c6938f886618cc926538da71a1e0440386f9269606ec0d2805527223844066938f1cb201cc9c280a327270a4c72d5391a71a1e0440386f902a237040dd81a5017a02ec02a80710516028c066938f26db17c49b64e25a69638929c6d38d271f4d2c171932b0376069405e80bb016a02bc02a86a1044e00c401a816f07fa05cc70c8e51019a04f4038828b01461bd440b8729065207529c6d34b05c605446e080bb016a01549c685f1045a39642d285c12556393a9c6c2e3017602d402a822d0b4a4aac7408e830b823a72740c5c9270a3a029c5c3bf07454e262d28228a70f0cdc1615385817a02ec9c1c5bb0c6d4e0606692cf1c25389e1198e26a6ff10cc926537d8d424dee1928b80a6f338649108e16a6ef1c340d2937580aa04f409653738466070c05e80bb1c6218cc35e8e32a6e31af472d536f8fea1d9a9b6c6331c414d9e0d280af00aa1a8409e812703aa03949b3536b815202ec161532b81764caa9b4c33704b20af29b3c17302dd4d961728ddea50b069405480bb0d5a09ec706928505794d8e94c871ca4fb005c051927d0d911d263e48748a6bf4d7c705536187fa38b29afc3111cb51de64038778a6bb1dac3c3535b84fe4d641458e34a6b301d41378252a6af107c96c8e4926ab0a643195353a586028a9a8c6f701454c1606680c51c1e4c146d6534f81d2039c6f992551bb54d361888e4aa69701e4473528782724a1a70ed33d1c394d26188815aa68b01540629344a68f03347065345810a01a49a1c6e30dd94d060758126a67f0c44123533b81be495432f865326120bf299cc071048d08e699782390e7e2042997c669265d05b603b86af0d420a5c15e80a901b605b492380f303454cde0a381411b7d1cf618d82ab06791b6636c873c9b83375403b86a10cbe37040dd816d03220b7a98cc29504ad370645d8dc105fe4c623adc81f0eb54cce02a80cd0352075409392990e594ca63fa8746a60301dc350816d0d5e491c07981a300fa495498053199baa495445d865f0ca60bda980d3011b7e4a1e0a18dd69b83375445d8dc124aa01dc350865f0ca61ab46fd9319028604f46df92871bbd4c6692a80770d42197c32986ad1c26375c09c8dc3250f4c0c07982fd02e20a5c054928704f60af26fdc2371c1a04f46ec4dd59b0a4ce46c28dd51176197c3298dfb05fe0bda6fdcdd51176197c3298dfb05fe0bd26eacdd5262237ee45d82ed1bf537566e08dd5263204f414b8def264f037c161531f8f421bce3b586f2a62337cc1198df08de31d243e486f0a6130a5c16146d78dae1e826e0c9f7064a282a473c2010536095a45dc8bb26224c246e088e726524c9a988c8bb038e4c2447386af0d4201dc98f9311038605b40d1807d26664c9c9808d80a667239c98488bb26664c7a988c8e7261222ec98f832b2622374409b89e0a6231a845ea81c726224c8435e852f17be4cdc6e99333826e4c9a98fd255263d1b463a480170f921b42995d25526654c7e6df932b264d494e14b82269c0b1a346f0c6a91016207c40e473f8ffe1cfa45dc8bb0656239a45dc8bb263d372e051925300d122ee45d88bd0d422f5498488e726764c449908de11b8206ec923816d006207946e58bdf067e14bc6e48dd1046a15146e280bf044d3786473932711764cec98893210272051c6f0833f1c0a22f43508bd524aa06ec9238ddf02da00c411a81e51bb62f7c113852f017e15146f548bb91ce0cbc19688bd0d422f5445d93112642361492a81bb248e4a0c6c1816d01ca35fc0f28bdf0a5e36446ce833f0a8a363c20f80c90d994c7e9848def1b8649546eb8d8702722782984c8e726224c84350930900ee495498180f302de491c0c880bb017a070c993933f263e04f470f832b17aa1af429793411c414c7e3568d7f26860b946c592871b12363413d8263263d4d0e6ce931126421a845ea86bd0a5e36849a0d33717bd4cfe329865d1bd6360c03384c506561af45d68ded076218da99ed33d1bae05246c1533d828204fc6c34e1d9bd2387409e8d9aa6770cac45c530991ce4c4499093091baa4c9c6c2813d1bf637bc19f93399bf208dc6f8532786562782984c05d01e204d405d80bd038a381c35e86331c15239e98893210d4230f44739309264e)) (q (ReplayFast.packedGroup 6 0x4a4c9b081a500aa4e2c05186fb0fea1d9c13080a9017602d40fa934b2716089c171938706694e7e13080a901760b029cec22d057a0b8c19b8334a6d3015405186fb0fea1d9c37c88070f021bdc40c8743077e0d441d185a5045208b40fa82e3048e4da419a539b83fe07f430991e6a73304849a58243272b37049c9d2fd1c150fce2f883f2a4b7090c090934b1bee069402a925aa72304849a58e11048637dc0d280551b5e05dc35e8e5724b707146ee813d2682496c19181d4a7170a2c9c952af817a02bc957537385c6089a9b0d305073a04849a58243034a0154218842f08464afc7058e5b1d363a4c95881bf038a36f41888e211bda05dc926c13d24b539a6371879e9c2b0c7c8f34def85160c44009801502c60fac126426184c239a412182611bf204849a58e4b0622069402a86ad270a39ac6f78e130d7a399c0e28ddf027a496c0b9817502ee37246d98277249d37be0df82b78d7a399a130c0bd017618cc130812126960a1415b82432526069402a86ab249a4a7c05193610df237bc708834b100e0c4460187810be2385294fc42d253d4d860df924d0d7a38c611b8e30a49b08dc719426182424d2c14282b704864a4c0d280bd015e015435082611c1638849af81bd037e37b474d80eb249a028c37b86f91032201c38d878102c613a4746922107fa3a0c1a7835d07420efc73c426180aa090c09082b726960a1494981a504c24d842f8929f01461be440387811c2b4a7c05e80af00aa1a8435e862726e606fc70c922107fa385c1a7835d07460efc70a5373817a02bc02a86a11d1248841fe8e7f069e0d749b9529f8d424d5c219929e84c34a4c6ea826126c338446b7c1bf06731af472b42618672069405480af0d420c4435c86bd04c235bc3a188190dee028c9ab929f886206fc9504dfba4423a226b7c2ab049509863508c3d085a139427580a30dee206438d8743049a092c00881ff03fa096412f826102b6479c0b980931add0ade15b82b3024202f405d86330d56071c1a582b7055a4d2c14282430d5a37ec7058e5b04ee4e2a712c807253d37ee09080bd017602d405786a1046e37ec1138e25264200d42f893609bf7090c090934b2526069402a862501461bec3fa87670dea205c39481c70d420b8c19a861b1baa324c18881551c9a07541768dfa856f1aac0e38121017a02ec319834b2696090c35082b7055632546028cb1048a396c6fb86bd02b205541958e57038a3774999c13d26650ade090934b017a02ec31982850d56071c1a58243034a015419d9293056e3014658862926bd4afe95f8e8308523a329c7c6f501454e2e19d8311160d048605e80bb0c6604829c0ce690b7239729bec311186d4de6149828f1c91048609093779c9208cc719412182421af49b6d36d1c894a869508e88a6e74e2c73b536d846638c29b3cdf3046a37e2193c6a1064d1d962f88c3c864f386418885f109d230f2090c121038a376c1198dd882430c9c0908764a6af1a84216843126f104861198e0d046a06fc09093571cde0cfc733535b823612aa402c81f100a19429abc0a9017608d41618e66a69f07ec188932b84b2091a090c52b02424c4a943c32926f91d9605d80bd0eca4e52936c6a11c472e541958bfa8ecb0c9c70781bf0d7a3912193d26d1c4608cc090865f0ca60bf419382431be2069409e80cd051e08cc05e80bb00aa1a8403780eb26824ccc386870b0fea201c37d876501460cd431981551c664a165ea861d17ad49b67118243064e04f40d280bb00aa37cc9a0926d0e1636b44038765250a38d414583110669388e121813d019a02ec02a82e51be649b46d6928702e605d46e2924f250a388c3568276a60b02f405d8632a50f49b46d682431be604f40d280bb00aa496c1888e35250b4d6497a8e36a4db090c6f9806f064e04f406681a5017602bc02a817703aa496c39783110fea38d4377825304b200e40424e2380de069405e80bb26b238d4711828b062207e492d81751b8a493c12c82470c661d0c724881925b24d4292dc0eb00de370c0ad4e3b82e60754936872c9b8749b438e432786520cdc09e80cd0486069405480bb00aa370c6f9806f26821c1c38688170fea1ba437d8e3b0146388c01e82371c6e0af49ad8259064e36b271dc33b26ae38da6e1c23526d6389a376c5a50c6d0c9e0bb80848487069405e80bb015e1a840e181bb26e64cac1938243260a391470793911c7638d4983825704b200c401a816f07fa05cc71f80730dda0cec71b937726b21fd46d686ef01091bb609e9391260a0754999872f269e1fd46e286ef260602146d642438386495405e80bb26964d9c376938f04851bb635086530cba01c4039925b1ca1090e9a581bb034a01541218e11019a370c37680a29b874d2c05e80bb052618cc72d46eda65606ec9a58e11027a4db2121d32b037649540d280af00aa1a843768243250e04f49428dc3051600e407980a302de1bd40b988170dd202141318e0c84871bb4193932b034a015412180052701090e37683272656069405780550d42090c0b780e52703049c38687f50df64e62376c0c50dd9090e0dd824327020a2c0d2805526da028a121c1a500aa090c376936d27330a2c051536d864e4cac0d2805527321be2942cda92606370a376c1511b8206ec05e80bb019a034470d8da925624db470c424382e6) (q (ReplayFast.packedGroup 6 0x4ea49d9c299053e4ec673393af846a39129d4d3a90c654eae210805506ae4eaa9d6c05527570f0c1d153a987c63a2474783e3088a39fc1e1835701661084068806f00aa06c49a08e570516028c37c88070f020e8c9d3c5a50c5d0f8e1f180bf016213a435083f9273136ce06780c51b654e9672593a3846a38d29ccc29f05324aba9cbc25d23cd4e2672082351cc54d1e11a8e5ca55f397c92dc2351c7d0f8e97f83e29bb301e412b8027255d0f8e98983e305164e5c27481b31bb201bc02a925b1d0a03ac068842501461bd437b86f9102e2064403879b0e361d0c3c0815b0c663a1421280d1016602e405684451cf60f0c9c49347048d4e5e97f9396a55f1ab403c8253255e03029cbcdd907c60a2c989863300de13a474280d10366015421280a30df2201c3c086f710321d0c38d86f5102e1e6c02e80b3015a111473d83c32712091c9a3815b271b004c1d0538980aa07d400a81fb07464e2471f534782e609640498e85084a36dc041852f08bd37666ec9346a6db00a406053478622395c03c934191ce4db2989c4410c654abe06e827ca49f01e414e8257006a1a8422083fc9bb30c441f14dc388761b4614e863287c713a4350824300f611041fc42439ca201e44738e3f024308cc71640a1817602f412180a1018a03440908da71c064ac43199398824304840df81bd26250c9e6dd92b11d1d09866de92b11d25048605080cd018a36a40688e1b25623864090934b1c224c1471085f10d4209841888c3d07ca308a130c0a1019a03146d480d11c364ac470c8121269638449828e210be202641219293064e0c4470f81c51bae03ac9a38055007a07e4368824c8143048412180bd01761a8413080a11bfe488474c939881430984121812126964a4c0d280bd0176015405083e3037a06fc94a939701461bdc40c871b0e861e246e18e990d42370c9109361274a4e8c6f64dc39bc64e8c72743e381420984121812126964a4c0d280bd01760154350938d038a4a5498283e31b86488492792af0e36206437b80a3249a0c4461e8dd90c523882957c31102bd493e05d80bd0242098494a824326964a4c0d280551d02493c05143e3a60a028413086a126824abc1888c3d0c52492c1f18c1aa55f4d0498280bb017a0484130938d252a0714050824326964a4c0d280a900aa1a8405186f710321c6c3a187891ba24abc91093a5a73e4e8e07593a18622058a9cfcde5273737bc1f952af86224aba9a0d305017602f40908261271a4a540e2934b1d024d029c6c121271a02ec05e826125294e36982812104c24e5c050824326964a4c0d2805501461bdc40c87430e364a4c0d2938d02be0c449b0538d834a02a49b08dd10d420c449578c3d2442494635e938c9ba33884928831104b2058c00882468dff1bfc05140a184c2090c090934b2526069405e80bb00aa1a8405081bd037e4a549cf93970622028c37b88190e361d0c3c493050e8a48846e8925b273603ac0ad539b9af64d2635e8e889af7143c18885f109d213ac6f7824b049a0fbc6bd86b9063e4e6a92dcdeb09d237926e8ce9b09d2492a3a2ce830d7a39fa050c2610242069405e80bb0d4237440e280a1252a496c94f8dc324423a64188924d1bb21d12926cded085a37926ecc0552499370e0e28261048604849a59293034a015470b8de31bb203ac09e8dc2a53f4d2c7278e991d014a56145934b1c9e3a649c5525b814237440e28261048604849a59293034a02f405d80550d42028c37b88190e361d0c6ec92211d32493c92d815b002203ac12692951bd9496e6e880a10622493e37c88070e161bd440b872902424d2c92d8e109bb3378c72780eb269102866e881c51bb24c140508745a53e3882050c1212696098474080a102a605540b982432526069405e817502ee4e8421692d31bca373c6db924f1c5a09640fc82470e8a201c3858d6ea743055492583e187d20f846114e81a5de10b472d4dd982424d2c740938b1ba20714740815502e60984121812126964a4c0d280a9015e015435080a30dee1be440c88070e361d0c3c4870b26824abc9108dd91c4238646f785f107de092c0418259012636a26ecc15302aa05cc0e2824302424d2c94981a502ea05dc6b78dd91b7d4abe0b98e1702ea05dc6e68db5249e4abc7155341848604849a59293034a015405186f9100e1c2c13080bb016a393c7088ddd027a4d04171822d0b823962740c261024202f405d8e810c6d37460908261272e4d2c9cf82432526069402a86a106220a2c0518dd10dee206438d8743260a056c008824d274239fc74d922127194e8613093a0a72f02f405d86a10c664dfc73f93971bf537460b98121269609849cf828b0622090c94981a500aa1a8405186f710321d0c98293a11cfe3a6c70f922102ea05dc7448dd11b7617c4927825904954e8627486bd24971a84925539fa5de13a472b53918c3630fa97dc39d25f54d8619c8e5aa65704e40944dd99bba36946ec924f255f07e49954d6f80aa04f40944261848604849a5929326c2069402a93052716028c37c88070e161bd440b8729255e4e641308e5b1ade38449c8939f24b60ce29cfc121269602a4057817302ea371c025808e84c34c149579399048604849a5929326c2069402a938b01461bdc40c8743062209841238259273d098698292af27320c4412181212696) (ReplayFast.packedGroup 6 0x4d646d453e19b724d6472953df9cb64d646de53dd82a6034406280cf0136098402a8439279a3a147318db906ae4d6472983110be2092c40c877f00ca4f0c1d1424b8e361d0c3c4824aa7670e7432d8653276639029edc42707c34f0492541538d4209840a9843f25a10d661e4845e82a7054c18881b104c201bc05080550d420d6420f85450a8e4e641f08e7b00c212dc6f28e8701d6050409487070e1a1c2c40b87f5100e1ca43a3871d02b64f6c74c8e8d084e3a148f88e1903b205dc19d8db71cbe01d414b8daa9d330a7c74c53db883e0a2c71f81fb049a18a411a8e8d26aa397a1f0c15306b20c441f053d98676300a9ccc39d0852108c95f8e8527324bfa6b8d2e103b10d660a9828b03620984037805501461bdc37c8819100e1c6c3a187890e160d646b8824b1cf612dc6f280eb025205047434d7186b2054c145806f0362015405186f9100e1c2c13086b91af64f046b84d7b80aa35ec075812902823a5a9ebc2970c6535c613086b902a60a2c03781b100aa028c37c88070e160c449e48d771af635c48f4d1e90c594ace9648de6a3d308d49c04d71853235c26bdce83096e37b26bbc1b100de35ea6b8c6b90142197c32986331d06018425b8dab05fa37b4172889a8d73110c2238e8286b3054c145806f0362015405186f9100e1e0437b88190f121d0c38d831104c214ac959824b1aee17b41ac83a08bdb0f1474343598e861c6c0378013002a0d640ad824d048e143c18f85ed23d113ae05684e5817e0b02125c311051606c403784eb09ca37bc2f883ef049a092c309801103f207fc0fe86b902b60c7c6b891e6a7a74b34960d2c118ad4ace13092b327a63a349eac44727814f4e0a9828b00de06c402a80a30df2201c3c086f710321d0c38d8def27ae0a7c9e952b3a7aa4acc95747eb8fd6207c985c82d0d7d4ace0a9828b00de06c402a80a30df2201c3c086f710321d0c38d824104c237bc95993cd279e0a8498583a8a7af054c145806f0362015405186f9100e1e0437b88190e861c6c1308def25664f3a9eac26127aa387c74653d582a60a2c03781b100aa028c37c88070f021bdc40c87430e3609846f792b3279e0a649e9c3a127a30f1474b53cf80aa4f341d083a9078a169431b8e96a79b10e42238e92a5670154959415384c2054c9e5c07b0d424f1621f83f882a7098405093bb278a054c21892bf085a3a04030807911ce4b6411a8e5f052a36aa0a9d3c5052606c4130806f00aa028c37c88070f021c2c0a9934b1ca24d1c72ace4f096e37740758129028239529a3d34b06ae01541d083c51ca94ace1e183a082a74f1414981b104c238c40a992b304c206c4149806f00aa028c37c88070e164d1c9e4c0551c7a12dc6ed80eb0252050472153478526015405186f9100e1c2c9a384b7046a4f1e02a93651cca377c0a0812ca5670a4c0d88e2da55e01bc02a80a30df2201c3c0835707ca0e841e28e4287cb0d5c02a80a30df2201c3c093c682a701e4037805501460984050829526b2094c12b8259004e07d40a98dab07ca39ea6d5c6af0d421aac22185450182038c06f856e87cb1bdc40c86c90dea205c374806f00aa38ac6da803d07c9054e037805501461bdc40c86c90dea205c3748dab007a08cc71f8dad06ae054a6d5c6f710321b2437a88170dd201bc02a8e2d1b560d5c01c815382a60212718c29300de06c402a80a30df2201c3c08e511c6a4acc72784b71c614ace02a92b2a78f16a41d453c584c24eec9bbce5b00f2239c9bb53bb888e4eec9e0c29f0c654eee2238e1f0da24e929dbce771cf6393c2108dc31cf939de21484231ca2370c7424e6f850a0a3c71b4e319af6377270fc44726a935ee07583e385ca1b32130c3e304c235ec70f8327864e01bc0d883111c610c9e06280d1064d38c67378e311ccd39be35092211cde3a6c73f8431051a015405186f9100e1e0473b805f0dee20643a180a1052e4db474793b7275a169411481f50c4e09329dbc07b0d424eda73bce9b1cfe10c402a8e450b520e9a70fc2611af6387c72b4e6f8d42488473f83bf078639dc1fa8e8e9c3f01ec9a04d7b87c6098474d8e891af6033406780c51c3e399c6dd93591cae17c418893bb052e47f473753bb81a23a3c74d93bb27824f0e3108c5aa783196c3298c5500ca173c1e98c12a777391474d865b0ca639fc9d9c5d7275316a462a5359852a4d626bdc2611d120f8c1308e9b085a01bc02a81b10526028c37b88190e361d0c3c493a92696395c2f883111af60934008815aa7530f8c1308e9b085a01bc0d880550526028c37b88190e8639149d48e570be20c440fd824ca753098472283e31d3610b403781b100aa0a4c05193a9046a399a9d4c0790dee206436486f5102e1ba4130806f00aa0a549ac825304ae36ec12c81f500720f969da808507ca054e0a9801684c30f8c9d493b3036601bc13086bd26fe0a2c02a80a30df2201c3c086a124423a0c9dd807b0d423a4c21a83f8a77f02b41614261818a034435e8260a77b0efc1d0536d80f61a8421a80e326da0ff29ddc055078601ec9dcc6a107424ede1a783faa7674ea403d86a1276602fc1fc52818d7a4a0472453b387c64ea435e93b2a76b00e404453b380f61a8472d8257006a0fea736c33f1cd94ea61f184e926271af474643e387c64ea49d99312a7530f8c9d992ff07c6)))) (q (q (ReplayFast.packedGroup 6 0xb949424da98d423a4c6bd8e9723e21c1c99e8e21102e4fc26a6c6a1083e35326bbc6a1083e0e746a6d2d1257d1bce35086f326fe3a6c218842d1bf61d12379c41f26a905fe0d8801500de01540bf8d4d26aa4de405186f9100e1e0438586f31c864f240bf80151a9a06c403780550142054c9aa937901461be440387810e161bcc72186f5102e1ca435085450a8e14ac32f86531aee4acc8f88e2b096e0bf46eb8e1d250e0762379c0551af64f443794d4d82a61a8432d86530872110c22393cd276639042eb85a682ff36a49aa937d036201bc02a80151b524d549bc80a302a61a840bf839d24423534738831124a230f2738c0610142374635e8e8f1cae038c6da4d4d836201bc02a80a30dee20643c487430e36054c3508e9326ee492c071831103f637bc1f688d902be091c041817304b2024c6de417fa6f200540a986a10cb6194c2eb874502fe169e2d48d4d0c36353a0bfc6f710321d0c38d81b102a601bc3508e9b1afa3a4c9bb80e3062207ec61e815f02c6091c61d86bb1ba203a407780ed04b20c7c30385a723ce374c0bf92911b7936a600a8da926f239c43a284371ce73a3c35e8e929ce3196c329839d0bae4df40d8806f00aa028c37c88070e6a02fc05981530d4239c42d48c3b06220cac35e8e57256a0872738c1b100de015405186f710321e243a1871b02a61a8474d8d7d1d264ddc21a9313062238c60fd8def187a057c0b182471c530fb42f785f30d76146c07780ed1c2936a605f81b1002a01bc02a8441087611147428e411cfa0d5c14780a30df2201c3c093a70751048640c8788802b005420f8423084e10849aa924a802b06c400a844b02a601bc05080550d5e1a8435581210a8a4d549bc80a30dee1be440c88070e361d0c3c487810e160fc46d48d7b2792018491084b71aee4e7c2b78e3101be36d603c8295018136a69aa806f0362015405186f9100e1e041f88e2b1c790fc602a83c30de504860d8801500de01542218447087e4de405186f9100e1e040908e3d1b5238fa090c06f0362015405186f710321e243a186f5102e1ba421f8443017e02cc0a9812107861ae473d8e7307e20fb42f880091b6904862238443087e38ac03781b100aa028c37c88070f021bdc40c871b02a604841888243a71a058a090c06f0362015405186f9100e1e049bb85a92756048200ac243002a3836350842508424a8200ace9504864d549bc874526fa1a84910806f0362015405186f710321e240a98e0d079a005471493411d2d00561dc806100de06c402a80a30df2201c39a86f710321c6c0a9834f002600541db93b902c5383635092210dee20643c4871b0362054c0378e0d259a0c440af8173268202843c393491ce14b3635092211c531bdc40c878902a601bc96693769c1b1bdc40c871b0dea205c3cd86df0362054c03780a100aa0024009806902c60574119831102e638a49bb8e0d2693037c9a7534187e64d22966c6bd1d12395c1f69359080636ea74ac24300aa054c966841f00de06c49bc80a3276a1d149be9341079a3a529dcc5a50656087274ac6bd1d294ed637b88190e861c6c0d8806f24964ddc6f793b4a6fb391435e8e48a6831a8491086f710321e249be9341276b1bdc40c87890e3606c420f80ad0166054c037924b26ee0fb418883ff0806057c73c8dbd02e601340475341883e02cc0a9806f0d7a4d0474483f31cad4df637b88190e361bd440b879b0dbe06c420f80ad02a601bc05080550012004c034816302ba08cc18881731c524ddc706934f867e07a2706c44b0d5e1a84355856b1c1a07346a0861b08c94b360d8841f017e02cc0378441088a39ec71e828f01461bd437b881710321ba438d87430f1239cc1f680091bde36d6727935904a636d412c80889ce70a3c05680b300de0ffc2018e731b6a4d640268e4f269e0242715c2331c55090e121935526f20f0c211806f00aa06c405186f9100e1e043794dad9c6a4d646d6478788961aac357856b02a61a8474d8e2126ee153c9be46f3873a0e841d3834f06ae4fb49668e8c8487108c1ce844b00de01540d8824326f2112405186f9100e1e0405983c3084601549dc4243888206c405f80b30786108c037805527ea028c145828f048638d41ab935904a60e846d682590f0e100c37993b4a7eb015437b86f91032201c38d878107424fce0d8815300de004c1ab81630622090a9f8c72903b14fbe05186f50df2205c40386df0f0201a400483a09c8710c41ce80551c860d3c1ab93ed259a17b41d353ed8d424fae03d83fc9c8710c402a83a107520f142d48e42a7d3188496053dd846a38f2716c6f9100e1e046d4c3c300aa36a2707ce19266637926d4c35707410fe67168287052238da130cc230c4e30820a9c26101421a8432f865302a6030c06680cf018a034470993e3062236a403a83f927664f9496993dd23e2386470b8e0f096e4d5417e8dd71c424f9e17285f117114f769d9852b0cbe194c74292c92566390417e82e526aa2e242f88e92a76710e42218e7c87f309840a980cd018a03446d48075019e384c9f183110186028435093dd27ca0fe49d953e580be0a5c06053dd84c210fc9ee4da98d4236e48f88da8a7670e74350865b0ca64d542eb93b323e238647108e0f0be24ea29d9ce851d2617c49d94e138d42384c8f88e62a7c71a849f091f11c22) (q (ReplayFast.packedGroup 6 0x10ec9e080ed002a398c21d81b11ae6054c03780550d4239bc71b80a30dee1be440c88070e361d0c3c4870b07e239740bf86d101de392c9a68e311ccd0fc600a81b101da398c6e182439c96090c1e28e6481db00540a986a10cbe194c076841f0846109c2108e0d24964f6c0bf86ed244212dc71f83f127751bb621193dc87e30bf46f2832d86220b945c0417f8d424a8a076c0ed02fe054c03780550d420cb4376934b271606c405186f9100e1c2c1f886390d7a30fc3b283111ca90fc607686ed26964e2c0378055065a06c405186f710321d0c38d815107e11bb60d880ed26f201bc02a80a30df2201c385832d02fe1bb435e823527923912376c0ed24d60cb21f8ce5b26be30ea196c01501da05fc0a9806f00aa3974735878703620a4c03c88e7014638dc37c88070e160ade15b80ef896e4f1a076c17f02a601bc02a86a1065a0fc49a593c1050a111c2208445036235d473d8e7f1c9e028c18886f7187a20642f785f30d761c6c3a187891bde058c1f6801101de03b42009397048d0fc60d8806f00aa05fc196828501461bdc40c87430e3635dc0bf832d07e218cc14e93a287e311149ee432d802a39742228e9923d238da0bfc1b1065a0fc49a5938b00de015405186f710321d0c38d86f5102e1e6c0a980150f0e05fc1e180a11aee1a8472d863908ca1af42a385451cad0fc6196817f00de01549bc83f10362028a1f8c6f9100e1e041f843f9856e39aa196c17f278206c41e1806f00aa0cb414580a30dee206438d87431aee090e0378055002a0a2c05186f9100e1e0437b88190e3609040a9934d04850cb600a8e6f065a05fc037805501464e8c927829d0dda1bca196c0151c96493c14e876682ff06c40a9801507f24d2c0bf8787271601bc02a80a30dee1be440c88070e361d0c3c0832d1aef0c4461dc15300de1a840b18c3f00220ab412347878d424d3474a8e6a865b1a847258e5b0c72354435e86271cae4eac21f8e5082ff06c422080bf00de0154196844107f24d2c05f801500de0154725828502fd0fe60d880150f0e4de41fc824100de0154051839d0ca6196c2eb81531aee30ec11a8e451c9210fc1888e2d27a530ee1ce86530cb6175c3508e37269a39ac2d48c3a9aef005494043f9802a02fc0598787274a095c01a8d771af60fe49354d7b8d420fea3c3c015088e1e1c0d993b09aef389c71b4787888202fc3b3c01500de0154737817e865b0a2c0bfcd7701450056050801500be4d2c14b817f083e0cb494f863326fe054c05086a10eca0c446a688d91b550cb6196841f052e0e7421483e126da4d5495f43e1a5a63a12196c41f0846109c21083e082ff06c40bf832d002a0a5c9a5805f02a601bc05080550bda18cc94a80a30df2201c3858d7b26e21a843b345eda76617b43c38d798d7a1d923c3c5ed1d2610dc74145ed8876111473e417f865a005414b934b02a601bc02a817f0c664e2c05186f70df2206440387890f021e1c70a832725a638ac2f6835707e64f3a3c3c015052e0cb40bf863300be054c05086a11bf61d9e18888d90d7a03040718e9282ff0cb400a934b00de01540bf87672716028c37b88190f120cb43b380152696054c0378e71064e10e421f93cd07e63a123b3c44708763a3a0bfc32d002a4d2c0a980550ece4e2c037805501461bdc40c87890e861c6c056832d002a0a5c02f81530d4237ec1888c3d26d2058c0af86bd0d7639e4009801101de03b46be8e9307ea091c989831f0c0e17cc0bf83ec8ecf01bc350844108763a146bc8e5306ae0a2c18880a3187a1bdc2f785f30d76206438d87430f12058c6d4815e865b06c41968015052e01bc02a8767252a028c37c88070e161e1c9e08d7b852e4d2c02f815301421a843b28d7b25a639541888c3d11b217c46d58e7a9cab015472a47658d4239fc72b8e9b24420c443b28e888ecf0cb400a934b00de01541e187672716028c70ac6f9100e1e0437b88190e3600540a9806f00aa4b4c1d08e2b00264e82193c15300de3a6c72b832707e63a223c3ce15065a005414b934b00be054c0a880a10d421e1c06f80c111b21af49af47878a561af43c34e15865a1d9e9eb801487e70d5c1f9432d836200549a5832d271601bc02a80a30ece054c35093b50d7a38541888e95a72230f270ace570886393a3b3c1b1002a4d2c196938b00de015405186fb0fea1d9c37c88070f021bdc40c87430e363854056829700be054c738831102c6004c00893ad048e169412c939c9ce34d2c72b843f1c571be4403878126964d1c7284e15865a01bc225839d0a56112405680b3002a0a5c02f86a11bf60c449b486bd1cf20d741fd4dfb8d7a4dda196c0152696054c03780550d42111c220844503620cb46ba8e4f1cfe39ec188828b187a028c2f785f30d761bdc40c871b0e861e240af81631bde36a61f6851b002203bc0768e15048d0cb603780551b52028c145801526960cb47264da9888236a2196c441088e02b400a8297269601bc02a832d1b52028c8fd828b1c210cb622580152696054c03780550d5e1aac0e3856b1b52028c196854f0516395a196c6a1065a30da6d4c015052e35de9d386f38df2201c3c086f710321c6c9f993ac8b4f1a842d3417f8a36479a00ac01502a60284350865f0ca606c40bf841f0de615149aa85471aee353491084b705fa49349438da925b2) (ReplayFast.packedGroup 6 0x1ae46d5843f048617c473d4d7581a2107c05f80b30142015435086f524aa05c401880e501e6095c19383df24424bbc71e8de31b9a01c417281390ea50c9e20f80151b820154193807101461be4403870b0e8a17c471f8de51ae6373a3a2c0551bda374c6b98e48864f107c05f80b300aa0c9c71a8ddd00e60b94051929725d11bd6068841f017e02cc00a8dc100aa1a846ff8e0b24424bf4700935904a601cc6f88da704b2028c01e84032586022215bc0bf017202cc1fc80151b820284350874524aa05c401880f304ae4e2c15b82290b4a1bd421f89591a9b0f0c068841f017e02cc02a8063064e37946e78071007604e46e546f58cbe194c1fc874524aa0adc05c86a1016602840b88031017e08a492982f70b4a095c9c583c301a2107c00a805502a64d8403880a30dea1be440b88070dbe1e041d1800923fa4c0403442b7817e02cc35080a102e200c412b80f301ca495400a8dc11a9a10fc15b8959836a37b46f286d38be2377215bd38b01a2107c00a8dc100aa1b4c4ac807101461be4403870b056e01542d48ded1ba635ce17292e68da7034420f80bf016601540318e8d1c7e0c9c6f286d31b9d353692a92fa987738849418dbc8da701c40fd82e502721b4a4acce5b0b5238d23a2c0151b82382c3c3934b0e891e1e00a93108e8b4bf421f931a8b4f005498e43f9853218cc99a80150ca6197422384450b4e0fe43a28e028b4f00542238153088a107c05c80b3266a17b414c80a100aa1a841218dff00e20a2c92a81710146378c07280f30df2373440381390e16049c2d382e51c790fe600a8447088a1104329865d07f238043a2d25509890fe61fc934b002a111c0a9841f017202cc99a85ed0532028402a86a10e8a49540b8803101ca03cc11485a52756018c3c1828b0fea37746e3870d26551d161fc934b002a111c0a9841f266a17b414c8df7051603ba1fcc015088e054c220841f01664cd42f6829901421a843a28e3f064e3804147807107f11d1600a844702a6107c059829901421a843a281710062095c3c388e785160a3c71a4787a66a17b414c80ee8e8b00542238153083e4cd42f682991be60a3c07743e180ee49dc0b8802501e60f8406045ed802a028406680c501a2386c6dc92831c05169e00a80a100aa1a846ff925502e2378c01880e501e6373409c812705c6494a1fcd25502e2379407283e287c3036c06f81a286731df436f4243802a02843508dff0486393a193c01501421a847008e5104874aa40b84153836a06e46f592551c0d03be9d3806380aa01cc95e93aa802b018c00a80cf01a203bc06681531c260fe20a9c015018a034407780cd27be4f8c0a9934b0671054e00a80c51b5a033406893e301de4f7c050815304860c9c3a280611ba10c9e350865b0ca60e742d485d712b23742121c153002a033c06280d101de090c32d8653086e175c2d3874484871a847318e9327c20c4435e8c3d1d1e17c4742843f07c103be077843b26aa005406780a101a2018c12140ef802a034406280cf1cc64f84031c311002a054c350806313dd03b672f842b1ccd0056077801502a61a84355832701da4dfc1f885ed062230f43148e9b23e20d2c710876586762fea076c0ef01da0a7c97940ed8f0e03b43b28327002a054c350865f0ca61aac18888e723e20d2c3b38bfb05fa0cec25b8e1691cf239c9d7876491cf03bc3b2823525ad1e1e0768765064e03bc2178429002a054c188878727964e623c3c2410d421ab474492b104f236ec12f8b0e81db0c9c077841f01da054c350865f0ca64f041888e410f0e39f49108e8508564acc96482e505fa2e023c3c0ef01da10a42178e8527963a3a3b2c0ef083e4f0400a80ed1cc603bc0a986a10cbe194c35587651cba05fc2158e6723e212dc1a582fd0ecf4a1c936476581de0054214842f1cbe4f2c733432781de00540a986a10cbe194c355832726fe0fc42f686ed086210b4740807911ce1bcc8f88d4d06964d5c25b82fd067649b2379c6a125411bb672d807911ce49aa2f6c0ef01da1a84749842d1a9a488474243f1a54a39aa193c0ef064e0fc4977842b2776395a1f8c42f1cee4f2c72b4327883e1b42121ce631c960a746ec40ef81de03b40a9806f00aa06c4121934b050a028c37b88190e361d0c3c483f1064e1bb42f68285036201bc3508311187a058c00880eb048e096c9698e33273e1af42f88765096e39ea376c32707e206c4037805501de0a1405186f9100e1e0437b88190e861c6c0a986a1062230f40b180130022091c12d8e330c4e0ea2193c3f1036201bc02a80ef04864d2c14280a30df2201c3858e4d064e396c0a98e551af10c9e121934b01da394c1f88e5b036201bc02a80ef002a0a1405186f710321e240a986a10d561bb4943926d069647c419346eda69601bc17182ed25d63772193c6bd064d0fc607681b100de01540778243050a028c37b88190e861c6c1f8829f01da054c037831102c60044123825b25fe38ba1f8c29f2696394c21d86370b76396215bd2dd1c91090e07792f5046a03be00a815300de01540d880ef1cd60a4c05186f70df22064403871b0e861e2438582431cba05fc15b934b2736392a15bce6b03620adc71b4243802a06c4037805501de39ac14980a30df2201c3c080ed07e24d2c12143f19cd6398c1fc84391c8503be00a80ed1cc6))) (q (ReplayFast.packedGroup 6 0x12dc2eb93a91b2902769aa80151b0a111c00a8129013a3672094c0151b2d027622292b7083e03b44739293013a206437b877f0f86028c2748445256e107c99a80151b3236541ab81290a6d0276223841f0f121d0c38d84e9002a362c6b681fb062237bc126809d02c638a40af412988b60e82077c0151b0e03546cc40ed802a3632050c29905850276123801103f6058c71f84e91c89005612180150d42027403d80ef26961c1c09480a1278a054a050c6a1244201ec1ef8015014203b49258dff02e200cc1fe843f0de503b6350807b014203b40b8803307f503b600a80551bf24a4c70580cf0862028c37c88070f0203b49f6834f06ba4ef46fe412988824f02077c2430d42027491083df0dea4f740bf40ed887e169a04ec0151b820274077934b056e49544ac809d01de4d2c15b86a100ee02840b880f301ca090c2f69255002a37049c580ed00aa04a49258de51b9e394409c8071064e18a4051432780aa49ba094c09d01de4d2c15b86a100ee02840b880f301ca090c2f69255002a3704094938b00aa1aac03983e5064e028c215842d07d210846e98e9b1d2604e48f8834b1c420cec5014327802a37049a583e500aa1be4403870b064e17c41fc43278df2201c38580550e1903be04e8243002a028435083e100ee49540b880f301de06d40d581531bbe37b46f28dd723e24a0c6f38da51bd218e42019337145103be12180ed01de496c0bf40ef813a4de412180ed07c201dc92a85ed0d4202840b8803101ca03cc077832704821cdc1f8842d0dd91cde03986a100ee02840b880f301ca17b492a805501461be4403870b0e6e08d497a473780aa377c6e48d731c6d0c9e3508077014205c407980e50066009493b817324aa35dc3a240ed813a090c00a8dc101da4d2c15b92550bda25649c583268da70cec0ea4327856e1a8403b80a102e203cc0729255073a4afc00a8dc100aa0c9c03980a30df2201c38583e50da617c4386d32b1ba51b4e02a83f9a656371a1f2c6d31bd90c9e02a8e511bca373c038813924e104a672f8e4b0be239aa076c243013a4de4076865324aa0e7439b40ef817e095c19340ed873a194c32d85d7257e00547058e011be616a4076832f258103b603980151bf2033c1f2409d81de4f041fc80ef0486005405086a107c201dc92a927702e205cc0798633053a03b404e81b5037206ac0a98ddf1b7e37746eb803b250647c46f48da525664cdc12f83cd268903b612180ef07c201dc92a80a10bda1a840b880f30c660a740728e6f00aa03b461d8e351bb6371471f8071027204a438687f50df635340514c3b81de18b41fc82351875353632f865305fa090c00a8dc10d421aac21083e927121d9c8f8834a9877090c9c040ed81de0fe40768e3d0c5a16e472340ed84860f8403b9255014217b4350817101ca39bc11a82431cbe4d946ef80ed00e61b323c3c4e709c6479a1fcc39d07f2495432987378cba13022f6c0a1019a033c9538db287f303bc9e0878687c300549b340ef8486005405080550d4202cc05c80bf083e10ec22384450bda054c1f0925502e200c407280f304ae1c1c0778e5d1cf6378c6e680730272028c37c88070e1608d409393731c7903be12180bf01661a8405083e102e200c412b870701e6495400a844702a610ec05c80ef045216942dd83f88e0f0a2c1428e4a87f3353474840ef848610ec9c492af083e090c7378015088e054c21d85ed017e03ba1f0c015088e054c21d85ed088a107c05f8df91c02380c6ff828501dd090e1fc80a10d42090c383934b052e0f8496882b68e0f090c00a80a10d421bd4383807b24420ff46ff803302e11c1e37a83f926f2090c00a8dc1014201543508c3b00ee495493b817107c205cc012803301ca03cc14a87451af217c471f8e7b1bca373c0fd82e5007604e4743812b0e0e1c3440b87f50e021cdc087821d092a169473a83b707a23a2a6bcd2551ca237740da8d768e8b01546f68dd31cb6392474181b505ca00ec09c81fb0e8a3a5c383870d102e1fd43808737021e087424a85a51cf20edc1e88e9c9aef1a8403b80a102e203cc0729255002a370402a8073085a17c471a8dc71bba04e417281270e1a1fd437d80a3019a031470892831b5d30ee00a80a11bfe382c15b806100f20a546d5931a8deb0e74329865d0f0e495426046b9865627a21f0c6af0d420f8215bc0152729090e1fc801504861ae40a982b726964e2c05f80b907f24d2c37a92550d4202cc05081710062039493b8173083e197c329925305c60bdc61d936d0bda379c7298d7580e21b3261dc0ad017e00546e091fd05860cdc61d8d750be2383a6bacded2666388261dcddd2666384237ac0151b8202847018e0b26da4bf215bc243056e1ae605f80b3002a370405086a108724f3421f8e031d0a05c42f8803104ae394a15bc3f9048602fc05082b726da39ca15bc01502a60fe49bc80bf0166370405086a10f0e49540b8803101ca03cc12b8327019a03149b08c3b0be238649418db68487107c05f80b901660fe400a80a100aa1a8406882b70486054c35c934b27161bd492a81710062039407982291aea0f7c91092ef1bc6373403881390146494c37c82e31c4935d69a580150896370422485c126c23a742f886f38d7a1bca35cc015056e090c0a983f926f235d2121c0bf017202cc00a8dc10142) (q (ReplayFast.packedGroup 6 0x1b2239bc8190eed1aa641386a88e6b2094354471f903a1aa238dc81b0d511c6641186a88e1b2084354465190061942190c75f06411c2e3b183208dab1d8419040178daa005a367c6cf002d1b2e36580168d931b2400b415b834e056a383c05f24a51be633e86dc8d3b19fc34e46f780f248aa37ac0e12401025603a8094812301d4048422780be089a1fbc07b07ed0fee03d83fa845f017c117422b80be08aa114c05f045108b602f822c84af01e412b425180f20942129c07904a5095603c825489ff1a8427f45018d421402281c6a10a0513f635084fc876f01841db413580ba04d2047c075011d023603a808c812701d404946eb80ee47520b5c07702d505a603b816882df01dc0b745058d4214122f9c079263117be02f91ca8bdb00546cd45a7802a36622b5c0151b29116e00a8d9287e305240eb4327837a092e02e926882b701bc074817502b5091e02e81bd0269090e121817702ea3e5a121cfc902f6405a0b8c07103620c440ad824d26521c7a0afc0e108e104a63e4876881df1dac3c740ed902e1c62051c06d019209a40218084813b03b404e801501de365c03981bb24ee06440b9928324aa00543508d8f1b064b946bf8d81050a015c0da80410252021437588190dee057c0518d99085647c46ce4129802a096412f93071b1903be00a8d9701da03bc9a587070d560d2c04e807324aa00546c792cf1b06361c02b81b5067604a46c080e7026e05c40e18d9d085649c20b8c01524aa360c02b8e3b24ed04a600a8d8d1b1e35b435086ad260603cc6bf8279248e097c9918b2303862c1c2f785f304863672077c45b01db03b402f809d24aa01dc350865f0ca603bc0dd81710062494c17b833f267503be04e925502a2197c32980ef05ee04a2077c09d02a203bc094c8bb01da4d2c00a8d971b1a04a42f88da082ff00cc1cc40ef81da0a5c02f809d002a365c0948da101de0c9c0b6c07703860f82077c015269636342f8842d051649546c180571b0e06ac03980ef01461bdc40c874305fe05b412c824903f23622094c24707f103b604e80ed24aa197c32982fd037649dc0c881511176495432f812905b9054e00a8d9082530cfc3b380151b16365c6c182e507ce04a2076c09d24aa197c32982fd01d904a61f88b9081db054445d925500ee00546c58d971b0e360c14781ab05ca03b46d085f11b1a0a5412b8031248e070c19340ed80e6016400a8299266a3664077842101461be4403873501da08740fa81fb04ae3632076c299274d027604e934b01da05fc14f862f0b763822076c0ed0622092c094809d2696005435086ad1b1e169c0a9856b17f60aac13b8b0e8ad700549ea91f682a7027435583470ad6007c0a945a7802a363c6cb86a11b42169c8f885ec82a74d2c0a980d900ea00546c7805f0d421ab414f8d8904ee096c0468b0f03b6481c8fb456b8dea0a7c02f86530cba089c176933082a700546c78d970d421ab413c8d7f04be2c5c0a98b0e81db02749a580ec849704a404e80df052e092c161432d837a0302125c015067e3642123c2970b7618ba094c0151b2e027409486ab06964d2c00a8d8f048e4f542b5412982520274196824a8df70ec4260424ba69600543508da11b1a10b42f88311187a092c40c877f0df6365400a934b1b1a0c442f88c5b27d217046cf46fb885a0d5c4728c5b0c420ea2196c32d013a0a5c97c43f9802a367a196c32d013a4d2c99a83f88deb111474c43f9802a363418883f88de701e48f246ed853a18da35dc32517150fc619283f08bdb00546c68d99062217c499245a7802a0c9a2b5c0151b4236346c385f106224f6204ec09d08b7116c00a92e31b15116e00a8d8e87fb1bec0514247802a1a846c68d8f1b0e47dc188876482bf108496a415387ce2c2a04ec153002a365c1fe9379013a1abc32f865302be0bf422d81bf048e4d640cf806f002a1a846c58d831b42361c6c48d7f00b20b94216804302ee031c53c92c507ce29ca123c65f0ca6057c17e83fd048d116e19683fda60a02721fcc6ab0d5e15ac00a86a123ee36746cc8d870a9e30da1f8c6a117122e041f38b7c87cb00546d04247802a3634188824682bf027405e9355038a0cb204ec09d02a700546c2409d80de054c04e8079052a095c013825304b24d640d883e507d200540af8d9687d3038c21b80c082bf00546d0842d1b1601640af43e5813a01e414a8257004e4d64129825902a601bc0d892bf256e00546cb815f065a0f86071843901810cb600a8da1064f1af46ce4153802a361404e8327088a054a193c2950c65054e0378153266a027403c829504a609649ac8241256e4edc00a8d9702bf00546c58d991b1235fc14780430806032c9a98088813b02740a981b102fd054e0d88e1f02a5027604e815f02fe03b432f865305fa239c18883271c7e3794746805903f603ac1728b890c4e087439c87c90e1e04ba193c3110cbe194c17e8246856f29a41948a7e848f00546c58d8327ce36820afc01502be3612121c6bb06120c3c3c3415fa66a0a6432f8653013a0bf435786a10d5603b40af8061088a090c6d585450ade1a84188889b11b223ac468832907ce39b446542438cbe194c17e80150d42362c6c191f70659057e329865d1c3e131204ec0ed013a057c0bfd3931ba9057e00a86a10cb6194c6c58d971b420c442f88c3d23ee) (ReplayFast.packedGroup 6 0x127c42dc10910b5387e283807300da1eec3b4893308a20dcc20a4e1b80de01cc0368e1712b637f42838523126625bc22884f10f761da470384189c3314bc28485569c2f147c24084a6830f061c405932e830f061c4bd9259130a38563018db89c271e943eb858f0c96125a0c3c07300e2061c40592591c23262c6f8c9851bd718046f54ded80e601c42ff8ded1315377618b88e2831701bc0368ddd0315061e0c3891f0ce237c44b784d30d1517e6303871b0eca17e2707c6870989383634382f6830f37c44b781870ce21a2c264894d1c070e24700c47f095137c60c38e011c0637c4705c3890959382636285649c0f182c4c54e038a4637c64a68df10d213806338891f0d16061c266894d1bff148c6fec47f094d37ce3b2874a9bd3202c3484187830e37a44a6851910e2144445bc8b712dd37a608d81870e4721c428d8932830f0414037806d030e1a94391818d1be51c8e6fb8722830f061c6f488711bf70c644714df189a2216a0c3c18712b60414334806f00e601b438d87350f6a1c940f1818d1be137e63868df7901a4cba6f9c8711bd3061c4ad81050236253442d84d11ba9061e0c38df31315061e6f3818712de04146fb88e30a3a1a8418a8de89bef19a439a872500de01b40c68871116f22dc4714df38d62379c0c3896f0a3a19c40398071130a186c6f5877724b220c43fc86bf0a5618ec22585649be321c408d894c9bdf375c24c4ded930a37ae30d85f89bd336b44824de7930a18044c54dd38c0e261245bc32b116e0c9448282ff0bfb1b140f28348830f04140c3894d099201cc0388dd30bfa202a6e9c1871ba625326f2c7650f21378e6ea848712b5377e3e68554830f061c08d88711bbb073442d4187830e19c442d84d70ab2376623b868a830f061c26b885a8c9f0e2491341878c9e2534338868b1016204c3c481871bb2376a0c3c64f129a1c84082806f00da153c0c38ddb823621c2278c52f09e117f63d292590932192c4c285fd0c36262a6ecd24110b5375e3c088130d153756037807303c611ec3dc8dab8f4e1262327c10511c613243388dd100de01cc038875b0f4a496424c864b0c9e0c4c3528daa9ba713243484dd190161a2a6e7c80d093219243454dcd88aa372e30584189b9316142c180369b8f1d9438d4dc5890213f2279c07300e218042fc41e38a1613ca0eec1e303ba03026e1c80d23a5370608d82de9b7b01bc03985070a3a148c6de4dbf80de01cc29385211b7b256c279894c9b7737843454db980e601c46d74db78a2624ca6d9c80d0fd936be2ba85fa9b5b1b1435b4dab8bf62612279c47b09e536a6026808e9b4f4b2c3bf47bd80ae1ef490b812e9b4b06040424da18a4a068a6cfc33900d136766ce9165079645726cec3bf078a45826cdcfc9081e432a6ccc299087618c26cbc1c101f205a22b6c0ad015618ca2b3c56d0d66159a473c08511ce075a6cac1c10269364e243851d0a7213f26c8c0f3037606440b44d8f8582363605f84708b8f170c2e386669b17362c09c81472101362e7fe8141205d36261b383650ccd361e3f083929b0b10dc1db4d8388fe12926c0c273012135fe1a086b69afb0b3c16d4d7b81c60b0a6bcc3d1076d35de06d82c29ae700e41e4840f1adf01a46b6d343010d35360e2813498770a6415e4c3785320b02196c05d065929e605d81e894cb047c07a82da92b30d441d048e7a5961caa472c7e1072d232e28b86a88fcb098c3f248bba5324b7a415c0e90219209e2078086904b154c0eb4823a51e4b7a237c43708dd066606e8199011d1d663ac871a90430d6c1c9481f806a0e5240ed2df251e1c0240dc77324f5206624a810e902f498c0eb480fa5be4d8c0ae4807888a200e1ad83b68fd31fa409a47ff8ee21aa23fac6090e3d1fbe3cd845e8fd303ec16e47e781ba02423f2c04303f2021437882488fc30d841af866682e305ec0b847db8e6a1e242aa47d981d604ba3e9c68705e90bee94c812e82e303a40b842f385e6196417d47d18e8e4dbc19a47c980c2484a031c42900c512f625e84be82e30a2c0b847c780e24cfa1acc0d106b10fce03983f28f7b10ac95547b380da4d121f4c06107d11ec60d48d6e8f5f0f3490c406980aa01a2044c06d01110926038824882bb01bc0ae416380de058a1d2c05b07490e8e02d83a2810b01b404243ef80e60fba1d0c05b07410ea602d83a8874f016c1d3421d80b20872097c057025d04ae02b812a825b015c096412780ae049a1f6c07307d9021e03680868f5311548e4449b8cda126a24fc66d093d1276336849c893319b424c424d80e20932346c6690d191a463348690892f19b424b416180de05823d0d1cf14c9164e33585928b1f19ac2c745918cd616423ccc80f0fc91d5e40787568e27203c3894797901e1f6238fc81f0e3d1e4e40f87928e9b207c3a64721903e1c82365c8070d951e3e40387ae8e0b201c3824773902e4e3a3b8c7730ee11d763b9875c8ea31dcc3a847418ee61d02393c7730e4d1c5e3b987168f131f4c3e847878fa61ef23c0c7d30f511dee3e987988e4b1f4c39247778ffe1fba3b5c7ff0fcd1da63ff87968ecf1ffc3ed4651905619423b2c82b0fd11d8e41587e08ec31dac3d9475f8ed61e823a2c76b0ef51c2e3e4870a8e631f2439847438fea1f1a39cc7f50f611cbe3fa872e8dab206436a46c99032))))) (q (q (q (ReplayFast.packedGroup 6 0x67a426c84d016200b411383170cd2184c49489350a4e14844288dc30992373e386880d0d21370e03d8079115e255c7288972926b24a430983170cd201d403b81a1020a046c428893510ae22bc2688dc30e1924d633484c90e6a1c343c08dce90a319a442888a7128e37848f5492980ea01dc28385170a26068408d8946909b0c5c334807500ee2134451892d23d6203449a870d0a0e14440d0811b125124d630389349cb3413c17290d29caf132c72ac47b0931393603d80770a3e3932721ce4311e9394e015801b023d394612283e720ce0b9488745fb87ce17ea727c07500f201dc7d9909704be4262726c4810a05392e03a807900ee09d413d833f1c931ad40cf4e4785ca3b3c119903a9c8b39141728ff1207206047d145b18b62199a722c07500ee422c80481811f6937d638c86db0c751d6603c8077062637d43ac47fd8ffa1c62721c32b118d390638c87670b1d38fe10787229c7b01d403c80771f6e42340c0900a9c7715d42c84dc79b8e17da4aec15512b9224e33182de9123224c4c9860d1121224e3008607112538de30388bc9c6b14bc2774e3380f601dc718c4870a0538be45384c9115d38b601580af026938ae0c081751f79389605880a50581387e36d87189b5736ac3864e1b9c3e125a6ddc6691b7538460bd8fcc84130a6c1008228840f081c10486669c1701c414086fc9af30d6c6bc4dfb81be0cfc15e4df18b520e9a6f6c07308561dca6f3d0a3081242826f2c28f03724aea6f1c0df037e03026eec2950581376e21b84709bab455414a91609ba718243914dbfa3be1a324c2c05d130924c66df891306ee24c26dfc37906e624726dec63d1b731b6c40847a78f4e1fb26dbc35708520f146cfcd9f0741362e6c58db70272051c84385f120d136de6db81411ff217c48024db7a04217c481b49919f3605047c1476189be1d84373498b846a3e2a4c2c061098525ee07080d91f3125be01c8403010d256e1e183a6929b0f341e490789033011c40c4933892a136a381c3cb092a1c0c034491f81ce03ac7c247038e06043a482c0ff2489238e77585f11dc122de02b92709117161c438c6850ccd105e21e8416906706a494d812c8f771e1c41987bb0eee186c2fa86298c8e1afa162c27301b6024215fc2c501560afa299c5330c521afa3eac44723f11efe310863c8f2b475c35f4751950a0c745fc4725838e155a391c5730b2113c62d7841b8ec61f521cdc5230949063624384fe831703cc0b44187830e21c46fd87950fe2379c3f9872700de01b40c388710736063408287870ef61ddc0c5896f1b7a106c38c866d1299062e392839b030e062c438439b8e46061e0c3897b09e225bc292875112b601bc0398071131618244c28deb0aea1fb43f887970f0e163c0f1836f1ba5061e278896f030e2644360839b0bbe4822278c75112b601bc03980710a1213c46f287ba8f731294330859a88370e6c039806d095a382c1b7897b1266183c20d47518a421a843a886b711c6061c4c886c3064a24123a8c98b00da01c42ff87b912f618546f6888b0fe61d441568ddd04d51ee62ff898b0a4201cc0388985126637ac3f8877b0f7236dc45b47b980e601b420d836f06f2253420ac48109490e6e039807113160e6c3e692591be10e6e0c38991082a1b044b7839b129a14446df8105123e131c6ea895b131611646f186c3120a1acc03685590aaa073c295887109fe13f40ca867f1fde12ec21a841786c60eda1cdc4150d660e6c6c144159b7e041448f806f00e601b420b896f0f72141c20a894d0a4e147c499887112b6114427887bb0f7e1da439384190d4a06323dcc39b030e26446dc888b0f72253425286570cba1a6435b86150bc91ee620b896f1b72222c1cd891f0f72131c4ad86a10d6e1854499846d12f6262c1ba8453233d36e61cd8db91ba7360c4a64db99b72105c4b7866d0f72374c288895b0e321a843bb8ded0d6d36e60c38991063624143a5c3050d39105e0c38991082e222c3a5831f063621c448281e5060a0d2220bc91f1c220e6c20b897b0c2a1adc6ed865d094a253220bc91f1c2201cc0368db90d6e17fc499898b130a0dd420b4db98736247c32e8db9094a0ddc4a6474b80e601b4038898b0c1a0ab4135874b0eca37c2708c523082a25326dcc9850c0615d46dc858f1c0f1e5c3f64de58eee38426edc415030e264436087b912b61a8435b47b980de01cc3dc81e2873736fc499839b1c0e146c6ed441788a636e46f284169c0f0dbc03680731266381c20d87910eca1e5603980711c210e6e4998dbf009e0dbc082891f00e601b44a683930a2e0d741cd8e0708350e6e03780730f2a1e443d387b5093e078c263895b1b2625ba1c8c39100420e6a6dfce2b123e386c4a68dbf12de131c0368e2d1c4a262c22c846d1fdd38b648f8e1b129a36fc4b784c700e624cc228846d237138ae48f8e1b129a38ac1b989329c57247c70d894d1b7e25bc263898b08b211b48cf4e298e32389e36d86429c4b01341ae83929c43198c2d04e1f8f021cd26dfc91f1c36253420a807300de1ee40f1895b030e264436085391b2615942b4843502bd216e36086b68f73262c3dd877700e601c46f844158a0e10544b78dbd0a3a14943dc893312b621c43d3837308f6216c24e44158a0e01cc03684c71c3e36fc438893308a20dcc20a87950f4e) (ReplayFast.packedGroup 6 0x4ba470c565130a476246dc19f1b4203cc92248d98e321ddc2fa48d580be08a401680c091a3202c3eb858e918f11fc460c6870ccd1fae30787ea917b0ddc459c5750b1d1fae1ba858e8f77180429787bb0c9619243f585f48f7714bc30087bb112122be1bb8e1291571ad43b4c19f033a012c048441d8e321da420e48a78d0e12ea451c2d3022a0b7a448c5090a5e13b243fc6190af617d243ec385071a00da0bfc01d02fd0256026809490eb0d1c151863c907f24a4035407f80fe20fa439cf2d223a0efc88f486b8c4e16ba41fc06b107e24a42f14863a21a44842f8912a907f02c4016822702f2218c460883f1319218e0bc80b3016201ec03c886322a2462431889870be2464a431c0b102f202cc31880b1005a089c41f88632325219e3cb87fa90c7186445e483f843644a21f5c67d0d861a6a035c06b07d623d40bc889b0cea1a3441f866910fe370c405871f11de21fc05880a500ea01e416082ad1fbe09948a2483f90c6236c42888670a1e146441f48638a22142441fc8d51c9a2362035c32b00d520de2ce866305b51d6610785928aa3114c31d43eb8d8605e405880a505820d1a166c2cd1f620ffc7d642cd8806102483b42cb8cca0b72040c6c30d3901ae03588c700ff1b0c0bc869c80d705e4716807b10e6154441f832b10c622bc435806b1b2622aa035c8a70a3238dc18b866902aa11ec38d87b50eca078c277842b02aa229c28c8e37106e0c5c03a806b00f201dc46088bd048a0fac7db903d0eb201fc04081b70c9a0b3416585f70d92187c9a8486b9c9a22ac0aa807900ee429c12288bc907f3914428807b00f220fc290892d12ae25cc12283e72299215e3c08496907f21444a38857115e19d403a807703420414719868f12ad1546439855102f20cac2a383170cd238dc4318e451c5e229c28887350f021e2441f851100ea01dc43581c7033e066c290887490d7144403d80750ab2155c295887d0a42228c455847b10d6125a43ec51100f601d403b81a10a0221d60828e57115515460bc88750656229c72688ab02aa05cc2a380af014a01dc2a8883e90eb21cc2648515062e19a443a8e371b9d21d618b866923a6202c448871e90d7103c1ff8fe88aa307ac0e6908e82f338b41828e430aa205e44358873865621f2435c07500f2211443a886b11c222cc3048e4b10c60c6443785190a1e229c72688aa90df19c4702486b908a21d4058802d044e0cfc15189291c9619d449a85ff10d60c644688e531c9a381428d850f125521ae33a807500ee21bc43588730d1a15d440588110fae1b6c2c786430816103c702830b1c4d24d603a807904f524a603a807911c121d6058802d044e01d403c88c110ea238630a827a90eb01d403c897f10ea09ea468ce3d062224a243ac33f00f601d403b85ff0d6a067c49c899310ea15d418c851b11a21d9c2c7836f06f22544726895f02aa389c7238de691a319a438c484580ea01e413a424390161a320bcc55110fe05e471683051c86226c33a80b1005a089c34688110db6392c433807b00ea01e413a827b05460cfc2ff8e3d125223bc47582430be218f20bcce2d060a390c44d855110fe392c433867512ba02c403d807500f200b403b8e531c9a23642878227108a236c36285230d6e17fc30a88d111d6238447783e70aea09d43468e0505460cfc40588110fae1b6c2c7864306de366c20781791c4d211672588671ca6393446c850f1bf6204c3c48845039a135c2ac88ef08aa23422a8c3051c86257471680b1005a154444d8227126a214446d8dfb1c8a202c6f088d49c8b01d403b852702360682428c07500ee21426f0c7a50cea01ec03a80771bf6144426488130f1221146f088d908f61a3c24b81050336071c2ac88d107fe103c7d782e51fad37862908e32926b370c3348867063e24d446d85151bc237ee33a868c8df71a0c37d4dc38c0e23aa49ac86700f624d472988d51b86364c46c4dc391a2020c03d8075108a23ac08483e71f2d24d636286751c9a148c46c86b70a1e0c7c2ff8e04909b40440bb8f888aa30c147218e2d109a154472280b1005a089c12c807921a624d403b8079212e02c401682271bf6370a722c0b1005a089c12c80a500f239147278f29046e0b048854e4f816201d403c82331cb23b5c7558dfb1e020b940bb88629c8b096405880a500ea01e403b8e631f6d15460588259014a0b042a84e279f460b947da492980ea01dc72245518aa21acc71683051c8621341a58245015e029472789290a3a07aa2a8c551067e389c72780b1005a089c03c8077213a429411a8ef29c4f0cfc058802d044e01e41888e271cb23ca411b910a9cb308cc1188f3c9c4f02c4016822700f2434c49ad0df046a3c4a436c51b1c09154671683051c86213472d8e5f1cca0c5c12c89351122154471e81551ca639344ab88ab0a2a39722a8c31700f2218c43688750cea0ab43468e05218620442a88e269b8739646e188629ccb091471989289cbf399449a8e4f9cbe393a732c0b104b2029403a807900ee3edc84b8e6384d20b048524e5f80ea01dc131825b1f71397633a8e058cd2381272dc6c504b202c405282c1069538f603c8e3d1cb605dc0bd90149cb738f403a80791f1a05d47e24dc380ea01e47e78177215d257603d809c926b0964712492992ba21ca426c07500ee2134428c52503ca)) (q (ReplayFast.packedGroup 6 0x205c72c881c902f3a8c49b881d079a3a1400a8143019a00ec75880e70352205a758c06100ba41f2751ce851f5a207400a806100be0174898907b01ce38bc19b82e526653a1600a81731d0a02d401281689d0b05cc03080a70032023c7514e599cb20184742823321d120760308015103a3db24a1c181018e021a40ec061077200a400c881d092212541c98f5e903b018402e8edf027604144a1881d1d62029c00c808f00c2017476f813b020a213c2938dfc903b018402e8edf01ce3f3c77c81af103a3f227e7c0b5004a49124a1c06100ba385c26185391cae250c26989529f9301040bd810e9f8f00a400c852307253f1623f84aa9f7b02e405b8634924f0ee44934fbb8d2236e431d4fb98d061312044c26901113dde3388dd69eab3d547ab83cb22ed3d561e283bd1ea93d6611a91589e5336e499740158abe0052780c0611eb23a7674e83c50786462a74ed183079a4602741d199079646ca2eac3bf078a469a2adc3c50ab5157e29589848ab70f0c8e04015877202dc74e85d51eee157c00a83c3077e0f142ad8e831f5a462c8fe856e8ab73ca48d2855b233d3a0e7bb80151f5a0f141e1805f227208d48b640159d3a17547bb855f00c23eb47408015079a3c0200ac0611d8a00541dc91af07923a0c8cb4e59854608d4742455f816e01843628fb91cc63eec2af8e589f7701847179163079a4592731c6c5016e0f0c1e28e630abe38bc8b64e639cc646fa7dcc05f1f720f0c1e28235227a157c89c4fb980c2017c11a91350abe3a027bbc5d51d3a0ee40308f111f5a3ee47b68e811ed63dbc1e38f5f1e363a0c3628e2f1eed3ee67ac83b9016e017c7dc8f351ee60eec7b28f291e423ef42b791fd1f753ef602f8f350d8a38bc7ddc2311e9d3ee678883b900be0f041de8f331eea3d8c78f8e830d8a38bc7d8c2311e993a0e7948ebd0d6e16647414f5980c23d5c7ad83c11eb13eb61dc8f0c9f473dbc1de8f669eef08c47a44e839d6e3a0c2f04f298052006425183929e2302e40148949a7da0272493c931124e0dd44a44e558a163952786c0b9014e11c2780c23321f53af601480190725175678085d51d7a3c441e183c51e520ee402f8f0d132644e2788cebd1e02175402f8f111e6a3c34794ceb712d93c3672b89770b5716ac2d487958d161e544044ebd9e02175472b8977077202e40538943099a3af47868f65077611d47b94f0d80be175472b89771286133475e8f3500ba3b94030836f0d22202c3d2849b08f213043438f769d7b175472b89771286133478083b907863af2780c0611e02112c7408f111e193c0675d8f009e23175472b8f109e03018402f91311e023daa786cf6d1e0308cc7804e8180c2017c8998e8122613c0687e83cd21f53b168d883cd23653a7678680611d8a3c0474e90289e0301847868ec507723aec81583cb1e024092786cf0d0baa3ca403388549eef0b944564f2987723c341df83c51bfe00a400c8393204d3c367948e571d920ef47868ec29e53175476483bd1d863c34788c85509b225da786c3b91e0300a400c8dff07253bce3c192b9242a4aec00592de9d770ee44c945d58a8e175449b83b90172029c0308ebb08ea3daa776c5750c06164275dc5d5077202e405384751d753bae2c0859c9dcf198432a84c09d7724dc72b80b9016e017c7998f7309a63aec4c785a90c6a3dda770c5eb0bd216042d04ecb8ae6163a2eac5d5078a24dc1dc8ebd8172029c02f84751d2f44e411990fe8bab395c74b8937077202e405380610ba93aee26984c712a63ade3418e6a8bab11d48d745d18baa19542e84ea5816a029c0f84ea39d4642440bd8fc69d4706040ba8fba9d3b0f34030902a9d3704f48004e998ce21afa74bc4d309aa217a74ac4fb0a8924de22c8451126d3a4e0d792729d23147c35b4e8f9d1e3ae474f81771d6d3a3e7478ea502f63bb2747c18102ea3a8a092c12511593a3628885569d17115442e47598c221d62092c459117d048e092812324f9369e6d380869d13185435b4e7b846608d473d833f21d91d2e361874a9d0f0acc19e4e8580c2017c79890d7046e444a741c67f1cd53a06030805f07820f347984e7f80be3ccc86c8237222939f611882331e9d399673e8e6b1cc939f642a88471cd6131c4274e53817202d4030805d1ca6151273dc05d1cf3415c790813d216939de75d813b1da539d676c813b1d7d39ce02f805d1e6a39c682f813d217d39be02f805d1cde3b540a38ff69cdf017c0a0813b1d7939b602f805d1e2205048264e6b80c20174733c47f0981399673284cf09962462732c94309aa2452731cd7b22dd397e39b837c9cb722b410d896c9c7b38f441e4e599af6459a72bc985017202d4030805d0a8a19fc729c4870981393e7ad813f1db5392e10e9267025d391e02e8ee71e1a04dc7654e439232211c0e988f69c7b086c42c4e378d6e149c1c94e2f816e029c1614e2780be3dd489d82332201379e11a823321cd378630a8e2105b5370e1198f749b3716042e949938172029c23a40098dca1e0c1e183a1001201a24c6c6610cca082a4c3c521034525fe1a883bd07411de63bc878a92e7483c1db495f888a0eda4aec0bd015a07c231bc0ad015618da4abc35d27d513e627c924492a3490c113494789d2058a3ecc1af0fb124e6244836b0ccd24b627d922092570a2410e48ef836a) (q (ReplayFast.packedGroup 6 0x348e691850d19e146ce6958723169936fe3018dbf1165215e308871e8fbb215c3ee51a58a16145c67d51998c4e19dc35f47ab88f61eaa8c5c3791c25462610791e0a303142c28b851119f145de2648bdaa2df181c59347818f021f728b3c5170e31458e2888a749c371d8c40448a7890e229a3d5c66d1c351c5e3d58717029d457634183b109754556339868ca28b180c8a251518af6189c2fa514da29a18443078b46a29b2da43098d10a28b181c3028b42a27b11e424c47278d52020c393818ea26b11042eb5131a26244d455b8513159144d628a851b19d944c628b85110a322aea88acad30a3633da889cc6f0a362a62887c4350ac9442e06e808e8f031e0424f50fd80fa09f287dc60f11a143ae1b1843d07ed43a61948bc0a1cf11ec12150df8aea180c2c8d20d0b2123662ba860311b1400680084c2a1b3073c0e58a3ea1af1a0c2eb5037a06e2a7a4dac1cf1369434e6ec85568fdb1fb43cb88b2a19736442b44925802a249247bc01511ed248600a89209bbf1edc6ef50c38c12373a85ec029217942fe24480369b5f180c6d750bd81724faa121c57b0ce6201412150b3893a42be3c087dc9fe319cc7f8887ea14b425c6fbcdf7105d428e3308655097542860e080f902d5427692c90998ff218ea84bc6770c421afa84acdd30c7a08c42d74d3b9a7634fa848c67d0b99423e6588621195534ee3108d3a99c7186c3138ce2a11b186c3138d3ca10f122c333508182121a3a6ebcdd7093d41ee264849ea0f302ec0f8447788ee1a4283bc61b0f2941a61928c5299cb1ebc672483380ae20ca833c6090d5141367038590a07719c48f05039852a0b0a81bc1cd140d21a600a8868a05f36cc6f5502b802a2452741c6010c06355a46dc52511b5239e06388e6801303440044de580b237921f8c0cd07e11ef60db87bc80c703440314ce1889633820c4c3190311022602180888bab175474147bb8c361eea4a3c1b3128d22f630188bc9be310c46f848278196209a814c0e31bb536960208da49ae7032c6b947c785161f1a1f9c42907e51ece01c87b285d3080c1744ef988423be274ac1c31d29409e0e18834928701044a1487f8c0221fa6cac0f91b29360606e8d80a04b1a840b7803324ea02f49f5809ca04319a48f544f9838613e280bc6c10d3906660258198a02b1ad435885649e97111c14e80c09e3b3d2c78e823521d53d2e11882331e95402e22a8554a00b1d3c1355001914e0c9a391c20f0c221c8a39dc297045908ee107861104761c8c3eb873a9ffb4fbc001800f1b3d3fe600e803307290ba6174822a9fef18242c74ff19b661a2a7f7c6431b721a427efc66505f13f5e36f80689f9f0d441d24fc781ba024a376c4410dd924ae0fd892a8ea31d4418a831915313eb62858fac9f7f3efc7e38fc98c1618246884fc79f7e35843078d189f7f180430286031a253ec65a9860d1a7d3eb628c8517157138464d589a7099a26e2141c2831c2242527a8c523094d3b16516850f1355396607180df0acd33861e18e588f5f188430d8ce08ab7156c7ba87af1ef5156e2ad8ec49e73219c31e44f9820213e2792c48109fd3c360e1818a8313143c0c44f018b1200da3cac6710f293be61a983ff07d93b7e2dc895e8def080437b4ebd837a03649564e95887e3a5275dc2cf12713a9607882eb026918be34185cc8c5b18b405f862e89e315cc6e9862109e13a8e14b82289d3b0f1c20780450196108c1a8897f0efe4ae439b879f06fa132c22f4e8580de03ac0d7927c9d03183c2c748d18ce615cc468868c90ab11cc1eb481790aa132472b885e802b005440b83b91d020f1402e83c31e1a420a740c05d07723b941e08f0d1dc5398e1188ed29c6f0b3c16f4e0b817202dc31944978a1611ec24b49939e723d441188f24926f04146ff483589f605aa1cfc1a91325049699c87491c1500561dc8125102e00541e183c5077e3eb48cf8fc700be44e449b80b70abe0e7c2b7883523fa45b241ac05f046a44e21cfc817046a398a141c18102ea3efa092c3b90172029c23a8015102e0f0c1e2805f1d2d005640b8015020a04941e083bd1f5a3d8c14183b9017202d4030805d0052006426183931c2e1512141c817024a0ef41e08fad1ec6005409d893707723f1c141885f0d8215bc02f8f33016e3c7c8fe8fb08507049400a813b020a133475d4125802a205c08283b9024a0a0c211839f08523dcc42c8f711d6e3b7c4278f6506e6212a141c125002a0a0c785805f1e6a0b9441a499381a622da41ac8350352039c1dc805313261d4c06a8e369327017c1478f3485070ee440b8ea31ee60eec7b28993126e205c7518f73002a039c09284231d4a017c79a8053067e3d3c14180d705ca06d441a8752824b205c1dc81251eca0eec71bcf0d1ee5049600a81371e16017c79a85ed126e04141dc80b5014e00a400c8f0d1ee63a040f581f106860b9471b83b900be017435a8ebd094e049432b866505f93a061dc89939f8e00540828dfd1d7924de7d68f00903b06dc96f4817903a018449b881707723a747428992926f205c40e83b900c224dc7409165079a3c348b14e819d02207276fc02900320fd470b83929d030ee478682351d013aee6ff884e9d630abc18d833c9d473aec742c561130939668cc83c9236124de05b91fc902f2074030805f102e42f411990b2902f) (ReplayFast.packedGroup 6 0x4e56026804f0335451e03b8075228d4e4e2ea8f7aa72304c49c7c4c126aa12fa9c6c13105f14d0699a9340a717195c32c8102a713160c1c3859aa6db4db4638851718fd1eae28587aaa70349fc37053798a424de29bfc1e51b41274619289d0a4c31a142e9525ba4b64982999c38f26654df62c2859ca0f302ac83c53799c664c0401b52ad8d0e4ab289fd1031ef608cc89f5377859e222a9b9c53903194db6285850d18dd120e1c3848309554d8e30986071845421e3419086a49f493c699851319ed493e28885171a19451e05280af249d438e922819e9fc301ec9b14fdb8d424db27e8cfd1228e3f8413190ec9fa33f4412d82691fb53f467e8825f21c54dc6194832515dd4db699a88c0a6d314442898c6ea6cf029405882bca5eb037c0f8416782ce4bd29b2c29504a5230624388c0904f0114413536386ba00da9a2d345181e1334615534589924d12823c3fb0b060d742d04e9ba08e406c74d8ec8a6c3039c96f535f899227b2823d35b1dca050c823535b826e04e47855161846a45829abc32b18154d262f8824886d30da49f5525ba4b6134c9a4535588860eda9a9c2cf0fa54d3e16788c0a6031484247816726024a0428153018a424c0427f83f702ce483a9a6c16509fd4d265d28ba909922ec2983c685266a199a95fd307257d4d1e1928b7aa6270d6c4b94f1786b64cea6f3d3131e2e379c86a534589a6302a9a1cc8b064a30d29a0c687210d439e164866921cd4cfe2ce86630b06161416f933d822200da99dc2d105a600da999c38726654cd616a9334a5f7017c97d47e7809a1f9a99bc0bd076d4ca62439300a6274ca4989533585ae00da8abc29f0451331e8ab8a1309ae331a8abc4d10992285a855d157062242aa999c11b26614afe603832b1741498e2959300a1e7449487982331eb528e69318a39257e34ca998c8a305be0b4401b532b973a189c5cd5329846e08c4796532582360b82991c68709160b5c333531f9eba456c11a9128a63b0b8416f82cf060d4c6e343866505e949869308bcca63313245bf5313a222379c7a2531181a23ff602d8ffca6172fe41958b92a60f0ca41928b8c90b7149442d530581ea03dc33353038bb219f42e953018a4213f297ec0fb09813a662298e989cc3398471452fb80ba0bca97ac48f09fd3a663058e289bef37dc74c52f38a4a36b2977c6711b7d333666684cd09a22702666cb3309b2271251aca35099a134450d4a35999a136451a52eb86ee4b22974c6830b9d43de2608d4d09751fae2ba87eaa1e317ac8c84887802a221a870d0e121ee17c487852e78aea17d2972d13f22e208d47bd52e38a16145c67f52dd9a4e143467a4e3b8ce238ea96cc61b1b7a1a42468c36f11a14b4e1bc92d2a1331f5c84c44ef89de1c6a96bc30705b537ce6f9826a8dbb19f436086dca5ab4b54285850d19ed4b5669485171a054b4e1bb8cc2a59f149c2534f018d06199c2c3c5871e01477e8f28036a38f19d486f51899bee48aa71dc603041e38ea86fc5750c064622133c61b04cd42be0c883448fdb4c7c22f4497a15e125a133c6110cd6099c38f871b21be1fe43b2863d04b64b32140c7ed2599049614081249c771a2c8ef8e3a99830c1c16e47df86f20ddc66047418fbe1d048e3474387fa1d0c29b51db860217749014267841e38ec43382668c5318a42fb504d8c92476a133c5750c7a0974133904d259949c638f876d24e14b362ba85f6a593483445952c58af619ec30c914d843616ba8a2d14522994b0e25f84c108861512960c29f12a14afe26a8cd0a57b0acc7f752b785662c7295ac76d0e794ace26b92a89123142444852b18cfe0c0434f52af855a18f27ddc61b1f754ab62448666a55710d496852a988aa4a9e1568feea54b186c90352a3a4be1dfa3fec2af0ff913be3da84eea543045c16f529f8f12200294dc2b30c794a5e1c6859ea52b145c6855293855618f2948c2ad05662c92943c6b106994a1630d86790d7d4a0e38f930aa50310fc1fb527b90221dac2d74ddf8b02377a317c62f24ef0a7c113527387620f6a8c0c5810b3d377e1d8862e8c7f100c31f4ceda30233b2448cddf112149c6157833ca3bb11ec8ee526f8c3618ea68fc01f006a0e4a676cced0a2614246754ced99da143468f48718b0221c271ac47b1c6949b693686050c0e2d02936cd090c262d92931d263147149ae26484cd09a2285a7d8cfb10c02181c5aa5269a44212ea931c4cb099e3362930cbe3098e2ec27bbcf77093547ce19391f2a4b72f0c2668ba89473291c50f84c71471211e00a8846a0f7144483d4f59a24a3d647ad52558af618642fb52538a4e11fc9ad52518b0a082a927c1f1033d06860ce81a101b207c2926c29504a1043e087926103ad492e1ae83f6a457186c74c522787ce1eea8f4d1e90c0a181c3008b4896eb2dd4302860716952dd65ba86131a3548662ec869ea42716142c08972a40f36f499752018c4218ea8fdc71f23ef1db419e51e9a3d234643098b72a3e314542898ac0a3d70d741fd51e98c1618345a351e7826a13128f2c6850b12199a046c04b01b602328ecc6610cae088c2eb51d5a3be1a2a8e7c04f0729373e3348dcea3971a0c333516f8c0645ba8e4d1c9158a144c57151c98a36145468651b9a372144c28a8abca37f46fc639851b153946fe2898515152d46e6682851b15b5)))) (q (q (ReplayFast.packedGroup 6 0x4f061e183bb1ecd13d627a93c0a82b146428d8cf0a11311fc8e5500f88aa15627ecc47b021212627dbc07b00ea01e403b80831fb23edc1f3815511d50a0e141900ea0230e246c150078d66451a7e1c6a10a3a1ada46cc66b11b13f0632c86630b99226e192889a909b21348034f3d9f8242240bd90109d5705ec7e14ea79d563cf4753825b1d593cf612f82631e29226e194889a91c7238c76b4f1382ee075a755ceab1e2609a479e54138c36395aa08c6050a361c7aa07d40f15121444542540f8a2a14646154a999902145454c51d5a3aa0322a06d40d0a1e142c542540d950e1464614540b8a26146c54454098c2a0e3c2d0540784f6501606d808ea80718046dd5401863e145438f53ff86f203229fec6090c794fee3048dbaa7f3178c1ed53f78efa1eb219cc33920914fd606e93f3886a11c29f8c1e50ad14fbe2a384728eeb1df43ba4da7819641242018da6a7db15cc72053e981a21ec2964c60325914f9e69684d714654f8e26484d114814f8626484d114894f7e34282fca5d30914189514da5d2435c1d885ea8cf719ec8a653dd81e6409a456c2a311594bf697e90f6a7b7114c71453d9809e4c729ebcf0d09f9384e7098dd0903f007c40f53d58e0e4e6e16882daa683185477551198c2a167286ed341006d3a46223939a86d3121c1b4499393263a4411a823321dd3a4686e823722311de63508e90821f039c0d4810e86ff0d4c1f7877906fd4f4e4a4835d01394f466ff8523235b013c25251378a4e12aa7dac18102ea3ed25cdcc0106562e6a826c29d04ad1ed629791d70f6a413435f50718cda146438f5013a26e46b42d491bca01340247c5500f9f36403c0bb901aa01340240bb901291fb23f43214e51807a01a2727ce4f029204f48384ab39ca22aca836d3d1029204f483653d1a7a63b627a9d3d102923d4a9e9c13f1e9d4f46790813f1da54f3e116822905de490a9e6c02f07294f2e07592dea79303ac0ae53c7840e095a9e2c43f09f6255a9e0c43f12ad25d60d4813d12e94ef62da8666a7771cbc0ec53b981c611c29dbc03900d1492e21a924aa76b1b14291856e93672b744d981d315414ece360856e904b035441253b18b0217642ce53af84020a6c11341a1834206f40ce53ad85324efc8fc450386d6140c27f859f27530d7494053818866109c2aa533980ae01641734ef98c763be496653118d6209da981c6250a621afa887c29f045914ee29d910f09f94b9e26885191b7511862108460a41b1b04904469f8cfe1a7a900c11b247d0dae33084ff0a060dac94047178e2e127a8b5c6650cb212fa4e2d16b138e13244e2517396ae2d9c26589cea2d7135c2688b4c8f8714dc0ae927f0f8521d63fc88749bf3114c1ba863b10ce3a024b5cc430fa30cac5ed45ad89161302279c2ff247d139e18c871e87db19a418c851b1bf1090e17f8d7c83fb186c33886690af64cbc6fb92071cae202c40881b905660a9c15a92590ed61b6c279887f0bee16b42d792010856016c1ab821b0dfe25ac0fe80ef0612090c6fc84e708020fb20fec30f03fa1f4499c48ad8eee22b28b4c61b06960a8c903509da13a17d28b2d20b24d11e363a4878ca237490c11550d38b8235e284ac03b01d205d4066815d270201a2837c42f12fd415e211897ea09310a41ab83a0a03b03a40d3815c9adf0f2c2048d6e87e315340d683f0a01703e4813470380761c0a801c1b7025d3c9628f8f249ea704f482b4e5b8dca01a2723c05d1c8e396c80e813d2005396e09c81432091382e33f890c9b73144c38f45ab8b5644924bbc513201525d606681d525c201a24b8c3bf234125b69068e809233144426490d291fb36e434642f980be0174331865505f122b6459824104ed0bce70582f28c831604030805f26050bce3208975115a25dc00a891911fa25b4310805f05e6396c182912a85e7017c02e830305e520be2b98609105a20bc41887d70f321b6c84a48fd80c2017c2ee85d0915b19044ba88fd12da19cc346880923ae204436d876b1016496402f805d212e18840dc8e5712e20cac4568f3b85fe0bca4b8c05312e225ae31086730c0221fc2bd85f72402481c21585af03f625aa72bc2ad0c1a481a47ec97500c2017c47e90d692d7035c09248fd8ce2005448c805f00c217442ed896b0c1215c48f089710c36481c11b82311e7519064ba88fd0566190402f80610ba2005448c85db12d618242ee8977240e186c4b8464192ea23f415980a7016e0b0c4b691692236086472b89770bd219cc1dc868d1022202436d91d722ca018402e90970c4245ac8378f530c8206d421781412621446e4b6897511fa0acc05380b70586017c310911aa2cb0acc03091650b5245ca8b4c06100be45d48b485a9223113c633b84f08013108c0044d9f826e367a966c60325cd22ce30192cc8193180c4594089819202229d3c3d3205136960638da4a6e714749b941678a42059a9d2c61526f9105628f84148247015c09148bb827622ea3a9c0570ea53bce02b8ef29b3f06a49b047b1879200fc0344005827a00241e192150f62004c0028d9ea74701bc74948578cd6215a9d0c2bb057203029cfc50d0e194e760279225023d48ce02783928313143c23d8109093248cc0c4539b8532378a9ccd3991ad6182c68d53998c02181468e5023a0463d6c09c9070a72f09f413d82b904ad) (q (ReplayFast.packedGroup 6 0x434c7cf45bf8062069409382970b7d18d674f82fb242a1b9411a86351f1e026c093463581f23e7c1e983d1132251847cc412b81f23e0c072899102550bee07c8f8301ca23ba093c0f91f06015c3ce80e50066049c14b82951f163e340da807105f64aeca2a8f99289e0edc2d288ef0b8f499c495412781f23e0c3ce80e50066009401581a51b46030406180df1d3e3e1c09e81a9024e1d4c90a806f00061b947c2806901fe04041dc87c91f3d16fea3b8fa10b9208a22d8c2970062517a126c6cd01fb0b8c11540f981f203f47c7829728b503f6a218f8b006203ec07e8da31f3e3e44176822b0b7e4ef207cc0f91f0a0394018824d0b8e4a2c2d8844708823e747cb894706221d1a2d8c24d01fa03ec6d186350b623e7a31ac6350499171e126922301f23e140d892171f16016403780fd01f61e7401983fd0b8e3e744af8423096e3e524afc03301f603f412680f91f0a06c4037879d242e3e2c02c922307fa00ac01281a50b8e3e747cc83e128d9171e6d18425085e3e542e3945112bd488e012802b034a030ca2a80c108763e62126c025005606947d0824d018651540608f99087216da3a3c2571f1909367d080f91f0a06c490b8f8b00b201bc3ce80e5006600c412b8f8d03f60c443a3824d0be23e5c91183fd2516058c270920b0b6d488e07d80f9086610c47ce92231f291d1e037879d01ca1d1c963928b26a2058c218842d09c23e549108f96a42f511c90b45cb8b8a172c33352178062089a3cec79d05263e8266bc12f242e4122669c3c31d3d1e763ce827f0062515c114479d9f160a247c6827f0062095a36bc4171d3e152c21294551f3e0f447c987b103721b7c3e0853709c2488225cc0550a961094a2a87730f3651c491084e10e8508066d194291f3a3e6c2a58fa104023e341468071084e515401a86d7076e434c1dc8f931d3e01543ce9221090e490c25c8f83132206dc94687b08f3b109c2258f97205a51c42f883530f391b5e7d08f8d051a01c4a2a843d075e3e5c2f88e9f0a96109c02a83cd19ae364c3d78cd308ca14d436b51e58bc63e7a8ecc2d523b24792a3bc427086210b47cc8f951f2e01ec1f45375836a04f4a3b94630dbe4a3c9ba5463a8aa518c0345477807a3e22a3ac1b903563e747c380df28e9379602c8f8d00e21b7c37187731bca3e747c89475836a3e0c0d88f8501f206ac7c381a5067e07c4a39c539248951c6a2a844b1f2e40b4210845ea8df138429b52f785324bdaa36d4431f1d51ae066814900d1516e9c28e9ea69306e41e194550862016c146807107fa1bfc90a935d269251ac2d48f8b0e760b8ca2d8f832842400aa35c071051a10c402d94550dfe4d744ad534980b6515437f935d078616941d347d5851a4d22181c5a50faa3e2c14b873b05860b04a1286150bc60c0c7c847d58b4a16a43ea8fa09de73bcc1d054699f16519e2e08f9ea8cb49744955463879a3e6aa30c7b11f2551560688e9e87770eec4ac544b800a3a7a0d2ce9f034a4e167c5891f84663e22067c0cf1d3d20ce2e082288e231c449ae83a6834b069474f9461270a3e820d2c1a501763a7ca318229041208b47c493851f1a0b8c11b944b1f4201c41468f8f1f0651946bd88331f323e1ca2a80d10376247c3a954639f3e16ec7d094631d3e02a405d8f89046e3e3c16194659d3e3e4411b8f8f067e20cc7c35385a70a3e7aa30d461027a518e7c181c50b6d51867c381bf0b6d20ce7cf8e9f019a069405d805510660b8c9d7822d1f123e342e085bb1f2a3e84218944d0dc639441e28f9a90673e7c74f80cd0176368c9c28fa1052651847ca85c1045208247c6942900e23e742198832a8c3069414984311de620cc038800f1f1a0ea42d28208a8bf0b8c113545d9f32038c11b8f8ea8b70a5c116944b1f11392e210835307dd0046211879f257225fa006c1b500ae0b9400592bb0d9a4bb4008821c8017002c0068e4a8fb309fc14b8f8b03f60b9410e92670fb151667d080ab084e10c4219842d1f323e547ce8f970762488429c91fea8af16ec7cf545381c63e64211842528a63e52a2acda3084610947ca94291f39514e25b8f9ca8a33e64a27c3d31f3d05a60b48f84a89b01c414592baa89708cc7c882ed1f15512619f8f90a88f0bb47c8544588620e9aa21c2351d3d510674f943f846e3e22a1ed43d1f0e091c07c81b11f0950f60d38d951f0916de35e8f9c8b6316dc2d8543b8bb649ae30a8ee09dbf0f4476f4cc7998e3d941e1919e998f0eec1df8f72947328e4517ccc724d613642698a2e935726ac4d784c9137127264e494398c26289aa1bc60f138550d626884d71a5550ce61a84cb189550c611b9102a0d341a4654542fa85e2e641958bfea85f0ca41928b8497372e6c194942d864a2e1aa15d37115e20cac5835429895e12d49215043a18e3c140a09042a5b72e5c1958bfc9fe705040a381491fe53ea606692da9f4b3e94131825b1f513e967d2825f20a145ce4e29172826704cc34384bea69b14849a6502da85240b42048f98a853103c1ff8f9688c30ffc23085f10f3b1e7409083ee88c30ffc230542781a20f342328e6900d15096104827aa84722dc779942180260e8287ad0f5225208cc7ae44f7838613dc93a49d193a2274aa0fc325283b0ca45c1541b84520bf29a3c329268d506618e83151501505e18d831d14a9) (ReplayFast.packedGroup 6 0x1bf43a487c702d10ae605f8da3058635fc7c84007800e3e2c7cf82b901423e842d48f9507c60ae481c8f9f057202847d080071f1616a47ca85a50606105c7cb8e9f1f1a0dfc7c98d79017e0b0a1bfc5f1089610b401f83c9205a0dfc2c685e486070ee40038f8b1f3e0ae40508fa10522069403083d307a23e647c983031b6a0f847c68f9d00e2111a1f0c1a500c236d474f803f1f3251540038f8b084e12dc4c88de500d10c0e221843d1f3a3e5c03984468573001c7c585a51f3e3a7c15c8c3705823e8405f827f052a16a47c68f951af23e4c01f8303076e105c1a78f9707c20f8e9d38f9887c310b474f945507921ebc23043039f3e3a7c1dc83d31f323e6ca2a84271bca033ea3580ce8573001c7c58f9f1d3e01540d282b907c23e64a2a830307c63e5403083d11f2600fc1f48f8d00e20a240fd84471f3a110c060807700f63e147cb84b708420d4c7428f82888f0f447c98f9b07723a7c0dc84b887d301840d283af1b690f8e0038f8b0b4a0f8a181c0071f160ae42d283031f2a0f8e2d4862d1f410c0e2d281a50606110c2db84451f410c0e030830301810f862d28f9f034a03f47d085a91f2a10dc1f483d3060700bc1db40078b4a0a5c104873b000e3e646bd82c104f6185491d91e4800f16947cf82091f1a06943168fa1052e23540038f951d3e4d241818f9c873f090c39d4007852e3a7c100800685f7490c114429d850e4aea14dc423035204fc1e0829b001e508a14dc13f078206a47794201853611147cf820110650a6e11781a511a908be117873a849b35347ce422f81be3e1c0718f9902db3e4417182ed26ea3e0a0b1c03d28d63e1c11b80df1f1d04ae2dc863081fb04ac74f80fd1f1e3e7c21d898b01564e0a095c0fd1f1e3e7c21d81a5043a049e14f85bb11a904061ad8ede81fb3e7c6cc85bb28b503e648f8e9e819f51247c34057835a37b2006ce9f001a017c9c2400d801a0694005829907c10036001802d003600bc03d8f971f3e10a47ca85b907a625ca005d4411f1d000e01980031f2a03f47c2800b083e10bc2148f9d1f2e13ec9f5400b81fa3e1407c8f830f3a0394012802b034a002c7ce80cf001a3e840b184470182015c7cc897b02da3e1c7c78e9f027a0e7a02bc00d1f4204047c5800b1f3a009401580571f0e3a44a364057819e002c7ce805700063e5407c944b1f050036067800b1f3a03e47c181011f16015c3ce8003001a3e52067c1011f16000c7ca80f91f061e7406781271f4200362d4800c819f02fc0808f8b00063e5407c8f8301ca025ca2a80cf1f323e3c0958299052a04bc7d08f8d0e1e16a4a32412782023e2c07c8f830f3a039414e8f8d036a0b946ba4101824e03f47c2810101fe368c341822e824f049c14d8f8d00e21e7414b8f8f019e03e47c181b501ca00c4126412781fa3e140808033003a009401580311b46089c1148127260d08be33381278b6a3e7a02bc025005606940619455018210e47cc400b80163e2c018822f00ae033c7c78297024e1694114405781ca03e47c1822f20064a640058f8b036e015c3ce86cd289a3e3414d8162845f002c7c582e301f2000c29580fd1f0a04040188fb90455002e07c8f8305ca510c7c780031f2a08bc7d085a905f603e47c181b70f3a0394093800b0d990bee07c8f8301ca0a547c682e50b8e400a117d4431f1e03e47c181b70f3a039414c922307c6058e01880710e8d03f60b180fd1f1d058e0b18fa101f23e0c03780031f2a1e74012802b034a0a64911822f0182037c0718e9f1f0e3e6409e84231d2508be0b18fa101f23e0c0d7806f00063e5402b879d083e110421d86ff1f2e3e649ae835719a60e8207ec0fd043b510c7c5416381fa3e2ca36816300063e5407e8f8b0b5203e47c182950fb23e320b1c0031f2a03f47c585a901f23e0c0b182e5024d058e07c8f8301fa3e2c1728003043a3e52093c0031f2a03e47c180e5004a00ac0d280c328aa03047cc8439086a3e743de8f9681fb00c409380fd019e3a8c7c740fd82a2049c117803101fa058a117c0031f2a03e401884311f420a7c11782d70916040a093c0f902a24e2c018812728aa033c7cc8f8f0e0e0a5c6bd82d705ee3a7c19f80cd1f0d049e2d28f9f0b76049c0018f951f420876218816381f23e0c03781af01ca1e74366412780063e547d0843101f23e0c0d7806f00ae1e74072803300620b8c2d88f8f019e089c9d793510dfe02fc7c6927f26ba0c440b184e127d63e5c1ab83a8800f10dc7cc400381f23e0c003812728ce000a095c0f91f0600ac0d2821c800700cc09583b70006514210ec0e327ca049a001c0f91f0606d401980f91d3e2644a2a8f8301ca4b7c0019215084e1b947d087b11f263b7c7cf4003806604ac1db83b901f23e0c3ce80e5043a4b7c45b92150006396a10ec0f9132104ae00382e301f23e0c01880bf045e049e1728f8a800f03e47c1879d01ca001c20f8443087a10dc7ce8f971f3206dc03994550d99001e74f80071f1e00cc17d83b7046a51a2003c0071f3200cc17d83b7004a00ac0d2812701c60fa497b9458800f00cc17d83b70b4a03e43ce94551f363a7c31a812b13220f347c7870f242a16fc92e86e51f1601a4003821c8c6b03e4095921513221b943a9898a85f703e417d92150dca3a7c31a8f8b0b7e3e3ca278f9913221d4e06787b11f26))) (q (ReplayFast.packedGroup 6 0x371628f8dc48e93065c3a4416b832205aa7cac47f27a13e4e0e092569f23491c01989489f1f03746d44ebb8d0e3aea45dc0e711753a4e2178e929f1b184c9544f8b803a4c027c4c60d254d3e1e30692b29ebf04ec9ad48c18d4223026e6c5131b990a0630182809c6b160c90944ab8a1638d21b2c35b06ca12aa789c3cf08dd384e0638f12998f06bc9e549b58cae3f7a117c22f198e0f141e083bd1ec508be11789b507960f1c7b549b5a32a0f347af422f845e465a3d5c7ab039a074c55147ab936a282a39ac51306f21324709447789ae11dc92044078e6a1eac3c3840709d93e16289900e9f0729fc34e471782121c5a7bfc109029d0fae2ee83ea9ef3185c6fb45b78c1616da746c1d309963a32799c22304153c5e33b8eff8c4220bc84b4dab8cda36aa277c50f02aa13ba6decdbd0d193bf629292309dbf145c8c54edb87621a0c23f84ba9d8314949f84ea5882a492c6e24e9f8c42368e2b9867a9ad7368c1cd422f845e46ba6b4c60125b1359e6b38d690c4e35aa6b3c61b0c42359a742c43b08e9396e3e981349cb3180c3088b2a90d715ec4354e218a864d323a7c31f0106146c3a7826c8b8f0ab42e34df18cd619b46644ded8c12186c84c80c89bcb01c4978426984d23e947d34dd9890214e49b98d9306ba370e6cb84bc9b4715948f985689b37130407890f686230c448864d99860235f26bac2b322b5334e1829016999f15cc2234a7f88fe37f4252804f072a00cc1b0835d06b612ec26081c5026a3a9404e88c694f3490c8ab4a2b8ff61e6433d49d189ae1a423efc7df199e0dd467a4005884600124c8c1a903ad262e0a2882492f7051440c495f828642524adc60325d5251e4a38a53062a29424a3c31b062e29fa48fc31f063a2c9248dc31f06322c6a477c0611e2d23ae166907484d301f47d2904f04d2418a459c01f0062047a449c0ab14f1224608b81110b0d219e02788e48f1f186c459409b89b61eb43c7877d0e5a0e8404f809b03ad20ce217854d07424fdc26d47db8efe1b841d0809b00d1101e1ff84070fb5203e1e583f125c251aa381c0e90e051f6612281a48f7b03dc85f47b1886e130a3d7c2cf26ee477a3ced3d71c611d4e6e4816c8377012c885416b81e606ec0b5474981b21d1e025808e84031ad4100870f9c420b7a37fd33b1292199a36bc4c91b7518d631a86d71e0608cc85c46d7846e08c477f4635a1623bf411a90ac8b8f18343108f390e4516fe18c8dba8b7737242cf45b788aa18ea2d8d143221208cc7c044e59e6e153c79944b9897242dc883854f220112e625c84e5046643042a7914089cb3c3c2a78f7e8973370c89d44619126167a223c3791d01107e2c085db252d0fce1d88d9a87d3019c7ae43e3863a0c5454343e18a322ab21bfc509112215543248dd884b74f8c9f3400b80163f8c7e9825b1fb90c0e35883468573070c922429da0460a747fd81471db50a760a0813b1d810a365108a25099228aa138c6570cca0bda126cf790d7a3df2117ccc707923db210ec1bb03d5086630485730c76219c2c742179c9e410a100c387071e128c99841b585a6044416f41a58c0249520b6c6150b4105a6075880e82c70c6c42b4127823a0b7a090c6630caa0bd207ec42503721dca07cc0d30539033e4e88329001b0cac4f3400b8016452413190ee801709a412f90e4800f1acc0d140038016000c0068f95000e02b405581a528ee3e847cf85b923f100362118431085e3e647d0800d1f39000e74f938528823e3c0678e9f1f1200f400380031f06037c7c3813d01c63e640da80c300aa4ebc7c6944d0dc6518a067c0071d3e03e47c58f8928ba3a7c067943f1f1d033e0038e9f01be05b2001c0071d3e033c06f8f87000605247cd4003a8b6511c06780071d3e000c7c5822f0d060482001c007019e037c7c380031f2a12dc7ce81ad01c63e642128f9b0aa63a7c1e68e5901fa030c02a812702d20ec45d4891b02c505a65ee818702c7085c3b94127800e033c06f8f8701c63e640018f951f3612dc7ce80fd01863a7c02a85a50dae3e5c10c8056800703f43be8007019e037c7c380e31f32030c74f80030786108c6f89049074e3e847cb85a50dda3e341448ffd035a0932090c0fd0efa001c06780e31f3202ac74f8da3045e16944a884b31f2a514c4ad40fd9f36001c74f80cf0dbe038c7cc83cd02c63e22067cf8f043a000c0d294470269018e21a8120800f510474f8f8f1f3e001c0318f9901f23e2c14b85c10401018e7c781a51f3e001c21b945b052e170446a4007800e3e7c7ca816900c603f47d0812708e20f547c983511d3e0f547c9803f1f360ee421883a326ba1b9c067412781f20c0a090c3d508e1018e0b48f95000e06947cc82b91f2e04847c680791b6a4f947c5805d1f063a7c0da828f00c504867ca80071d3e3e6415c8f9727561e1492e81211f160a24495827100c60b8ca1e8f8282433e540038e9f1f320ae47cb93ab0efe04840b48f9f034a049c9f28fa100ee0a342f883f31f0a018c0ab88ea86074c247c542b982d2069403d93e528b509c62118e9f28aa01547c8947505ca5134976892a82d302fc0b482c328b6139435a942504e24ebc13d42718d6a088c9cb416d82da3e1a0b4c0bf0582107c05f8e9f00aa000c0d28259057209c47c68f8900e207e47c891fd1f0e068c06681ab0516) (q (ReplayFast.packedGroup 6 0xa76158829d10ba26142958563a14a3de442c429d814601740128019053a085c0f2811f0047148c05186c5016e02d4030802311c2404475b856127f10ac605186c5016e02d402e80250032008c4cd885f053a085c0f2811f0a4623848088e6b1d6e14ac4c0866f1dfe263a0f8c2b327f9028e05181f11e42240c7178f4e83e307c411a8e2f1b1507c60518843016e017c73990db264e240c88b40a3908602dc32093270146362c11a82371cd9028e05b8641264e017c02e80a31db204be7318ed4814702dc32080b51c864c9c05381e9032e06440b981f1108623dc030805f00a604bc7958f311de23aa473682b1054a01bc0d780a30dd21dcc2118f370ac239fa097c0b70c8202d47219327014e07a40c881730ac608c477a82e501d606bc0308f49002a04bc66b87091e3a49fc0ae84e12179158e05b8641016a390c9938927014e07a40c881f10ac6477c47b80611e363c5477782b305620a9403781af01d6262418382e30d9a10bc2118f230ac23c7a4c4c0611e3617744c48fbd0b523c9a721c843016e01747378e65264e390c1188e769ccb051c0a082331fe9390e02e8e748c8338bc421805f00ba18c631a906d029204fc7a982311da907c642188f7016a029c02f82f303e2074c71786348ac7210c00a80b5014e158c0f88e430c623c2c7398233216918c617988431cca135c33f89248ac738bc3188843002a23dc78880b5014e018402e802900324104320905103d2149449182b31db23d2409d8ebf130a065c2b085631d5a3d3435b8e9d0c2a0e547a35051a082210c00a88f700ba248c159906d1e051906820801511ee19047a75041802a23dc6c586418566248a318c84311ee02dc053805d057a221c155906d0c623c0c8208141218918c632088f7110e0aac05380b7057a02d401381e90c62065c6c582511d4d362e421805f1b1605048768233222d362e02f805d20a208cc82c464191ee221c15580a7016e0af4421801500ba24741078f1520a205048764631910e029c05b82bd108602e402e80290032009c98e864101220fdc12886311242362c75350c180be42de85b8f0f046643028efc0b7014e017c1618992a3630bf433284c0908723dc1928842a35f108c1d0505f89c2057279bc06100be3cdc2178f309ef3018402e89851dce14ac7bc490980c2017c02e890920bd240e02f8902a317178c4c951378ce6180430c8dbc812f025c034507da4ca331a39ac60f0e6925b6307857312d9383e0d681d68b57018402f85ab230524c6030805f00ba26d4707492780ba462c16d42cb82360b2c89b49159262249c48a4fcb87ae112c47e4fc18ae649ea7d9c5230ac9003e068800e9c17180430c863a921b143c27349098b5241f247bc90911ee018402e89851dce14ac7298fb31c1523de47b8908920708c4480c2371e6923de47b806100ba2614773852b1f66243490686c10df2177c4818f1712013ece7bc90a512053de6030805f1ef2435a7b7c5151b75338618b831914cd25c66708f7512e246c279ec6630cb2197c33285d325823f02670cce127823dba577caef063e29a23dcc5df07121a6435886b30f71113e30e844f0c75195e30c840d881a18ea327c6550cae193a2a8c60b0aa1381e0648e0725993bce9a58274909b3bcc4264003800605ec0bb90188007000c0ba8fca9de73cf40c081751f65003ea11800f1de51c4638892de80af153c02b4e4b8be2392a8cbc68709823b9c32e86651f5d437615582b316ed41fe335866d1a713f3606580d51f9912b629184aca01f0cac6024fafa55a4372749c06f1d251eee6ac8d651ac61eec6a54381892a011c1c048eb8d42199c247c48f091a00da166c2cd11d63ebc207907e8513305426c89f8849307ec14482489a17403c56185151a153d2e03c8f4a80af108406a80570fdd32f665e8cf106ee343a206c40d07fe17d2831d0632409445688a85190a2e2b128cac31f1619066e0cd89871f25462e32c866500c213028a4c51706f21e0422351418cb2198c2e74b6da28234543098b6ca28318443078b4aa27711044ab510b8cd6182427351078cd64b22880c4550c8543961ad9354a1a7132472a50cb80364f3285fc5db1dd542e669f860519e904ce29f81329d6b04fc75a50b18452082414b8274a15b186c3008df4820704c40815099984a183c62850958c12182c60f5063a6aa3b9a827d0630e590ade82782b6a0eb01bc274842b0e85418e94c8cc6a09f0c941958a6aa08711fc1cd502d8b6635e2811cfa51bfd407660e85151505403e289851b15c1400e16182749ffb18842db4dc3890e370a54cca990a32144454e4ffb9832132460e4fe399e6180467a4fdf85d613027eecd2b0c0634ba7ecc1d303962a226e1cdc309f93f4e2d083d10b39292e5f3860317dd290e5218a4b0c062932521c6090c022922145c28f051644323d5c7ab193a2b7c0e58a429f73291450681cf136d2abe4d38a9503a62aba6e1c4871b8606327d4c65909813e9e1958bca9f4b4dcc29c90ca9f43196432f8665278d03fe07f816e9c27069c7094f9f8c1a4a4a752c51f1d493b7e3078ede9f3b142c7ec486b8cee21aa4afc1a712bd203e01f880e874f10bc1d3429b81aa0a6a7cdc1a91f5114ee28e853a9f1700c47c54e4b87fe392a760c6c51d810eee21183ba9877038c61d4f99818a4eda7cbc1752039) (ReplayFast.packedGroup 6 0x100c1ff8fe690bf45e42078fe890b33fac8c3840922f5085e7bd9103210a085c867484f8a1a36ea425d3370495211e13b8d7704f502460488bf506362c220d0cd950341210e08d8665198120f645982de8127036c0494741841e1c8c1558740801f003c7a54839801e465a41bc00f11d5123e007848e902f003c7d745bb801e16ea3a9c00f0ea51ef600787bc8b0f003c2c347e3801e3c023eec00f1121080600782008dff003c37f47af801e1eba3e3c00f25391cd600793068e4b003c6e446f1801e4e82366c00f1d2119be00793788c93003c99f4641801e3f82315c00f1fb516ae007933a8ac7003c999455f801e4cc22abc00f266913be007887c89db003c6da44e5801e378a0eec00f03b9030600780c0806f003c01b4485801e121223ad2590fc510ce18e81cb06790f861bc8a1083f333a4661805f03f233621d3d417152a0c7c58e436b8a16145c65c42f9862a0c6454a42f38c1e180c65f42b18d4e0de40ac86470c921f747fb42198a2e0de439a86470c921f7474041f988aa467a0accedf1ba1028e26880a282af142c1f040b9858e0b6a053c047014d02de36d8609115a18f205ac3e71c0d029e0ab815924f9028e76f8de881230c5c18a8b1c810b182c3078cdc80c311541bc821880bf33449698cde80bb147c1b54053a53e16da021c04304c607e404286f10f8d00a600781172679009e06f9038801f028c0078305124d00961a8837c8047185441b40198c1241c200ac60f273d003e0078925001e028c7888019002a009c44f8675004a40ac26891d310161e9402982f30d8a00a443485250d6e008c30a8921122a36fc48e402989a23e7448b80291b25014e00c800f004a40ac2688015004e227c28891d310261e2402e89850a56155c0e380b71c9d009600c8015001e009c44f802505e620e405c80a7124611d4489902110261e2440886db09ae0054030805312ee16dc30584551f0a14ac2198fef0392024407c823504364ae41d38f6a804b00540078027113e19d40518f110172029c02f86c50a461adc0118e89005211c448e85eb1242244c6df89931c4e09cc1ff840f1fd9008e2ff8015001e009c44f8675110e248c1568dbd0c36248200cc847001f003c01182f3016a029c02e802500320ac442f82f912c6147c290895303d6047c2658e9a85f3008c05c80b509c213ba158c027001e141c01182f309ca157c27684d713a2202c40987a50f12155c92082f90a420ac217cc1c705e6135c05c80b50a8a391c2b18527016e0be22b1c1050ac6434c452832b11a5158e454832b11ad13b605c80b509da13be2a2898489db19c428382f30a3e213c42588171d1648a2272c55f0ce2003c28386b300460bcc05184e506920bcc05a80a7038e07ac48c8527109d139626b89d110261e243928348898b182c7f7400f801e13148088eb70bc5131601180b9014e018423983da85f321840e6883c856321841958864805302e401483f6853b0c64277400f8146017c02e800f11a60cac79d88a4801f008c179829d001e071c030805d05f219c448c852b0a5e131415888a8898b14ac05182ff12610be601182f3053a003c0e386751232008c179800f0a56018402e852f0656235c158c487031a13146c8865905bd0a7605188f1053a0bfc19588c2853b3c4402f805d053a0be4461429d865623c210bc03d12e902de1588640801f009c007409180be024409e84e48123017c02e90610a9e4172007c02300ba26142958e530d06003c10b885f109e216440b85aa801f008c4c28e530d0619bc29582f30772018402f809110be213c41e88591c7a144440b8795066218ac199890922663cd400792288123008c179809109ae132c4a940918046261472986830a56190415888c3116a429445f402781460bfc97d40238146008c17f829c804713b445f88c30046218401388b10c12028c0f286c522d222e2013c0a30a4a22fc3628f11016e029c00c80270d6e1854160887b012222e412882ad226e22d42ed800a804713b43668563118620f401188431161008e2b184ed014622fc41e88c30d8a182445088b90aea2174452802322d1217626881092291210e05186c51e22185435b90bf0a3a148c45a88a9114a1c9e33990808ac7158c39342f9936a0be49a7472782e6018402e802500320b8416d811f0cb2399a366c4ed01461b3412188bf118621ec45882ad0c1a19a4107874f11411b3636684ed217e028c3628f1104861adc45f88c310f622d4283860d063e1ba63398e048d9b1b3405b80a705821c9c27680a30dd20bfc276883d0212008c45246e9816e029c16086e90e4f017c6f346e981460bfc0e385ff118621ec334831f1142146c39346cd8bfe02dc05382c109da028c362834d0ac621ec18f88c311421afe338886c8ac70bfc05144ed8abe13b442e856310bd13b64c2852b00c2017436686e91dce14e4421899b12c6254c33c847b11c24b5449d86bf105a1edc27683e713292386030805f0c2e188486b898e908713444a790a51ef2252a374c6e90d9a028c36285230ade360c02e83d52182052409f8ee88dd3028c0f2802300c201740128019023e0b7c3328fa88d9b2614051829d1e2202dc053806100be0174158864103ca15848fa83db07ae16642f18ee725f2435a320c05f00ba18d483689031ea50ac6051805d067e39cc73d82e51dc9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132426b89d89cdf2f842648bca9cdb143c6754acd8a122aea4bacacd282a25d2690cd21159e145c5604d218a32146c6794cc199823482735cddf07e60a7c97f4e679772146c53b4e659cca2b4428a8d309ccb144428c8ae08c5f0ec49d285810c5e0fca731c9b10a36289a72cc329140d348667a851b15a13416481931c9977199432c89512281254e4a9831b062a2c525e1d0091f6a3aac8454a99a34a33bc2868d2093bb32ec54c8323281d23c64ee84d117851da647887691a09335664284d114112b36a0a8acc930b261466a8a9e94c3396453083191629396618f83171519394e5ee84c9178d252ea1a894a9c9f121c0c684fd1b2e391e87584c29c870c5c5fe4e4182360b2c16e8e3d87160e0c2d54e2f8d060ec423f8d9b1bf9003600689d29c4f145c5c8493192622edc28b8bc29263144c2888bb282cf24c4243816723cd38860198489891243da703c66525f937c616d82e1022e16aa6f4c02905bd378e0ed834a9b17362c28a851b176d374688985190a2e2a5a6e4c9d90a32268265dccbb178614545384db986562fe26dace5922de3292564c4d1159120f6168883c9b1729bc2898a7495bf47c456f4d779aee2ecc28d8a709aef146428b8a6e87e71a0c1f94d6b98ea146c54f4d118a721ae2687c5810d0611fc6ff8f952086366c1c383b50dfd32fe3ce8e16966332fc5988605166d32fe3038613197d213e63d884f1929337e1c382d11205337629f86b899b7146c2878bb499af2b5c2868abc99ab0c7c5934cd18a1e33ea602cc05062a0c6c58c4c05965a0c5c6024cc996060c5c5c54cc5993e2f841918c489983146428b8ac2997714648b14cb990d2159a65bc27b04ee036c3a34ab184122ac2609d305023d30367f1860b2171302e01b8725255929062458a408cdf23042c2866e981331ec3098b2c980318546d648a79b2643ac4534bf5949a181c4e6496392c6341c28b8d2c97572eac698851319e92eae2889294946f4f8469884d7146d2e9e28b8d008a77364c29d83f6974b185413e499b8b06266a5bdc0ab1b512ac6114829704ed2abe06f82c09557240c2af413388fe04ca520c687272128fe4d981cb039e29024e8c68708fe24924dacaaf152a1cf452a499b8b0a240a4cac58320c5263e9169304931345146878b431a22189c2bd85f7048a307a4c2c31b063a297a4c0c5171b7525d628b8abe92c714442898cf092a72ca418b8c00929f48b4991494b947e132451849478c1e36e248cc94712320c6418f8b0692773c9421f879c8ed3145c695416583b614840b287689263121c7104927a1d602723cec4810a3e1e72492c6670d5e129a491c6a10902199a490c31d2821247618d8b10920704744814919863a251a2e6c661095e173248bd411273e2b1a48ad1ad094d0dae266836a92273e541ca904292130bfc90048a78a72229a3a7c6130e9d240e08a803691ef088c93048f18a261444677448f891e1eba43dc87b14d923ae18e907091c31ef48e548d789121f8a469c0f3023d230e7bd913f28621c1c8b8489188161d62443c891110e2ab245cc1e50a4a1b14338856f08960bcc15188fc91631bc4179487d8c3616da087c137021d1ae623f85230d71210e1b790428d7335ac6ff44bd8d4214746d64417862e215a158c11b10863d42042c487031a4ca46ca84c3097a0ecc20b40199172006419586b880330ac40428019175e2eac30488ad13aa22c426b8ba90a461b14811887d10dd22c65d786090ce229b46dd887b8a362e8a35ec843094d1ae604280191822305430482b10d7222b44f484d710de303c283887b0d8a408a35cca8116f619d4461851b18110216042832b0032021433a8c1113d21ae426b8c0f20860dbc6df8c128d730ac4042801913d24cbc4098789101649645408c110d72303c920852f0a561af46068dc507be4b3460946b98cea410c1b791d518250bce362930c856348dc00c4085803248dc35c40199172021445882b10032234c19582f324b5234e9a282f38a3a4dcc29c8d931b86365c1b184c28033234c348880b05e6235c348880b06560062179ccc919ba2ac4179907080332ebc00c8a6c91a730446058c151502182428c8dce9163021445888e1115922d628b886e916322d415888ad1162234c1958bae91a7235c3048dcf0a220cac5d481e50d8a45a45d648b5856230446058c15116a2dec33c86091b76144460788d3115902de30d80b691c328e429c8ec091af0cac5d248d383ca1b148b48c12918730449fd8c14916b13444f446b996f60c6453640859be20ac40428cd119be33a45d88c1719aa19e430482c908f6142c38d86510aea339a042c2b10d7222d433a80850d1522d66f88baf175622d486142b1856222e65d8832b182d0ac6997880b11720ac435cc8bf0d7213449ab48bf974a13444ea42b185620cac6058edf181122e660888b186562eaa0abc15711622aaa45acba50a162e9a042c80d101637c4042871f06d633149cf8cb685632e945d782b1174522c628c850f198922b69a38b8f268e22a61958bf4914b19ac72048a18a2a3812134c26902823a9a44fc47f0fc52246287851b1971221e2868aa890fb29b42878ba690f72a042878c0c85f3506417c8bf485e70bcc3008cda90d302b405e81e8810b02141798cba90cb068c02682c490c33eac829826320c9216642c885f90be) (ReplayFast.packedGroup 6 0x52e02481238d120c1c05c40ef8bd2464205cc2cb1c8a0e1c6f84049809202e407783290cea2a7c6418ca70a3218047458e0481df02e409183290cea1a2c408876b01de329c9628ca28173083433a868b009220543b88689060e0b7405c8f51042102e630191d11cba02e40a542dd841a19d402482dd1ea23744a0142dd841a180c0248c89154a14648e8886e84230acc777420d824619d4345880b0fae210c064414d86563142024c3290091052e33a868b1012124c73f4049809250ba077c689060e39dc87840498cea1a2c405860302461a241838669264a0b6c32c80490e3e1e749b640498cea1a2c40587d71dda1a24183932505b60b1c408876b20464b1410682d10cc6199498e86750d16202c3348575100a20243aa9339020a1f5c77680c900920dbc92c87eb1c8203bc47c8bf9190a00a41d6836d07be0c246d741238cea11f40918a430296279c72e8323134614544f8414b934a279c7b741238d120c1c23e81ed029a0d5434486750d1620543b888130e2a204436d880b24b21f5c3018eed01923854106821105ba29a415992bd086618f430f861d0246277472e4123862a1d4498e8fd915120dc4082845d0246052a534d1d11cca397216ec689060e19d43458603102a1dc4408876b1e460acc962843305ba0c8c7ec833c85bb0c545468a6905ba3902791d1d11cba0c8c7918a90829b1a24183847d03da05341aac9b1218d0536344830708fa19d4345860310161f5c776902b0422083492c8e15019215d40a686030cd246fc38f414d8cea1a2c40987890e2a204436d880b0d1219a47a9931d05b60414163880506aa3d342db84551f0a187c30e864303a2048c11b814ca057327c8e89009154911f6194847c9df3306422a8c2a88fb1a2433a830708fa281c9928a0102b227fa23ec689060e11f41f4ce410bd60fa223ec47d194e326463a86750d16204436d887c88fb1a241838cdd0cea1a2c404875510161f5c33485751dda083410892d7263a0b1c0829339100a408c077902b190103be345880b0fae03241aa92591c2a204436d87a51caa11f400b80ef0c363be2815c8110db621f463750239912056463d486b843621aa782cb25163a07340338f04a0430e1c2d54fa19f4209da804c5151b9d3fde67985131a5d2b3e5678ae49e23263c08f4cc5989e05646114b2d8c0e180459646d78cea331478886d70c0e0c8c58c4ff5965a331430386d68fb32c846448c850fb22fe27f6c6591c0d3fae300860518f53fa618a831b16153f9e36b8c729fc72c7c18b8bf69edf3dbc5024e0b8c3216da1d5c6591c0e0eac2d5440190fe10047054785925218543c24fe185c23784082836f1bad1e162ce86631fc11cc639887849fc34a843244fdba6c62c5a566cacd15713ef655281d315c1049e451875302da198c0934aab925218549c493a50b460e3c55549b19362436481b8c989adf03146b749958b022652720c6890031173634185cc8433132410c4005819a00120fec60103f9158e2b192529bbf176c6ef4cdd9c8a3902099c13319b90fce2ed83f29dfb1b1477e4fb58c123b2a327c5df0c9d3e2e0198f8a9f5f19a483f4fab84fa17cc13d4ef98c123be27c1c67f1f051b5e28886d6825711140954fa98c0242726b7c0451add1f0e0d987c28e07051c3814df98c1e37e2542c92904011d4e49487529497292c304860117c926c654f89b103a62b6a532c04f14c9296652c831923292966542831714b1298e531831f062e2a3a527c319149d298e58b831914c53e76666831b18c7318c26884cd13f9318e50084d918c53de67bc8b21062e2fe27bcc31b062a2c32534c9e709b20c7418a8a690cea47541ba8f4c93cf279c18e831513453dae4d2831f137d247e48f8a9c96f32de418c8a6a93cf269418c89e69ea72a7418c8bfc8ac739142b14b2b9ea62cac18b8c029ea70c6c18a8b169ea33d340ac87509e9b3d345fb8319152d3c9e7a88c0306322a8a457cc33062a32223f5c68b10161f5c35386a523aa22bc3f58f27062a31ba7a8c31d062a2a3a7a6c31d062a2a0a567cac102b22b3a778c6830cc63bc42d5493ba5fe175a3cecd9321d639ea09cc139019d062e3ce83f7017a062c49d4f4b8116014279ec7e11e77013c1cc4a2186ee0dd45104f378d060ec4798c47f21ed3cae33387e1094248ca793c37706ea3062792c47f1bfe3e5408a87e29ddf0cf477780ce9e47145466244938cd215d46df84930ca13c7e73f8bca9e3b1aec5cf4f1b97c20cac6244f15941a32249738aa491d7329c69b88eb15cd3c466448bcb064630ca780cc9517ae0c8c61f4eff9c8a494c71e8dc09deb04e48424ef18766175a777c1cb056d3b9e47787e29d7f3afc28c850b14e53afe5e0850f14e1122601983b309113ade1948db890eb186c43a4ead8a2a2892755c24104152b7e8f88adf0a363422754c3b10d0611fc6cd8e009baf1a9c6eb4ea795a20c746444ea5832e09d274ece9d15160c7c5894e9d862e0c6452f4e8b9d162a2c18e8bfe8957395470c815b09553a4689e86669d170c5418c8a9e82cb02a40b24e8187e649dc6ef4e479b2a391a5d3c50b174d39fe1958c329cf714e40b34e778a4638ba65cc5391b263a9465c83f685bb11fc34183b11c0e366c16e4e75979613444f14cd79e7a0eb42d54cd199ae146c6684e73890e14e48ae48f191e2)) (q (ReplayFast.packedGroup 6 0x372418e82b08407276426689d50d12080c10682b1874e21ba106c51713ad080e4e9831b07e626ea091c091001a02d44ec86711b7e0de44eb40b5801a02444e989d70c0a0ac44d0831d0d7d0246006804909b2134404880b5172623c445f83a714e20c744378ebf0a72121c8ae82f9178d02d6048804909ae136400680b50246080c291901114da21ec5d1831d05b9080e53a8ba91b162edc18e83890c0a3aa4702867317b9048e5c783a9172d02d6048804909ae136400680b50246410c1b786690ce21a346df880b14ee24845dc412397b629d45d481230c060c7428391071c0a0dbc3398ea917b902d65c78b971732410c73b836f07062e449958cb9016a2e52048c04909a21364006868901220ac447888bf040608341aa83a78c0239d21aad32f101a19a443782f9178e1a0c3ce8bb3273e2f0217cd32f1012475c405925922a246641ef84e31b2643a2106c31b07e62bda101c00d265e204436d8671178a180c6df820310de2ecc205926f1795080e18a8b7e82472f6c5d486031c5e360c4688bdc81232e3c5c992530ce20dbc1c48dbf17310036194800d065201242688db90652048c048820d0cea26fc4d28f6b0c0e21b44ff4123824602441068203246e0d5433a914505f239721aac31d0636267a17cc68d101a202c3348e631b7e0dbc20a82f92822143c51142f9935a4e7c4d442b18d120d52101c091041a26fc8e38a068123083433a80490d12136426b809104060c8c17c85232086404459882b1074e37644438e0485f349b460783892022494c2838e5d063a0c6c52e42038122012426b84d9041a19d41018523202222a2101cb250406181c2838527123e3812048c3290092135c26c820d0cea1a24334868d10161f5c92c82f906aa0244821836f0192261463394111cee262217cd23718e6247ca088a9c841b0ca410682f907d219d44d28a010a32279c70286011419134e1bc80b488fb28042648a0487d31a241f4847d07d20be433a868d10161f5c821836f019239621f4c68907d224a40938387071e16ac96b43e985f208341f4862e88bb26bc26989a687d319d4346880b0cd211741f4831d1c0a504475643e988ba26bc4d4851307d118be4d28a05140e145430183e98cea279c70242f986520be41f4804888fb24a46ff812719be4b5a17cc3290092136410686750cd21a34405847d0c3e318454a82f9282111f633a820d08fa0244346880b0fae19a4317941120860dbc0648c748c5f0244346880b0fae0c64821836f01922ffa048c091153d11f6194804909ae083433a847c8c3f0e24093447da37e31cc3028f531c0911763018605144d0fce494931d08ba4b5a106c32900920fcc106445d822e0eaa106c68906aa318c5008675265e20443b5845d140e083466a92c5141911766df837913fd0fce344804906aa0fa6268930a86ab149c08d86bc85bb18144374203a0223192048c8431b7d01260248091262d052e505832313ed024619480490656300a024c0490122274c16e89e2812302440248689060e052c15f820306aa0aac8ac435596060acc6ba913715fe176c0858af28407080c71d942e84070afc1f98b02829702440248af128262e7a048c14b0122012434888150ee2080c21982b31e39080e16e8a7a82970244024866914d61a444058b7928222e42048c0490d120c1c048869110161e940a580b9263a3784082836f04061a8c24f8c0c84070b743388bcb177a3f844c0414b8122012434483071496052c10182dd17cd080e348880b0fae03241018bbd05bb0acc6b442038cd23b7c5e58b7f257a0c54205871e82971a2466e83e88123012434483070d2202444058b990f4a02e498e8de1172604141b78e27093d02462ba8689060e4c749928105172645245c840498092080c194814b1419012619483550c02024402486750d16202c10182dd123211f48388eb685bb19d434588110ed61a24183845d07524b1416e9413110a343a23ed41314a5117615f86010cea1a2c40a877110221dac405866903da4b1422e847d28263c1223ec9b514a62a7422c8f8888bb117423e85db22b64324156861d839a2c9223ecc9b28022ca222eca5315420ab42ed915a86ab0ca41aa444f8b0242221aac09104061e840248675154a2cb48048c9f1e2a1a2418383a906aa31aa1d4c5232021080e04880490d120c1c1d4868904050ea698e8a651bc10b2e0e58fbc840724a498e8de119be0b6a0a5d413137d024604880ce8217019c7a24091865202440a580490cea1a2c40886db0ed6202c344830705960afc596900f258a080c16e94130d061a24183866911022c844418885163a37c42278067006600841a783b31cf6054c7ab8b2311ae0ea423d868f058e1dfc0858107100a15fc36442dd857e17a459482ad22b5080e1019159055a2ca2165c0490cea1a2c40886db0d120c1c16589291bc237c41c2861b065622b42a88bf685971a240248091029619d41838c8905b63f8432c8feb0f3a213a048c14b00921a24183809105960afc16e83f38566456216ecc050dad02460a580490cea1a2c408876b0d120c1c16582dd258a0244a018507228e37c48f6803317360eb63418371876643da048c30712a6080c048835580ce3d6a101c5db07e63a0410192d685bb32246028ff485971a241838211925237846f882db06b63fb2106c5db0c5d) (q (ReplayFast.packedGroup 6 0x1756341921f1b3515762ad88211451129e514801888bb17549c942a19c22133c26c8ad2853f16040c4429d88da077a134c45d137107e618285ea83bf0e440fc4189a10e235c01b4095939e062425382ff060a09a416f8dff107a0b4c32f86630cb2274c2308095148a091c0ef81e702f245ac29e80c104aa002c4c988c3053e212c6668a2484d30b644e78189094e1b140bc830505fe09a40f383270e9226545d2859f0b3a1ec49ce86ad1f660e1c792852b26aa18b42ad8a071bee28920c4c9cf094e1b140bc830505fe17a43418779107a062416f865f05a6381c2dc85c1076a09a40f381df048e03048b582a10aba3a2412a42699456129a0c4c4a705fe273c3bc883d060a17a42c0868305b24e742d0943b07e617fc35686b50cce304c12a89d908f2012c0e381e7064e1ec4704852b095e08bc0c4829d04d2333459d429d9c22284c50a89e90cda0a720c4cfd1166a2ccc58489c1031229523bcc779208529163628a44939f0c142f584a705fe273c6ff82df07220b4c00c8a2b03ce091c52b4a2b8d8a0d2a4e7c3050bd6129c36282ff139e20f41c88a2b03ce0c9c00c8a578f6228a65148a5707960f1c7ba4a579ece0f348d047b18dea1ec42384a2b8bd629124e7c2d9060a17ac1fc84a702f20bfc4518f952086227c52b484b999a2d5c26789ce8bcf333426684d910de0c5c4f643558cc2198c32a8583132a0b7c4258d9a840308041aa44a78bce0b7c168830505fe129c51c8a2b068629a2515c2ff060a179c16f84a714720b4451586591c0e198c1a586b10b3a17a4538c5c1120128ae51c8391003229a43588a2a894f0bfc2f382df0cb20b4c3328e17094e1acc1a5824722d606fc96145e7950e0bfc1828a71150e0d2c90d89c305b205e423f88a3023a179c3928a8d27a62a143f193cf0b32264a542ca870696486c23f89c305fe179c4518179023a1c9454693d309460b641828a84951b129435a85a08bcf047445182d902f20c1417f8a8d0bce08b44c94a8d8d06227c3578a7e950f0b640bc830505fe1ac435586b3150b11b45428a39273a3b842d181f9945207e2542c47f1146047425287e30bd2295c53ac7250b39295e2f4881f14ad29c651c883d14d329a44804007800e0d2a4a6d083129a3b92537c2371ee5043619b83c31ee6420c87f9033007a039c08687050e5a3e6c11b90cd067e45b2536c59f08c216142c18028943b284450e8a1f142e3e344e041f99c8211b40fc4a6b8a4e0e42534c9e11386089a532c20b001e175a3bcc3050ef1213642682331785295e1158992949b118408e85ba8e9f083c3a74a4593c2264a515c46d145528966738b3b19862ad467482ad0106186c7f2445197622ebc579941317590f0e2288a4508a62892166c3c31e5905561668ac5184e2d2c681824502aa40f2525c8591a35290e42c8bbe94573b84514d1a71ef60f248e04a23a38a281e6718ce488a3114422c8a28936f234400c49a7a24a050482d48819eaa2202262c283098a269a4d4cec91e16060475944c5936e26e44d4845309890f0e88f83c3224528162ad80189403433c7bd813d21092786383834a9203240473e8f21046a43b2480d1171202436a4ddc32b16112686027839689c727944f089a113760c7c27149e39e6a44bc1e4913893bf43547ea82632219277643d8a631b9d272e526860d1395274e0b6861513a52766362856f122e0d2a4ebc10505b23a424e9d397009a36a4a028d8701563e824e1c0ab017607aa4dacb0b167e295c59e8189138526967a18f7d0be23dc24d1c0cd03b126267a08f690be23d824c2c04f05c117562ea8fa293031b1419f895ba772248621c85688ef3148c36285eb0b3236b43bc891fa3d602720bcc2ff02f124766b385b0922f038c6c748f98786470a468d18d1eba0f248bf48bda31e461c2f8914e91533d748c683c323090db6331836c910322048be47818a3204241bb87811179221628c850b15b1220e335895a91033d6c1df918290f72fc41958c5c90db378453282e0909f1e047da4843945616da402c523241a11fc6fe867f1b060f446cd47eb8ae645221b5c8a706d5055e76284d902ad1e865d392dc8eff144c286851b15a9102e353840b1cda2ada39ac7350a36143452d473594ae143c59f46d78dae146c2868a868daf306c2878a8287d30fa4638850f152d1b2660f851b15151afe287850d15751af644585870e691a3e351915123320f7c931447d88fa135c2688c808c87336c537850d14e518be30d82b3240d180e8bb8bc48b1f3fdc28b85111a1115463eb87a50b1e192c24e428788aa182c2db8f8512ee190c9c08287035a49e2271c6071b9d120e28e85391c9d102e302891687e74dcc6c985391c8d0fa628d850d1535048e091831512390e9e3028b0a86ab120c7e2838f0abd0c8e055825685f3145c5a042dd81a201a2158c513183108364948de105b60e141c685aa8407186c2a8414b950a24a409382df09060e3c2d541239c862c9205ac929036a0b7c33182d1012313bc0b6404986de494a006c049001a02444f084d909a2135c5d68bc917be148c8218e77177640441b78beb21f62f92048c00d0296003402484d1016a012426b84d9065200346348c9d1cee148c8218c79195640441b78090816b321c1918c30812343ec652400d8092003404889d3016a048c4ef82031342) (ReplayFast.packedGroup 6 0x143c569429f8a72370a14ed30b064a0ca45bf426986e60ddc68a426386ea0ddc67b4211912e091447a41df8c2250e20edc31f06362a9a0cfc1cd039632820bec60b0c1234520abca47039e283a0aac51519f103fe331866519be2a32077c66b0b2102e651f8a08812b2ddc18f8aec811b06dc85440819d8a146428589ac8037317c1958bf2803319641e98e06800f090c04680070bfa023400380950422001c040808d0172006c01780a50166391423885eb00320e5c51440b9800e02346f88007011a00642f5846d03be149c08d836511510256003808100d6023400380951be247b40468007017228e407780330759025604a80070102076a04ac08d000e4c92046c00702a6090c04640938a7a1bc2046c0ff0d8a001c170808d01260d343a4830304f9024e046800705c203fc36280931d1221b42518126812703fc00390170bd6067a046c00701fe1b141a3800705c2023416d82d1249a1964332809300d603fc362901706920c9c6c880df09824dcc16081570532410c91091e9122e05f41318155199a025445f886305ca2182131ca35149505f600382db01fe0b8436283491b224dcc32c8665064e1304910806b02ae410c0e3901704d205f40aaca4302aa0b94431417da3d2098c443845110c643841198dcf07863bdc0be8eae84c7218c45e90e110be26d4131914b07923cfa131c26304663aba134d1e9000e03fc80b8d2113b903fe003815301fd07e6670891b1525076e2f581da833746dc47c8f8081ff090c003808101fe066c00385e903b728e48c840ff8d0603fc00382db0cca024c0cd8a3921e5067e16d90f505a21c1a0cdc00705c2066c2f480ff000e04540cf80231c4a0b6c66f8a4c833f066c2f4800708da067c32c82d100fe0064481825506b623420cdc00705c203fc00393d5033617ac87a419b85b60b440cd83b3107e240a0cdc1150d063cc207fc00705c2066c00380ff0bd222cc115931e81ff1a0c0cd800714724e740ed8581260a47b487b80ff0b823d620cdc00705c2001c0fc819b00d507e60cf82d10cb204542368007120607e42f4825506b629344db4255822a3cc20fcc65908fe0dc20cfc00705b5066e03c80a5015e09dc0f5928682af2614477410d942a14bc50b400785fe09a400340518cba055a021c2d910cd001e0218007067e0d0412a830502f2010c0038051021a0cfc17f9237244a0b7c32c8e0711de01349ca8987033649140e1916a821b11b4088811b022e0b649198a3911ae17a42ae862d144501461828043000e07e408689171dfa0142086d26b0f09014617f830502f2010c003833f03f201442369253147205cc38786b5033a365474d810d14390146088811705b21d4c2dd87250bd23b849b28051053e1ad4162820b033e17046ca84f9098507e6003833f008607e453583911afe046c432428f803a51ca0fcc043000e07e419f834104ab14944ad856e83f3010c929830505fe077e51c81db8bd60a72003c04305e607e40ef804302f20c1417f8563244a28e414782df0cb2381c1ad88ef009a001c123916b26aa0c1402181df0ac60bfc0bc81f914720a3c16f92250cb2381c477804d000e091c8b5834303b611b45d28d1f04aa3f440b983b50a8a148435b8599054226ec22842a1821a0a5e81a8ef51ef50a3e2b18d1f244a045c16c872511c208ac48041f980860bcc0ef804324a60c1451c81f905fe118416f85e90cb229c470341f98086077c9298179060a0bfc088811705b216ec39287530b4217a414f81f905e6010a0fcc5e9147211b40fc81db03c2091c0cb8a710bd21a0c11784c314ca14ac9d78fd116722cec83b8b3683f31ac41a541df80860c1417f9237051e3bf451c81f903bd0a3e02182f308d9010e17f804304d3197432986a102af055c04e42018bd60fe20abd22121ee00cc8b2412b8c5a16c204ac4cd02ae179a049c29712a1010e09582690126010c04a8341067e05e418282ff051e1ad42cb86150ade0a8416f820105a228e446142a185b24e7422783870e7618b4481820b052a0b0405683b70ab6281c2d8412b8126010c04a82ff02561ad4147c59d1dd60d52134c09300860bfc07fc59f23020d52049c043012a0d0419f8179060a0bfc04982df0cb20b44703801913c20a841c888ef1bfe385c02680ff11860a3c13442a1803240a45144093808602540bc830505fe024c1c8881f0946240c1ad8a0502572604236409380860c1417f84a70086025418282ff01c6376c22e801880a31a0c33385b321ed010e04a834105fe0cfc02182df05a22784331865902f207e410083051c0e4e9c2f485b91de201442cc804d1afe4e5c32c8e0705a20b4c151924d21d6024c2b383f3096e13dc09582a108a20a3c1e1caad15522a045598a5485430a84147c84d1d1d04ae74d84c4812719942948a39012604ac50e8e9b1b2a3534282412b80ce0f0c74b409393523dcc7598f431e423cd44d2828f1f9a1f92028c16d01260142021c1f9060a05e404a834105b213649ce82ff067e20f44f085e91dc21a0ca1d8581053e175435a8917249a4c1402584870ade33b40b78a390086138c14c8c37025602a4117824b0ef1138e34185d70966138c3bcc7791439138e4f1894d00ce0b9427140439df63dcc7598f431e423c2c7e681770085136622785e884d309a426a84d915c51de673c82331ce1)))) (q (q (ReplayFast.packedGroup 6 0x85e33883551e3e217c3648af6826f0a242b1800d08ee001c1c683850b560b7c088810507720cdc1b78173026e079476092f31a9a166410b41378ce2029c09b8dd71e3d0a264268581115e1a1438782cf0512107c85f4289915e090c42685810e1e0b3c48c862f123219a46318ccd11824cbc4058325098a0a22317d1e91b9e3744690862f19812136457824312321c3c42691e910dd16462c884d11f611c3e45782430e1e47a448c886f082a1b5a45fc5e913251c3e457824312320e1c8f4886f0dae062c70b46d78e1e1b5a457c47711571a24129488f90d64f0c33d485d9e360cac29646c9865626ea23bc06b00190e9e42e84d10c8e0562129c253001a001c1d386c9111e4cbc40587d708ee29644558b0b1dbe13444de48ab863e1d641bc8a8288ef1a94997880b0fae001c23f87fd14c21c8c7658a51137a0dbc1cd841516222c3c29784768d930e9c997880b0fae19c48a28e050d920cac3218d771b161b1468846c98dae218c36484870a721b14688872322ba25d21d3c6711d3a0e9c8a28e048d932c2c28d8a50874f1b241958e6684a7003412983a723d2223c437832b1aed223e1958986874f19c434688110ed6202c0068253115619a41d3888f0e3e261c531886b14c122ae00386830b0242fc48b841f883e1ab460982de911f44c4241940c874f3f6c9b183a684a7001c23f83891146380c3fe9043151a03fc32a825290c7502c80e484d92ea33040fe8d2084a7047496b8725000e0e242d086ad0d62199c4318485131a094c9b2884c8b232fd430089ca880322245d5858f12c6100489b867305661642143cc0d115e0a1c151888d84ee082448042879fde18f41438ef90c320c5464248899112373a399c0af014a02c405988d5132517ce30a88b30e6617cc65b473391662e94399832386461d1a444c6e904b51d5605587468e6709dc13a861500963c42375c07900ea0294058900284931ccc12446d58dd6428425f4675a1ba32d486e89808ca334546a583e71ac5165e306885e8afb144c2888b3c8abb2614296855d117e2c547c68c208abb2c5c7c68c228a5b14b462242e78f6e496438f82e723b90d061d882d105a60b641a08f4b006d14b645f8c468993135c9af44138e4645ca1bfcd2d02b2341a0e4c9a513e6313460f88dd11be310c84a8e051f1a16dc7c286d52702188c0e881c926a10c3658c8c511c7e315a173c30d23c50a1e697845519e5061e3398137062e33245b98b5521ce2d7209bd1e919da39747378dba814f33b433491e90b2e04dc0c3855d16de2d445a2888915fe2d645b183e70cea0b246fd847b08aa13241bf880b101237bc32888fd0a5a1e4c3db857d0afe0a9c15a8413014e477209bd1e919da22ac47c813715f62c0457a899515f104de33982c91bf6086c45f880b102220244098b5b16ca223c4468b470f4a1b6c3aa8789099239541738f85026e0a1a47ccb53117e2bda455c67311f1165e4dd8597188a2c544e08c208b2f47a42cb88bf13860ab458b459797022df42cb88ab1711270e33988bf11fa4c3c62349bb937630ba4cac57b1329157618b855c938313247c649bb986230cc45f8b7e8abb15746e74023841a17a4011455d8aba38124dcc4d113e126de3308d9a8e4f27dc61e8c3118aa1c9c54749b59e760b7a4d5c9ab09ae2b224d4cc49152211dc4fc494d93e6310c26b894c934b31246128c51043230ca4cac61907ce11547d4447587ce11d24c3caef062e293a4c2cb8917062df47058b8693030ab4597496d8c3e17a4555450d92da2b642868ac492db146c2878d0292b7176c9a0494d98862e145458c1f13e637ec0e688130f123e1248dcc4906322b8248bc41f0bb6335a47cc3171c09094641e825091df083c07748d797ca2f245ef8219177521fe6628c3088eb21fc23a92c4917f37ec70d92c490db0c1c43648bda73608aa455c3e71fe1221e3078cf4910b27cc76f89ea90cb0de44b648638e762134116486185660ab4583485f855a36f2426c9c30695014e0298f84907f34cc1bc8d0c82cf047444f40858d0614840b383b101091ff64518f368fb31f645538319180d1146306845084c70a8c87e405f84c6017a3f2c9290e4906ee3a481bb0add1f6618e831515251ef616c8f2a8f6300dc3de80f1097d0f761ee83af08e5102e6908fad101620342054779870e240a3a9c04b023d1c3e19283e889c7074c27146f19a46142c28b8cfc8ca7191c07745af8ae616ba2f3c3251865175e3ec8c868b770d547cf859f864a2c322cbd319170516467f38c6e8abb19cc33a8e528a2b27cc6168c3921022a2a282cbc50a2e2ee227ccc250a2e30ca27bc5171855138e0e58a5c899b4e0429887948687507c96d419f833e13340e98ae283b7076c1a18b2e89b319ac9f6434383b60d0a266ca0f033e2a9a262c60d0e3e0c94a0644a7864a0ca45c5446186f242cc223445186361ff2227ce3d09510fce32c83b11c0d0f8630d8d1a82af055c4dc436586da0d921e1ca1307c228621d6c38f20410dc61b8832b06522fda1b8cb7d064a2e4215cc2b911550db618b831b180d0d9658d8315165d0d568468d3a869b258c2c7868f19d90d06332836c82fb05f41a08d64868f3fa47f14343863a299a19fc33f0c1e184459e43418c12183c68e4269a80e09da131c26304d234e219fcb4f0c2633ba150c8851a52) (q (ReplayFast.packedGroup 6 0x178c179873b227d102e03588aa880300648a2433f84b628dc74f88f0839319c434688130f12204436d91450ed2373c0e4831706562bf20efc33f09a227240ef943684d709ac558436b8c1a182c58f434d924215ba1a4cadf1582139c6114137809604da191c6270f550b56334868d08163812163c22305f90b065d5858f03fa258a15cc6012549062e65f8e17082a0d740c5428985aa3cca143c4b327bd084e823809c841b3ca443e41f5979622d45de41e1975638120b2c3d50ac902d62a4863a80330064494811f0ac61e14053816d02ca001c121895b07aa19c477e868d10221b6c05a88f1146e096c310832b1ff616dc29640b58032047c0b28007041a256c30a85ed016a14846bf888c816b047c2b180191252029c0b6836f02ca001c4ad80b5020a1e141ea8efd0ce21a3440587a5036a13bc31681f507a20ee430a82590b1a411c676849f06aa44148dd91b51efa1e5401e821306ae10bc39883a082cb0064494811f014e05b43c28563001a0b3c95081650bb61a146c383930cba0d740c641658d12006408f800d02ca0b3c16f81051252029c0b6836f036a1e142b186150bd213bc1e883d50c5a4cbc40587a524b22304823818d08f209ac10581e1048228dc12d847d19da0694192849d186109ae104821f108d0786343820b049e078425882fc83c3159c22481dc831b1a1c0c3c09d0ccd059600c800d059e047c9508929014e05b40da87850ac605942ed86851a3e061c6c341658d12006408f800d1252029c34888110db6202c92c87a5059e0b7c082816d06de158c30a85ed02ca1b1c7448507093e3034143840082cb047c00c8929014e003416788c10d12047c00c8929014e06d40b687850bd213bc31681f507a20ee400682cf05be04141b785630c2a09642c6904702ca11e47bb8355220a46ec8da8f7d007a084c398904882cb17b41678d7d0cce0bbc1058901049e009c9ac82c30152236a09bc32304d1047e00c811f02da198c16f85810caa196c09385f2823f006408f80070c3e20f430a838d04d24e5c5bd8256823f1a2400c931d009e185408f86630caa16043f2858501e2003455882fc823f1a2400c931d1252446408f85db026e0eb41c384a1031600348f5809d10e104de9ce931c823f006488c8689263a013c49485e912da0f44436883d023e03c441c40198512158c00c858104d60b3c1218d7d0d0a4a8416f82b9230216842ed85ff0d5a04dc51a8f9d199a28bc437816528260dac96e41378d22202c3d2813713ae145c0f082c1031a2c2a160d41318f20c9461142b9851209ac2b18019059e0b7c08892a10d0a16041308f2b1a3e061e320809c826f3de46e78137030e322209bc13705720c9459042b9864a504c643426b803200341308006826f04dc58642618bb6085e7359272826f504c61840198512158c00c82cf04864a8416f810523d204dc2dd81659182160c33741378b5604dc28b816503c331ec0c3c32509f1059634888110db605940c3818d864a2c7a0c3c6710b2e0c94a09908e82cb2fdc58582611f3d04de8f4869110221b6c40592590f4a127c24c8dcf0c962cac1a389530cae301200cc1370512158c23b800d014e168400c86b10d6a059432c85990f3a07820b2c00d000e0b7c088859903ca14ec77e8ec108d60ae2053c6630b0616146f44019826e47a4144800d000e0cdc23b8a6d0ce2158c0b985a10d621ad40c682d3042e006477e868b1b762044404876b0db6475c0538165026a45ac295818719920cac16041878aba0c5c9159314814f029c66482c1030e0c5c5b842178cca1a4440588090e9a1d6c92c91d7069a1a9c16391e9001a07941a482d9042e4dfc0ce851700fa054420f826b09f24ba468c441f95ea0cac585426b8ce2165c156826b04c209141958bba8583315c4358c5a83c307941a482d9033a241405d80a905820bca0c6c1370b421ad435891e90512003400386710ac64a8416f81050d16202c40887a50ed6085c26285910936063420f84991112078432582a3096a3324195888f18ad12d6338868b10221b6c2ae8dbd062e45a4944441f8a22107a0f0c34b001906360f08d91031a150425a88548b230a2409b800d0ac6168416d92a105be19c4345880b0f4a47a410b84c50d5a11dc41b866713ae144420f82f326ca1cec4c644c5820a395408886b5001a0cdc0b984c503ca0bcc76082c50a7e438a262c0a7187e061c6a7449b8d6a1ac47d24137851204dc16782df02224a841218563057e131424d88c10b2216ee2dd862f1656254c0fe8c048c5f21bc37887a103fa4b8a2ddc5911ef218bc997886f10221e8436d85ba8c5f33549b686e88937126c2ebc6a1123d126e1b78289026e0b3c16f8105048635f4348880b0f4a158c2d5849b08f24a8408882bf098a199c17789008b571a4440886db101649642eb85bb0bcd13162ca87330e4904de23b800d000e0e3414483850b560b7c0888563026e166429d84c48b3319c44e28a3704b618842cb453b8a421b147d244c5866e05cc26280a7146d131629281e51d823bf429f87e721c504de1448477001a001c1c683850b560b7c082867106de158c345880b0f4a47a410b849f20f6107c76093a9013a00341448563000e11dc1c2838d0b560b7c338868b101647a410b87a506de041424f907b083e1b1424d84790a7604da20fc85d1261) (ReplayFast.packedGroup 6 0xb0400b886f114e1b5a169c36f07350b0600b800c851b0dd46654289855a1d3a12bca2714620dcc50c423994420f0a10cc1050aa108263bf8acc83eb0b3c7f641e1806629020e4c5890511058628486be8267193c3dc41178c0245a2083c5db1cd502de0d9907480af0cdc51f4017800e090c08380170032015c77f8161022e04cc0038eff00323efc997880b24b2204412181c903c21e3c05b92a504821ac41518ea506950786997880b0fae26941958bcb27fe2ef20e4d32f10161f5c064836f000e3bfc00c8fbf24b219c416f82e102f20d041ef92cd1b5e186c0f08309134904ce997880b0fae03242ba8fbf10221b6c3b59259058221bc099878f02b20c245be888f184104ce4d28fa727fe2ef44358d16822f041c02b8161000e3bfc12180190266072433881f50d06001c1d88eff00323efc121801707e638844da811705463f2a08bc243000e0ec4341811121ee198432e811707e60b6c0bc88e1090e08243588277275e093c49d83d68413378c1eb813523de130a0fac00704860c320e4c8d7265e20443b58671067e0cac43f4161800e005c049c8511dfa3b04234853f1161015e00c81071f7e4cbc40592590fae204400383b90486005c049805703ea058406480b7254a1e3c1b786b10d6a0a8c12082191f89058612180191f7e024c0fa8adf10de001c121801700321a2423f87fd00fe08e408e81610546082418c81c882c3058413486b1043108e622782de83eb062c0fa421984ea077e3a4834a80af3efc99788130e2a204436d880b24b21f5c0ef913110de08642ba80c91dda4a948c4878f0c36056411b828506124b3431d8ffb18322a0c4f588cd00ae3dfa10cd131265e202c3448669069208e44d5910b188e086461842398ce221fc2df8ace83770ebc22441339ab6346410c8d3e8127001c1218017037608e43628e7702661ae403f809284730a8c00c8fbf265e204436d8007048619c4344883d03be1c1c24193fd254a0b5430b862104720fcc8a683b10d0626dc16f42398e4e0c6457441bb8d8a001c12180170472148c6ff81bb04ea006434487fd02c108e636280191f7e4cbc4058007048619c4344883d03be120c16a86a7047209dc13a86b503760b7c1f9822b231508e641e86c50032496400382430d1209049d7904d04ae1e3c1a580bf25a2027411c82df132605842ea8661229908e616983f3048e1c9c8b5910b0a563c5c57441dfa65e202c3eb86691982077c11c83ed18b64ffc619423995d64ffc56841c9a65e204436d93fd0c4207248808adc84134cbc40886db27fa18840e49101188907d6997880b0cd2342c437891b03ea139c1958a7a83eb30fc29789a883bf2b0c2738c2483934cbc40586711b7a1884610910b157d0586104918a82b3186c20641078486041c00c8160820f041c00381df1dfe00640fa8159039225320fac60b04b642620efc107265e204c3c4880923ae204436d801704b20cdc00c876903be05cc4a58fbf10de08e43e8825b10fa07d212dc32b17cd08e63388c4311be2374628870b22024c0c7c282a7056a06ac37e41f597ca0cac62741dfa65e204436d80191f7e05640fa83ed03be2b6a0facc4310fa313a0efc87d15c9041e00c810702c32ee41958c1e820f4cbc408876b0032001c0428107246e05840e4c3ed065629da0b0cb85189e21ac73b8c4c82b32b9c1f68c50820f021400c810711720dfc5f34107810a00640838a7706562a2a083c3ed090619c428a408580323efa035c6531c09005e12181c9000e1ff4035800703be072412d8159002e02143388611041e47842b880190d1211da042d32f10161f5c0ac87590c22083c3a680850d4e104413682ad17550216997880b02b219c4308820f23c215c440886db0032105c04281f51349021600c8689047234c200bc671041e4cbc40587d70eb2437c1bc837b1156163c14681730ce218448f085790aee192c99788130f12202c3db87a50772169400c84170932307446688cf110a133408386cf0d96005c945878b26ba12ac0b083ef0746306c1d8808521363a5487c428d8d121344146415988d61a248b9867102b2107a12dc1df04b600644a58769080245144378317183d10060ef80190c2621bc18b8c431f1a314212dc01915fa0cac58941f5855a44020efc68903be0724200825b082607d4205849b11722f2c19584f88937096c997880b0816100420b88b9186511de67a8239855a395c11c8617042a45320fac1c904b6104c997880b08021f5c3ac83790816126c35388b908ee0cac0fa449ba65e202c3eb875906f2105c23bc8b91849104e200806b003222ac209850506ff0cac1bf441380d61004455801910de0c5c1bfc8b918a1096e200806b000e096c209837f115622e45a444138802102c45c8b5486ff4cbc40583790a2e1544082830d87e60b7a12dc06b0032100445588b916d507260e4868903bd094e1b78d8283bf48dc035825283934cbc40587d703be006434481c91296104c12d41c98ce2077c99788110db6202c3eb801903920c3423b837f1a7a28cc6788f8716a111de8d9872316aa3ff459e446b95ee0cac586430da65e202c76f87d7061a258c5a2841718410c36391841e8393077c00c806b115605cc19b81c883bf19c400c932f10161f5c23581df08163bf422582f3054623f473a832b061911ae00c86890816))) (q (ReplayFast.packedGroup 6 0x44948918491067600f479680090e72136c2a9854b2176449c0df81ea804b0eec022840f00490d4e1dc912309220cec01e83d11e5a447420a9253007e4fa491087470dc2448442c87370cdd06669f483ff06a6397c370410d867600f434d86a7033211bc8ff91271b8a21cc08641998d361a9c89083b9223a0d4c248833b1b0606647ea804508120df43a286b98dce3e6479646a7807a1a9a34dc03d0d361a9e21a84728d3711b479683b9007a3c4c88f91250922448434d9127087211ca34dc357067620cc1f590bb0d231d247ea468ba7ee1372337c35306f9199679683eb878a0ce619c8f9887474d4c1934361800e3af219dc33b134e3cb219dc3eb217606f41b0824b203e0cec796436187460fac85d81bd059e396a1afce3906be0d849a7458f809e195a27bce391d760d6c8908da7223d1396213842522561b3489343eb89ee3cb219dc1472249036e20787ed104d03660c0858e8187154c0a48d7128d500f634583eb2246030c8928f2d09ca3f5406d80d9222242ec2a98149007a51ac372833b03564eea01ecf2d007a4352272c0a5015a1a440558665217613946f346659e5a00e489286910d160fac891855328d6052437086e50dce4b2c397875f1c26427c337911d0cca100c34d46658d160fac89180c30152250c043845f203e1084332466f9e5a449401c868b28d61b9c3af86e125960fac89185530d2202a420788270a12250c337458f8b1e407a351d09f0d374f14890469187d6448c89386910a964492348d1270d363f5434890bb01be379a348cf2d035a0fac89184250d16030c05686910f3e1f1422f8403081e448488e946f12ad1a4601c868b0dc61a4234dc0db1bcd05de0bb909e8d2351ac892468f80aa3cb2345c3eb0d03448c33cd1250ce70f34796466fa03e19962c791208ba70f2c1e2911d2252040488f458f82e605dc84f80f31069022604490d489ef0524892448d89f63e4a1f5c0e31bcd0ac633586090e350a361588bab07d60a3415682b90b1d0fae3a5924e816b1a8c30d80b524550c3618283eb000d0a36158828d09ee24c42838ced0d4244c418686c31d121da45d5858f0d4638cc33c861b060a001c6f8887507d6123492c8963105e1a3a27bcd99061b005c92742b1861a0c94158430da6d20c3463942b1856213dc60e42b18a220ac22e7c5cf0ba6111436846598cfa1a62165c5b1275a264a05cc2cb1f71015e02b80b88caf155c3e9465381fa1fba327cc590c9e0c9465742898cd60a22327c24317da0cac62c433f859e0bfc343833e8c6f033440d46318976130c24582468c5f13ec905462b8ce63f048aa461388b60ef42f645f3800e00322edc67d243116fe2df8325182916fe0038c6a8b5f08cc2d745bb8ff24a6a2d5c611255d126e24d8ca7055a2c9a2ccc2ab16b9165e6368325182d145628a88f1179a132c5f142638656098ca19857c8b2318ac09a457d865627ea2bcc007060d15de34391b080af26cc02b81cd19350b2e7de81cd0596327a13dc6b1057e4dac276827a8adf01347d5413f827e0504787456592b6001a2b1c6db0a7515761bc8dec8a930c7c206453b8cda459a296c3b10d06366a28ac8f113c9142621083ff06b113e6947877d085e508440e44d789ae13e44df45059d363fcc2828f5f028a3b42282cff31d6a3ae227cc2b30556273226bc2ad05562832266c631120113266bd80e31b19131605f93be896b4bd405d9326852f0a5c09d81471dd109d69d7873b04e912c635886970b4512ae16b922e8953447c2179126893f244419288f4842308444cc4279832e09e224dc2ab2471123e32887ba88d711dc235839a890b11dc24240038006424c0018e2b2019121630a8faa8907155c01b8817204a040a23bc6150b0a1682235c66128121212227c52f246a395220fce190ede39521d1c68707450dae1b58c0882070b5c08144178d021b0434d441389ce1fe2208c57b1b8d102e306862108151036306840b9c3e4aba200c62d1ace45d21f7c51b27b50f0e3358946874f15d430d8df887470b5c9c6437f92720fea0f3c1e727690dee335851710c90d261ca84a885f318846fa428d8afa0be45a642098b1a32f41bc828c82c3081c13441558efe08240b08154804b1dd401243418d42123a081c48b020504862da8120867f4d2c17a430d8a2e3202169c2410501024e0498006836718dc742408d8366023481f41b3835e06cc8394263899226e4615418f8c2223ba0b3c11502cd021600b8019010a063c63a8abd063a4cbc40a8771144e072c7438d1283ff17d40ff8124831f063c00c8085002e00341698cd1114e46e20c7c017001a0b3c186808500321a942ff86a30c0a4514572932f05be202c40a8a49020a1c843b881cb0866098c0c7430d810a005c00c8d6b194a1814169ce8b10dd02161698085002e3d32169c085002e0cfc186847f063a0c544f38f270ce24cbc6df881305a61e245448fd909ae38640c583e2867f0d0419f80170582021416782df023a11fc343891913ce3d4c79384d70d22202c3eb80c906de360c35a86af04d2081c09bc1371f550cfe1a08085002e11f4348880b10220cfc76f86db190221f47534341810a005c186904306de4bbc793430d810a005c186433f990e2a8c1d38a0a861b279c051875085ab0de424e4085802e0b54042886f237e0c9443142d5810a) (q (ReplayFast.packedGroup 6 0x41f47cc400981e2416c079909f035e03dc07a80e5224a0cec71c92df242a1b947968f99079a448c89484370f910016004911d000a3f540cb90bb032a427c0d3800102e6151c19d8f2d007e03340eb872d0dc601a404fc3cb224900260028fd5032e42ec0ca909f034e05cc000803d001200e4796911f0a8e0cec06681d70e5a1b8c86a8e51010f0f1489240099e5a00147ea81972176065484f81a70002151c19d8173224603540eb872d0dc60d840439122800b00040b985470012447479680052176027c8918087018a0cec7cc83590dca449c3978e0e813f001485d8f2d001244740009125018a05cc2a3833b007a00e488f83c51f32027c3724039879e376a002cf2d0072002488e817300020cec0c8909f0142416c1939373016e448c1af8681000a100c1fd9120816f031402a8547067615841fa9127224a44841f580b709d2447c13f8853086e0772050c33b035e02842b09127198e1c2493f93c909c213a41fa9120814303ac0d7833b1046448c796833b0dbe3e64043c3cd2249002600480c51e5900260049124804b10dc996400982e6009482d80091e5a017684f80010a8e0cec1e58d731ade3e6489191210dca10d43978e1321761584193868706d24dcc934400982e6064485d805d223e0ef4004840f0812448c8908f2d101e449c022c4fb25550026022833b001101760c890bb008a05cc00085470676017404386ef013f1cbc0d581d680bb102404f9120804b00042fe804502e60cec02e87830dde0094043911f0812448491084e1013e427c0d78168813f05cc4968191224e42ec4078f2c80bb05cc0008547067648543978cc71322427c0c890ba804b0d441de80450a8e0cec82b906f074a0e848249123224e169404f84312242158489590bb11ce096461d911104be1bb488640099e5a00167cc80c51ad9000600086a7224a44a47969121000201741dc833b07a6447c004912100ba00041e9911f0852001488e803d01423cb401f805500e60ee403a802502e6065c0ca90bb213e0334a35880f034e1b7c893877308720714025c27f01810096025802503e60286890800100ba0ee419d803d20b643d41e99125223e3cb4050833905350286002911d007e01741dc833b02e635bc7ea8197032a42ec84f907d28d5002619c8fd4800b017400083d52251000689191250002154c85d82dd20b6448c89280010aa642ec0bb912700ba0ee419d821d223e3cb40028009242a331c84f84fb22420ce4348400181424474891805d01860b7482d80010846108488f912107a201ec272931e85bb35f419340018186087488f8001035e364484f421d814244740d4805c80034494891805d07720cec00080130dbe0b7479640138efa4a3c1d0801325bd030e85d80a1223a013c10e837d01863f521bec03d0e8d0d8672890d4843b3cb489190bb02ee449c050911d224a01741dc833b02e60d647ea8195213e069c412821d209e416a1acc0d506763e6437086e525961cbc4b78e130d4508760b98f2d02ee449c89291230676065484f81a7104a1cbc25b8009223d05de050911d224a448c02e821d02e63cb40bb8359217505de0bb83a320b50d6619d83f10e5e00240f74177a2464494050911d02ee017210ed123224a028488e804f00ba00940f9905b02ef3cb41dc833b02ee07be88f81a987a244a20bbc0d1036e000427c8fd68187009419d88d302ee26ba050d12522460cec05091270a96109406190bb1e5a4fa440786e702e61d7c1a98358818700f410e91230186416c19d8cc7242a1b949f48f2c818700f40de80c2814300f405090bb037e448c061cf2d03de07aa050c36f00ba028482d84b707ad028679681a9224644942a980d500ba0ee419d803d007e4fa406186e50dce0cdc397875f132205cc1a9835908ce109c159912b014244421a9c03d081e0a6e3a38fd483df0cec0b9819703dd087684f8191043907be6b98fd4823317ac894405da24a009451c81190d12449402e911d067600f434e86c323fe448c1e38f2d27d21b7c372877d251e1ce41dd84df223e154c25b90bb20b606fc66381ef0322427a08ccf2d224e449408c854b08da448a08cc33b224a017488e83cb142d04362a6876128d501768928f2d00ba447c1e28025067600f4919835d22420fac8248fd50f061d246d481950e5e42ec0b9909f07e2069c893882523fe448a02ec025009e2082012c33b021a448c892805d0ce6285c08691231e5a4494012905b0ce60cec01e85530a9642ec89381bf06fa427c66392150dca3e647ea819703d5044e372873909b50096892810d224619cc892810d22460174012911f096e449c2a58112804b0174892810d2246124419d803d07820a6c08c85530a9642ec89381bf06c20c9c7968fd5109207ac012803902e6447427b858e85370a6c086912320b63cb4002c33b0012001490a90bb198e05ac84f429ba24a04348918423073a0cec01e8e4d06a6416c26185430a82030413f829b21763cb406893a3213e0df60c88f0c86a710540278e4d224a043489181190aa642ec193835f0cad0466892810d22460f0402e81138676285a02ed12907724494086912309220cec1a9911f06fa0464089925307063cb400492150e72136c2a9854b2176449c3a481bf03223f5484f83eb198e448482d807b07f601742c8437d821a44a41a9911f0772) (ReplayFast.packedGroup 6 0x3e00791248013449401c912b0012003e2e98f2c801300e489581ab224a449c01f912100e6000480f803d1e5a00ec066946b00b61b84372828505164b2c3979111001e017400481c31faa154c84f826f224605d438187e7223901760d58001203e0cec0c080451b4a01740ea825922220cdc61d405b80aa022201cc05b223a44940478f2d007a0f341e291230072447a047c2930356449401f912100e6000480f8f2d00aa00ec0668089a51a51aa031c1731b51016e14981ab224a00fc890807300273cb402a83cb019a4a3400940458002407c0c080f880830334796403f80c6449c022909f00823f5489283df007a3cb402d9123086a047c88f83c5011205cc9f7803e8113000480f833b1f1e021488e84950d1641ba031c06300424a02031c063223a10fc000901f008a427c07480411faa449419d803d011e05cc40c870101da4b4427080d880c7010407a8fd4808b018c89384fb038601140b99274808b0114891912500c6449c21f84fb12ae4474000901f0676022482d80e710321c043be9057125a447a044c063091a449a031c3df008a448c02dcf2d01a2018a022c0411faa00f421a804502e6016a022c03d00823f5421a804500b7023c01083f6808b01047ea8045224e10d4892819321760fdc2a68001203e0cec1a7835d06c6447488f8495077a026a020d1250002407c03e8041011242ec063818102b603e4893805b213e13ec1fa911d092a030c82d810f0a8e3a52061d00b1b423a5202dc0892176056c8938001203e060407c912501d2069c06181c500b61c144bd80d3223a1cac1fa927f20bd016e396805a81134494000901f06763cb406280f3223e0f147cc80f7213e05ec38180eb01f2022488e40f79e5a0cec89280f3223e0f147cc86e50e721b8439b86df0efa0f7c09691270002407c27d80f707ea447424a835112fe3f3c26e8381086218aa07bc3df025a449c27d8f2d224a03cc88f83c5087e0314000901f224603e40b98183030a402c908815d20b503ce1ef812d224e3cb41b180f301ed057619d854702ba449c27d90270066482a0aec42309f21e6c3d6846508be137c305886e82b70f7c096cf2d018a018a08fc0a127e9018e89291210002407c796803b0676018c89183cd0a96109403494270dbe1b9439c812d023e24cc88e412d8efa448421e8441223e44ac3109444823f018c4ab84e11e5a449489183cd0002407c19d803b00d21b7c3e0854b084a06e429b4063807a10d403184728227125450940639e5a00f4089806321e9044e2a391250002407c01d833b223a0f2c24a811300d10466000901f00760cec21a8437224236dc88f410d9056427a07cc0f91e5a0cec34087b281f3096403e803d1bce37744ef40f786763e64910862f09c203ac84f40f5807a36a403d835d1be103ce1dc803d0cf24fcc89140eb8002407c0bd80e90dbe03b406cc1b102b9034e000901f02ea44940698f2c80b700f421a8001203e1c740ad805b222213b4188405b8002407c07481a70e3a0574270803d0f8e0364895805b2442447a02dc1a700de016c21880f881b30cec14c805d2221034e000901f034e262c89180c3019a0fc43819127223a12dc1fa911f09c20f144af40c3834e000480f80e920b63cb406688bb0e061c7488e815d011313841fa405d81a61b4a01fc001203e03a4217833b0f8613841fa911d20de4a8c40c401188060e4c0268fd48013000480f833b038a06fc0e1905b2176427c0ba8990800b4fa47348508800300040028009223a00fc82d80f10022448c1a990431e5a02243a98fd480230044004911d224a3cb41e5805c8023002488e91250002151c19d86e50e72004479683cb09be00140009017023e0462008c011223e02861e99128811b10dc1e987c8807f002488e9125007e0f2c796403f807e427c19d8cc7242a1b94796805d800a0cec01e8f99053500fe6c8805d224e06dc8928009223a00042a3833b21763cb401f8013021a1b7c372928f0e5e04b44d182e3066e003202ec0051e19004e01f946a80230044890803d000a1d1c7ea8009223a44941de833b06723cb2008c03d000a1d1c7ea801122460e7400085470676017482d80130952158485d808d27ba427a046d04f1c2501760089123224a002488e83bd000a000419d8f2d1f321b7c3be906f224e15840e2900b2176036402e4013807a00143a38fd5224a002488e83bd067625649ae86b880234494004911d077a0014000854708460d4c065801108bd002600280010a8e0cec01e804f001236a4251851d1faa030c88f80f3014244841fa84f52276448c8938567095244ac065816b03e6427c046905b1d2603ac00987110f36188c23240f38186039688f9125078a3cb2061c00909460d6c0d4923281433cb4002803d1b523f54892833b07d5002689280050676002488f80a122463e3c7ea80c30cca4482061c0a12496448a050c009223e44941e080050002151c19d8f2d01423f547cc86e50e72021426f40c1a002159a004cf2d0012448c1e780b7886e00f4238400981423f54004835b000a000404484032242488489483d1053d022619d9125079a3e64373875f0dca1cbc37092cb018a0014000854708be109421091272242409c03d8089213e444470984e5217500260048fd5014300141be400981e2416c079909f06b60cec00483b91e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac4208d9313de27dc1f38124825b27ec08c880923ae204436d880b24b227ac42083df13ee0496305861b245617d46f5863b0c7a06e42bf825d08ae11340924119a65e27ea024c11913d627ec997880b0fae19c44fb93ff1b7e01244f6411f8c1e145c1bc821905bd046604289fa81e70acc07941139436001c4fe81131b320ca44ea4113943e001c08940d98c024cbc338861b057221bc40888a11bee0a1428d86db01b218ea089c9fd0b7e043e15982b8816f1b0405b410d871211aa080c51705a903e62c488f681ef18040ac40f5859e0eaa079c60b220103b628b846081d70b3c1f940e9899e1e02073c3b910950396265844706f2125a06dcdfd0d66482206cc0d7084a194a069c0d3064a3042069c00718cd033630285fa819723646fa83ff1149031e3168d6708024424118914280bf0e4402f8d67235503160628bfd018e005c62540c7818a1d2c5fe40c5a83a366462580c50032310a062cc491b32312c99788110db607c430d8c46818717649a040bb914643da05bc6c3068502861928cb4813f032c06d406980d22c12002c5df0009026e2ec865881331aa4714877108960cf40e393b2812f368c20d8eca811f181c43740898b061682043cb1b064a2cba034c20f17d1018e18c871880bb001c29192491b59016e3008fba809718047e4404780961d2c0238c80800322f4000404b9a660b04022cc2b008a3204699828d062a00647ee886e808b34cc0228d2f0d4a0cdc1718941128a34c499782b90c36202c4088df724b21b6c0dc82850c76109406b83fd26de0cd4184878f009501166988d33008a1824025c0191a55011e1928c2a808b0a344374039842e00e201fc99314f2010201cc03f000a00e201fc03f0c5a010201fc03f057e13ac8fc839f0b6101068ba8f81046e442201fc0050c2a4e9488c8581156200f600c803b9ace04aa009c66d0819001633f8005002616b407880fb05bd004e002920d24121ac400983d9071a0f6c21c8473014a29d2009c00524121ac4851859c800b001490486b1002648142ce4013a4121ac425992b10026198c2ce4013a41219fc355869f0cce004c07882de8027161471684ef096100465ca8c93258a3252007c29d0013132c0674005895e0ec41d792090d661ac433f87b90d8648342d180051fa60e343318009001e48742a28da904f602ec1148992801f140c46982de80130f4490486b10d86401c3248eff06b60e62002c5851fa500060028009000206a488e4001a24a00141dc8001203e3cb401d8009007e448419d84950332028489140059e5a001488e809f000a4474000901f067644947008112800b004c00791231e5a0cec89283cd000a449c2a58a16800b003c8918f2d224a0f34009800906b6001485d803f2242000419d803d037e12bc50881eb259e004201cc0191acd004e0079123001244a4080912b06b600fc89080011bfe405c008839100320f8468e400f816e002688f8f2d010e000480f803b001205cc01f9121223e0d5c00290bb06760ce43ed8fd524be064c08640098012003c00290bb037a00043f4400f800a42ec01e8009037a07a400084f28013416c88f803f2242000480f833b1e5a00ec07290490f064d7490a86e7012e4d82002c33b007a00240d6800f2246011406a854f1faa001488e8da902e6075c396805b0012003c891854f01aa01147ea8005223a00f40098da902e600e429581c7007e4484000901f06b6004424885271b8a06747c9905b021e00ec79640138d1e002400791230a9e035401f9121085606b40398001203e0cec020881b02e605d484f800f2246035401f9121001210ac0d680730002407c19d8d970026416a020c00f008a3f54002911d009a00e403a804120b6011c02d804b052644aa02dc00f223e0b3401f912106ae4ae400791af2245012e1ad8807088a1a0c2e184b30dfd011e00780451faa001488e80092246153c06a81ad067600f4396806303ad010613f800f0012448c2a780d5035a0cec01e80412222011c94c872d270e0762023c0011b3e407a020c001203e002400791230a9e035401f912108560104231879f2532367a020c001203e039c004800f2246153c06a81ad06760aa40ec872d25322072002c00f0012448c2a7803f22420cec00240398012003c891854f007e448419d8039223a00160028f2c807307bc1dc800f008a3f540049123035a00fc890833b007a0d5c01c911d224a46bc3c1872f00c6209201cc03f22420d5c004800f2246153c06a842b07fe117c3cf92b9235d004e07388b6801f00e401f9121001e4474004842b035a01cc0099124807302640078f2d00723cb488e80090002407c19d91250a9a12541e58a17095a284a01cc001203e003c88e804700120cec1dc80690dca1ce4892854d1265003e00481ad0002407c19d800f0096416c6cf92990e5a010413f809900710106004804b20b6000480f80e7007e448421581ad00e60cec02088b68097003c796805b213e01dc0e09125019a015401f9121001210ac0d68073067600f42a68119009618da02dcf2d019a000480f8055001e00fc8908009085606b4039833b09d23e5c94580ed07fa1ca413f803983aa0cdc1528d7b2221003e000901f02e606047c78fd4801300fc8908001203e449c8928009085210b488f912b001e3cb401d946b0dbe4a3c25b8d9f20b5) (ReplayFast.packedGroup 6 0x2a405580a51b0a059c1808687059e088c2e085c50b92172c1768189211223042e692a10daa3bcc12880e7027e0492073c00b01cd059e0cc86871b0a054c1678e0d02ce0bd20cccd9911a2054c16785e90bd621c42e0931a832b1854109418b8656314a0c1c183039a072c64641839406073c51d417d8b3232520bcc2ad05662c8a000c305061a000207dc2eb01f6091a0b3c4b30b95024688c80910bd1040e3a58c7f064a30a204bc61f246e025c726889710f2259c49f82111f6d025e701847f022a04743928389151901ce304809680930124081807282af19b44654103848615f44f240c18636063a039c325141d01c6802853b0bf21b6c31f403b807601fa036c05900aa08f202ec07100ba040c036807280e30174038801912f901c603880c100e5031e300871e80e7031c00b805c80e301740398071205e4cba063c90b00e601c40ab880b24b2031a0abd32f00b9040e9978db31c2903d6335906680db0c94474405d80da0174487832511e501b602e8d9901ea3664192806c81eb2324195889c818f37ac48340c1864a23b2037c325018901b64648329113101760608cd300e601c44cb806d133a01744aa80f50fe237aa02ec0c100de260c036805c80df265c70a87f30eba01bc479406d8d6a1ab42ff8997018e21dc060807300da01c40818983180222544ce831f1bd60ab46f94103932e031c43b80c100e601b470a87f10eee1dec418893d133a146c6e5844b202a090c2959285118901be063887700de01c418c83130592090c46240f581821b1403780730f0e078c7e18964818f03042fe82ff118a0cac47940c18e9625e4039806d00e224f44ce8dcd0f221d946f5899680d7005c060868900d6046c98e406b8ce201ac06390df1545031e338806b064a437c54740c18582090c060831b08fa38ec12c8b2a81830a34308886e80d7083c18f861100d640ec14685070c8e1a3440587d704a6164a030c62100c101fe00e8041801a4afa01dc02b000d00e66c98539249643ac060402b80560e2c1c1801d0ffa00ec2af801d0ffa00ec01583830072240a01dc0a50162211403f82c2807348dc015838b003a11fc01680c7007650143a387490152092c0208039060e19fc40292c2807300743fe9237010a00e4015838906de1d2c1a581e7091e4c446b382d310f5010691b818a807700743fe88a3246e00ac1c4819908fe062c168808506de47ac02083d1007619fc34c86b1030500ee13a803a808309d404290f70caa19fc105864f0482178c3168d6710f6404c1408650807348dc0158383003a11fc1ea83cf1f1e07d404282db11461ff416f90f704ea195433f830702f2240c105824f25fe2472015cd830d661054821801d08fe00e402080f50d3a228c9b58135005503d600e8d830d6a38040208935060e031e08e80f505b5010601c801d1d52410c3a582bb12da178c1ee83d88073360c35a92531c021acc00e8ea908fe410c20a827704fa17bc3a380a90496379c01581df04f900ae183867f2585007691b8041003a090c167847f010a00ac252891506de175c06386eb0071031e6cc819f059e1a1c46385710c5a359c2f180c7114e07b40ab90d0818f05f41bf850d237a1f6445286508057010400e868708fe1ad43578182803b067c167868708fe37f40158e0113a24b3c35a86af0716007449a889f0329010616782df033e3664167868708fe069c35688c7035a031c92181030bc2162c01087e1208611b4858915712e20b1450380408207001c0d382cf0d5a1bac0b340c7835a069c356819f1b320b3c23f80c71116244c236819b0ba215b487a899305320b0c97c91fd002e12e4081419b833e36642f540c7833e36640d685e10236001c3168085018e359c264819b0b2d06b616781a70d5a1ad40cf868708fe36248e784a4807311fc01c86bc834f067c167868708fe069c02781a90fc20e520d4c6a1013a0d748b241a7834e0fe4929868708fe060e0c18136834f3664770419f859e0b7c1678199118e185449a899a83331abc350847f123e12920cac58b0307007c0b041039aba34346af8cd9074e3562015c3831c010076098848b0df600e40819025129e00e400e8031005600cc0ca84828073060c09886870b5a0f4424586fb05ae00e41fc82fd03320bea0abc19f02ad066601980bf044a252425541838066066408a89a0827f280409f818283330074245813105ae00cc01580310d0e16b43d881e10886252443841958b2a00e20c7c573031d064e341848881d703ac16f41918b621cec0204185a75e1cec13b41839dd20524825418182f6060c7fc881f03010406223864b020105ee23f90f7098203ec0bd418183024c4a0bdc48b006600740bd8e00830711fc70084c121ca12fa0c0c01d00424cdc09a417b924a16541a44177848e03ec84341758cba4f4c1cd416b8ae603b20b4c5bf055a4ada0aec31d0ffe10ca0adc15b133e26fc0e789c682b7138c30e8a5282b319fc16c830110ce11fc2ea85e4825b0aac03381d3047e1b6439e412580921bdc85541198cd61fd2024c0490e96366406741138a2e3a62024c9eb0232204436d8049022627e410189f6809327e408c88110db627ac02489f3024a03142db86170c42377c4fa412593d6182c08c880b009227cc4fd8669075227b428b871f025a27ec08c880923ae204436d880b24b2)) (q (ReplayFast.packedGroup 6 0x2140278d4b0cd635546818d530c3602b2028c085000e032c003801f009e0144040cbd100eb0ca4647405180a202c407a8075010228b44418a3c80eb014400380b101062a6c03a80e91925020e058805100ce007c1948a731d7e2f040e58377099e1c5a028c083000e007c05882bf0222044c08580d7009e179433e80070106044c058801f02220afc028812503da04840c180671e05049682181591bfd048600380b1009e2b5c52d8a9b15aa26b4107812c822705e40be411194060ca44ed40838106035e02792090d661a7c3498a7e8107001c00f8083113623ea041c04f01061ac435a8f828107013c04182db05a204dc17040839146007c34a847f21ee014406b80831c01035e08e82d90fc605846c489728107228c40f835b0ade00da027c0830c2a24a406b8aab0c3e052c093804f003e04741d6877909420b6c1fd82690af2027434a820681af0444003801f01ae3c02088c00501ae02146aa40d781f2035c058801f000e044414e80f50106044c5da832918e1044e336845306e6044c20e82a300fa2e9206bc0f90106021407a895b0222001456c89611a52340c32790710cda19dc31082f90ff24a0c2db863d084a035c0dc82a700690446300860b19fd020e04280f5010604445af8d55012e0a84694866d081609843274111800a020a07ccfad19d6146c5634083800e020c07c83e88107001c00f80831e0103f61948c948107001c15f80b101ea05e407c8b2306d62a6c638808308a60fbc7308fc71b6103e600f832926f503d61f180f506322fec042874b188103d61f18a9b0e96021456c408f862e023a073c097003d038e8ed801e81bb0f1c05840d998be186c62e40d3a46e2a9c04b8ca918fa00ac59782891969032e00f92be817f3a1c3b880f48163001c00f88ac815b15d406540ab800e007c00640a984821042052c43b02bd02364ae832c81130924495407980ba322c00c805f990631bc02e8c8b265e204436d880b24b23224338805f190d01d602e80851915017e6df857501ed01766cc829c8053035c2128028809f0e1c044403f80ba036201ec05d01f900d602e8742805b01743b9402980ba1bf200fcd7d0602007c2f58d7d0602002c00380190b2d0086304866b0566057200fc021059e007c16f800b000e00a401a802d21621d54114403580520b3c00f82df003a22ca014c00b0042007c6cc8007059e37043c280d30052347c0168215140e18b402f91ab0c560822016ca07059500a6003802107f2002c01486610caa281c1658ea3007d00a600f82cf2542001c37583f9102d00861fc82cf003e0b7c00386eb00424a843ee88170d0a088c2e781c88043001c0058d99010a165a00fcd990016001c15f81690b2e006487780d3041e2c741928b08801700a401083010016007c117845d005a00f477080070d621ad426480351e8d00f6005801f08ba08bc01480210602001c77086b10d6a13246ce80358bd600647448674805b002c00f8021060200b422e822f000e3b842f584c90c2a006433a8d9d1e9100b6005801f08ba08bc0108301077e0ef40038ee10bd6132430a80190cea3d3a014c00b003e184c2b540218016007c440400b8016007c16780290d0a00842c08d7d05da00d47958e36804300a434282cf004200b40a9923f10ce12840908666805b00b401040358cb64f4c89a809c805b0c042f54021805200b400f80f90d0a002c167820100420bb42e8855b25fe02c401a8e36805b0c049014029859e0b7c01485e50016007c01682ed004100b616787d3001600a42f283f9059e0bc43f091ce8053002c014802d009e0bb401e404f803e00a4010d18500423d72016c01f0602105c23688a8805336642f4400b805a0c0400585e9001600b418082cf000e1a14014931d27be088c2da804e806b1f8401a404f809e0b3c00385eb0dd620dc0ca9305181500d64818866805338dc00f802d001601d408882cf1b82013c3428301000e00d43f088670032127c01491d90de6072201ac2cf0cba00d49ef4075a73a013c34282cf022a128417e80358d0a0b3c11185b50c82061a005c02d0602007c16780350d0a03e41fc87e1011a0b7c003804f07263704481807900ea0294057936703d2002c09f883a811b1f840039341239e4c7201ac01f0aee38dc00f855b005a0b3c17780350452081468f84a11246199c1fa809c806b38dc027801f0162087c41c402d859e3832010c3c52321007e010835b059e1a1c00f802d006a0edc49382fd05ee1714180908906b6001c9ec8392806b02fc1da941a805b00840168687096606a49a7402d8042007c098802d205a0d6c1db8581059e198432d85cb000e00d4958801d1a0a4d9c4c94035a562001c4d0931c805b0d6c0038035241d007e010835b0d0e0b3c003801f005a00c4046865b0b12081439283b711ca02fc056801d057a1f4c18088be811b1a1c167808d096606a4333408d805a0d6c167808d1a3e48dc003886903da0edc0ba8f24811b023434382cf1c3a3cac282408d86b61a1c167808d058e0eda046c01f06b61a1c167843d013a199c13883010092231c00c8396806b013c6cc931c8043023401a82cf005e00841b1809d06ce205a046c08d02ce0c0451480a9076a17a2054c3b712920b3c2de85c1050d02366ed8437129202a46c280e3059e4f7c259808d132502a607180e101ba) (q (ReplayFast.packedGroup 6 0x139c6274017803a00ac2f9400b802a002c055932f1012475c405925904b200343348fbf00520004668802b006a24340108abd002e2b2a01ac6710a66003462888dd183e48ac15c861b07ce478c29a82b503fd00a6006802918a207f47398c4c80533efc1dc800d00420cac01488a714ed00a6006831907da24bc01f4021801a2b9c1f68d1280174cbc40886db001a002c0108045002a002c010932f10160034014849104863efc4754029801600340408021801a016c0a68be6801700540068d571d062b6c4b5932f1012475c91582b9054e00344b481b910221b6c937802902520ad401e879b084a043c171833507da002c22f4015802a00340108c510486003412d4021801a00d462780150042024c01a805d018a016e006805a80bb4cbc40886db001a0314627804590fa020a01ac015004200d4121800d06562f9201ad32f10221b6c049800d05720a8c195803512d621f45dc403589e60cfc17f8345060609e2010c00d265e204436d8021006a011402e82ad16c22da443e8b4280bb00346b08b6b06560172022c32b001a01146b08b6b00bb2f9c04789090519011600682b904862f9201ac00d004200d4121832b17ca0ae45f3403585460bca010d237001a2c4c997880d228a00343348021051a313c05a870c8043003462886c503ca003408b8c4e802b3efc997880923ae204436d800d0042138400a8325194a23fc6538c75057221f4937922b054e0ad4212832f006900860008fbf265e20340068669246e2a643868fbf265e202c0068669002a0c546528ca718ea017c00bc61b05cd00560068c4f18a2043c5ff400d802e0034344807f00d50036160800d0042005c00a8c23184a043c5fb4021801a4cbc4059259101a16343348fbf0486005401080450e1a0c5463d83090f1d0116997880b0ce2202492c8493064a31ec187878e80430c9463c4015a65e202c3d287d70d120084080400d801a3064192801700f10036006932f10221b6c405824300f20c54619805d18610036167808500d64a840068689265e202c92c87d7101a19a400a83c30e3e0004022809300f23e2c06580c9080a36bc96686eb04820d540e4834081970c9461840759ce60002036c4fd000101ae00b807500d6151c0364075819601b4997880b078603cc0368547019601ac592932f163e0f0c405406d810a038c1609237265e20543b888110db61cfc405874d0fae02140b980cb01560b3c1dc806d00f2047c4ff8b1f18f60ab42d584d10c4a083c3ac80751f1101b603680d5023e179a06ac325184901b605583b901d203cc1578f9f239a3ac421380d508be0a4c0d5879b00da00b2079c325161503a63eb80cb0cd2047c38f859f11224732071c58d2289035e8a2871e8197032c7bc82c1265e202c167811f068d032e0558eff123102d618b941318a1028e1b980b0813f41a4121818b17d1026623d8511080d016e02d820d183d016e02d851306562ee202dc66906562ee422a90ad062e1a242a38bb915fa00ec22a860300b5020e3348601265e202c40888090db6475c60f82b9016a0c9415180c709ce0c2c1848c75157a0bfc279833f215e429a040c01d1a6d002e1dc800a80e708bc1eb80b080bb49643eb857501ee0322028c6871fbe199a006c609110d0006000808100a2388a000c007001a3664006874b010232540418c8f00e632346388455000248dc02e83791bda324a039c00d0e960204000923700ba2e540418c8f192a1b746488c710c420de40394083800a0032040c32926f601466cc800c809f13540584021820a4c72006c0210032013c010800d191e35240878d46801b020c010804f001a4cbc405800101563bfc040810f00a1020e0278021001a4cbc40886db101600046498d5119fe0b3c08f8d2501e6046c6ff8d408103000468082cf003e3bfc08f8d2680eb027c1364051809e00845018079014631c2027c017004331040108c4104860c9464b402186562f62008c37701610006041874b01060144008802100021be43598e2e800303d400080750022020c02880210dba013c040828d01320ca45918c9504ce324a04ccaf9172a2f3c1558857039e47da040c09917a100860278011010200845e9832919210086008800100422d745eb87411929008600080f50b8e18845918735004101d60088a9b065229ca010c609023216ea008cd9901050006041804f01ea004467d802117a202646a2821b000201d204cc30d00e900860718d490c161d2c64782b31a8a007431081030ac618f2008c0831b3200440aa802101ea026430481190ff2035c01080110132055407a82b10ec6020c3a58b951d3e324204cc0831a9e2f5c10d800101f9004601080830d821d2c91e80990a463c040278fbf01061b0491e874b01ea032c1f480108197013c7df80830d8248f407a80110652190a04cc0830d8248f43a5802101ea03e404c860902321fe406580d7a5360ca430d8bd4819731c414e837b192102666808d4f06f6349a008c74b0cd60ac43b180990022324204cc2b30131008604180510dba055418680f500422ae46388d0119f2073c05f402180a2020c33586dd01ea183c38f87f90196035c56a8d43004228ea06bc0510106032c079808300a2177419492b117ad032e36e830d191a325443e8c9281070214065850d0105032e042804f1a9618246aa408381ea) (ReplayFast.packedGroup 6 0xa02015c02b00f2035428b866d0142016c010811901f2055c29d871f0eba1ddc41680170c3609148f18dc70bf218a432683df0a560544189402f808a145c02f402b8142005c30d8325008a017c336851708a1007630d8016800336540004003800600ac003400380060074020402b800600dc1d4802f035204fc005904306de00ac08f9237006a048426c402f805e007423f852c806f00bc00e847f0a5a000c015811f003a04fc04b800b0ae648dc01a8037012a18842e3808301c6210c01e4037801615cc335871b01de1d8c034867b0c42063c042402f88fe4b3c7008e030056000c00e87fd001619ac01a836f023e04fc7658767022e1c62001c02f0cfe1d2c00e847f246e000c12a80370076201401581ed124e0afc88d86351362056c05c85c700ad00ee01b801d0cfe000c12a847f00760d6c0378802807700dc0178d830d6617949044037803a19fc001825508fe14b40c983b5006e360c35986af0d3a482416c87c8806f007433f800304aa0ed423f852d022a047401784a327a63b9c03b807b015e38b425f81591052049480b4003a46e00bc33f874b003a37fc6fe80db1c0207b40b4809902f6432c7fc881f00760ecc01b816f009a11b400182b68133380406d867f003a11fc1e880ba8077380406d802f0cfe00740c0402f8cfe0074099803b005e036c700817b1af20e3c1c380b30abd00be01d81330cfe007423f811d022a09544938e350cce0b4407f802f12e501be05e824b271d00ee099867f0bb6026c2ec85810d621aac06d87bd0b35000e1418e8f032a000a00ec01d007604cc00f403b81ce00766cc82430016007491b8d99024211fc00e82cf1c6e007c08e81151b32043c098803b0f5e3b6c2c3815f033e063201dc13f0cd648dc01a870d0f2e00ec6c1836f1d950146343866700a20d6c2ab405b804205cc292852700b601bc060832500f2035404c80f6818301bc02d852502e6149c02f80c5008a026633680cb013101be29281730a5e01bc07b405b8a4a027c0b980c900be030402d40c98a4a027c0b9831501aa03d4060d227002d027e07b8315018900ee09f80c9027e049c01d80c101a60dec04f40d381ca00ea04fc09f0a46040a04fc60f024e141c0c484d9013e0c9406940c18076049c0b48103027e0c941bd80d4807704fc28380f901820174093805f06f600ec02240c98ae6141c0b985250a4e040408580c501920112085c1010c1e042c07b812d062a1362085c5730192040a080c05f01cb0c9406a40cb89960122064c0e500910286050805a80c706a430a8165034e24d408680cb04ee09040d486150202024c0a68021027e005c2bd80350c2a18b408581370bee0324079805f0eee19b403140cb834e06a430a8935021a04040b28093006a0534151802123f204dc08580cb019203cc02f863d0cda104a09bc017030e042c1f39031107a04da0b2c53d034e11a40d486150d8a18b40b2865b0b0636b40b38183037505962348615223216847e98165070a11240c18166834f17a40d4810b0c5a069c01141a98bc6042c3169193034f0bfc0c8419d82ce05d40b0817980da391c000415182a205e20a9c15304ad05363a58937020a13cc0a5874b033a041427980490212053401c419d9d8204140ce419f887e061a0cec1e50d8a0d2c9bf8efd03ca14940ce81c30d8a0d347c892f3051e3602058c3c90161019603280b080cf019c058419b899e02c20ccc459016106561e680b08317131c058418989c214a20c3c4e125a1060e27083fa82fb1384922416f89c205ba000c4ff000105e6280800082eb14e400041738a4200020b4c51f0001059e28e800082c3121c000415f8d420002046d079011905760828296812f04cc04b41599c6215120aac50b089d054e2c682388253197c65d411186161ed2038c51700e1040625e8000806b04440808129090200d46ff414d865600a20a5c08f016b0cac022409f86ea02c2035c4330091005e0358017064a02d2005c00b013d039e00580e681b3002c06c40d38016034a04bc00b012d012600580488143002c0504069801601a2043c00b010d04fe005864e8263002c24f412d801620fa094c00b0a19049e00587d88243002c0ed411f80162dd200dc00b0035025600580948237002c1b2411980160db208bc00b03f1044e00586748223002c88a410f80162db2085c00b1acd040e00593428203002c8e440fd8016244207cc00b180d03de0058ca081eb002c65a40f3801633da074c00b177d038e0058b4a81ab002c63e40cb80163472064c00b158902d60058cb28157002c5d0408f80162f32042c00b16ed020e0058b668103002c597407f80162f8a035c00b18b9017e0058c2680bb002c58d405b8016317a025c00b171901160058c34807f002c47a403d80162c1201cc00b152500a60058a7c8043002c9cc401980160dbc1bc809f12b611dc0538090802f090c005887a802b00545b882b31651005615582ad1959003658182b315e1002e00c800d002a002c00b80210052002c8a2886e8043008423f8015001a141c2878001237237f401ac039208500a60058015001a3a72010c00d002a002c74e80290016008443780150016003428c801680430034010402980164512010cb4f1a6a504c69b401795ca297ca098ae6801700540068669265e202c0058ae51ac2005c69a85190096)))) (q (q (ReplayFast.packedGroup 6 0x1742055c05f0ad1026604c818b0051018603080088153005c12340118052004403e404d80a20044051804c814f000c000401980324a42005c0190015003600c800c802b006400a40a180324c82003c0c3000d027e00c900e813b006483c409b8032218204cc0b7000d00160028006812f006424d4095803212d2049c0190989024600c84d6811f00649b5408d803236d2045c0190685021e00c8370810b0064091408380323de2040c0190341009e00c802680ff006415b407d803250ba03dc019173501e600c942a80ef00649d64075a762001a038d20d000d01be00c895c80db216c003406b8df2001a034d209000d018e34c800680c31a5c003405f8d82001a02ec67f000d016e33e800680af0064655405380322e72028c01900f1013e00c8c76809b006463a404b80323262024c01903d9011600c8c9c80830064658403f8032328a01ec019195900ee2ec8006806f1774003403380322e7a018c019057d00be00c8b248057006464f401383461adc04582c4801f006401540018032004c00b802f019e003c7b980190a8e0a3400b800f0066074c09e810500f205540e68031056e1e940b987cd0aaa14ac0b08001210500ce00781050a8e0a342ac87cd0f9e1e94389814f0063006400385a7020a005c14e8067093211e433f852d223600c2017c013005e003c7b9916d046e43fa017c02f001f006400b800e805f006400b8547005e38b4019829d219a006400b80cf0a8e073415b81a102e605540a18f728067006406f808c805f005c00c90331ee604e48414013802600bc00c8007002e00c41a186dd21fe1cec537916c806343fc89c82331ee5004e00c8017002600c40678141000e006400485a705b200bc00b829d0cfe0014a1783711e7a0de47b140318026005c01a813b02823b1a009c02f006e00ec00b8013000e006400480fb0cfe169c123848b0cce00cc018800506861b742c540138032005c7ff80131dc500ee00c8007002e0c9c82a8ee3068608dc11986dd20d61cec82e40378032005c01b803b01e235342b383428077006400b90451dc6052406740378032005c01b8ec71e1205140674037806e00e600b8034806f05240a39018806b0064067402f8032005c067801900ce3dcc0cd829c805b066c02780468057224c993402980320a72011c0070cfe19740af809d124e067c25d402190ae4ad200fc0671d990076008884e8037001c11689510cc24242004c0070e96002200cc74b000d002600480179b32001a004c00900320024001829d002e0d0c0c58f5a8033019c0674009802e0d0c00c8003053a002400385dd117a43ca00cc69f000d005e80b80068027051c067400b83da42dc0c8832300ad001e00180190486006c00b861b000e006c00f801d065600f404783170025001e00d801f003a005c02e82670016008406280230032006c02f8017000e3bf42fe81071d820bfc09f817508ea012a011c01b003a017400f80170c36011433685490071008600d80170c360114336801f003a008401487f90e3e045c00d80170c36151c01488010f12007c022866d00421fe438f92590f26007402e80490996017c011922712ee05cc0b0852b00da0f7c6e582651bd500a600e805d00360ab4010863c803f0064017801f0a2e0cac12180e8803f0064017832b0486023a00ec0190486006400f856500160074074804b002e023c1bc8517003600642ae910708aa0c6403f80930051007600d801d003e00ac05a80190aca002c003802d002e134c03a402b829600ac016c32b00bd00ae00f801b005600743fc801b004218ec1958022805700642b2800b06f20a3400380210aa20414075401f803204fc03186770056002c016801b0c42007a016c01b00fe023c03080e88057006c00c8063051a04fc33b8021009200b400f807f0a2a03a422a8053039a00ac014402d827e188400d401f80920a3400f82590036006419b80210656017c062826306620ccc19585b708aa210c02987fb05f21fdc32681cd03a21d5c2989339005a0c8200fc01b003219b43228faf01e6159400f8243027e011c0478621108500ae31086770fee16dc295852f0ff205cc0b0879300da0f7c20c87a900fa0dbc2424023818a115402f401f8aca018a00dc0190486006a00cc0a10032007c06a40198206005c336861b003200d409380c70ff2008494d401f8206005c00c80350cda007c01181270072031c3b682b300d5008e07c801f802e008400c866d006a049c06387f906560c94055801f005609140118086805714ec3bb861b0cda1e3c0d2800b027e256c040811300e10066050804100420064015811b062a0b3c950804500be00fc1598037027e188431e87f90fae4964667800b036a18543f28017012209ac75581a4806f007c4ad800b002e036479c93fe805700640158325005d00ae0158019014201040108103006e0c9402f40378a761b6c3368036805700ac043401980f2035401080190a761b6c28b802b010219b40508041006f007c00b80238c3602b431e800b0546256c30a8277015204fa00cc02b01f20354040807901fa0284020801f002e186c00c895b00161574269845500ea027a00cc0170c360b3c950801f0a2e04fc316857b006e002c0118615036a0b7c053826b02da0064048810507ca0144928847902c2090424e87a7019900de30d83790612) (q (ReplayFast.packedGroup 5 0x14401780190996000c00c808d00a20a3400b9035002a11e40b08dab093205543d186390222026a00ac52d002a18b402091c4805f000c028802f008e012a017c00300a201140178047899645c2022c20f21dd0086001828d002e01540108045008e058c19487f9006607c2023c01726e101163368097008a0ca457e404580060a34306831b065201148fd402180060a3400b8055008e074c02d8021169d016e001804703a60a3404180be80b3000420f901b02c214b2024c031002e012202ac053002e00c40028049800601c40168049055a01e2029c017009b129c03a404980ce3d3a022c1d317b500ce019861b00a60c945c440338d7600ca021c00300a1010631080410c4e005c5f74041865200de31386210081002e03893a50f0a08ac005402b806a00a4265808a8013010c004402581f60022006c2e9001100060018009004a003401b803b0b4a0e4405280730b8216cc0158045009a0154000805b006247f414a825904fe43ac0248f411312022417182e502ee3b72024c059032a468c8a9919b03f617c4216808900ca012202dcf47032a457a02ad12d032a3cba000c045001a00dc01d8391000208c478c4001809a003401b8025032a0002026c045001a00dc012803b072201cc2e08f65225e4584004800d006e00ec1c880a5008a46a401280730b8244bc148919f1eca034402a84270b4a0a8c01891fd1baa09640fd90eb233a17c4044804986663792022c009001a00dc012803b072201cc2e080a5008a012402680b11e9e3cd47be803123fa0a5412c8f4321d607ec7b88e4b0f1a1f52026c049001a00ec01b80251ee6019c0a94049801a00dc01280dd000100ae2f685a701ba116a012c0e1001a00dc37a805b004a00aa022c04d05661f7c68980a31a6d00ae00b8630801b003402d806300be1ac402480950056065c13e402b802e016c031805f013a01bc319812905bd0036001800d00a2016c031805f00560274557801700f2011403ac09f006501161569171099600d2006c05b00c6017c0228017051a071c006802106522bda010c31b00420ca45e2400d80b6018c02f8017051a071c006831b00f1003602d8063008a01d48a2866d23f60ca400640758cda0aac19e80d70ed9011635880748057016c031805f002e0a340e380470cda00ac0428329013100ae02d806300be0a340488047005e021402d806300be00ac306866d0e1a1e5c002804b041e3bb4022409997c22bec3069270803702b402d80630d564bfc00d4091802e016c031803100be1ac404e8091013245c2048c031012200b49728067044e4df47908097041e01e2052c0370b72029403940ada5fe) (ReplayFast.packedGroup 4 0x8ac88794290499001e00280090016006400f803f0086001c1e88f6506f2013a00fc0091e6a005c00c821b00663df403b890080233df4020807a8017005c0048019009a01ec1598f4f00ee01047be4005800a002600b8053000e006c01a800b0076007c03d82b300820022005c0110015007e003803b002e01ec029803500ce006c0cd862d014218647be4011800e005c01a801b0336019c01d8011003e3d92009c01700f5000e001802a8023000c008400d801a004a00fc0030721007600188b28037000c0144019801a01aa00ac00302fd00260cd8008801b0184003400b8bca001a004c0671e9e01dc7be40078072001c0048109002e041403f8071001602040ae800680171acc03440018002003416f40098006005c0144007802a005c00d805d0016001c0018067003e0fe400480111ecd002e001801b00ba01c41468019002e014c00a8029011601ec00e819900fa029c0d9800a803701c4001802100a200b42658017002a00bc03e803700f6005c1d888c3227e49cc110801a806f000c02887eb010d00be00b93410c2a061403d8037025500b600b808a8043005c0458003002e00a426581d3002e014c03486b3083e01640b081790a563a343e591d70652425ca164019800600b402f8062802b005c0268071000600c402480550042))) (q (ReplayFast.packedGroup 3 0x4400680090062003c00b802700321cec03b808f0126008c00e806d030e09cc0da80a902fa3b544718ecf1dae3b4c75081f702e2002a006c0090032008c00e800d0043005c00d807f08f6042400fc005002e01ec03e816b010d00360028031003a023c02e852500da00344c7827302fa392200ec0170339002e002801700150046003813b000a002400b8019001701ec03e8573000a005c03e801b010e03b423d819c8003001400b82150456000403d807d003a08ec0cb8ef300f1001e00480190c5a00240088f35000e3db400580191efa16a401e861b00ad004600480170032443c00840078012005c2f68019000e) (q (ReplayFast.packedGroup 2 0x42a380170006001a000c02d0012006401c801100160004007800d0a7e02ac292802102cd003e0048017000e008c02e80191da20514266911b08f2007c00d400d800a005c00381350496005400d807d010e0de478381451d85000601c800b0022003400480191db20004097400d802e009419382de8017) (ReplayFast.packedGroup 1 0x90032004c000800300a619dc0208609000a1efc3fc87fb0fae1e642d78dd2800b08d411b84f08007001400b807c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36740 : (runProg 6 (evenMask 217) (s36740,get4 s36740 0) p36740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h102 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R Z7049 u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z4828 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,(R Z5516 u93 93),Z1926,Z1926⟩,⟨(R u62 Z2774 62),Z6272,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z264,Z4201,(R Z7279 u108 108),Z264⟩,⟨(R u7 Z1132 7),(R Z4967 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z6648 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4446,(R (R Z7559 u52 52) u82 82),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R Z5218 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2345,(R (R Z5729 u102 102) u120 120),Z2345,Z2345⟩,⟨Z3412,(R Z6781 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z663,Z4686,(R Z7749 u28 28),Z663⟩,⟨Z1736,(R Z5423 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2535 121),(R Z5960 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R (R Z6883 u52 52) u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,(R Z7114 u108 108),(R u65 Z23 65)⟩,⟨Z956,(R (R Z4849 u76 76) u102 102),Z956,Z956⟩,⟨(R u7 Z1981 7),(R (R Z5537 u93 93) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2830 63),Z6348,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4326 u102 102),Z7324,(R u7 Z316 7)⟩,⟨(R Z1177 u95 95),Z4986,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2171,Z5636,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6714 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4498 u117 117),(R Z7591 u28 28),Z493⟩,⟨(R Z1521 u26 26),Z5237,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u126 Z2384 126),Z5762,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,(R (R (R Z6802 u68 68) u82 82) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z703 u94 94),(R Z4736 u76 76),(R Z7810 u52 52),(R Z703 u94 94)⟩,⟨(R Z1787 u43 43),Z5441,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6028 u68 68),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3696,Z6900,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3993 u76 76) u93 93),Z7191,(R u1 Z40 1)⟩,⟨Z1023,(R Z4884 u76 76),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z5564 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6432,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4360 u120 120),(R Z7421 u52 52),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5008 u102 102) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5660 u102 102) u120 120),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3302 126),(R (R Z6738 u28 28) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z555,Z4561,(R Z7630 u52 52),Z555⟩,⟨Z1650,(R Z5261 u102 102),Z1650,Z1650⟩,⟨(R u107 Z2438 107),(R Z5819 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3515,(R Z6821 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z742 71),(R Z4772 u76 76),(R (R Z7844 u52 52) u108 108),(R u71 Z742 71)⟩,⟨Z1823,Z5465,Z1823,Z1823⟩,⟨Z2649,Z6108,Z2649,Z2649⟩,⟨Z3750,(R Z6932 u82 82),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,Z7224,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,Z4932,Z1080,Z1080⟩,⟨Z2053,(R Z5587 u102 102),Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z6513,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4400 u93 93),(R (R Z7502 u28 28) u82 82),(R u71 Z369 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5039 u120 120),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2295,(R Z5698 u117 117),Z2295,Z2295⟩,⟨Z3352,(R Z6758 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z624,Z4641,(R Z7708 u108 108),Z624⟩,⟨(R u65 Z1695 65),Z5292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,(R (R Z5857 u117 117) u120 120),Z2489,Z2489⟩,⟨Z3599,(R Z6857 u68 68),Z3599,Z3599⟩⟩,⟨⟨Z798,(R (R Z4809 u76 76) u117 117),Z798,Z798⟩,⟨Z1873,(R Z5491 u120 120),Z1873,Z1873⟩,⟨(R Z2713 u120 120),(R Z6196 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3784,(R Z6988 u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7055,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4833 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R (R Z5521 u93 93) u102 102),Z1931,Z1931⟩,⟨(R u62 Z2783 62),(R Z6288 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z270,Z4233,(R Z7293 u82 82),Z270⟩,⟨(R u7 Z1141 7),(R Z4972 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5614 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3071,Z6664,Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4458 u120 120),(R (R Z7566 u52 52) u82 82),Z453⟩,⟨(R u31 Z1449 31),(R Z5223 u93 93),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u62 Z2351 62),(R (R Z5734 u102 102) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R Z6788 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z675,(R Z4698 u120 120),(R (R Z7757 u28 28) u52 52),Z675⟩,⟨Z1752,(R (R Z5427 u93 93) u117 117),Z1752,Z1752⟩,⟨(R u121 Z2548 121),(R (R Z5976 u68 68) u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z6887 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,Z7153,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4856 u76 76) u102 102) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5543 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2839 63),(R (R Z6364 u28 28) u82 82),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4338,(R Z7359 u28 28),(R u71 Z320 71)⟩,⟨Z1191,(R Z4991 u102 102),Z1191,Z1191⟩,⟨(R (R Z2186 u108 108) u122 122),Z5641,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6718 u68 68),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4516 u102 102),(R (R Z7595 u28 28) u52 52),(R Z515 u43 43)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5242,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2396 u102 102),Z5766,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3469,(R Z6806 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4740 u76 76) u102 102),(R Z7814 u108 108),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),Z5447,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,Z6044,Z2632,Z2632⟩,⟨Z3713,Z6906,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u76 76),Z7199,(R u1 Z45 1)⟩,⟨Z1046,(R (R Z4890 u76 76) u117 117),Z1046,Z1046⟩,⟨Z2024,(R (R Z5569 u93 93) u120 120),Z2024,Z2024⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4371 u93 93),(R (R Z7451 u28 28) u52 52),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z5666,Z2254,Z2254⟩,⟨Z3319,(R (R Z6744 u68 68) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z564,Z4566,(R Z7641 u52 52),Z564⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5265 u102 102) u120 120),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2456,(R Z5825 u120 120),Z2456,Z2456⟩,⟨Z3524,(R Z6832 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z765,(R Z4778 u76 76),Z765,Z765⟩,⟨Z1831,(R Z5469 u117 117),Z1831,Z1831⟩,⟨Z2658,Z6128,Z2658,Z2658⟩,⟨Z3756,Z6940,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z163,Z4074,(R Z7234 u108 108),Z163⟩,⟨Z1088,(R Z4952 u93 93),Z1088,Z1088⟩,⟨Z2061,(R Z5594 u117 117),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6528 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4407 u93 93) u117 117),(R Z7515 u82 82),(R u1 Z392 1)⟩,⟨Z1369,(R Z5047 u117 117),Z1369,Z1369⟩,⟨Z2310,(R Z5705 u120 120),Z2310,Z2310⟩,⟨Z3372,(R (R Z6762 u52 52) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),Z4649,(R Z7716 u52 52),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5299 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u108 108),(R Z5866 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3611,(R Z6862 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4814 u76 76) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1885,Z5497,Z1885,Z1885⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6220 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3801,(R Z6995 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7068 u82 82),(R u1 Z15 1)⟩,⟨(R u20 Z880 20),(R (R Z4838 u76 76) u102 102),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1942,(R Z5526 u93 93),Z1942,Z1942⟩,⟨(R u62 Z2790 62),Z6304,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4240 u117 117),Z7300,(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z4976 u93 93) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5627,Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6684 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4464,(R Z7578 u28 28),(R u90 Z472 90)⟩,⟨(R u31 Z1461 31),(R Z5228 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2360 62),(R (R Z5739 u102 102) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,(R (R Z6793 u68 68) u82 82),Z3430,Z3430⟩⟩,⟨⟨Z679,Z4703,(R (R (R Z7764 u28 28) u52 52) u108 108),Z679⟩,⟨(R Z1759 u102 102),(R Z5432 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2582 u52 52),(R (R Z5992 u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3671,(R Z6891 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,Z7162,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z4862 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6392 u82 82),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4346,(R Z7400 u82 82),(R u71 Z325 71)⟩,⟨(R u20 Z1199 20),Z4996,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2228 107),(R (R Z5647 u117 117) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3201 126),(R Z6724 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4530 u102 102),Z7613,(R u107 Z535 107)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5247 u102 102),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u63 Z2409 63),(R Z5771 u120 120),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3495,(R Z6811 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4745 u76 76),(R Z7825 u52 52),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u107 Z1799 107),Z5452,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2640,Z6057,Z2640,Z2640⟩,⟨Z3729,Z6912,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4012 u76 76),(R Z7204 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1072 u117 117),(R Z4923 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,(R (R Z5574 u93 93) u120 120),Z2041,Z2041⟩,⟨(R (R u57 Z2948 57) u61 61),Z6472,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4380 u93 93) u102 102),(R Z7488 u52 52),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5018 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2258,Z5670,Z2258,Z2258⟩,⟨Z3325,(R Z6749 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4580 u120 120),(R (R Z7650 u28 28) u52 52),Z599⟩,⟨(R u1 Z1663 1),Z5272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2469,(R (R Z5832 u117 117) u120 120),Z2469,Z2469⟩,⟨Z3534,(R (R Z6837 u52 52) u68 68),Z3534,Z3534⟩⟩,⟨⟨Z776,(R (R Z4799 u76 76) u93 93),Z776,Z776⟩,⟨Z1847,Z5482,Z1847,Z1847⟩,⟨Z2662,Z6160,Z2662,Z2662⟩,⟨Z3762,(R (R Z6955 u82 82) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4103,(R (R Z7253 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z4956,Z1106,Z1106⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5600 u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6568 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4414 u93 93),(R (R Z7525 u28 28) u82 82),(R u65 Z415 65)⟩,⟨Z1377,Z5209,Z1377,Z1377⟩,⟨(R Z2319 u61 61),(R Z5712 u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3378,(R Z6766 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u93 93),(R Z4658 u117 117),(R (R Z7728 u52 52) u108 108),(R Z651 u93 93)⟩,⟨Z1720,(R Z5304 u120 120),Z1720,Z1720⟩,⟨Z2507,(R Z5898 u82 82),Z2507,Z2507⟩,⟨Z3619,(R (R Z6870 u68 68) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4819 u76 76) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1895,(R Z5504 u117 117),Z1895,Z1895⟩,⟨Z2735,(R Z6240 u82 82),Z2735,Z2735⟩,⟨Z3808,Z7037,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7077,(R u65 Z19 65)⟩,⟨(R u20 Z924 20),(R Z4843 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1948,(R (R Z5532 u93 93) u102 102),Z1948,Z1948⟩,⟨Z2826,Z6328,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),(R Z4315 u93 93),(R Z7309 u82 82),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z4981,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2159,Z5632,Z2159,Z2159⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6704 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z484,Z4486,(R Z7586 u52 52),Z484⟩,⟨(R u62 Z1510 62),(R (R Z5232 u93 93) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2367 62),(R (R (R Z5747 u102 102) u117 117) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,(R (R Z6798 u68 68) u82 82),Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z4716 u117 117),(R Z7801 u52 52),Z696⟩,⟨(R Z1763 u102 102),Z5437,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2598,(R Z6012 u68 68),Z2598,Z2598⟩,⟨Z3677,Z6896,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3927,Z7173,(R u1 Z36 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4866 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z5560 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,(R Z6412 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),(R Z4354 u117 117),Z7412,(R u71 Z329 71)⟩,⟨Z1210,(R Z5004 u102 102),Z1210,Z1210⟩,⟨(R u107 Z2235 107),(R Z5655 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6733 u68 68),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z548,(R (R Z4544 u102 102) u120 120),(R Z7623 u108 108),Z548⟩,⟨(R u31 Z1608 31),(R Z5255 u120 120),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u107 Z2428 107),Z5777,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R (R Z6816 u52 52) u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4749 u76 76),(R Z7833 u108 108),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1818,(R Z5458 u102 102),Z1818,Z1818⟩,⟨Z2645,Z6084,Z2645,Z2645⟩,⟨Z3737,Z6921,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4030 u76 76),Z7216,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨Z2047,(R Z5579 u93 93),Z2047,Z2047⟩,⟨(R u121 Z2957 121),(R Z6488 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4392 u93 93),(R Z7496 u82 82),(R u71 Z362 71)⟩,⟨(R u90 Z1317 90),Z5034,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2262,Z5691,Z2262,Z2262⟩,⟨Z3333,(R Z6753 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z618,Z4630,(R (R Z7693 u28 28) u108 108),Z618⟩,⟨(R u1 Z1674 1),Z5287,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2480 u64 64),Z5841,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,(R (R Z6843 u28 28) u68 68),Z3589,Z3589⟩⟩,⟨⟨Z783,(R Z4803 u76 76),Z783,Z783⟩,⟨(R (R Z1868 u68 68) u108 108),Z5486,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2694,(R Z6180 u82 82),Z2694,Z2694⟩,⟨Z3778,Z6976,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,(R Z7268 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R Z4962 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R (R Z5604 u102 102) u117 117),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6628,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4432,(R Z7546 u82 82),(R u65 Z424 65)⟩,⟨Z1391,Z5214,Z1391,Z1391⟩,⟨Z2334,(R Z5725 u102 102),Z2334,Z2334⟩,⟨Z3385,(R Z6772 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z655,Z4667,(R Z7742 u28 28),Z655⟩,⟨Z1729,(R Z5418 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2516 57),Z5934,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3635,(R (R Z6878 u68 68) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5511 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2743 u61 61),Z6252,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3827,Z7041,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7050,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z4830 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z5517 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u62 Z2777 62),Z6276,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z267,Z4203,(R Z7283 u108 108),Z267⟩,⟨(R u7 Z1135 7),(R (R Z4968 u93 93) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5611,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6652,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z436,Z4450,(R (R (R Z7562 u52 52) u82 82) u108 108),Z436⟩,⟨Z1427,(R Z5219 u120 120),Z1427,Z1427⟩,⟨Z2346,(R Z5730 u102 102),Z2346,Z2346⟩,⟨Z3413,(R Z6782 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z669,Z4687,(R (R Z7750 u28 28) u108 108),Z669⟩,⟨Z1740,(R Z5424 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z5964 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z6884,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R (R Z7133 u28 28) u108 108),(R u65 Z24 65)⟩,⟨Z958,(R (R Z4851 u76 76) u102 102),Z958,Z958⟩,⟨(R u7 Z1984 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,(R Z6352 u82 82),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z317 7),(R Z4328 u102 102),Z7326,(R u7 Z317 7)⟩,⟨Z1182,(R Z4987 u117 117),Z1182,Z1182⟩,⟨Z2180,Z5638,Z2180,Z2180⟩,⟨(R u62 Z3191 62),(R Z6715 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z496,(R Z4502 u120 120),(R Z7592 u28 28),Z496⟩,⟨(R u31 Z1554 31),Z5239,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u126 Z2386 126),Z5763,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R (R Z6803 u68 68) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4737 u76 76) u93 93),Z7811,(R Z704 u94 94)⟩,⟨Z1788,(R Z5443 u102 102),Z1788,Z1788⟩,⟨(R (R Z2612 u82 82) u122 122),Z6032,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3707,Z6901,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3994 u76 76) u93 93),(R Z7192 u28 28),(R u1 Z41 1)⟩,⟨Z1027,(R (R Z4885 u76 76) u117 117),Z1027,Z1027⟩,⟨(R u71 Z2021 71),(R Z5566 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6436 u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4362,Z7423,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5009 u102 102) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5661 u102 102),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3303 126),(R Z6740 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z557,Z4562,(R Z7632 u52 52),Z557⟩,⟨Z1651,(R Z5262 u102 102),Z1651,Z1651⟩,⟨(R u107 Z2440 107),(R Z5820 u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,(R (R Z6825 u68 68) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4773 u76 76) u102 102),(R Z7848 u52 52),(R u71 Z746 71)⟩,⟨Z1825,Z5466,Z1825,Z1825⟩,⟨Z2651,Z6112,Z2651,Z2651⟩,⟨Z3752,Z6933,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4064,Z7227,(R u20 Z158 20)⟩,⟨Z1082,(R Z4933 u117 117),Z1082,Z1082⟩,⟨Z2054,Z5588,Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6516,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4403 u93 93),(R (R Z7508 u82 82) u108 108),(R u71 Z370 71)⟩,⟨Z1341,Z5040,Z1341,Z1341⟩,⟨Z2297,(R Z5699 u120 120),Z2297,Z2297⟩,⟨Z3353,(R Z6759 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z625,Z4642,Z7713,Z625⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,(R Z5858 u117 117),Z2490,Z2490⟩,⟨Z3603,(R Z6858 u68 68),Z3603,Z3603⟩⟩,⟨⟨Z799,(R (R Z4810 u76 76) u120 120),Z799,Z799⟩,⟨Z1874,Z5492,Z1874,Z1874⟩,⟨(R (R Z2714 u84 84) u120 120),Z6208,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3786,(R Z6990 u52 52),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,Z7056,(R u1 Z12 1)⟩,⟨(R Z859 u82 82),(R (R Z4834 u76 76) u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1935,(R Z5522 u93 93),Z1935,Z1935⟩,⟨(R u62 Z2786 62),Z6292,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z290,Z4235,Z7294,Z290⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4973 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5615,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6668 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z455,(R Z4459 u120 120),Z7567,Z455⟩,⟨(R u31 Z1450 31),(R (R Z5224 u93 93) u102 102),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u62 Z2354 62),(R (R Z5735 u102 102) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R (R Z6789 u68 68) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z676,(R Z4699 u120 120),(R (R Z7759 u28 28) u108 108),Z676⟩,⟨Z1753,(R (R Z5428 u93 93) u120 120),Z1753,Z1753⟩,⟨(R Z2556 u117 117),(R Z5980 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,Z6888,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7154 u108 108),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z4857 u76 76) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5544 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2842 63),(R Z6376 u82 82),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4340,(R (R Z7393 u52 52) u108 108),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),Z4992,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2187 u122 122),(R Z5643 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3195 126),(R Z6719 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4524 u102 102),(R Z7596 u28 28),(R Z517 u43 43)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5243 u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨Z3470,(R Z6807 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4741 u76 76),(R Z7817 u52 52),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u107 Z1793 107),Z5448,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2633,(R Z6048 u82 82),Z2633,Z2633⟩,⟨Z3715,(R Z6907 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4006 u76 76) u102 102),(R Z7200 u52 52),(R u65 Z66 65)⟩,⟨Z1047,(R (R Z4891 u76 76) u120 120),Z1047,Z1047⟩,⟨Z2030,(R Z5570 u93 93),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6452,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4372 u93 93),Z7462,(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),Z5015,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2255,Z5667,Z2255,Z2255⟩,⟨Z3321,(R Z6745 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z569 u28 28),Z4570,(R Z7644 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5266 u102 102),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2459,Z5826,Z2459,Z2459⟩,⟨Z3527,(R Z6833 u68 68),Z3527,Z3527⟩⟩,⟨⟨Z770,(R (R Z4780 u76 76) u117 117),Z770,Z770⟩,⟨Z1833,(R Z5470 u120 120),Z1833,Z1833⟩,⟨Z2659,(R Z6132 u28 28),Z2659,Z2659⟩,⟨Z3758,Z6941,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,(R Z4080 u102 102),Z7243,Z194⟩,⟨Z1100,Z4953,Z1100,Z1100⟩,⟨Z2074,(R Z5595 u120 120),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6532,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4408 u93 93) u117 117),(R Z7516 u82 82),(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5051 u117 117) u120 120),Z1370,Z1370⟩,⟨Z2313,(R Z5709 u102 102),Z2313,Z2313⟩,⟨Z3373,(R Z6763 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z647,Z4650,Z7717,Z647⟩,⟨(R u65 Z1704 65),(R Z5300 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,(R (R Z5869 u117 117) u120 120),Z2504,Z2504⟩,⟨Z3613,(R Z6864 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4815 u76 76) u93 93) u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1888,(R Z5499 u117 117),Z1888,Z1888⟩,⟨(R (R Z2718 u84 84) u120 120),Z6224,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3803,(R Z6996 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7069,(R u1 Z16 1)⟩,⟨(R Z889 u26 26),(R Z4839 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1945,(R (R Z5528 u93 93) u117 117),Z1945,Z1945⟩,⟨(R u62 Z2792 62),Z6308,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4244 u120 120),Z7302,(R Z297 u102 102)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4977 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2141,(R Z5628 u117 117),Z2141,Z2141⟩,⟨Z3104,Z6688,Z3104,Z3104⟩⟩,⟨⟨Z473,(R Z4470 u102 102),Z7581,Z473⟩,⟨(R Z1472 u61 61),(R Z5229 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2362 62),(R (R Z5740 u102 102) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3434,(R (R Z6794 u68 68) u82 82),Z3434,Z3434⟩⟩,⟨⟨Z680,(R (R Z4712 u117 117) u120 120),(R (R Z7768 u28 28) u52 52),Z680⟩,⟨(R Z1760 u102 102),Z5433,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2586 u52 52),(R Z6000 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3672,Z6893,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7163 u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z4863 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),(R (R Z5548 u93 93) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6400 u82 82),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4348,(R Z7404 u82 82),(R u71 Z326 71)⟩,⟨(R u20 Z1200 20),(R Z4998 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u107 Z2230 107),(R Z5648 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3202 126),(R (R Z6727 u68 68) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4535 u102 102),(R Z7614 u108 108),(R u107 Z538 107)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5248,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u63 Z2415 63),Z5772,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,(R Z6813 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z4746 u76 76),(R (R Z7828 u52 52) u108 108),(R u7 Z720 7)⟩,⟨(R u107 Z1805 107),(R Z5454 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2642,Z6060,Z2642,Z2642⟩,⟨Z3732,(R Z6918 u82 82),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u76 76),(R (R Z7205 u28 28) u82 82),Z88⟩,⟨(R (R Z1073 u93 93) u117 117),Z4924,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2042,(R Z5575 u93 93),Z2042,Z2042⟩,⟨(R u121 Z2954 121),Z6476,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4382 u93 93),(R Z7489 u82 82),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5019,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2259,(R Z5683 u117 117),Z2259,Z2259⟩,⟨Z3326,(R (R Z6750 u68 68) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z606,Z4582,Z7662,Z606⟩,⟨(R u1 Z1666 1),(R Z5273 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R Z5833 u117 117),Z2472,Z2472⟩,⟨Z3550,(R Z6838 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z777,(R Z4800 u76 76),Z777,Z777⟩,⟨Z1850,Z5483,Z1850,Z1850⟩,⟨Z2663,Z6168,Z2663,Z2663⟩,⟨Z3763,(R (R Z6957 u52 52) u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4108 u117 117),(R Z7254 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z4958,Z1118,Z1118⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5601 u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z3020 57),Z6604,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4415 u93 93),(R (R (R Z7527 u28 28) u82 82) u108 108),(R u65 Z418 65)⟩,⟨(R Z1388 u95 95),Z5210,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2320 u61 61),(R (R Z5713 u102 102) u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3380,(R Z6767 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z652,(R Z4660 u117 117),(R Z7729 u108 108),Z652⟩,⟨Z1723,(R (R Z5307 u117 117) u120 120),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z5910,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R (R Z6874 u68 68) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4820 u76 76) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,(R Z5506 u120 120),Z1897,Z1897⟩,⟨Z2738,Z6244,Z2738,Z2738⟩,⟨Z3809,Z7038,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7078 u108 108),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R (R Z4845 u76 76) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1949,(R (R Z5534 u93 93) u102 102),Z1949,Z1949⟩,⟨(R u63 Z2827 63),Z6332,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4316 u93 93),(R Z7313 u82 82),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z4983,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2160,Z5633,Z2160,Z2160⟩,⟨(R Z3119 u122 122),Z6708,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z485 90),Z4487,Z7587,(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),(R Z5233 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2368 62),(R (R Z5748 u102 102) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,(R (R Z6799 u68 68) u82 82),Z3443,Z3443⟩⟩,⟨⟨(R Z699 u94 94),(R Z4722 u120 120),Z7803,(R Z699 u94 94)⟩,⟨(R Z1764 u102 102),Z5438,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2607 u122 122),(R (R Z6016 u68 68) u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3689,(R Z6897 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3984 u76 76),(R Z7174 u82 82),(R u1 Z37 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4876 u76 76),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z5561 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6420,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4355 u117 117),(R Z7413 u28 28),(R u71 Z330 71)⟩,⟨Z1222,(R Z5005 u102 102),Z1222,Z1222⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5657 u102 102),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z6734 u68 68) u82 82),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z550,(R Z4546 u102 102),(R Z7625 u52 52),Z550⟩,⟨(R u31 Z1614 31),Z5256,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2429,(R Z5779 u117 117),Z2429,Z2429⟩,⟨Z3509,(R Z6817 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z733 71),(R Z4769 u76 76),(R Z7839 u108 108),(R u71 Z733 71)⟩,⟨Z1819,(R (R Z5460 u102 102) u117 117),Z1819,Z1819⟩,⟨Z2646,Z6092,Z2646,Z2646⟩,⟨Z3738,Z6925,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4031 u76 76),(R Z7217 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z4929,Z1077,Z1077⟩,⟨Z2048,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4396 u93 93),(R (R Z7497 u82 82) u108 108),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5036,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2264 u43 43),(R Z5694 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3335,(R (R Z6754 u28 28) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z620,Z4631,(R (R Z7695 u28 28) u52 52),Z620⟩,⟨(R u65 Z1689 65),(R Z5288 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,(R (R Z5847 u117 117) u120 120),Z2482,Z2482⟩,⟨Z3591,(R (R (R Z6844 u28 28) u68 68) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z787,(R Z4805 u76 76),Z787,Z787⟩,⟨(R (R Z1869 u68 68) u108 108),Z5488,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2695,Z6184,Z2695,Z2695⟩,⟨Z3780,(R Z6978 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4194,Z7273,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4963 u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5605 u102 102) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6632,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4440,(R Z7547 u82 82),(R u65 Z427 65)⟩,⟨(R Z1392 u95 95),Z5215,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2336,(R Z5726 u102 102),Z2336,Z2336⟩,⟨Z3386,(R (R Z6775 u68 68) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z657,Z4675,(R Z7743 u28 28),Z657⟩,⟨Z1732,(R Z5419 u93 93),Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z5942,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R (R (R Z6879 u52 52) u68 68) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4824 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5513 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z2744 u61 61),(R Z6256 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3828,(R Z7043 u28 28),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,Z7052,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4831 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1929,(R (R Z5518 u93 93) u120 120),Z1929,Z1929⟩,⟨(R u62 Z2780 62),(R Z6280 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z268,Z4204,(R (R Z7288 u52 52) u108 108),Z268⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z4969 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2119 121),Z5612,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6656,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4451,(R (R Z7563 u82 82) u108 108),Z440⟩,⟨(R u90 Z1433 90),Z5220,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2347,(R Z5732 u102 102),Z2347,Z2347⟩,⟨Z3415,(R (R Z6783 u28 28) u68 68),Z3415,Z3415⟩⟩,⟨⟨Z670,(R Z4695 u117 117),(R (R Z7752 u28 28) u52 52),Z670⟩,⟨Z1741,(R Z5425 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z5968 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z6885,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,Z7145,(R u65 Z25 65)⟩,⟨Z961,(R (R Z4852 u76 76) u102 102),Z961,Z961⟩,⟨(R u7 Z1986 7),(R (R (R Z5539 u93 93) u102 102) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2833 63),(R Z6356 u82 82),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4330,Z7332,(R u71 Z318 71)⟩,⟨(R u20 Z1187 20),(R Z4988 u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5639 u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u62 Z3192 62),(R Z6716 u68 68),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z499,Z4506,(R (R Z7593 u28 28) u108 108),Z499⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5240,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 Z2390 126),(R Z5764 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R (R (R Z6804 u52 52) u68 68) u82 82),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4738 u76 76),(R Z7812 u108 108),Z705⟩,⟨(R Z1789 u43 43),Z5444,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z6036,Z2613,Z2613⟩,⟨Z3708,(R Z6903 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3996 u76 76) u93 93),Z7197,(R u1 Z42 1)⟩,⟨Z1032,(R (R Z4886 u76 76) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z5567 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z6440,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4363,(R Z7440 u108 108),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5010 u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2241 107),Z5664,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3306 126),(R Z6741 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z559,Z4563,(R Z7633 u28 28),Z559⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5263 u102 102),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2451 u127 127),Z5823,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,(R (R Z6829 u28 28) u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z4774 u76 76),(R (R Z7851 u52 52) u108 108),(R u71 Z749 71)⟩,⟨Z1827,Z5467,Z1827,Z1827⟩,⟨Z2655,Z6120,Z2655,Z2655⟩,⟨Z3753,Z6934,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4066 u93 93),(R Z7228 u28 28),(R u20 Z160 20)⟩,⟨Z1084,(R Z4934 u120 120),Z1084,Z1084⟩,⟨Z2055,Z5591,Z2055,Z2055⟩,⟨(R u121 Z2963 121),(R Z6520 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R (R Z4405 u93 93) u117 117),(R (R Z7510 u52 52) u82 82),Z387⟩,⟨(R u31 Z1358 31),(R Z5043 u117 117),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2304,(R (R Z5702 u117 117) u120 120),Z2304,Z2304⟩,⟨Z3355,(R (R Z6760 u68 68) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z629,Z4643,(R Z7714 u108 108),Z629⟩,⟨(R u65 Z1700 65),(R Z5294 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u108 108),(R Z5860 u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3609,(R (R Z6859 u68 68) u108 108),Z3609,Z3609⟩⟩,⟨⟨Z800,(R Z4811 u76 76),Z800,Z800⟩,⟨Z1876,(R Z5495 u117 117),Z1876,Z1876⟩,⟨(R (R Z2715 u84 84) u120 120),Z6212,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3787,Z6991,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7063,(R u1 Z13 1)⟩,⟨(R u20 Z868 20),(R (R Z4835 u76 76) u120 120),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1936,(R Z5524 u93 93),Z1936,Z1936⟩,⟨(R u62 Z2787 62),(R Z6296 u82 82),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z294,(R Z4237 u117 117),Z7295,Z294⟩,⟨(R u7 Z1145 7),(R Z4974 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5625,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6672,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),Z4462,(R Z7568 u28 28),(R Z461 u26 26)⟩,⟨Z1455,(R Z5225 u93 93),Z1455,Z1455⟩,⟨(R u62 Z2356 62),(R Z5736 u102 102),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,(R Z6790 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z677,(R Z4700 u120 120),(R (R Z7761 u28 28) u52 52),Z677⟩,⟨Z1754,(R Z5429 u93 93),Z1754,Z1754⟩,⟨Z2560,(R Z5984 u68 68),Z2560,Z2560⟩,⟨Z3668,Z6889,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7158,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z4860 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5545 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6380 u82 82),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4342,(R Z7398 u82 82),(R u71 Z322 71)⟩,⟨(R u20 Z1195 20),Z4994,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5644 u120 120),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3197 126),(R Z6720 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4528 u102 102),Z7607,(R Z518 u43 43)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5244 u120 120),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2403,Z5769,Z2403,Z2403⟩,⟨Z3471,(R (R Z6808 u28 28) u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4743 u76 76),(R Z7821 u52 52),(R u7 Z714 7)⟩,⟨Z1794,(R Z5450 u117 117),Z1794,Z1794⟩,⟨(R Z2634 u52 52),Z6052,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3725,Z6909,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4008 u76 76) u102 102),(R Z7202 u82 82),(R u65 Z68 65)⟩,⟨Z1049,(R (R (R Z4898 u76 76) u117 117) u120 120),Z1049,Z1049⟩,⟨Z2033,(R Z5572 u93 93),Z2033,Z2033⟩,⟨(R u57 Z2946 57),(R Z6456 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4377 u93 93) u102 102),(R Z7479 u108 108),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),Z5016,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,(R Z5668 u117 117),Z2256,Z2256⟩,⟨Z3322,(R (R Z6746 u52 52) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z570 u28 28),Z4571,(R Z7646 u28 28),(R Z570 u28 28)⟩,⟨(R Z1658 u94 94),Z5270,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2461,(R Z5828 u117 117),Z2461,Z2461⟩,⟨Z3528,(R Z6834 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z771,(R (R Z4781 u76 76) u120 120),Z771,Z771⟩,⟨Z1836,Z5471,Z1836,Z1836⟩,⟨Z2660,Z6144,Z2660,Z2660⟩,⟨Z3759,(R Z6942 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4096,(R Z7244 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,Z4954,Z1102,Z1102⟩,⟨(R (R Z2077 u102 102) u120 120),Z5596,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4411 u93 93) u120 120),(R (R Z7518 u82 82) u108 108),(R u1 Z404 1)⟩,⟨Z1375,(R Z5054 u120 120),Z1375,Z1375⟩,⟨(R Z2316 u61 61),(R Z5710 u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3375,(R Z6764 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u93 93),Z4654,(R Z7723 u108 108),(R Z649 u93 93)⟩,⟨Z1706,Z5301,Z1706,Z1706⟩,⟨(R Z2505 u108 108),(R Z5874 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3615,(R (R Z6865 u68 68) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4816 u76 76) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1893,Z5501,Z1893,Z1893⟩,⟨Z2723,Z6232,Z2723,Z2723⟩,⟨Z3805,(R Z7025 u52 52),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7070,(R u1 Z17 1)⟩,⟨Z917,(R Z4841 u76 76),Z917,Z917⟩,⟨Z1946,(R (R Z5529 u93 93) u120 120),Z1946,Z1946⟩,⟨(R u126 Z2816 126),Z6320,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4247,(R Z7303 u108 108),(R Z298 u102 102)⟩,⟨(R u71 Z1158 71),Z4979,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z5629 u120 120),Z2151,Z2151⟩,⟨Z3106,(R Z6692 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z476 90),Z4474,Z7583,(R u90 Z476 90)⟩,⟨(R u62 Z1504 62),(R Z5230 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2364 62),(R Z5741 u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3437,(R (R Z6795 u68 68) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z683,(R Z4714 u117 117),Z7798,Z683⟩,⟨(R Z1761 u102 102),Z5435,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2589,(R Z6004 u68 68),Z2589,Z2589⟩,⟨Z3674,Z6894,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3895 u76 76),(R (R Z7168 u52 52) u108 108),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R (R Z4864 u76 76) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),(R Z5549 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6404,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4350,(R (R Z7407 u82 82) u108 108),(R u71 Z327 71)⟩,⟨(R u20 Z1201 20),Z5000,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u107 Z2232 107),(R Z5650 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3207 126),(R Z6731 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4540 u102 102) u117 117),Z7615,(R Z540 u76 76)⟩,⟨(R u31 Z1574 31),Z5250,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u63 Z2417 63),(R Z5775 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,(R (R Z6814 u68 68) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4747 u76 76) u117 117),(R Z7829 u108 108),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u107 Z1808 107),(R Z5456 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2643,Z6076,Z2643,Z2643⟩,⟨Z3733,Z6919,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4022 u76 76),(R Z7210 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4925,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2044,(R (R Z5577 u93 93) u117 117),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R Z6480 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4384 u93 93),(R (R Z7491 u28 28) u82 82),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),Z5029,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,Z5685,Z2260,Z2260⟩,⟨Z3327,(R Z6751 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z609,Z4583,(R Z7663 u108 108),Z609⟩,⟨(R u1 Z1668 1),(R Z5274 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2475 u64 64),(R Z5835 u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,(R (R Z6840 u28 28) u68 68),Z3572,Z3572⟩⟩,⟨⟨Z779,(R Z4801 u76 76),Z779,Z779⟩,⟨Z1856,(R Z5484 u117 117),Z1856,Z1856⟩,⟨Z2664,Z6172,Z2664,Z2664⟩,⟨Z3775,(R Z6961 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4112 u120 120),Z7266,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4959,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z2081 u120 120),(R Z5602 u102 102),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),Z6608,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u93 93),(R (R (R Z7529 u28 28) u52 52) u82 82),(R u65 Z421 65)⟩,⟨(R Z1389 u95 95),(R Z5211 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2323,(R (R Z5714 u102 102) u120 120),Z2323,Z2323⟩,⟨Z3382,(R Z6768 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4662 u120 120),(R Z7732 u52 52),Z653⟩,⟨Z1724,(R Z5308 u117 117),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z5926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R (R Z6876 u52 52) u68 68),Z3632,Z3632⟩⟩,⟨⟨Z811,(R (R Z4821 u76 76) u93 93),Z811,Z811⟩,⟨(R Z1919 u102 102),(R Z5509 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2740 u61 61),Z6245,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3823,(R Z7039 u82 82),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7079,(R u65 Z21 65)⟩,⟨Z943,(R (R Z4846 u76 76) u120 120),Z943,Z943⟩,⟨Z1950,(R (R Z5535 u93 93) u102 102),Z1950,Z1950⟩,⟨Z2828,(R Z6336 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z308 7),Z4319,Z7320,(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z4984,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,(R Z5634 u117 117),Z2161,Z2161⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6712 u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z486 90),Z4490,(R Z7589 u28 28),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),Z5235,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2377 126),(R (R Z5750 u102 102) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R (R Z6800 u68 68) u82 82),Z3445,Z3445⟩⟩,⟨⟨(R Z701 u94 94),(R Z4723 u120 120),(R Z7804 u108 108),(R Z701 u94 94)⟩,⟨Z1765,(R Z5439 u117 117),Z1765,Z1765⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z6020 u68 68),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3690,Z6898,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3990 u76 76),Z7176,(R u1 Z38 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z4879 u76 76) u117 117),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6424,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4356 u117 117),Z7416,(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5006 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5658 u102 102),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z6735 u68 68),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z551,(R Z4547 u102 102),(R Z7627 u108 108),Z551⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5258 u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u107 Z2432 107),(R Z5780 u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3510,(R Z6818 u68 68),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4770 u76 76) u93 93),(R Z7842 u52 52),(R u71 Z736 71)⟩,⟨Z1820,(R (R Z5461 u102 102) u120 120),Z1820,Z1820⟩,⟨Z2647,Z6100,Z2647,Z2647⟩,⟨Z3739,Z6927,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4038 u76 76) u120 120),Z7222,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,Z4930,Z1078,Z1078⟩,⟨Z2050,(R (R Z5582 u93 93) u117 117),Z2050,Z2050⟩,⟨(R u121 Z2959 121),Z6508,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4397 u93 93),(R (R Z7499 u52 52) u82 82),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5037,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2266 u43 43),(R Z5695 u120 120),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3337,(R Z6756 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4636 u117 117),Z7705,Z621⟩,⟨(R u65 Z1692 65),(R Z5289 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R Z5848 u117 117),Z2484,Z2484⟩,⟨Z3596,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3596,Z3596⟩⟩,⟨⟨Z788,(R Z4806 u76 76),Z788,Z788⟩,⟨(R (R Z1870 u68 68) u108 108),Z5489,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2700,Z6188,Z2700,Z2700⟩,⟨Z3782,(R Z6980 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z247,Z4196,(R Z7274 u108 108),Z247⟩,⟨(R (R Z1128 u82 82) u94 94),Z4964,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2093 57),(R Z5606 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6636,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4442,(R (R Z7548 u82 82) u108 108),(R u65 Z428 65)⟩,⟨(R Z1393 u95 95),Z5216,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,(R Z5727 u102 102),Z2342,Z2342⟩,⟨Z3388,(R (R Z6779 u68 68) u82 82),Z3388,Z3388⟩⟩,⟨⟨Z660,(R Z4679 u117 117),(R (R Z7744 u28 28) u108 108),Z660⟩,⟨Z1734,(R (R Z5420 u93 93) u102 102),Z1734,Z1734⟩,⟨(R u57 Z2524 57),Z5950,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3642,(R (R Z6880 u68 68) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R Z4826 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1923 u117 117),(R Z5514 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2745 u61 61),Z6264,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3829,Z7047,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7054 u82 82),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4832 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1930,(R Z5519 u93 93),Z1930,Z1930⟩,⟨(R u62 Z2781 62),Z6284,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z269,Z4206,(R Z7289 u108 108),Z269⟩,⟨(R u7 Z1139 7),(R Z4971 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5613 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6660 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z444,(R Z4455 u117 117),(R (R Z7564 u52 52) u82 82),Z444⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5222 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,(R Z5733 u102 102),Z2348,Z2348⟩,⟨Z3422,(R Z6785 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z674,(R Z4696 u117 117),(R Z7754 u28 28),Z674⟩,⟨Z1746,(R Z5426 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z5972 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z6886,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7148 u108 108),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z4853 u76 76) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5540 u93 93) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2836 63),(R Z6360 u82 82),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4332,(R Z7333 u28 28),(R u71 Z319 71)⟩,⟨(R u20 Z1189 20),Z4989,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5640 u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u62 Z3193 62),(R (R Z6717 u68 68) u82 82),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z514,(R Z4514 u102 102),(R Z7594 u28 28),Z514⟩,⟨(R u31 Z1558 31),Z5241,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u126 Z2393 126),(R Z5765 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,(R (R Z6805 u68 68) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R Z4739 u76 76),(R (R Z7813 u52 52) u108 108),(R u7 Z707 7)⟩,⟨(R Z1790 u43 43),Z5446,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2629,Z6040,Z2629,Z2629⟩,⟨Z3710,Z6905,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u76 76),(R Z7198 u108 108),(R u1 Z44 1)⟩,⟨Z1044,(R Z4887 u76 76),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z6444 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4364,(R (R Z7449 u28 28) u108 108),(R u7 Z336 7)⟩,⟨Z1235,Z5013,Z1235,Z1235⟩,⟨Z2253,Z5665,Z2253,Z2253⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6743 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z561,Z4564,(R Z7639 u108 108),Z561⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z5264 u102 102) u117 117),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2454,(R Z5824 u117 117),Z2454,Z2454⟩,⟨Z3522,(R Z6831 u68 68),Z3522,Z3522⟩⟩,⟨⟨Z758,(R Z4777 u76 76),Z758,Z758⟩,⟨Z1829,Z5468,Z1829,Z1829⟩,⟨Z2656,Z6124,Z2656,Z2656⟩,⟨Z3754,Z6939,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4068 u93 93),Z7232,(R u20 Z161 20)⟩,⟨Z1087,Z4935,Z1087,Z1087⟩,⟨Z2056,Z5592,Z2056,Z2056⟩,⟨(R (R u121 Z2964 121) u122 122),Z6524,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4406 u93 93) u117 117),(R (R Z7512 u28 28) u82 82),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5044 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,(R Z5703 u117 117),Z2306,Z2306⟩,⟨Z3359,(R Z6761 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z632,Z4644,Z7715,Z632⟩,⟨(R u65 Z1701 65),Z5296,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2502 u108 108),(R Z5864 u117 117),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3610,(R (R Z6861 u52 52) u68 68),Z3610,Z3610⟩⟩,⟨⟨Z804,(R (R Z4813 u76 76) u93 93),Z804,Z804⟩,⟨Z1879,(R Z5496 u120 120),Z1879,Z1879⟩,⟨(R Z2716 u84 84),Z6216,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3789,(R Z6993 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7064 u108 108),(R u1 Z14 1)⟩,⟨(R u20 Z877 20),(R Z4836 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1937,(R Z5525 u93 93),Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z6300,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4239 u117 117),(R Z7297 u28 28),(R Z295 u102 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z4975 u93 93) u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2128 121),Z5626,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6680,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z462,Z4463,Z7572,Z462⟩,⟨(R u31 Z1458 31),(R Z5227 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u62 Z2358 62),(R Z5738 u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,(R (R Z6791 u52 52) u68 68),Z3428,Z3428⟩⟩,⟨⟨Z678,Z4702,(R Z7762 u28 28),Z678⟩,⟨Z1758,Z5431,Z1758,Z1758⟩,⟨(R Z2581 u52 52),(R Z5988 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3670,Z6890,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7159 u108 108),(R u65 Z30 65)⟩,⟨Z969,(R Z4861 u76 76),Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z5546 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6384 u82 82),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4344,(R Z7399 u82 82),(R u71 Z324 71)⟩,⟨Z1197,Z4995,Z1197,Z1197⟩,⟨(R u107 Z2226 107),Z5645,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3198 126),(R (R Z6721 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4529 u102 102),(R Z7608 u108 108),(R Z519 u43 43)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5245,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u63 Z2404 63),(R Z5770 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,(R Z6810 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4744 u76 76),(R Z7823 u108 108),(R u7 Z716 7)⟩,⟨(R u107 Z1796 107),(R Z5451 u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2635 u52 52),Z6056,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3727,Z6911,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u76 76),(R Z7203 u82 82),(R u65 Z70 65)⟩,⟨Z1050,Z4922,Z1050,Z1050⟩,⟨Z2036,(R (R Z5573 u93 93) u117 117),Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z6468,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4379 u93 93) u102 102),(R (R Z7484 u52 52) u108 108),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5017 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2257,(R Z5669 u120 120),Z2257,Z2257⟩,⟨Z3323,(R Z6748 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z572 u28 28),(R Z4578 u120 120),(R Z7647 u28 28),(R Z572 u28 28)⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨Z2463,(R Z5829 u120 120),Z2463,Z2463⟩,⟨Z3531,(R (R Z6835 u68 68) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z774,(R Z4782 u76 76),Z774,Z774⟩,⟨Z1845,Z5481,Z1845,Z1845⟩,⟨Z2661,Z6148,Z2661,Z2661⟩,⟨Z3760,(R Z6947 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4100,Z7247,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z4955 u102 102),Z1105,Z1105⟩,⟨(R Z2078 u102 102),(R Z5598 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3018,(R Z6560 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4412 u93 93) u120 120),(R (R Z7520 u52 52) u82 82),(R u1 Z405 1)⟩,⟨Z1376,(R Z5208 u93 93),Z1376,Z1376⟩,⟨(R Z2318 u61 61),(R Z5711 u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3376,(R (R Z6765 u68 68) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u93 93),Z4655,(R Z7727 u108 108),(R Z650 u93 93)⟩,⟨Z1712,(R Z5303 u117 117),Z1712,Z1712⟩,⟨(R Z2506 u108 108),Z5878,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3616,(R (R Z6867 u52 52) u68 68),Z3616,Z3616⟩⟩,⟨⟨Z808,(R (R Z4818 u76 76) u93 93),Z808,Z808⟩,⟨Z1894,(R (R Z5503 u117 117) u120 120),Z1894,Z1894⟩,⟨Z2729,Z6236,Z2729,Z2729⟩,⟨Z3806,(R Z7027 u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7076,(R u1 Z18 1)⟩,⟨(R u20 Z922 20),(R Z4842 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1947,(R Z5530 u93 93),Z1947,Z1947⟩,⟨Z2825,Z6324,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R Z7308 u82 82),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z4980 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5630,Z2157,Z2157⟩,⟨Z3115,(R Z6700 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u90 Z483 90),Z4482,(R Z7584 u108 108),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),(R (R Z5231 u93 93) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2365 62),(R (R Z5744 u102 102) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,(R (R (R Z6796 u28 28) u68 68) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z689,(R Z4715 u117 117),(R Z7799 u108 108),Z689⟩,⟨Z1762,Z5436,Z1762,Z1762⟩,⟨Z2592,(R Z6008 u68 68),Z2592,Z2592⟩,⟨Z3675,Z6895,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3914,(R Z7169 u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z982 20),(R (R Z4865 u76 76) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2010 71),(R Z5559 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6408,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4351,(R (R Z7409 u52 52) u82 82),(R u71 Z328 71)⟩,⟨Z1206,(R Z5002 u102 102),Z1206,Z1206⟩,⟨(R u107 Z2233 107),(R Z5653 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6732 u68 68),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z547,(R (R Z4542 u102 102) u120 120),(R Z7621 u52 52),Z547⟩,⟨Z1606,(R Z5254 u117 117),Z1606,Z1606⟩,⟨(R Z2423 u43 43),(R Z5776 u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,(R Z6815 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4748 u76 76) u120 120),(R Z7832 u52 52),(R u7 Z723 7)⟩,⟨Z1814,(R Z5457 u102 102),Z1814,Z1814⟩,⟨Z2644,Z6080,Z2644,Z2644⟩,⟨Z3735,Z6920,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4024 u76 76),(R (R Z7211 u82 82) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4926 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2046,(R (R Z5578 u93 93) u120 120),Z2046,Z2046⟩,⟨(R u121 Z2956 121),Z6484,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4390 u93 93),(R Z7494 u82 82),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z5689 u117 117),Z2261,Z2261⟩,⟨Z3328,(R Z6752 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z615,Z4624,(R (R Z7683 u52 52) u108 108),Z615⟩,⟨(R u1 Z1672 1),Z5275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),(R Z5840 u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,(R (R Z6841 u28 28) u68 68),Z3575,Z3575⟩⟩,⟨⟨Z780,(R (R Z4802 u76 76) u102 102),Z780,Z780⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5485 u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2665,Z6176,Z2665,Z2665⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4115,Z7267,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4960,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5603 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6620,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4422,(R (R Z7530 u28 28) u82 82),(R u65 Z422 65)⟩,⟨(R Z1390 u95 95),Z5212,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2325,(R Z5715 u102 102),Z2325,Z2325⟩,⟨Z3384,(R (R Z6769 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z654,Z4666,(R Z7741 u28 28),Z654⟩,⟨Z1726,(R Z5310 u120 120),Z1726,Z1726⟩,⟨(R u57 Z2515 57),Z5930,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,(R Z6877 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5510 u93 93) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2741 u61 61),Z6248,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3826,Z7040,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7097 u28 28),(R u65 Z22 65)⟩,⟨Z954,(R Z4847 u76 76),Z954,Z954⟩,⟨Z1977,(R (R Z5536 u93 93) u102 102),Z1977,Z1977⟩,⟨Z2829,Z6340,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z315 7),Z4322,(R Z7322 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z4985,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,(R Z5635 u120 120),Z2162,Z2162⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6713 u68 68),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z488 u76 76),Z4495,(R Z7590 u28 28),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),(R Z5236 u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),Z5761,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R (R Z6801 u68 68) u82 82),Z3446,Z3446⟩⟩,⟨⟨(R Z702 u94 94),(R Z4734 u76 76),(R Z7808 u108 108),(R Z702 u94 94)⟩,⟨Z1771,(R Z5440 u120 120),Z1771,Z1771⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z6024 u52 52) u68 68),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3691,(R Z6899 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3992 u76 76),(R Z7178 u28 28),(R u1 Z39 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4883 u76 76),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R (R Z5563 u93 93) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2902 u64 64),Z6428,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4358 u120 120),(R Z7419 u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5007 u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5659 u102 102) u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6737 u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z553,(R Z4548 u102 102),(R (R Z7628 u52 52) u108 108),Z553⟩,⟨Z1649,(R Z5260 u102 102),Z1649,Z1649⟩,⟨(R u107 Z2434 107),(R (R Z5783 u117 117) u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3512,(R (R Z6819 u28 28) u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z740 71),(R Z4771 u76 76),(R Z7843 u108 108),(R u71 Z740 71)⟩,⟨Z1822,(R Z5462 u102 102),Z1822,Z1822⟩,⟨Z2648,Z6104,Z2648,Z2648⟩,⟨Z3741,(R Z6928 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u76 76),(R Z7223 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4931,Z1079,Z1079⟩,⟨Z2052,(R (R Z5584 u93 93) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2960 121),Z6512,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4399 u93 93),(R Z7501 u82 82),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5038 u117 117),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2267 u43 43),Z5696,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3351,(R Z6757 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z623,(R Z4640 u120 120),Z7707,Z623⟩,⟨(R u65 Z1694 65),Z5290,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,(R Z5850 u120 120),Z2488,Z2488⟩,⟨Z3598,(R Z6856 u68 68),Z3598,Z3598⟩⟩,⟨⟨Z794,(R Z4807 u76 76),Z794,Z794⟩,⟨Z1871,(R Z5490 u117 117),Z1871,Z1871⟩,⟨Z2706,Z6192,Z2706,Z2706⟩,⟨Z3783,(R Z6982 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z261,(R Z4200 u93 93),Z7278,Z261⟩,⟨Z1129,(R Z4966 u93 93),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5609,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6644,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4445,(R (R Z7557 u82 82) u108 108),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),Z5217,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2344,(R (R Z5728 u102 102) u117 117),Z2344,Z2344⟩,⟨Z3390,(R Z6780 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z661,(R Z4684 u120 120),(R (R Z7746 u28 28) u52 52),Z661⟩,⟨Z1735,(R Z5421 u93 93),Z1735,Z1735⟩,⟨(R u57 Z2525 57),(R Z5956 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3644,(R (R Z6881 u52 52) u68 68),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4827 u76 76) u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,(R Z5515 u93 93),Z1925,Z1925⟩,⟨Z2772,Z6268,Z2772,Z2772⟩,⟨Z3830,Z7048,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36740 ok36740)
