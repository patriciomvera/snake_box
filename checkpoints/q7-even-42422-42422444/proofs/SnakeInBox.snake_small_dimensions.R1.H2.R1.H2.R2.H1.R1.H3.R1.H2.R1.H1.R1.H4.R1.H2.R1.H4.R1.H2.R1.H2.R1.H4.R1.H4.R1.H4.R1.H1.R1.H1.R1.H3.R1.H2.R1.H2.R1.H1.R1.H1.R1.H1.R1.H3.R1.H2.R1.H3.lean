import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s18287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144013269854797876) (lf 90117) (lf 90117)) (node (lf 15637815433) (lf 7674593206973476683784) (lf 15637815433) (lf 15637815433)) (lf 186922681647124) (lf 3359063)) (node (node (lf 80999653353768227677749252) (lf 9372062982216054931510) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 675621314274443284) (lf 11879702701) (lf 11879702701)) (lf 13134550210374361710628) (lf 954862082686615563)) (node (node (lf 117110136348821) (lf 1035933474525855808) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823216705567) (lf 909828290939273254) (lf 69823216705567) (lf 69823216705567)) (lf 1761463) (lf 16644104312)) (node (node (lf 104464276209814) (lf 136354475212896) (lf 104464276209814) (lf 104464276209814)) (lf 12101532530700077006856) (lf 3490077) (lf 123155772080156))) (node (node (node (lf 1204359) (lf 9371900851529957670964) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 936849886690279432) (lf 96218878664867) (lf 96218878664867)) (lf 15034138836) (lf 3309929)) (node (node (lf 1302673) (lf 116555346772026) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 828759098391920660) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1908841) (lf 126452897726522)) (node (node (lf 963870386419851398) (lf 15301640264) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 141300197744817) (lf 936853188446388286) (lf 141300197744817) (lf 141300197744817)) (lf 69826438225983) (lf 8486313007608072929308)) (node (node (lf 6644097059) (lf 6493884492663606050824) (lf 6644097059) (lf 6644097059)) (lf 42336231399437) (lf 3309867) (lf 98967589650476))) (node (node (node (lf 2483200005) (lf 1035927976698921014) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 5534689831825006821388) (lf 103915460010125) (lf 103915460010125)) (lf 14832853205) (lf 3506553)) (node (node (lf 5435957261) (lf 17046683706) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 7674584207470803320854) (lf 101717107859607) (lf 101717107859607)) (lf 876621) (lf 13691314252)) (node (node (lf 981871590655615114) (lf 136353133035596) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734412161093) (lf 1044949469739335760) (lf 46734412161093) (lf 46734412161093)) (lf 3252619) (lf 8043645193033766928412)) (node (node (lf 125906229502117) (lf 666607517949919240) (lf 125906229502117) (lf 125906229502117)) (lf 6376005711) (lf 3391803) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 112162400469046) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 7010456379322219577356) (lf 7449600047) (lf 7449600047)) (lf 105785658228184424664121374) (lf 963856091224653852)) (node (node (lf 5570207763) (lf 963875880487796800) (lf 5570207763) (lf 5570207763)) (node (lf 1414164371814629402) (lf 8560172038198548529174) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407076245678) (lf 1117012563415990362)) (node (node (lf 990895282651873420) (lf 125358687682646) (lf 990895282651873420) (lf 990895282651873420)) (lf 5839069251) (lf 3260685) (lf 116558702215196)) (node (node (lf 11208532105) (lf 6272586614173472079880) (lf 11208532105) (lf 11208532105)) (lf 12396644407632502292496) (lf 3293511) (lf 125355869110316)))) (node (node (node (node (lf 155659) (lf 8486367063997741006900) (lf 155659) (lf 155659)) (node (lf 1044931881714614408) (lf 7010528434717234380808) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14832803989) (lf 3539291)) (node (node (lf 112711552868493) (lf 981890277923356730) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 6272586620770541846548) (lf 11879686289) (lf 11879686289)) (lf 127558718357668) (lf 12080701492)) (node (node (lf 954862087519248530) (lf 139650862661696) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 140200686117039) (lf 1071957877524906022) (lf 140200686117039) (lf 140200686117039)) (lf 3080313) (lf 6641602571436743295004)) (node (node (lf 237585) (lf 136354743648356) (lf 237585) (lf 237585)) (lf 99739700883462732043010058) (lf 3244321) (lf 125354795368476))) (node (node (node (lf 1597579) (lf 119858847760436) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 855758702299824136) (lf 1417261) (lf 1417261)) (lf 1794139) (lf 3285391)) (node (node (lf 1695883) (lf 1144031961552699450) (lf 1695883) (lf 1695883)) (node (lf 103366442524836) (lf 936849887495585812) (lf 103366442524836) (lf 103366442524836)) (lf 66527500738633) (lf 105562176553024)) (node (node (lf 188425) (lf 16643981384) (lf 188425) (lf 188425)) (node (lf 1153027620231151800) (lf 1044942878038360132) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17114718399) (lf 7084369465202851627036)) (node (node (lf 93469629776035) (lf 8559919828922833928200) (lf 93469629776035) (lf 93469629776035)) (lf 114912724082829) (lf 3309873) (lf 8412535047308448284716))) (node (node (node (lf 10000343173) (lf 864791188845625398) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 6272559594774731063308) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101305037) (lf 3416479)) (node (node (lf 401425) (lf 12885491776) (lf 401425) (lf 401425)) (node (lf 12819292311) (lf 7453250300183650320406) (lf 12819292311) (lf 12819292311)) (lf 630829) (lf 1026937272333533268)) (node (node (lf 1946378261) (lf 8412724220483030745172) (lf 1946378261) (lf 1946378261)) (lf 97926090784102505085681668) (lf 3449251) (lf 105563585773596)) (node (node (lf 56628540137507) (lf 6051207670890045292552) (lf 56628540137507) (lf 56628540137507)) (lf 7449731147) (lf 3211583) (lf 1116987273641525292))) (node (node (node (lf 79174032212100) (lf 9371909859828724056118) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040468655) (lf 828759097855049740) (lf 16040468655) (lf 16040468655)) (lf 6510338129) (lf 10470088732)) (node (node (lf 10403094675) (lf 8412697187890150195264) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 936849887898239002) (lf 12953559213) (lf 12953559213)) (lf 811059) (lf 1117015860944044043)) (node (node (lf 253979) (lf 8412724223781565628506) (lf 253979) (lf 253979)) (lf 1468220762757857346) (lf 3211535) (lf 8412679153700431380508)) (node (node (lf 15637815463) (lf 7453178234893030866952) (lf 15637815463) (lf 15637815463)) (lf 123159329751244) (lf 3195211) (lf 1116987273641803820)))) (node (node (node (node (lf 548883) (lf 918833285130944564) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 8560054936911655288840) (lf 1400875) (lf 1400875)) (lf 6376054867) (lf 3318163)) (node (node (lf 7526974222789667537028) (lf 12885426234) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 693635712783958036) (lf 3959857203) (lf 3959857203)) (lf 7449944167) (lf 1008906378532012043)) (node (node (lf 3691175955) (lf 14227767368) (lf 3691175955) (lf 3691175955)) (node (lf 1144019871287591070) (lf 1044936280029069354) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 17249018089) (lf 94568469331996)) (node (node (lf 794641) (lf 16643981418) (lf 794641) (lf 794641)) (lf 120410282221763) (lf 3162407) (lf 136349911810076))) (node (node (node (lf 7158066364012550996100) (lf 12080463924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 8560172030501967134728) (lf 3020251173) (lf 3020251173)) (lf 1558297154224209946) (lf 3473779)) (node (node (lf 1433759) (lf 14630469690) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 8560145015501272629268) (lf 30239992635415) (lf 30239992635415)) (lf 16712016101) (lf 12885426187)) (node (node (lf 85231410240267290920763402) (lf 117661435084876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1071971072872398928) (lf 1597507) (lf 1597507)) (lf 17249067201) (lf 9371765730346996776988)) (node (node (lf 55528894275589) (lf 6124985639985762959368) (lf 55528894275589) (lf 55528894275589)) (lf 121509793800333) (lf 3424565) (lf 864785690750566444))) (node (node (node (lf 13221601413) (lf 8486367065097252634678) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 7231790286609372577804) (lf 3288719399) (lf 3288719399)) (lf 14832738461) (lf 3539327)) (node (node (lf 11879456909) (lf 112163071557696) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 855785094336987158) (lf 12416639157) (lf 12416639157)) (lf 69826438324271) (lf 1008923970718318603)) (node (node (lf 1279038238836817932) (lf 125358553464916) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 125908377247941) (lf 3178761) (lf 981870486714122268)) (node (node (lf 1324114369164197927) (lf 828744803935240200) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 14027448523) (lf 3522881) (lf 954857686116761644))) (node (node (node (lf 352267) (lf 1026920777712959542) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 5682272796012252938260) (lf 12819226791) (lf 12819226791)) (lf 140752589652176) (lf 1026915282100977708)) (node (node (lf 3556941843) (lf 8412724209487914467392) (lf 3556941843) (lf 3556941843)) (node (lf 12684992669) (lf 882806693040783396) (lf 12684992669) (lf 12684992669)) (lf 2040039) (lf 15301959780)) (node (node (lf 2080595991) (lf 14630600794) (lf 2080595991) (lf 2080595991)) (lf 1468229559387799618) (lf 3326223) (lf 9150548916650155622428)) (node (node (lf 12416589989) (lf 6493992579054663139336) (lf 12416589989) (lf 12416589989)) (lf 123159329734800) (lf 3211601) (lf 7084369478396991160372)))) (node (node (node (node (lf 1138821) (lf 8412670159695316156468) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 8560081958509419560968) (lf 58827831894059) (lf 58827831894059)) (lf 15101255893) (lf 3514795)) (node (node (lf 647215) (lf 139646433034298) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 6494001592850987663380) (lf 1482805) (lf 1482805)) (lf 16040927463) (lf 4832313355)) (node (node (lf 10256777044239291965458) (lf 14630469704) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592305) (lf 1044936280431722544) (lf 4362592305) (lf 4362592305)) (lf 2105533) (lf 810733699665920028)) (node (node (lf 1335331) (lf 5534653800828964536328) (lf 1335331) (lf 1335331)) (lf 981897982089117834) (lf 3309863) (lf 7527082324569524437036))) (node (node (node (lf 4630585349) (lf 100060390441014) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8560226073697495678984) (lf 95119232770189) (lf 95119232770189)) (lf 120960977551514) (lf 3408249)) (node (node (lf 1187857) (lf 1144039658134208570) (lf 1187857) (lf 1187857)) (node (lf 1396146124410372118) (lf 8781587009179482718228) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 7181262891) (lf 125353386082376)) (node (node (lf 120407194837147) (lf 125358016593996) (lf 120407194837147) (lf 120407194837147)) (node (lf 680003) (lf 8560226106682844512324) (lf 680003) (lf 680003)) (lf 1157564758855778496) (lf 1008892084880883740)) (node (node (lf 12148121765) (lf 7010429355525432049672) (lf 12148121765) (lf 12148121765)) (lf 990906280989720716) (lf 3408183) (lf 1144008871808286764))) (node (node (node (lf 7231862348606289805445) (lf 12214403126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 8559955859918876213260) (lf 4228243499) (lf 4228243499)) (lf 52232909938767) (lf 810733698323546123)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 1044936278686892054) (lf 16711688377) (lf 16711688377)) (lf 13503584176538181550126) (lf 14362402902)) (node (node (lf 103914386137229) (lf 1144030862041235540) (lf 103914386137229) (lf 103914386137229)) (lf 954875284410613892) (lf 3326217) (lf 112160655638556)) (node (node (lf 15503646887) (lf 7674521149379438624776) (lf 15503646887) (lf 15503646887)) (lf 53331750412361) (lf 3162439) (lf 8412724198492798189612))) (node (node (node (lf 1400971) (lf 9371981917422762115126) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 828744804740546580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1876069) (lf 1116987274648551468)) (node (node (lf 5704491029) (lf 9371954901322555981888) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956091) (lf 7453250308979743342630) (lf 69823350956091) (lf 69823350956091)) (lf 2089175) (lf 1117019160485757030)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 7047094345) (lf 3195163) (lf 119857237147676)) (node (node (lf 15637880997) (lf 8560027915313891016712) (lf 15637880997) (lf 15637880997)) (lf 6107619411) (lf 3391829) (lf 9371765743541136310324))))) (node (node (node (node (node (lf 155653) (lf 7822284277342989189172) (lf 155653) (lf 155653)) (node (lf 15637880969) (lf 747672311242735624) (lf 15637880969) (lf 15637880969)) (lf 1531270608053633044) (lf 3359067)) (node (node (lf 81000833945388945089052676) (lf 105557948629050) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 8559964871516177481748) (lf 106114751783085) (lf 106114751783085)) (lf 128108474179749) (lf 963869285364187188)) (node (node (lf 117110136283269) (lf 9371981922920320254016) (lf 117110136283269) (lf 117110136283269)) (node (lf 96111964126363120197550110) (lf 936849888703545382) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2039929) (lf 16643981323)) (node (node (lf 253981) (lf 139653010145376) (lf 253981) (lf 253981)) (lf 1663051) (lf 3522845) (lf 9371954881531346681884))) (node (node (node (lf 1335431) (lf 8412679166894570913844) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 101164197330952) (lf 783720904639398026) (lf 783720904639398026)) (lf 16644751572) (lf 3391851)) (node (node (lf 1433745) (lf 14227767354) (lf 1433745) (lf 1433745)) (node (lf 169328347742228) (lf 7674638249566820237332) (lf 169328347742228) (lf 169328347742228)) (lf 66527500755045) (lf 1105978)) (node (node (lf 7896026205551422750854) (lf 1117018059967332424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115557171377) (lf 1044939579503476798) (lf 106115557171377) (lf 106115557171377)) (lf 210015244632158) (lf 98966515908636)) (node (node (lf 11208532131) (lf 828739306377019400) (lf 11208532131) (lf 11208532131)) (lf 5167996941) (lf 3178801) (lf 819749694074175532))) (node (node (node (lf 4630683653) (lf 100062672142390) (lf 4630683653) (lf 4630683653)) (node (lf 846773498580123812) (lf 5682263784414951669772) (lf 846773498580123812) (lf 846773498580123812)) (lf 14832853197) (lf 3539321)) (node (node (lf 139273) (lf 1144050653250650170) (lf 139273) (lf 139273)) (node (lf 12416639143) (lf 828753600967917590) (lf 12416639143) (lf 12416639143)) (lf 876589) (lf 1117004866834595916)) (node (node (lf 981870491076804746) (lf 139651667968076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505183301) (lf 8781695128555888640080) (lf 55530505183301) (lf 55530505183301)) (lf 3318163) (lf 8265006121918684200988)) (node (node (lf 125905692565637) (lf 8559955857719852957704) (lf 125905692565637) (lf 125905692565637)) (lf 7449747535) (lf 3440955) (lf 9371810775139363586092))) (node (node (node (lf 4899020805) (lf 116560447045686) (lf 4899020805) (lf 4899020805)) (node (lf 11879702699) (lf 828752500785184780) (lf 11879702699) (lf 11879702699)) (lf 105785658228184424395685918) (lf 963856087935844363)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 936831192174034966) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 139654017433774) (lf 1035951068658057312)) (node (node (lf 8117414155484147122316) (lf 126458199326806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 6912860233) (lf 3293453) (lf 9150539909450900865052)) (node (node (lf 15637733541) (lf 828747002958528520) (lf 15637733541) (lf 15637733541)) (lf 12396644407632502259728) (lf 3342663) (lf 1035922479409578028)))) (node (node (node (node (lf 286731) (lf 105565196386356) (lf 286731) (lf 286731)) (node (lf 1044936279761125512) (lf 7231889363602151653384) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14295802005) (lf 3162463)) (node (node (lf 112711552835717) (lf 1008911876090232890) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460881) (lf 6493947549655459119124) (lf 12953460881) (lf 12953460881)) (lf 15369535652) (lf 12080021515)) (node (node (lf 954862087049461892) (lf 9372062987713613070400) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117023) (lf 7674728331454972461094) (lf 140200686117023) (lf 140200686117023)) (lf 25233924200) (lf 7822194192156302082076)) (node (node (lf 532509) (lf 139653278580836) (lf 532509) (lf 532509)) (lf 99740291179273090748661770) (lf 3277089) (lf 1035913683316555804))) (node (node (node (lf 1335443) (lf 123157382692916) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 8560145008904202862600) (lf 26941055131685) (lf 26941055131685)) (lf 52232909840411) (lf 3482023)) (node (node (lf 1302663) (lf 1008926169741606970) (lf 1302663) (lf 1302663)) (node (lf 101167217803412) (lf 101165002637332) (lf 101167217803412) (lf 101167217803412)) (lf 1621353597059760200) (lf 954868679756480523)) (node (node (lf 172041) (lf 17046683720) (lf 172041) (lf 172041)) (node (lf 1153027620231151792) (lf 1071964475802632260) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 140754603065534) (lf 7822239228152575868956)) (node (node (lf 1351717) (lf 5534689829625983565832) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 3326257) (lf 819749697295401004))) (node (node (node (lf 11074084997) (lf 7822284278442500816950) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580074636) (lf 6493920523659648335884) (lf 846773498580074636) (lf 846773498580074636)) (lf 15101304989) (lf 3359103)) (node (node (lf 663569) (lf 1116998268757803072) (lf 663569) (lf 663569)) (node (lf 12282290327) (lf 828759098526138390) (lf 12282290327) (lf 12282290327)) (lf 69826438324327) (lf 14227767307)) (node (node (lf 1946378253) (lf 123159530176596) (lf 1946378253) (lf 1946378253)) (lf 97926681115941660810297348) (lf 3514795) (lf 9150449837458353291292)) (node (node (lf 56628540203047) (lf 6124994647185017716744) (lf 56628540203047) (lf 56628540203047)) (lf 778319) (lf 3244351) (lf 112161729380396))) (node (node (node (lf 1138699) (lf 8265123229802647207990) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 882806691430170636) (lf 11745452199) (lf 11745452199)) (lf 193520556818512) (lf 10469212171)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 828753601907441700) (lf 12953559197) (lf 12953559197)) (lf 679987) (lf 1035953267949748324)) (node (node (lf 253975) (lf 123159932829786) (lf 253975) (lf 253975)) (lf 1468229558850879554) (lf 3244303) (lf 8486466129995403804700)) (node (node (lf 12416508041) (lf 693629115714191368) (lf 12416508041) (lf 12416508041)) (lf 1008921229322190992) (lf 3260747) (lf 136350985551916)))) (node (node (node (node (lf 548899) (lf 12080185396) (lf 548899) (lf 548899)) (node (lf 25841543503907) (lf 7231916385199915925512) (lf 25841543503907) (lf 25841543503907)) (lf 6376054807) (lf 3342687)) (node (node (lf 7527046280383705464964) (lf 1116998268757737530) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 8559982885914686996500) (lf 3557187603) (lf 3557187603)) (lf 7047274535) (lf 1035927978913873974)) (node (node (lf 3691241495) (lf 117654858416200) (lf 3691241495) (lf 3691241495)) (node (lf 9371810785588483047582) (lf 7453340383171314171946) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17249018041) (lf 6715425576528734748700)) (node (node (lf 794689) (lf 17046683754) (lf 794689) (lf 794689)) (lf 120410416439491) (lf 3211559) (lf 139648446742556))) (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 8781532959386884407304) (lf 26941055082509) (lf 26941055082509)) (lf 1558295504352788506) (lf 3539315)) (node (node (lf 1695903) (lf 123152416636986) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 7674755343157132083220) (lf 34638307581975) (lf 34638307581975)) (lf 136355080093924) (lf 112159246352456)) (node (node (lf 85232590831888008332066826) (lf 119860458373196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 565315) (lf 127555697705054) (lf 565315) (lf 565315)) (lf 17249018081) (lf 864776894657544220)) (node (node (lf 10773348923200854310916) (lf 6272559592575707807752) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 990906280989769924) (lf 3506485) (lf 94562832302124))) (node (node (node (lf 11074183301) (lf 864791191127326774) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 7453151215494289850380) (lf 4228259887) (lf 4228259887)) (lf 53332690034775) (lf 126452897726475)) (node (node (lf 14026940557) (lf 8043735284817523802176) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 882806692101259286) (lf 12953526455) (lf 12953526455)) (lf 69826438291535) (lf 1026938371845161046)) (node (node (lf 86322065875085) (lf 9371972926716181774420) (lf 86322065875085) (lf 86322065875085)) (lf 117111747289221) (lf 3211529) (lf 85769021095964)) (node (node (lf 10847144912193109418018) (lf 7010438362724686807048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16040730831) (lf 3547567) (lf 116559775957036))) (node (node (node (lf 614411) (lf 125356540198966) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 6051207677487115059220) (lf 16040452263) (lf 16040452263)) (lf 6913040483) (lf 1035922481355735084)) (node (node (lf 29139004465171) (lf 1008911876761583680) (lf 29139004465171) (lf 29139004465171)) (node (lf 864795044384964764) (lf 936849888569327652) (lf 864795044384964764) (lf 864795044384964764)) (lf 2040023) (lf 126452897759334)) (node (node (lf 4228112411) (lf 136354072559706) (lf 4228112411) (lf 4228112411)) (lf 5436416069) (lf 3227927) (lf 8265123215508996046876)) (node (node (lf 11879620745) (lf 7231862342004387381256) (lf 11879620745) (lf 11879620745)) (lf 5839167571) (lf 3244369) (lf 7822239241346715402292)))) (node (node (node (node (lf 1204357) (lf 8486457135990288580660) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 855785093397463048) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16711868629) (lf 3391845)) (node (node (lf 9961593105864873607178) (lf 981896874993221690) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 29140480991253) (lf 828753600833699860) (lf 29140480991253) (lf 29140480991253)) (lf 131407277777063) (lf 116553870163979)) (node (node (lf 819742003734659206) (lf 15033172040) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 1071957878195994672) (lf 175926223028272) (lf 175926223028272)) (lf 1810621) (lf 8043591149838238384156)) (node (node (lf 2617548835) (lf 5682227753418909384712) (lf 2617548835) (lf 2617548835)) (lf 1679437) (lf 3326247) (lf 7822230229749414133804))) (node (node (node (lf 1409392645) (lf 954863182198292534) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 8781587002582412951560) (lf 103915460059277) (lf 103915460059277)) (lf 120960977551514) (lf 3424633)) (node (node (lf 1140957193) (lf 15435874362) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 8781695095570539806740) (lf 105015777091751) (lf 105015777091751)) (lf 61030076604459) (lf 1105992)) (node (node (lf 120407060603027) (lf 126457528238156) (lf 120407060603027) (lf 120407060603027)) (node (lf 811075) (lf 1044942872669569092) (lf 811075) (lf 811075)) (lf 3187075) (lf 10469457948)) (node (node (lf 11611185285) (lf 7231790284410349322248) (lf 11611185285) (lf 11611185285)) (lf 1695823) (lf 3424567) (lf 7896071249239915102252))) (node (node (node (lf 1122439) (lf 1144014369366540342) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 8781316788803793485836) (lf 7449468971) (lf 7449468971)) (lf 69825364451415) (lf 85765799510027)) (node (node (lf 936845489248239752) (lf 9150539929242110165056) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1116998273120780468) (lf 1071957876451164182) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 140203773452495) (lf 14362001419)) (node (node (lf 846763051944411276) (lf 139652204838996) (lf 846763051944411276) (lf 846763051944411276)) (lf 1026932878448541828) (lf 3178765) (lf 8265096193911231774748)) (node (node (lf 8486322024707295297670) (lf 675614717204676616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53331750395977) (lf 3211591) (lf 1008900881645305900))) (node (node (node (lf 1663115) (lf 12214681654) (lf 1663115) (lf 1663115)) (node (lf 1369121227842879504) (lf 7010438369321756573716) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6778806309) (lf 98960878764043)) (node (node (lf 5704687637) (lf 1026926275271098432) (lf 5704687637) (lf 5704687637)) (node (lf 69823350956087) (lf 828759099599880230) (lf 69823350956087) (lf 69823350956087)) (lf 2089143) (lf 1106026)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (lf 5436416009) (lf 3277083) (lf 9150566931048665137180)) (node (node (lf 15637717129) (lf 6494001586253917896712) (lf 15637717129) (lf 15637717129)) (lf 5839151171) (lf 3424597) (lf 864790088797077556))))) (node (node (node (node (node (lf 286725) (lf 8043645206227906461748) (lf 286725) (lf 286725)) (node (lf 828759099600830600) (lf 8560036922513145774088) (lf 828759099600830600) (lf 828759099600830600)) (lf 186922681532436) (lf 3391835)) (node (node (lf 81000834017446539126980612) (lf 954868679756480570) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 6051225691885624573972) (lf 12953460911) (lf 12953460911)) (lf 15571132612) (lf 963869282075574283)) (node (node (lf 810733704834072708) (lf 12885770304) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96114251522628260181950494) (lf 101166210596902) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 25233924200) (lf 17046757502)) (node (node (lf 6509813789) (lf 126459138850916) (lf 6509813789) (lf 6509813789)) (lf 50033081294923) (lf 3178785) (lf 8486529180390187106332))) (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (node (lf 94569476931722) (lf 1044936277747367944) (lf 94569476931722) (lf 94569476931722)) (lf 16644833494) (lf 3162479)) (node (node (lf 1695889) (lf 1144030862041055290) (lf 1695889) (lf 1695889)) (node (lf 103916265447573) (lf 855785094202769428) (lf 103916265447573) (lf 103916265447573)) (lf 57731273498697) (lf 475147)) (node (node (lf 188437) (lf 15435874376) (lf 188437) (lf 188437)) (node (lf 141300197695665) (lf 1071961177267748926) (lf 141300197695665) (lf 141300197695665)) (lf 210015244632126) (lf 9150395794262824747036)) (node (node (lf 11476967587) (lf 7231754255613330292744) (lf 11476967587) (lf 11476967587)) (lf 44535388872717) (lf 3211569) (lf 7084369473998944649260))) (node (node (node (lf 4630814725) (lf 12214288438) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 6051198665889813790732) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832853149) (lf 3187075)) (node (node (lf 3288473609) (lf 981890277923422272) (lf 3288473609) (lf 3288473609)) (node (lf 12416639127) (lf 7231871356900223533078) (lf 12416639127) (lf 12416639127)) (lf 827469) (lf 963886874261880843)) (node (node (lf 981871590588432522) (lf 8265123246295321624660) (lf 981871590588432522) (lf 981871590588432522)) (lf 55531042054213) (lf 3326211) (lf 8412580074508629049372)) (node (node (lf 8412526040113556504708) (lf 8781316786604770230280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 647243) (lf 3506491) (lf 963864884029227052))) (node (node (node (lf 1188989885118226436) (lf 9371900852629469298742) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879702695) (lf 828753600296828940) (lf 11879702695) (lf 11879702695)) (lf 105785658223678075989245982) (lf 981870486713761803)) (node (node (lf 3422773267) (lf 9371909865326282195008) (lf 3422773267) (lf 3422773267)) (node (lf 11584834533905444192282) (lf 1044917583902130198) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1144045712428351662) (lf 15033491552)) (node (node (lf 990895282651824268) (lf 14362165334) (lf 990895282651824268) (lf 990895282651824268)) (lf 6912925769) (lf 3326221) (lf 9371900838335818137628)) (node (node (lf 12416589991) (lf 7010456377123196321800) (lf 12416589991) (lf 12416589991)) (lf 123709085573325) (lf 3457353) (lf 126455380754476)))) (node (node (node (node (lf 548875) (lf 9150449850652492824628) (lf 548875) (lf 548875)) (node (lf 1044936280432230536) (lf 7453250292487068925960) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 120960574849172) (lf 3211615)) (node (node (lf 112711552966797) (lf 1026926274868150330) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 828747003763834900) (lf 864788446912544912) (lf 864788446912544912)) (lf 127558718357668) (lf 100064618414134)) (node (node (lf 7822230220957683957892) (lf 13690830920) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1144019871287656622) (lf 828759099868315690) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 2040041) (lf 8412490002516081475612)) (node (node (lf 794653) (lf 15435907174) (lf 794653) (lf 794653)) (lf 99740291233317385788735498) (lf 3195173) (lf 126454307012636))) (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 7674728314962298044424) (lf 26941055131661) (lf 26941055131661)) (lf 1558297154224275530) (lf 3359091)) (node (node (lf 1433735) (lf 1026940568519524410) (lf 1433735) (lf 1433735)) (node (lf 103366241058964) (lf 1044936278552674324) (lf 103366241058964) (lf 103366241058964)) (lf 13282196222757368004680) (lf 1035933476472012864)) (node (node (lf 1269787) (lf 8412670172889455689804) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119024) (lf 114361558089808) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17249067257) (lf 8264961085922410414108)) (node (node (lf 55528894275619) (lf 5682263782215928414216) (lf 55528894275619) (lf 55528894275619)) (lf 121510062301381) (lf 3375413) (lf 100067101294636))) (node (node (node (lf 13221568645) (lf 7896071254737473241142) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 828743704692031500) (lf 1433647) (lf 1433647)) (lf 14832804045) (lf 3383707)) (node (node (lf 5436219409) (lf 1144019866924679232) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552431766) (lf 7231916392896497319958) (lf 855785096552431766) (lf 855785096552431766)) (lf 61030076833839) (lf 1144030862041055243)) (node (node (lf 15944730714125) (lf 8486529211176512684116) (lf 15944730714125) (lf 15944730714125)) (lf 117111747289283) (lf 3547567) (lf 9371810766343270563868)) (node (node (lf 1324087980348203042) (lf 6272568599774962565128) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 909391) (lf 3277119) (lf 9150503889449974857772))) (node (node (node (lf 106507) (lf 119858981978166) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 936849886958714892) (lf 12819226795) (lf 12819226795)) (lf 15101305041) (lf 954857688062918700)) (node (node (lf 84672462880915) (lf 9150566950839874437184) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685058221) (lf 828755800930730020) (lf 12685058221) (lf 12685058221)) (lf 203416228479026) (lf 15301927012)) (node (node (lf 516127) (lf 125358956118106) (lf 516127) (lf 516127)) (lf 1468229559387750466) (lf 3260687) (lf 963856089278496796)) (node (node (lf 15637880999) (lf 8559982879317617229832) (lf 15637880999) (lf 15637880999)) (lf 114912791199888) (lf 3342667) (lf 139649520484396)))) (node (node (node (node (lf 9518817198302440800260) (lf 918833287144243252) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 32438747504683) (lf 7674638242969750470664) (lf 32438747504683) (lf 32438747504683)) (lf 1540282755446358038) (lf 3440993)) (node (node (lf 7527046286980976582794) (lf 112155286896698) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 828752501322055700) (lf 3959873587) (lf 3959873587)) (lf 7449927719) (lf 12214255627)) (node (node (lf 5838725143) (lf 14362001480) (lf 5838725143) (lf 5838725143)) (node (lf 1144019320927797406) (lf 882806693846089776) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16712016057) (lf 810733698726395932)) (node (node (lf 6510092305) (lf 139654620758136) (lf 6510092305) (lf 6510092305)) (lf 8043708269824413548682) (lf 3227943) (lf 7084360466799689891884))) (node (node (node (lf 872488965) (lf 139650057355316) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 909801897828368392) (lf 97318390292645) (lf 97318390292645)) (lf 14765744330) (lf 3252619)) (node (node (lf 1695919) (lf 15033172026) (lf 1695919) (lf 1695919)) (node (lf 1396149973036711974) (lf 936830092662407188) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 7449960523) (lf 117656804573256)) (node (node (lf 85232590957989897477251082) (lf 8412724216084984234060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1071984267011932264) (lf 5033730115) (lf 5033730115)) (lf 17249018049) (lf 954848888547131420)) (node (node (lf 10773348927598900822020) (lf 6493920521460625080328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 990906280989769868) (lf 3522869) (lf 1026915279751823404))) (node (node (node (lf 13221666949) (lf 105565330604086) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 7674512144379207122956) (lf 7449485359) (lf 7449485359)) (lf 69825498701915) (lf 1105931)) (node (node (lf 11879456905) (lf 8265096213702441074752) (lf 11879456905) (lf 11879456905)) (node (lf 12953526453) (lf 936849887629803542) (lf 12953526453) (lf 12953526453)) (lf 69826438291503) (lf 1026938372113596502)) (node (node (lf 103914386186389) (lf 126458065109076) (lf 103914386186389) (lf 103914386186389)) (lf 125908377182341) (lf 3227913) (lf 10469572636)) (node (node (lf 12282290339) (lf 7231799291609604079624) (lf 12282290339) (lf 12282290339)) (lf 16040714443) (lf 3195205) (lf 117659287601196))) (node (node (node (lf 1155211) (lf 9371972910223507357750) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 6124994653782087483412) (lf 16040583343) (lf 16040583343)) (lf 7181492323) (lf 11543830572)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564735) (lf 7674728330355460833316) (lf 1564735) (lf 1564735)) (lf 2039991) (lf 15436144742)) (node (node (lf 6375596059) (lf 139652607492186) (lf 6375596059) (lf 6375596059)) (lf 7047028805) (lf 3277079) (lf 8412697168098940895260)) (node (node (lf 15637815461) (lf 7674584199774221926408) (lf 15637815461) (lf 15637815461)) (lf 6107603027) (lf 3342673) (lf 8264961099116549947444)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 882806691161735176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16711950551) (lf 3457383)) (node (node (lf 1187979) (lf 13690830906) (lf 1187979) (lf 1187979)) (node (lf 169328347856932) (lf 7674593213570546450452) (lf 169328347856932) (lf 169328347856932)) (lf 16040911015) (lf 117653516009483)) (node (node (lf 963857191810515078) (lf 1117015860944044104) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691421881) (lf 7674728336952530599984) (lf 106115691421881) (lf 106115691421881)) (lf 17181671612) (lf 8264952078723155656732)) (node (node (lf 2885984291) (lf 6051162634893771505672) (lf 2885984291) (lf 2885984291)) (lf 44535388921925) (lf 3195179) (lf 8043591158634331406380))) (node (node (node (lf 2483134469) (lf 963870381587251254) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 1044909887320735752) (lf 103915728511141) (lf 103915728511141)) (lf 14698496154) (lf 3449251)) (node (node (lf 139277) (lf 1144040757645852730) (lf 139277) (lf 139277)) (node (lf 105015777091735) (lf 7231817313704694988822) (lf 105015777091735) (lf 105015777091735)) (lf 13355938164155175485482) (lf 954875280248963148)) (node (node (lf 711654513434574986) (lf 13691076684) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624713411) (lf 8781695121958818873412) (lf 13624713411) (lf 13624713411)) (lf 3195139) (lf 1116978477548388380)) (node (node (lf 15369347237) (lf 7453151213295266594824) (lf 15369347237) (lf 15369347237)) (lf 5436465227) (lf 3522871) (lf 8412580083304722071596))) (node (node (node (lf 1237127) (lf 8412634131997808754742) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 828744804203675660) (lf 4228243495) (lf 4228243495)) (lf 69825364418639) (lf 954848891969896476)) (node (node (lf 1204243) (lf 9371900858127027437632) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 7674728322658879438870) (lf 34638576050203) (lf 34638576050203)) (lf 139654017630414) (lf 1144031961552699403)) (node (node (lf 990878240020267148) (lf 119861129461846) (lf 990878240020267148) (lf 990878240020267148)) (lf 1026937276495052932) (lf 3195149) (lf 8412670146501176623132)) (node (node (lf 11879637157) (lf 8559964864919107715080) (lf 11879637157) (lf 11879637157)) (lf 53331750363153) (lf 3227975) (lf 123156845821996))) (node (node (node (lf 1155085) (lf 136351656640566) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 7231799298206673846292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 55531981545509) (lf 918833285130780683)) (node (node (lf 46732801187861) (lf 125357211287616) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705591) (lf 855785095410728998) (lf 69823216705591) (lf 69823216705591)) (lf 1892567) (lf 1138794)) (node (node (lf 12819095707) (lf 9371981940512506298464) (lf 12819095707) (lf 12819095707)) (lf 7047028745) (lf 3293467) (lf 8412724189696705167388)) (node (node (lf 12416589961) (lf 828753600028393480) (lf 12416589961) (lf 12416589961)) (lf 1744981) (lf 3490133) (lf 1008905279020417076))))) (node (node (node (node (node (lf 548869) (lf 8265006135112823734324) (lf 548869) (lf 548869)) (node (lf 1044936280432230564) (lf 6494019600652427411464) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14832804037) (lf 3440987)) (node (node (lf 95118293082253) (lf 963875879145439290) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 6125012668180596998164) (lf 12953460909) (lf 12953460909)) (lf 15571132580) (lf 981883680853491723)) (node (node (lf 954848892909928580) (lf 136352327729216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 1044936279760633894) (lf 106115691372703) (lf 106115691372703)) (lf 25233924200) (lf 17046683659)) (node (node (lf 794655) (lf 15301689444) (lf 794655) (lf 794655)) (lf 58829979623499) (lf 3211553) (lf 1026906484061798428))) (node (node (node (lf 1204363) (lf 8412697181293080428596) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 1071957875511640072) (lf 95668988559498) (lf 95668988559498)) (lf 16644833492) (lf 3244399)) (node (node (lf 1433739) (lf 14362001466) (lf 1433739) (lf 1433739)) (node (lf 101716973625493) (lf 882806691967041556) (lf 101716973625493) (lf 101716973625493)) (lf 66527500755017) (lf 136348502523962)) (node (node (lf 1543675913) (lf 868424) (lf 1543675913) (lf 1543675913)) (node (lf 869299194305118384) (lf 936856486981271620) (lf 869299194305118384) (lf 869299194305118384)) (lf 210015244501054) (lf 9371756723147742019612)) (node (node (lf 11476983971) (lf 630578720930889736) (lf 11476983971) (lf 11476983971)) (lf 114912724082885) (lf 3244337) (lf 7527091331768779194412))) (node (node (node (lf 9463472261) (lf 1116992771199549494) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580123788) (lf 6124985642184786214924) (lf 846773498580123788) (lf 846773498580123788)) (lf 15101305045) (lf 3219847)) (node (node (lf 5435957257) (lf 1008911876090298432) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 7674593214670058078230) (lf 105015642742935) (lf 105015642742935)) (lf 827437) (lf 981901273039798283)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (lf 55531042086981) (lf 3350935) (lf 864776897476165660)) (node (node (lf 1368103) (lf 5682272789415183171592) (lf 1368103) (lf 1368103)) (lf 6375989323) (lf 3522875) (lf 11543314476))) (node (node (node (lf 9731907717) (lf 117659958689846) (lf 9731907717) (lf 9731907717)) (node (lf 12819243183) (lf 828755799320117260) (lf 12819243183) (lf 12819243183)) (lf 1843297) (lf 1008892084880637963)) (node (node (lf 10134659219) (lf 8265123235300205346880) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 828753601236353050) (lf 12953559221) (lf 12953559221)) (lf 1144045712428351662) (lf 15033171979)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 6912925763) (lf 3162383) (lf 8265105201110486532124)) (node (node (lf 11879637129) (lf 7231817306008113594376) (lf 11879637129) (lf 11879637129)) (lf 123709085556881) (lf 3162443) (lf 11543593004)))) (node (node (node (node (lf 286739) (lf 9371810779537410097204) (lf 286739) (lf 286739)) (node (lf 1044936280432214152) (lf 765686709752250376) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1761367) (lf 3277151)) (node (node (lf 6346382602072256233604) (lf 1035933474257109050) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 7010456383720266088468) (lf 3691421747) (lf 3691421747)) (lf 1892455) (lf 954863182198259723)) (node (node (lf 954862087519248516) (lf 1117004865827602504) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1144019871287656606) (lf 936849888971980842) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 2039993) (lf 774704904928591900)) (node (node (lf 6510092317) (lf 136354877866086) (lf 6510092317) (lf 6510092317)) (lf 120410416455883) (lf 3227941) (lf 10469851164))) (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 882780300064096264) (lf 24741897609229) (lf 24741897609229)) (lf 1558297154224275482) (lf 3391859)) (node (node (lf 1695879) (lf 119853881704506) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1071957876316946452) (lf 1499191) (lf 1499191)) (lf 15638257893) (lf 12886007872)) (node (node (lf 50031738724379) (lf 116561923440716) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620096901296) (lf 1044949475108126800) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17249067233) (lf 100066027552796)) (node (node (lf 55528894341157) (lf 6051198663690790535176) (lf 55528894341157) (lf 55528894341157)) (lf 114912724033677) (lf 3391797) (lf 9371765739143089799212))) (node (node (node (lf 10000375941) (lf 8412580088802280210486) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 7010429357724455305228) (lf 3288719403) (lf 3288719403)) (lf 14832803997) (lf 3441023)) (node (node (lf 9731940489) (lf 8265060184905422045248) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719541) (lf 7674638250666331865110) (lf 106115288719541) (lf 106115288719541)) (lf 69826438324303) (lf 981902372551442443)) (node (node (lf 1946329101) (lf 1026937270387376212) (lf 1946329101) (lf 1946329101)) (lf 125908377182403) (lf 3383707) (lf 963856087936204828)) (node (node (lf 1324114368627269666) (lf 6493929528659879837704) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 7449862223) (lf 3350935) (lf 8412670155297269645356))) (node (node (node (lf 221195) (lf 123157516910646) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1044936278015803404) (lf 16040452267) (lf 16040452267)) (lf 17248821457) (lf 963864887317676076)) (node (node (lf 1220629) (lf 9371927879724791709760) (lf 1220629) (lf 1220629)) (node (lf 12685058205) (lf 828759099465662500) (lf 12685058205) (lf 12685058205)) (lf 2089209) (lf 15301640203)) (node (node (lf 778271) (lf 126458467762266) (lf 778271) (lf 778271)) (lf 1468229559387799624) (lf 3293455) (lf 117658213859356)) (node (node (lf 15637733513) (lf 6272631650169745866760) (lf 15637733513) (lf 15637733513)) (lf 123159329751184) (lf 3178833) (lf 819754092120686644)))) (node (node (node (node (lf 1106053) (lf 112162266251316) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 792708307516522504) (lf 58827831877675) (lf 58827831877675)) (lf 1761431) (lf 3490145)) (node (node (lf 647199) (lf 589882) (lf 647199) (lf 647199)) (node (lf 3691405347) (lf 7674584206371291693076) (lf 3691405347) (lf 3691405347)) (lf 13208364209916567371814) (lf 1116992772206690358)) (node (node (lf 5838921751) (lf 1008926169741606984) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 936849889374634032) (lf 1581121) (lf 1581121)) (lf 2105565) (lf 7084360458003596869660)) (node (node (lf 10625756967207314882576) (lf 5460866824533992112136) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 927853687049044106) (lf 3260711) (lf 810742495758942252))) (node (node (node (lf 2483101701) (lf 864791188308705334) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 936823495592640520) (lf 97318390292621) (lf 97318390292621)) (lf 14765744282) (lf 3375481)) (node (node (lf 7600842271574581133446) (lf 15301640250) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396149973036711958) (lf 8560226080294565445652) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 7181459531) (lf 123154362794056)) (node (node (lf 85232590957989897410068490) (lf 1008918473831350348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 614467) (lf 936856480941473860) (lf 614467) (lf 614467)) (lf 17248821441) (lf 981870486714007580)) (node (node (lf 15369281699) (lf 828743704423596040) (lf 15369281699) (lf 15369281699)) (lf 990904631520952460) (lf 3359031) (lf 11543199788))) (node (node (node (lf 13221798021) (lf 9150449851752004452406) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 666609716973174796) (lf 3154468903) (lf 3154468903)) (lf 69825498701911) (lf 810733703893778460)) (node (node (lf 14026940553) (lf 8412670166292385923136) (lf 14026940553) (lf 14026940553)) (node (lf 16711622837) (lf 101165136855062) (lf 16711622837) (lf 16711622837)) (lf 13503516619794991923246) (lf 1035945571099918422)) (node (node (lf 103914386186381) (lf 14227947604) (lf 103914386186381) (lf 103914386186381)) (lf 1026937276964839618) (lf 3293449) (lf 918820093004709916)) (node (node (lf 12282355879) (lf 7453160220494521352200) (lf 12282355879) (lf 12282355879)) (lf 1712209) (lf 3342661) (lf 119858310889516))) (node (node (node (lf 1269899) (lf 126456051843126) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 6493929535256949604372) (lf 1450033) (lf 1450033)) (lf 7181459523) (lf 11543863340)) (node (node (lf 3557007381) (lf 9150593972437638709312) (lf 3557007381) (lf 3557007381)) (node (lf 35738356244535) (lf 828755801064947750) (lf 35738356244535) (lf 35738356244535)) (lf 2089191) (lf 15435874315)) (node (node (lf 4228112407) (lf 1026943867457142880) (lf 4228112407) (lf 4228112407)) (lf 4899512329) (lf 3162395) (lf 8486484144393913319452)) (node (node (lf 12416491657) (lf 738665111987978248) (lf 12416491657) (lf 12416491657)) (lf 5704933443) (lf 3375445) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 9150539922645040398388) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 909828288926007304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 16711950549) (lf 3228009)) (node (node (lf 1187975) (lf 981901273039798330) (lf 1187975) (lf 1187975)) (node (lf 169328347856916) (lf 6494019607249497178132) (lf 169328347856916) (lf 169328347856916)) (lf 130857454854310) (lf 119852807700491)) (node (node (lf 963870385950048390) (lf 1035953265466703944) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691421873) (lf 882809992917844030) (lf 106115691421873) (lf 106115691421873)) (lf 2089087) (lf 8412526031313100505116)) (node (node (lf 2886000675) (lf 6272523563778688778248) (lf 2886000675) (lf 2886000675)) (lf 44535388921869) (lf 3244331) (lf 810742498040643628))) (node (node (node (lf 4630618117) (lf 1026920777309962294) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 8781695088973470040072) (lf 103915728511117) (lf 103915728511117)) (lf 15101305051) (lf 3473785)) (node (node (lf 3288473613) (lf 868410) (lf 3288473613) (lf 3288473613)) (node (lf 12819308727) (lf 828752501456273430) (lf 12819308727) (lf 12819308727)) (lf 876645) (lf 1026932874287022156)) (node (node (lf 8043492070650799079562) (lf 1117004865827848268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 8560226109981379395658) (lf 1613893) (lf 1613893)) (lf 3227907) (lf 7822284264148849655836)) (node (node (lf 15369412773) (lf 7674512142180183867400) (lf 15369412773) (lf 15369412773)) (lf 663631) (lf 3359035) (lf 864785693569187884))) (node (node (node (lf 1368199) (lf 918834386655871030) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 7231799293808627335180) (lf 7449468967) (lf 7449468967)) (lf 105784551419033653416149022) (lf 954848888546885643)) (node (node (lf 1812111379) (lf 8486466149786613104704) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629418) (lf 882787996645490710) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 139654017630382) (lf 1008926169741606923)) (node (node (lf 990895282651873428) (lf 123159664394326) (lf 990895282651873428) (lf 990895282651873428)) (lf 1026937276964839556) (lf 3244301) (lf 8486457122796149047324)) (node (node (lf 12416508069) (lf 8781325793804024987656) (lf 12416508069) (lf 12416508069)) (lf 101553310987325458780586000) (lf 3260743) (lf 8486529189186280128556))) (node (node (node (lf 42334217805837) (lf 139650191573046) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474381430800) (lf 7674521155976508391444) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 57731139018789) (lf 954862086109429812)) (node (node (lf 117108525670533) (lf 9371972915721065496640) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705583) (lf 882806693175001126) (lf 69823216705583) (lf 69823216705583)) (lf 1892535) (lf 136348502524010)) (node (node (lf 12819095703) (lf 15033253984) (lf 12819095703) (lf 12819095703)) (lf 44535120437257) (lf 3440925) (lf 1008892085552283676)) (node (node (lf 15637881009) (lf 7231871349203642138632) (lf 15637881009) (lf 15637881009)) (lf 186922681647172) (lf 3539285) (lf 12080070708))))))
set_option maxRecDepth 524288 in
private def p18287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa325e5c44d0a392f2619983688b9b05fc02e85cc977f073c009836a97770a4416f4bab84ea13925d2c02b038915562aa80649747120c1064ba18bde0f7a326c48306b9191e0ba86188c8b16dc2d64635817e00f411986348c7b140408e463580da2eea2b1c06d0ac518ce0368ba08c6301b45e4462b817a2f2a2a0c2510a81151e1e28546843701c410d462987822fd2312c25317ed18861e38bbe8c3f0efc5ff413180de04c2042c06d010904ce0378132826f01bc09b408180da02021c5c073071504d60378134871301cc1c4408380da020a10fc071043d0e36039838c8b7718f42dd453f8c6a14fa30ec6350c3d163e31a858e8c3319145d245e78c8a18922e9c6450bcd17462e985d08b8f174c2e345b58ba616d22c1c5d30b05185e30c86168bfb18642fe45818c321602309c62b0c39179631585e48a8b19342a245cf8b9e184a2fac5cf0be9175e2e785d68c231844310460f8c52183a2c5c6290b1514f6323853c8bab191c2ea458d8c8e1632276c63309d918b631884ec8a8b18b427640158a8a005229fc53f002914f629e80148b4b05a42d24b7b80f22dea1cac07b0729024e03a8092872f01ec1cb41db80be076a113c079044d088e03c8222844b01e4112411b80ba046a090c05d0241048e02e8122812301d4048408f80ea023a04ac0750129047e02e811e823b017408e413f80ee04fa09ec07702792d1602f8b448b9b09d45ed45cb80ba2eaa2d2c06f01be0524098415d875e0fb20adc15d0a36056a2cec2ed0485165612980c9063209e222cc5a50b390cb622d84590b9a0c12181c25d02e60c0c5d185950c6a172a193c32d0a320c9a2f6c5cf0bd915de32285768ac7094405f8ba3045a158a604c06d017e08cc01e808096bb01345ae4ba1846602fc5d0456d808e033c034409b8ada026a5e4cbc90109301e00581ce980717642a8454780e6151c6004bb78bc60da22f4cbb70135177612b8ba28ad7191c2f445678136159c2b586450c6a15442ee8c0306d130161638314873301ec1cc4c03800e0192600c3bd066e2ffe1bd836a8a8303141e584930a812ea65d4809a97fb09bc27145718ae2026a5fdc09b0ace19142a8806497f3102c2134b5f88d22d7a2a0c37d0a812e962b3809a91df067c31746498a420c6421588ee8c5f2e940e745cd8b9a026a2ccc6490c5e13b22b1c0810ac61662181c2dd06052fde18c827e97eb11a41f14bb7976e07422e6c56d0c5217322b4c015013615a429e45a18c2216825d7c079175d08d60d2823497e702d41f74bf1834a091a2f1c5cf0bc52f265e4809a96bf026c1f18b5f0acd050e03b80dd02852fa603c8be8846b01e411a822484370b7410d4bef80e2086a5f6c2f90635170632485c097d716842b1c6110ac5150e2a185f497d3069c13582268a970fd42a546058c92181231dc63d0c7515be2b7809a8bf319242fc4be785220a7a5cacb9505392f9622b852697c70a4414e4be182fa0c525efc5b50ba6190c2844bdd852a0bf4170464b8c9a192c2934bdb87a602da5d9c17917651646067859097b301740bf82bd0235087610e809b0ad216725ebc09b176e2e8a5eac6350b29155631a85549773026c5dc81188b7f19342df4bd381660c525e8cb950a0d2f3e0648bbc8abb191c2ae4bcd8c8e16725dbcbb70b292f2e0b4814b0136020c5e4c5670c8a156a5dac0bf046609ea2c8c075008e023a2a3c5e30a87026c2a385708a7716442cc853b0a8615442f08bb4978f15ac04d45418136159c2b5853b0a8215442ee8bb5976a01925e2c6350bb92f0e2cc86110bc12f060cf81ce977f0cdc2098370977b026c2b3853b0b4609ea5ddc08104f215742d2c6470b4915ce31a8572977315cc5dbc6350ad516a62a185a8976b001c1b54bb3882604622bdc6290af52ec632285908af3191c2bc4baf834a089a2ecc6450bb115a63238568975b15a404d45eb8af618a42f54ba9975215ba0a0c07702812eae073811a8aeb15d43148596975307345d3c5430b31188e3248622974b166404d85430add051603b81449747067c0e6414581d605125d0c2790136168c3228566973f02845cec0a306292e6e5a685048b7b06fc5ba430f80ee0512186c30f01620c322a6c54d0b792e2e14f8b8b0b7d152e20085fd0a12152c3204b998a4e153e2a7864a972f17f4148854b0b660a7a5c1cb830b7d2e5631c85af8c9216ba2a7c54f0c6e14221f9c3f308012e4e077829e972313ac14f4b8f8bf610022dbc64d0b6d2e363258b8b8c9a16b25c4c28f053d2e1e08b82b68bf718f42fd4b858bee180e32686029707193431b45498a9216ec15b4b8188960582300c64d0c012dfe2bf85b18c7a16c25bec2eb0a392dee13582228c2b11341a883b287e311ac31d863d0c290fa61f480a507e12de61f983fe96ef006c016835896eb0b545b9c2e705512dc6073810496df09ec2c886450b452db62988b6b85d214725b4c5df16cf18a42ba40a9815202bc0184b658a2a109a5b1c449076901a602d80688c1719143054b6188920ee25afc6450bdd2d6e03d833d16b52d7602d80d700d12d6e1d383d107292d662288b5785e214725aac4510a39186e324861a96a7112428e4b518a0e2d3e2928b4d8c6e2d2e326864a96932d2426181bf10612d260de81bf0f412d1e14a82f705bd2d160d3826b03b510b622983f90859) (ReplayFast.packedGroup 6 0x2b7c20583590216041c649846f02520dec5714adf80ba04a456f4cc781922ad2662c2a50a391a3634686e4998718e42d78b88998304a453f433b867601741d84cbf815e027c1f6433b80b6270219cc05b00be26c412882b183fe26d2008c49504be2f1c5e2837100220cec19c8bb9056232f628285450c6d32ee1f789be8d1b119c3464cb98a3a30e41758104996f0dd4516468d8d1a02bc04f83ef196d32660108017193132de02d8187146d2ad6128856f174e04440e6468d830e1a3402e8ab517f20ddc65acc89196704a456e4c8b87de2ada61ec5af05452ad60c38c89156930160fc8a96945307fc55146ed82522b4a360c377164d193601280170c991a266028669801a0dc2047c159011d0ec60948a80847f0ec411f43dd889a30f21ecc08d0771061e3468427191628a41bc83db0d820dcc1bd83d907ba1a3432a866900be017402d89cb13aa0d440c384b303fe07e424789cf189a2722334c68d0e02142c0c68669089a18e42d7812503261abc17586ed081a04043448be70d4532c625981ff03f2123c50989f3189b066c5f546ed97f20d4462686ed098e19d2514c68d06f20dcc1bd805b194a28c45fc812513850c4e05680ab055e0c4c5144caf85f2149a656c337071132ae05680ab063a0c4a654c2a505d60b6a653c5af053931f663e850a99170dec1b9805b194d2b964e88125136d1a3602d8ae50d1a145435d8c8b06f60dcc653ca1d0816044a645c05b004a005c1bd83731915328e02d837914491aa602d837913851a36651868d0d51309600980051849329602e805b06f22772645cc8b14391a36286868c993f0dec02d83731375044e02e805b193d044608981110ad11a3627a868d19472b9402d86b586f60de451e468d8d1a1ad402e82d915ad1ad608b84f30d69328607d8404993f326c4db805d00b604944e84c9d8042005c08382ef0215326e094812b14f10c0e02e805b1356017c4d880ad01560084011831705d20bac18e8223027a26e44d989ad05660c0a2bac1d30aea0462596c9d9024a26fa572cc9d165a327c289851515ca326c204851c993f145402d8021002e2b9451e8c9b08160a94517810506ea0bac3544c9d965a016c057809f0042005c28a851315ca28dc64d8c9907d52b9616c812900ba2b941be86a89937017402d89db024a2702514c05d00b6276c1598a289933041c649810a992f0c6c2e886508d6f0bc462646a98d6e064c3544c95825204ac53f4c9385de2d52648c4450a39323e02e805b191b2b540948a20991712c41ae4b2d965a3226057809f07dd0fce07d83f2980b09446034beb84a218ba29dc53b039d2b2612f81ce8b430f7c2aa85f28afb09c46024561867a0e5210dc33106660e541d58a2c829b037c0a6813282630b74116821b0262000c0078ac8843715f42bd85a10ac2086c00280809593093c5f5492f82f215ba430c4c110c11c7e44e84c1117d1bfe49e84c90fcd1b86260893a8d87130449746a789821d6233fc3e708e1197632e80f701f61d7232ec71f01f2206232bc67f0cae03ec32e467f81f203dc33f4697815a008c111805f0cf21a5c37f86c30dc22b243534b6b8a6e2daa643c44b08e132162378b6099070bc40468246990327f41bb8afe98ff03e41f94a678466299a1dac451076910ee21f843a98fb18e42d78be698f703ec63ccbdf053d31de0de824498eb0a3c07b829e97030bac03a8077170131ce17e8b5098e318e42d78be2962712842434af987ea1002564c217070e2c4c56482b315f131be1fa80fb080231b614f85b50bfd309e03a807904911bf61e28c268cef1bf42618676988b0a1c12346f18de212fc37e4a61988a29822a4c5490c9d31ae15b85090a9a190a21dc07b00ee10ea322c295053e191415b4c6985d2312a633c51b065d2986547814f14c131160a4814b149d024662282f1012131961e48337092a0dc2631c3970732110c21b4c6180e60f1c30c4c5f809e034411b80928d7f05f409e436796b610dc203846d084d05c60718171175a2f1c5dc853d17aa0d9c0e9404b809601a235cc4a912491ace25384a31241192e3258636868f0d1c35983450d7d0d1e1a383410d7131761cf839d14a100562f6801498b70efc1bd8c2306dd3166215838897d708b45f54c5780a6042a5f5c08117d62fba22cc5330a3909e6127827908b22fba62ac3cd09220daa629c17b01d6048a628c41906b1313e17e8b98989b1144046816498970a1c1974c4983720aa2623c5350a39043e074813c8213043c00d810886bf0234125435786ae007c1af4c4581a6024a621c0510756310619e8358987f07041564c3d86a2103261dc28f05f60ada61cc2e70a3930de1a8848a986b170c2d88be6886311542184b8f80de01cc61583f5171e181a136c26d062130ce08082ac98631604617c0fd02a130b614882e298570fd42194be184da2f82603c5e1178a2e9c6038bc68c5b125c309862c860b0b741824c298aba176a613c33706fa30961b58c2398060192610c4130c422da408c4c1f829e020260ec44b02c9011e0238090983709a41e984e0983305ec075813c982f029405184e2982b05ec08d4c13887e10d2608c0c1007e0e940424c0f886a05025d4c06f04ba05cc5d4423f847e1472606c44f0a39302e04084c901052ffe1e0861897ef01740bf80b686470c8c28e4bf584d2)) (q (ReplayFast.packedGroup 6 0x28540cd8045198d06be1b980cb196228c20b8c05b193e26fa0acc3cb02de02b402e805b004606bc0b889d51356277415281c90a2a07e44ce814702b232a44e481ff044626641578045139e158c4e641af80b6124c1ba89bb054a072464e86bd02b20bac20f807104ae269416d80bd053105c620980ad00b6008c0b881af03f2270c4d48c9d03e2267420c8a19044619bc1168a10835f016c120808f03f2270a0b8c4130a36146423883cb013e005c0d7817103fe02441d4834706720a940ac81c8867305bc02d8339136a26f4064807317790d1e056805b004608a404789af136a088c11589b2835f016c4e18a3113f212341528c9d133a10641d78683035e1b4a0b8c51502e207fc056805b004626d450989f1134226741d782230b2d05c628d851900b60324128868d02e226ec4d289f30d7a00f41a341718156016c0108333075e0bc417681c9027a26bc4cb89ad03360114036811102e10ebe3378419091619b41a286708677018c086811900be017402d89fd139626c44ff841306e60dd45008a0508da11bc28e8c9d133a07e420c808f03fe19bc34689fa8393008400b8104836b08cc0424063821a01741bb86ed036a0ddc086805d00c604a453e4063867611bc0e4844908ce018c1be8377021a04641d784130de632621d7c39b07960174570805d00be2b1401080170a3a0a944ce8105011e07fc0aa8a5f159a2af403682510c550cee1bd8377021a017465a4299855e17a20e4c37b06ee043402e8cbf196506d61bd8377021a0174659410d823201740128017021a06d41ac840b03920a64189c37d060704a4541429980b6009400b83590816101c1ad80af013e017c02e89ab13621aa44e18413137e124c1f58c51083e11bc36b851d060613fc24381bf05b507260128017036a0d642058119015e027c02e81c906260dec1f6829914fd0c4e0e48017004a06d402d83590816046402e89ab0533104c36c41c9802e00940da835b0906043428a83590816101c08c80af015a027c20c83eb09fa140427c829905b60c94272831303921bd2189c3cb00be01741bd8a7f153a2a5c5518ab902f2066c06282b184a21254329862e853301740128017036a0d6427c850109fa02bc04f840b08320fac1ad8483021a14542508407015a02ac01082ad19560b9c17682ef027a10dc27283950d2e141431c85c10ce607241bd8cc08393017c02d89b1092a27120dac1c90816008400b810d193a042c153802506ba121c28a8bf9062614dc29781ff0caa06d40568023044e090c19d8674836b0dec08681c90042102c00b810b054e00941ae8119090e14545fc81ff0c9a0a6423c83cb00be0174061816f00c604a45638acf158209440cd8bc70b1e06d20e4c119021a0ac40e485430d2604a4209817908ce0f2c05780ad00be016c4df89b10e02270c1d383af092626f44cb8621017a177c5e2860f178e118c12f851f09c62712349c10d05620cfc25085150d5a0e042f2863f0d251ab60868119056204a42a1c05b073601744d58a7f06fa0ebc5418a4102de150c0ff8a768a87017402d89ab017600d41be8a8300be29d436483e183f229ca0e4c2b1023201740e48413191229fa0e4c2b102320f2c086805f00ba0f841be8543191229fc54e81790d5a29541d58ab3066e07fc551807304a203145e38063178a2ad41b8800f03922ee2356cc8907361ab45144325864a0c8a356c0bb006a017c54e86c91809150e057809f19150f8602d80af013e32ea158c1190796043402d837b06f2270c35683510562119c5b242b180b61c0419c805d135605e41cd83e1019a0ac21f0c54307c11c060368073132e0eac4de46ad86f6016c08c805d1356104c012801706ba1ab4379c6e508321b62356c46902311a860cd81cc8d27142c38046738ce61ab435086f30d260eb610b8b46821b044c08683ad191219362378c92875b102c02e8a7900b604a44db410d80b6043420589b706f62aa2086cc8f002e043402d802106f6328c4db864d075a11c428c82a902150eb66498511084d0436086805b080e145c64989b6821b009400b840706b211441d6851b00420dec1be8aa9165e043432682a8933b008400b82ed05e20412382c2571781192e32585068df711241ac46c984a2066c11986c8811f027c00b808e8d9318c404283630abe2f540e746af807a18c2346c0ad00b6008c11482230d1a2674115899e8d472f445c4468d845a08cc4f74597845e281a19dc0ad01560c4402d86fb0d461c14357821705f2282208cc68d0676016c012801715be0464236846f1446165c51e837515c628ba2cbc05b0b2e07fc50b45978042005c65c80af013e0fb428a805b00be280c0568021002e008c1898a2f0a3a0a9408282db028e0bc40ac82af134e088c01f8563141d0c4e2058c9882332b7c346833b00be017402d8025002e332451b8a23147a280c4ed8373077e1454517840b06b207e42118c9913ee103c29b852f03360c4c0b580cb03fe285c12881cd0b2e2f545b38bc70012046235ec0ad00b6008400b8023054a3274082840b05e2088c5054347998a067c12b807100ba016c010801702160414205851d13aa055465489e7055e05c21a1c3470d7a0d0c3644cc980b60de451b4adf86ee1a3456f833a97bf2f7c5f34ae388162b8a649c025002e2b8e64c835895bf01740128021002e) (ReplayFast.packedGroup 6 0x295a386c6110bc11c0622b85228df70a3c2a246f98df21bec263894e8df7130c37cc7cf097e1f4237ac70f098e1e1a34bc6970a111bce25f84c30e191b9663683f2853b0a3c14e46e38982130c3e646d9898613043cc46d78fd2132449f46d38f3e132440a46c981fa18aa35fc4c1097e24b235ec27704851ae635c8977098a24da35cc4c1097e24d2359c3d1072d1ab626585248d5306f41214697851e2e52349c3d107dd1a365f3829f051e20fa344c069041115f6174857c8d07142c31c85af17ce0a7c14788428b4316845a8467987320f441dc4675831a1d12339c0e9020919c649384bf124115a62b48990846f08e411b82048c9b02c4059864c8cdf04b4616466d805a007c0854661897e262a2a5c0fb0a95195e17d85248cab11d465e465385f2141c5c18bba8c9b089c0178398827f05ec075813e8c571424314c6390b5e17e4236462589d61002300c1ab172a142a2afc4b10abd151e14385468bd7132c49245cf899625522d0c4cb105d0ffe1fa8c2b170a0ffa2cbc4bf11ad165625f88f08b1f03e42a5458b868a2de22bec287049515de25784868ad312fc4c44563998614220e1c1c30915157e0de848c8a9b06f42434547837a092a2a1c513120914ee271878e8a2712fc47e44ed8512092a271c4bf0f11137e25f897889bb12fc4a844a3905e132c41a446d9722100220ac82d097e20c2203c0c70b4104c6129813087d70f5463140238192008a1ecc0c718b50ebe0bc8c20860b096418243a9818e151a0dac03d036906be1be81ae86c3128c35c43478076307a1a1c0cb0c510cee0648624821b00ec086433988a20f62158c17f0af90a9617d8526852f03ac60a4241892a057211dc06f00e230b210dcb7f053d069e30c800d06d102560698094834708ac2ca41a187aa061e13784e082bb309429d4157829a261c262893c829b130425f89388233248c359891e8227066c12e81cc808f033c02340e1887e10da060c0c1078618c2057cb9b0a4502ae0d38b7a813f03ac5ec40918346076a022c4dd016a137a012c04d00d1005e24a8ac880230044095805b054a017400b8c8913b204643724023829e061a00bc0110256008c02e805b054a00444ed816f02b2005c12080251331005e1e5805d00b6027c00b815d0122055c4ea839b0752271c19989d701be052421583890bd604ca012c05d00b60a94011811302b2276c0b783cb08da119c00880ab004200ec05e814f004a27741ba89d5008a08a417882ed183e195c09e855b083e271c2bb8367029a02b621589d6808b016c152805d00be272c24983cb022602b404f8045139231344e783250519011602d82a500ba017c4e584930796044c0f889cf011e09445f58411013617a414b81a109da162c2a6819706320ada012c05b00ba017c4e581ff139e09445d6855d030e07e44e4402380ba0a9402d833913b2044c10d8045194a145400881ff139e033402f89cb04a20efc055802103f227240cd80af0a3a008c0128b6b05e20bb409e865705b6271c20c82af029205a42f483650cc1009615283390436011402e805b13b20de40898ca50a2a00440ff89cf00be272c0fc89c9033602bc28e80230082033412883bf004a005c11d8999046619e4070866f18a210641cd835d036a11e42af858f036508ee011809f00ba016c00b81570126271c1d580df13ae0cdc0b48568804702b402e805b004601c403689cd04762662057c0cd077e016c02e805f139614bc4ed816f015e123c32a8bea815f016c02e805f139602bc05684e50562277a070c25106ca0d845f581cf0a0a164c31b853d0c0203840b784148673017400880ef06f6325210dc05d04360ddc1bd8adc854f0dcc51b42a5824a004214cc3f507fd08ee11d822282e307fc0b8424180de01b403880ad0156016c01080230482266c4cf822305e204f2120c06f00e6027c02d801702ae02441d489e88323095430c4113802203bc089415d815e027c0ae4187846602020b8c1f1090d0466233811882af02ac0108157027905662368158823311a40c3410d829e02f40414045804a005c22386fa802302bc04f804507de0042047c49304a203246038371001a004c5f54063889a1032008c063021a016c0088a1d06e62882008c10d00c6023c28a8119008a109427e84f902e2103c0b784a100be016c1e5821b00220dcc23489ff14661254371401180be016c5008a3b092a1b8c37c8653032200420b8c0af015a1392047c05b035e28c41b98a38808b0cec2338063021a046402d816f008a26dc50e83cb06e60ccc510846d02e209044d1808f02b109062b280af013e016c010806d017a00fc2b8825d07da286c1cd8083028e052c35f89e282e3016c02e89d108260f2c05780ad0bc6173c1b88463091e125428f84e5144d0566237851c811f26740474045821a018c0228021002e11b4223844b020e05c2022c119021a018c19d815900b6147423781af0436104c022421b80ba016c4ea81c986e627620d7c379196d011608c86d9021a018c19d81590a3a11bc0b88021002e106408582a70916144c1e5816f035e01141a141af80b628c451681ff0966032c0d78a13091e1a22022c119021a018c19d81590a3a11bc0b88021002e106408582a70916041c29b8513079605bc05780ad013e016c5b0865507660f640a9828d086e06bc516821b13ea))) (q (q (ReplayFast.packedGroup 6 0x16940418081042a18641098a1f0856288a10ac385079628d2109c229049a08541098a0f08562832109c22300560b1408f4141817a2dfc20c8a03000604cc01d807d142e01fc036831708ce27ac4f189e902de0cdc0cb85890b0e16142ae8c610102093411481410a7e0664109822313c1050650180dd01e2047c5ec84fb059e279438a82ff0e4d04ce09580038a6e111c001847081570dec55b40038832000c0b4816f04fa280c5484003817a2dfc03f807d142e000c0558035062e119c0cb85550b1102ae20c89c1083e1d3c20989ab140626b40708367064a1d42001c3d7017a2dfc03e8a17083201fc18b833f088e119c0018a03083e09f40cb80ab0b1216144d589c1178a182c1e584130ee2117c214850916b618fc4de85e50c42129c1c040ab86fa00d450180bd00da0c5c0cb85870b0a1574040822902522a041e581410c3229ec0558a8280070c5c05e807f08ce2dfc20c831302d2065c2c3855d0ad615e418e80e113822d6c1e589bd066e10ac1c681330006130c040431d862e02f403f846716fe106418e8312864b10ac4de431d82d2065c2c3855d006a302a055c25304ba096418e81ff153202ac54f431d864e07a454d4313817a01b418b8467135a00d4548816f0796065c2c385850aba1864040822914e20c4c547825d04b22a1c0558a8886270b245a8427d82de05ac540414182fa050421a8143874e243a03fcb85081610645bf807f0296053c546831d02b101fe205807f029e052c5bf8419151901fe22383250a6e10642338b7f00fe102c3d98a03028e053c18b832b05d20ec41f0816d017a01b418989ab138226d41e582530c32050c2d180ab136608b413e43e193720df455843b18832280c205846703da0ec44dc812914f50ec653b83e107960ec44e043e184a605b405e806d028618cc1f0414382da026c3078129138226c420982b308be2ee421481428f67052c0a7807d062e2a444d68a6102de0f2c1be8a930f6607fc545863303f22a123d9c25303fe2a2a03fc537088e107c5b58c3900fe0d443384797897e249a03fc14f0f9201fc44a8bdf102101fe03f87b317be1e5a487c3d10f951f263e4807f121d2e1629b8ab285c30a541704a8d9416280c5464a7794ee273c4da4a7194e204a44d64b7f8a6e111c01280d708e109e60ce822b04f12dee0928a4c8baf0e9c1f645658bae1592501c0eb1405042e024810a96f3048408f80a116ef006c03448f9980e0dac317c00d002618ba3c1c78311f206343a647838326062c3c144d78986135a5b3c3cf078611aa5b2c56d04092d86073811e96a305fc0904b4f837e121a5a0c0f90809183622f81330af2183222ec45d01352ce61838326964b0f1419b836881bf037c0b4813294ef04ac0948a76963b110421b4b0d8a622bb61758c0c95cb031403245498a922f92571c12d15992b8617b8acc8397072c24b4adf892a2c9256ec50308492b3e1478a3a959b0a441704ac9888a311a563c37716712b1607e840495830a442a24abd892a27f255cc29505ee0ad22a3c2e90a8d008e01d8022860b05cc1824ab58a6e321a0dac0bf03690d1e05e83468277111409d41d1892a31945e181d09567111c238499b8a5e10fc23843f387e60a444cd4aa380aa2ddc0834a9d85e2116254bc04900d129fe1768c4894fb03f45f34a7585da1472539c05506b1299e297851c94bf0a4451dc0f718f128ce1c78434945b0c2c18480b69453264426089408507092c1248283044d149e22a852680f701d403d83b694330d442424131817e04c24e7c12b024a273a50bc2eb183928560b2816101d2315a508c055021518f631e890a818300fc0604a0b99362b92504c22b0635281e5868a6715d927de03d89f68f470bec17c87a2827704ec21b4a0382f604724fdc17d061d27de19e80308c7b230c17b8880859b18f416649cb942a0ddc58e40a9888a272c21b8397027602a24efc139086d27564ea89de90730be441c49f18d6a2d024f7c2ef1865139e05180a509cd279e511812915ad277e44982fd10ad276604683b4907b0be417d883c93af066c5d449d585f60be442349d192560f6c4a14459889611624e5c445086927266388506938b03a40b04087810e05824ddc81707b6204a4d7c2f1011a06f4124440795ba0dec4ea439d873a101a4d4c20d0096081a4d3c4a5131d269617d831a93470f9c1f280b6869b0d34206454f8a9e2f924d0c4c311f51f9e26384bf0fcd174e2e9855a92470a3c07d829e8fc3248c26184bf0fc1267e22a845712b9267600e802b0215266e07d8c6c9333057c0b0804f0215253e5a7850890bf01440b146e581f61b923d3c0fb15f11b6636c84c909821eaa36cc85f09861e9a369c6d90da524fe00e802f06b11f4e4ab84c30fa519e633c83b6926b0d443e5c33d072d1bfe37f84c109861f2a3f5c97109861f5a371c99109861faa36bc6e30dad1eb626187ac89d713ac49a493d925a25fa49cc45b0a4524de32b82fb192d24d65c9840c925b130c3ee4925930e12a44934923930e131c3f3491f97a20a8a478c4a10909217659b8377146d1bd631c85af0dea217426388d798ea1eaa42ecc7510e11efe26387be84370a3c07b821b02a1210e0db8486902b032462647e98982217202bc44100ae014c20643f187e2141a3e7c4c30f391f3626585228f3f03ec31547998826) (ReplayFast.packedGroup 6 0x10f426d85618186265a26dca43019629541e88a5314ae10ac52d815b0192292c26d8201093d136e523849503121dda24ec137078a1196214839914a50fae0108027001202e406580b707a62952126c61d04990ac61138a48849b00ac0ed800909fa048204ec3eb013a296c12a83d8813b0fac12680dd005602741e983d514aa295c52982b103b60abc18a84651482104c5d98b691649119601583eb049a0ac416581da862b0dec3e489968563027426d848f07aa294c52b83eb049a03740158009044e292412c8a4f062a0ac415783af148102761f5824d0042009c0158009016e089c52484e1013a21921f5ca4704ae292412683858056089a04fc24d0782002404f82bd14860484207837b070a294c2158b250bbe183c232851f06290e165ec802d013e0e1452583eb14b6097c0f28a46870b09541f58a5a82cf05bc434411382f2295a04dc3c304c22f1a019c26917b5002624e8a47001229040bf8a4f04ba00cc52a80cb0226265c1bd83bf02ba125452d803314aa002452080cb077e05ec521806f02ce1274523817f149e097430c85ef14ae11a4089899706f60f7c1cd809b0c1e02cc058848f09ca147c23084290856294c5fd856100722942089c49d148e00cc52a80091482032c1df817b148601bc0b3817f149e09745e38bd5178a02840898069055e01345bc8a51081e07f61b98bc880131e640044113893a291c050804b022500260198a5501960efc0b38129132e0024527817d148601bc0fe8385178e2f141b7837904f709ec52c4385893a291c1288a4b036704a40d941fd8252265c24e81fd148d09ee1018b7a801300cc52a83bf019604a44cb849d148e097400481fd89261f0a019c033149609ec0d9c1fd132d00ce050849d148e09442d18a5904f6265c0588b5d00d2012c1c2801d006629140cd8493039e164c2c681b3045208ac1118a488227044c52245a384f60cee3cd899684f709ec0948a41018605ec521806f14ae1274523825d107229640b38a4d079618642d181ff0676292a41cc0c30f621274523816709260df447c825d04f516ae11a8a48893b12740b3812901862904526817f02f607b40ef81e5149e290c52b8a59148a292c129806f006e0df41e58bfa84ff095413f457583da291a2abc447081912ae209836e893b003c4cb449b8252265a1ecca4b058f0794526427b949e05fc12dc1291481074e52883330955003e0f58a4c801707fc526400982ee0acc0048bc717722f5400781d2801300240058574813b01c405c80a50142028c04e825b132e035c4278a5514960efc127822b0b562ef212dc49b14b202e401b837d00ca15442ab825b0b52292c127822b04f5096e06c8a551072036452a80b9006e123c03883d9081e0b1c12d849d14b50b1e0948619148205a40b68a43149e0b1c629488d81b220e452a4879825221d608d8a408f67103c20987b290d30f045af4865949a077c522485189ae2912427c05b01aa02da420c16d04a6186241fc07104b22f1a41cc3c114ad204652682c114811f261bc87c38f3629623dcc251077e033405283d514ae294c039816f08d218642f787b906e6009452847b9877e0f7c0128c5c8f67048c52047b18796295a063c0c700c91c3652581fd83fa2932313c0cd07c518761608a4c89571244528838506ea315438684aa8bcf01c447745ab82de295a26cc4d90177033412f837b017513664cb84d783ee293222bc255019a115c13d8491077e136431384d689b30954066845704f612441bc861d098e12aa22bc49106f2095406683bf0b4e168c2d58bc50bce17d41b784d907c6115c52b47af81d61e96521817514ad1e8e0b4829714851e6e1018a4c81bf037c45e82f710f11dc643a88ff05ee22e23afc75f109e0bf4446475f85f60be441f475181be0bec17c88408e9f1d3c3d287b105fa1f0a3a7c7a30f5e0bdc3dc40918122083a31ec9d50c791c2e46d874b01fa2032384c74f0e1603ec384474f81ee03e43cd46f1888a277a376c6ed14391af63af80fb0e4118d607d80f90e4d188606b8a968b4b0bec41c458990ca229417b88dc8b0f22a443482f711c916161bd83731461155600e802f06b9148e1be8a3689d30764106445f837e15da200c3f501f210021f0c50917062d1a1d8c44b14cd0a4e01a8c030159029e0948ad080eb027405383b100ea0a4c14643b18de212842a640758de219dc03a807918ed0e16522847f14a10d9e205835c852701d403c867705d231120e1c355038503ce14980f3053d0c9630d8ca709d21202191cbd105390c7612881ce86271d8c07d872485bf0bdc5a3831b04221af2167c2f118190316062824f013509f618c82530c69090622a8522842b146c123421385fa0a5416f419781d210da0a0c44f081904ce16882a881bf240c44782fd10a102ee1e68240815b02ec032408184de089a001c40b000501fe015810480770bac0b04003800602f45bf807f00fa285c01d8467062e0494099841f00da14dc22384710282276c505816f0796065c2c385850af215743058619010202b44e380df0426274c129832314ed084e0be8c0e81bf05bc5ad83230852273c2308253045a147c4e989cd057e2f82056c9db025a037c1b380ac8283106429b844708e2000c05e8b7f00fe00ec23383170266107c0368a0306ce05040b481970b0e16142bc855d01be)) (q (ReplayFast.packedGroup 6 0x5a42a880050026036452a805d081e003c4cb8a57077e05bc000825d149a027c5274013949601e4523825100ba103c04785510bb22ec403a8097004e073c009836c812f003c06d800480eb023c2a88a4b00f2291c128805d081e003c4cb837b14aa009c03a8a56811f292c03c8a4700ba103c52b8251079605bc000c0050172003c4cb827f004e29541bd800080f30084004861d023500062b3800100b501d61e585d9000a02e41b8800d02de186202ec02100120472005c03906fe031a003ca41001e126a002c0210012001404b8006800b00840048005055e21d4089805c800b01740028a55001e265c00580c9011e291c128802700ea03b452d815d06ee294403c81d114a60f442eb4079804200242078115013101760108009000f001c06e805c804f1254013405d8f62001452a800b011e291c12880c904fe0e14013c49301da296a003c00514aa002c0478a4704a2003c4cb80c9000e123c0138a5b01da1ec403a40278016023c5238a4104a203241e687990709001e520800b011e291c12880c9000e296c24a83cd070a1bdc08b85e8800f001452a800b011e291c007899701da124c37b854114ad0016005808f148e094400789970192002405d802706f60efc52d815d091e001c524807904de02dc02e8a41022605e45e38bfb0ace2f5400281170399001e0478a47001e265c00580bb14b6009c0038a4f04ea03ac0898a4117ee01dc3d240eb811e291c0cf8071077e003c4cb837b00160944064802100122f1c2b38bd5081e073408b8098800f023c523819f00e20efc007899706f6002c12880c9004200240038bc70ace2f5420781cd0566026608e8a40800f0efc007899706f6002c0478a4704a200840048177148202640e6859b176215445728007023a103c5db409982ee290415787a2811f003c4cb8021001206cc43c400b8016292a02fc0eb16d60fba02dc37b018d002e00581690926003c4cb805b00ba017c52080c3148e0df452681f1148a066c01b80650aa217645d881cf0132099a02dc16900b6296c007899704be15841e6807586fa057202dc075001e265c004803304d2295405b80cb07aa294c60085e1174e1bf401b8a4503ba291c38285aa801f1c340078a5501ae1e6c52c807500b6002404781d314b60f4c05b827304de09d45238a49149e1c145ea85a7034621420e9c00f14aa1e6c52c84d716ba074a047c0d70f36296403a805b0012124c2488a4714b609cc5ed400f801e1e6c52c808f03bf09441df83790926189c2f98bc517aa2efa047c46914ad009e5238027148a077c52d80bb08ae023a013c25101960eec010800909b2296c1ea8a5314ae01cc19b831502de23e42b78619178e124c5d38551178a29641b487b3055e087c01341df84a20f545298a57062a01cc06583bb0f72265c01b816f17f506ce0948810830f02e40324179834201cc52940ed949a29642ba8a590016292c5268203132e0944064825b07a603b45248499030d03b603880210012046c52b82af079605bc5eb400b80162962075c3ed08920fba06ec40f023902760b78c608067036401940218f62008452b408f86762962013c1fb132d00860478a47004203241ec402181da290c0108027055e00ac0478a4704e2076c06e8a4900e2123c0758a4102f202742b885e3095609345bd40dd89ee2f82013c08f148e008413880eb148205e4209809d01ba009c5dc807117d22922013c0c907d609e4525826314b500860478a470042009c00481df036602e406580c914aa292c019826514b609e4131c49103d229620d9ca4f01ba03ac52081df176615cc0478a4702f2104c04e8bb9107e292413581b283bf023c52380eb148205e4209809d055e0b1c5258a4d019207ac0ef824d132e291401b80650ab2098c5fd85e3091e19a2126c1ed03d629641be8996836700ac03882b0811f023c52580eb03662902047c0eb148205e4209824d132e023c13d4385892a09fe603862f06e109e60758a4101ba008401380090172032c05b8a5507a2295c1d78a5284cf12ac52b40ed81d604b4076400f801e291a131c09d168a29240388bfa849b03ac12d421f80ca00140e64169858e291a09bc2b3039903ae0b4813714b609cc523821f04de29240cf809d04d2292c0e7849314b209d45278a4d01d6290c16e80c903f2291418c8278843f05a409b8a5b01d6290c13a8a4f04de292416e8269149603243d780b500de027406e802d0b262f542bc849d178d04de09b859302d209345258265148e098c524819f002d04de0758a4302d209345258267149e098c52482dd04ca291c0cf87af016a027406e802d179a15e410f813709761192126c24d148e03ac521816904e2293c06487af00de02741e6856f0b520c64064827e849b032452b83cf0f5e03ac521806f013a2f1c5e2856f174e002424a80170bd2004c1578371081e04820b4c16914a60e14075802d18c505a621e8a5b004e00840048385016e02e41268a4701d6290c04e802b079212540b485e7056110f6013802100120e1405b80b9049a291c0758a43013a00b40158a5702ea318c52983c7044e29242f3838d891e13821c2c24d148e10f41c28a49077603ac521806f013a136c52d83d514ae294c0ba842b066e15c42f684b90719136e1dd80eb1486027452b849502ea179a21ec24d01d6032c1f58a5507a2) (q (ReplayFast.packedGroup 6 0x106c469849711d201d44624497843a026417482f1031e23b420d88d311121d0420084638936157a10ec18f05d2241c174821d0836236210ec2e905e2118c200419d833a0872231c7a70bfe16d407d8be7031a1cca0c4c75b01f606220c7c40108c60a440c78c7888c70ba444882f101ba1272217c5a51131100620080dd05da0ba4217818b100d10be0c6840185e20bb4391418f85d20bb417880dd085e100428087f50e26063c3f8440185d20bc423182ed08011196361895688c7064c17880dd01ee1e02217c2e905da0bc4217846301ba11940c9873888cb0ba417682f1085e118c06e80f70971118e39980f70ff510be17482ed05e20e8c200c74901ee202a1d1c2f7052a049463543138982205a17fc6350eca03dc410426789822272116c1ab090d060e0de815681bb060c0c582f105da1c8c176841d05e2106404c80dd0e6a1d8c0758bde81bb08b43bd873701ba2f7a116c267045a1cf2133c1890f3e0c4a0c4cb9715f1060e20c841d01320bc417682e90306062439f874b0f3e1c5a0c4c41904ce062436484f911b9099e27c880e8313107427c890a83070ba417682f108c608a40c188051006163c406418388c6119447688db0626224c09783f5080217dc2ff81830312180c2df85830b6a10cc2178acd185e099c1e382ff07461aba232c46301ee2f7c315888488c71d0439f874b0a961c5a189c31301f203dc40f439185ee0b82137c8cf0682231a03ac34500e90266280809882bb12fc45f409989f2026417882ed05d20e441378463092e0bdc17c87310b1203f4315815d10b601d419f83450abe119224bc2e905da0bc404c830d0a36125c25d841d05b604241bf44bb85d20bc43c1846304de0ba417682f101320e4428d8193052212ec21b812d15c2170c2d885bb053e049461d44bb83161cb2231c26f05d20bb4178809907220c3423187f90e260be425d818f0fe912ee38987f3083a042425d446384de0ba417682f101320e4426d846303161c9a26dc26f05d20bb4178809907220bdc186810909b6107439284bb103d136e17682f104de136c0c5871c89b7064c137c2e905da0bc4137871709b6203420e818d100d136e17682e904de1fc440782f101320e44231c51b0a12118c31c44bb85b603e4552426f85d20bb417880990722146c13782e9097613cc42b44bb85d20bb417880990722136c20e890b13aa12ea26dc51b086e04b417682f101320ba41c8878305e20ba45ee85c30b6209345f344d98962153226bc59511e512ee174809905e20bb438588570522146c21b812d17160b82137c26f0e521b24425426f8a122f7c31c826f08c717042318bdc87230e4441b87fb0e660a3c51d8893083a063444543918722127225cc18f0ff912760c9843d83161ce21c8c30d083a0b6c1c887ef1076211c116c22d0c550e461c8818b0e290e46084828f045a2a9417d843d1185065e3308992814f21cc25f887a8133106c28082ed05d20b6c27c82e905e2146c24b819705da0c34053809906ff2a940928ad0814f0ba41bf82f10a36125c0cb839105da09ac24e830d014e026623284bf01310dfe0cb815684b3097412c8af6832f146c1bf82e905e2065c205849706aa0bb420d850105b624d405284ab80d2282a09bc251033609e409b419785e20bb428d81970819127628d83618c4215b41dc41c386c223cc0c5877e832f070c0cb810489370cfc03a4497983210da232c75f0ee1118e096843688af0be4566443d98f220021f6c35502ad04de12e813687d70f2c25543d986f216121c8c3910869031603880c4815300ac054413182e604c21e2c3c5195907f61df81fc879303645fa434d889a0d321d7c43f146502b601a80ac870b0f545fe436d88920db21bfc44108690dc62588b4e85070ba414140a9803602a21b6c5370cfd0246048820c86cf014419e83ab06b50c8618f83210a390d860c681930e8d0ca617b8328867716ec15a425785d6095a195c1a501010ca614a8b86862b112453342c781de1ada159c1b709110ac617482870d510a864c784cb1321029e0538a1a84ff2b6c0948a2684f70f4c1f7427997aa169c5da4275897e1efa138c4750996125a137c8dd01fa1d3210fc40b043d0876038821c84d701541b341c7838e09dc103426785220a82131cac3025227f212fc2950b31096e01f83490aca020a12bc28b065d093607b80fb0e7d08b607b80fb0e69087e02a866d06b907c603e822d140d074e017848706b9074635e80f901ee206a0d9c2f705fa23320d3c3d10729068e1e38c58833f0584027815e82f30704245417785da30fa0b6c4c1128505a641e884c82bb27544404007800e057425484a7130905764d38988828b0a745c6865682670bb4156411986a6018a08ac2f102bd044e17681b9026503b6016801f020903ae07580f901f61c8a075c76101ee207206ec0f901f61c6a06dc79101ee20ca063c45312cd02ee4b5899f12e9027e28d8328813322fc3c7883114be264204bc53705d60ca2047c17b028901e612b85e680eb03f45cb840480bb0a3c63d4021837a15da009c1091415003e175832a8013032c5ff400782320d84494400580a227da000c007000a02e400789970042002402e840f0026036452a80010bb201d443c81b3149a291c15e8a4f02da09741bd81a680eb00144468012804f11a423140018026) (ReplayFast.packedGroup 6 0x2a601680a884f3094413c417582ea18320f8c27703e1074e00e81d2845b0324420400982de0022013c16f004d029e11680a7095e0084170422d8206135c15c822d0c69135e20a8831062612bc50c422d895e08b434b40f180820a3c07842b98572180a0e1c1c3097e127e24f818b0cea135a24fc74503261df223bc1930e390f860ca86f50a150ae615c87e1095e0b821e7c8d70e1d0ae60ca80210a1618e42d783cf057212fc34680f709c50ae608182b901ee14ea1e7c1030042105215cc1950d0620c212ecb2906e62cba044c08909d9073e59d83771479040e0e7810305aa29fa081c1cf03720974010810314fe07fc1af850882670f3c3c44103820613f43014103839e29fc27b83e105da06e401085030ce2065409982ad020613f421282b9093d0f860dc8be903ca167215ccc1700d205641ec41338372102c099425d87c2073e22f87e0829b112c50b80e90075045e4c38951029a20b2078c0f10b6e045c5c382b9033609740e785930a7a11dc1fd85448c6b1f840ab82c70ac518be14386fe8b1b1304468455f930e26144c5852789960372251c4a3106114262a1818b0a75137626e8956895324cc2608970894f008437f43e3926213044b243e18042055a06fc75101bd0b9e17387a9097e1eaa173c4c3098e21c20cac50309420654003854d0aca129c2f3819587c2008433883e100420f841f1819509520ebc43982e711fa10644b085090c6e16dc19488b6879f21cc28486390b8216bc3778229079e262c2978a75105a22dc346814915c10b9e1d78873088e0ba429b828705ce20b45678789056a0bd420c89610abe22da1f0c6ff09420f8c50c87e0832b065401084a1032a0f8c170ca190dfd0656254848f075e261c43989790fc208a417088fd032a22da10cc6b702ad065628486430ba218dc2db82f707c22ae418d82190e0a06545b742e189520ebc43983e305c2262c2c6882d0a622b3c167878885c312a41d788730a1218dc45b8b4b05fa149c170896c8b530de41be8a2087c70f8c01085a903560f8c1d78b490c3b1a5c3d6887a8b532c4c1f145a3853220a21f1c3af0a0619c425483e312a221cc2d188fd0a1218e432185c10ba21f840a6882d05da06e42d445a38b4619c425483af10e625443f0858d0c390f3e17d80dd079e2e6230ec05d1059085e10b83e08b530b7c45b414d851e1b2463c878901de1adc0a645a38b4616a430e87e1037218ba1e7c4d1079d18be1d78873091e22dc5ba807911f90f3e28486430ba203741e789a502de2f3a30ec3af0b5218722d1c5a313151876416887300ba2542301c503084517f618988308bd31b844c645a58ffe20d42d2880a875f17a41d7861d06a2180c25385fc8c3b23c41d7460389fe17a41d7898d0dc2128450c45fd8bfa249a2ffc4c30f4117de22585f68bfb130448645f78a6e2df22f4c5f709fe17f425389271026044c2f445fd905e044c2f345f7875e17dc1d784ff0942123419f85fd094e142431c85f9194224422fec79f12a917de0de85ed8f3e1f4a1c3c81710620e1c41445e989861f1a244cc57142212222f3c98d09861f922f1c16d1325177e1be8379137d114e229897c8baf130c3ef45c9898e12fc3f145bf887e1472049c01b0125067e0cf8093007516e61ca802f044516ce024840c8b4712a4495427584ea168a2d5c45b195d16a625486708b4f12fc4b243af8a0613fc0034393886a0ebc55a83930d65169617c894e8b4726843de455f852a045c5c386450b7203bc2af459b85e21666046845102c10b8617e85bf05c1152608b854885c30b840968b1c8b2b0a1c5b2857c856b14dc007407985fa0a5406e85090c7218dc3218c4f02de17042db85d1079e084c15a8bed019201e2217c35d067a2d8a0d9c42f109210bc0d98882885f10bc17b85a510b5163e1948b470f8a085c489458d8a620b9a2c4c281051202da2c2c0a304e61a222b8c6770ae1160e187803a8b030b1c5c4454185e21502103c20b0aea081a2bcc20b040e01342bac0d500d115ce14b815e8023321c05b80d3183900160088004806700440194571802228b22b7c01113ed159e00889a2816f004405b4031802200c22b2c7c70986249a2b0c2eb159110e660784388abf1704571815e8a9706ac2be42e785aa0b9c6254541811a092228dc4fd0849136e27c84228977039c08e401180221aea25cc37716150d26199834883830704125432f8a6e0bac19744418882103224ec3b1084d126e0dc89ee892f0a3c372446385ee28245a3435f85e20d7a21ec1010281100e02a885e87b30f645638a38880311441dc43e3924a2642098c14b02610f560a78a6e845708ac531409d88d202721e1c3cd06dd0c162ed85d5069505ce0b9830505ba17242bc8134822b112c08a43bd8d4e1e3a1c1c3c307c50a860c5890684df0f541cb421d83fa30a4608418f80de191a04ec3bd019602745d04189814202cc1f740dd8a122d3432b4099966a1254583407d8542265203ac07505e2063c3c8818b00f901d603e819301320374178841b00fa10040c48773128a22ac48b807508c625a20c4c41b087a062c0c4407d8802063c06e809905e20ba428d821d1116239c3a188f7025e106c46a8a7d01fa0fd42d685b30c0616042fe8c2b185e100c1c1807d067e0edc137421d81320ba41788401031e087447687411112))))) (q (q (q (ReplayFast.packedGroup 6 0xa9e1538a2e855b0dc43f042a5854a0ab216fc4050fa50ae60ba8189173a0fba15bc9f506e627ca156ca0106e627fa152c37b09710a761b98a12835f06bc1ec428986f62d0a063c5a9018d05e60bc86c1144109d60cd82790639031e512837b165d02ee06380ba842f102462341cb8bd624aa0e0c3db128102ee4af898308b602ea063c99f018e02ea0bcc37b06e628720bac0b517a5041e02a826b005a041a0b6c5a904b904f6016813c822f115c0a48be682072be441441018c82185c208846a81c712fc3f440dd8316135a03cc11f1415017602e807910f5029e01081bd079d01e60538079020601740ca84f90a0a18dc5a58855108a21dc43f82f90d5901e602e80790fee1e7c431407980f21064053407980ba01e40c9886e80f3215402ec07902da017415c407982da01740ca85050c72186c053817900f2040c080811709f2255c2338147032a141431b85b7169618e42fc85c1081e263445f8993052a0bdc1c882a501ba0adc1d184d301c62be40ba4117832625fa03cc17902da01740ca85050c86174431c85c10b5e029c418829d00f2045c231879f114105e60bc81b9014e01d40b6805d032a141432185d10c72170416f88be82f305e4053807502da01740ca85050c86174431c85af0a060b6c418829d0356070401083cf04ee269421383b1124625620e0c19500ba141431c85af039620c20bcc49b089e029c03a805d032a141431c85af0a060b6c4188581053a2e240d580ef0ae605040ab802106aa0f3c14484aa82db01744824101832a0f8420c8101032625da080c43d067e040417782ad0356120423985c8822f248c3e84079883201e42318193116501e60c987da80bb01e402e81170986062c388411787c6017608b805d037e122c053805d0206065428286390bf205b403c8179067e13e40e08b4109c5070608184f9075905e60b68117032a01740df80790a0a18e42fc874911b203e42028177867e122a0b6c11700ba029c03a81bf02f2102c156405d80ba065428286390b5e01e40b680eb17120e0a0b6c195022e01e402e80a70832141431c85af098205dc5c480ef07ba03dc3ac4079822e06540e0816d020611dc13a82170a4e01e445d42179182085c3f64477837e0bbc28286430ba218dc5a586390b82140c16f84770452230415280dd0a4e269426784d102de1bdc5e7416d8382029c0b681950a0a18e42d7849d0945138e4ad852712a9128e26187d312461e8224ec419032624b20b6c50305b607040ca85050c86174431b8b4b0c7216bc08b80a7037a008403a83cf04ee13e424e8581134a05b224ec4a30cae20d20e0c195022e01741f183e1037e0bbc28286390bf2140c243849d11b207040ff82a883830f8417781c102f20cfc6218299182623aa24ec3e1084d11de1f082ef0939017602e83e389861f0202ec3e311b2017440543e3822e04cc1a8858c822f1f8428984bf022e040c2af827589f2029a08bc4bf04ea0ff408b427587c61be41f1827508ee12fc0c5875c88ef0f8c2cb427584ea0bb41f181030b2e12fc4a6819312920ec4293895287c709d43f080a7097e126c1f143ad8f26149c3c64275875a1be41d680a704ea12fc20c847709861ed223bc21703261f621d6c1950a0a18e42d783ad097e20645c480ef0cba1adc35f43ad814e0eb425f83e38832127a1d6c1950a0a18e42d784bf02ae160441642e78c42099e1bb8a2484cb03e407d8718814f029c301421984ca076a0e5cb8901de08620bbc18b08ed03c623a84cd0395029e078885901e2029c1b28866814f03c40538876826706f424540f1826623240788133032a141444b86370b6e18e42e0858e826703c409980a7032a141431b817705ce0eb4133836509861eea1d6c3e10a2505de0bb83e301e20d940ca85050c7217043ea83ad114d0f8e0bb80f10266029c1f186f7032a141431b89630ac620ba1f1c3e1097e175a0bbc0f1014e05dc2f343e1837e27ba078c0f1119203c409981950a0a0bc432185d10c72170433881bd05be225a133c6f707c22022078c26701e20d9447143e18ac6237a173c8e106ca2402133c0f102660b9c24d844f032a1414133836508ea209425f860d06a22582133c1950a0a18dc2db83e30652099a078c3e1014e1bdc0ca850502660b9c24d882f0c7216bc31b829d01e22e221f0c0a712c50f3e121824b168a2d92173c133014e065428286390b5e126c4188b8901de1adc2f4817786ca2592099c0a7032a141409984e302ee1cbc31c83cf0b5e18dc3fb887708ea0b9c36c844d06a213ac5608844879f062c42941778266138c0ca85050c7216bc2768177079e2b3c2618794879f062c276417790620f3c1f08697035630dc264817689db140c21284470a12029c0ca85050c6e138c276859d08ea164c1a887230c1b18e42d7863709d61bea2cec6f70e421dac2b1c69701e2158a2c9c1330dfd142605384ed02661bca276c4ed0ea5138e09984e3037e30dc37f44ed8f160d943b644e382661f8226bc74903261e02099c13309ae21540c5872e89af065428286370b6e18e42d784af18ea1dbc3a483290e7512be405838383161c8a170c87b159e1e3a0bbcacf0ead04ce0998179081605da099c503084a111c09984bf120a0ae60c5878e82670ae409988fc85731e1c0c588fa810f0ba404340cd819a0e0a013c3c1004d) (ReplayFast.packedGroup 6 0x6a448684c5099224840de87c683bf1e5c49081dd125206540ef83dd01de31f444b41df83ba24a40ca829f122107760e5889703ba0a4448d8193119214d40fa891118de246405481de83eb0a44277892b09ea106c42c891505fa15220efc18d0ea9077620e891503ba107c48841dd80b60fcc40941cb80b6204a08bc5b50b8e045a0e2c495079a2faa0e0c2510d4102b6056816481bb135c0c680dd11e9067e50f8a230856278a093c1a500b6071200dc01b079d02b64e2810a812b0f4c272400389ea108c16983b706ba119c18383af024e13ec27f83bd033e02542b6804b03e629bc06b84e703be000c12e81ca812b0b4c0938307075e0d7427d83b7056213fc1de819f160e0abc1068a25046a2c442ee8bb10aa228640e0809514de02b400182d10aad067e1d782d3035607d4241832f0aae03bc1f0850505ea18e42d782a3106216840cf412786ba049c0f781e103b213d42b684230a8e13d400286e2824f13d421182d306ba076418383af024e0b2c00281dd07890016002835109190f1659c84bb02510b2e16984f503b2109427d81d703d2078c59c800509760d442b3804502f20ec2093c4f5084607641ae82d3060e0ebc1de81e30596049a1decc3700090c1e1ae82d305620c1a1dbc4f50849077e58d8b09166a077c59843718a2e319a093ca2515b2049c556435d85a60dc429b835c87270f2c582437186e210921c1c2510c650dc6169853506bb31a43f0435580d200942d942a790ba0dec15343198672022417342b1837a0ac45f48594833f067c3c9430789ea1b8a10cc21913e10bb61f1890485cf0edc1f442e18a6a31a2166c0ed06990a1622780ff080605020e0c537065e025c12b8285060e024e05b8092813f2bd41bd82b680f7145c04f405393020704494402980a6071200cc01900520d7403d42ad88f2150a121c08d05e2114435b824302c10aae02e829980b60a0e0ca822102e21f9c28586390d6e03bc25f808d1062152c61e426d896606ba121c0e91421088623c8156812704b4049830e82e306540b8419788f2065a0b8c4bf00b620c428386390b5e05c2109c053174a0412101c6390b5e170408b41a9808e055a0b8c78f18ea21ea0b3c2690b0905360658166827b04f4359410382ca03a44fd40b79702112c1c980b6812b02545c240a985d63242023c4a7000b001427d80a90426011c281853902060b3c37f41038a06109c054c0a90426112c2978b570dfd02a60a68047032a10642838637169602a414182e1055613044b289710b562412054c047032a00140a682130dfe0bc42258c27091610641aa834f00b602a43788437023a00c424381d503520844110826d020605c4101824b02a60a0c14c88c10486242214cc4c1106222fc3298904829b016c0a64283926224341b2893a8487141c31c85c1106a29dc18c8bba8427016c2fe83bd14be1c7a0cfc83514be23020bbc3f915810536232879f0bf9040e5f4822700560b32049c093020504b622582eb033d011e3178005008e0bac37f824304960b4c2b68be90409011e00286ff05d2090c1258be9008e0b4c1024103889605342c14005800a218443d40058206065437f805d000a113c5b682b10422141c31c85c10e3e084c2f14005800a065428386390bf205dc14c40058dfe01740028b1d025a065428386390b82016c1588211055a1c7a002c6ff020602a402e848b088a24fc141800508690a66232829909510b86260899285bf168c40e429f81fa18a428241038a060b7c21382df00ba1bfc174805b032a0a8407585050c7216bc2fc810317120a7c31288628207040c40e42df80ba1bfc02d838303660b8443084c1051e28ec3ac41b38e460634415416982d206cc1b280de802f066c13c8016855b30b417182950fed0aae45388bb06ca225a150c5370b7d09de13b87b6802b0cdc00a83c484ef132444e411381de0f7202dc05b04ee044c156427784ee13bc02d429d93960dec14e405b854209dc089805a8543016c17682ab062a06e4150405b80b61b8a168cb2905ce0972150c05b05410aae0ab805b06e228a2154cc9516590a864838193130106fe150879080b706e402d811300b9016e3f081bf09161f840df82a905a20aac37f8c37067e03bc1d785050c7217e416f4037806e016a18dc4c90eb10b5e45b84c70f6d0aa60dc805c815702ac4e1427788be11cc0df82a905ae06e402e8907132a21f417d807d0cae19442e886e314520c6c13b818b06be1e4222fc45f08e706e402e82a905ae15a205bc6f1016d041e2058106874713f421141818302159a181c3030746270a235ca2b02562ac2231c76906ca1e12223ca9704150aa623181b905520bb422343b78d260eda231c37114fe1f8222bc95b0b9e255a0b4c1690b0d0cee292833b0c9d05a60b482fd107a221a10cc6b50a45082e10782190415111e02e86e2855329fc154439189e2146a154c391055110f606a824a880f02c4050828c880b1c440c687dc87c307d41934129944a04a456c43db898e1e240c68978837316f40dc42d586e62cf20dcc2d50fc206e45b94289851228fa1ecc40b15450c0e0958302879f00b41ae43b1839609fa1d6c44f08a20d5a1d1c12513b90bbe17789fc8393101c1bb81c8872306fc3f041cb8396249a1c1c44716d50c76249849116110bde5978b29074a29ba177c37b1605)) (q (ReplayFast.packedGroup 6 0x4bc61586070c1218ec2e3850717ba00ba019c415006600dc0234033806620ac016818d0e4500ce418802d0bfe110c0194037837a1b4a01ac5fd005a06cc418844d0bfe00ce5b584ae805f0ebc3fb402d9062105409c85fe804f013c07481530209008e22882f1011a058c2a0400d957a289a005c0e705e90026004800b13fa00345618125152e2a6a006c00b13fa00340118b07004e2c0c004802515fe280c20781fb040215b45758afb14ca08cc10e402780462c1c0068077001627f400481fb0c4215b41008aeb1536299457d806d017a053c13e8c0915fa156c2e68b0507262c240b7819080470034501840f052e05ec03b800b13fa002425083af004a008c57f839316060dd45e485e1009626a43088aeb006611fc18e84ac8047280c2078009004a2bfc582837503fa2f142f98342801b002c4fe8009001a2ddc5828a9b0012009457f804315ce0524025856d00d2016c5758a6502b6007c05e80831602008c583820115f609f457e817f0592046a011caeb15fe11fc011811d0166318a011c043081e0e4c199837517920994182400d801627f40048a9680170184582812b1536098c07380c3005a2b9c013800b001a0ff42058b1d15fe320401c833300b60414076804f14ca052c041825b074a2c041cd81a71605003602d81088017016c073806105ea2bfc6408417023e13ec15786f109ea108c1998039028e05fc57e80b301622b9c1c98b0502de030c1fe8409001629940b080230106096c178800d16020e6c2dc400b87fa051c0bf8afd016205bc0618061006a1044006800b066600e40bf8afd016601bc0b780c3006e0dac017855300c900be0d28aeb033200bc1998afd00de175429e8349069603941cd847d08fe0e5462f862d16022bec1938648806f176c5e285d5178e0d24129839b18be2bea01ac039018600d2013c061004d00d66118bc8805b01841318a030a020a5a006caf704b20032011c33305260da2006c2dd00de0cb416e806f026a05cc2bd845c801708dc1114009806a2c0c5828469160a002c532806d006a2c0c1e080230172029400680090bde0f7c1cd839f074a00b4580400d801a00d458183c1004600dc4fe80d515f6093c57b803d0be617c45e2856b0aba01445808337073e2c940d1838908262b9c214808f1585014601a8b0300a206d41958aea80a30e6c1d2826f067a2bfa01bc0610142009e131812b04222a6c28084ba801b00d458183c1004602e4584800d15f603544fe802716020cdc1cf83df013a17cc2f880510ad60a0a013cb09001a2bec06a89fd004600d458180a1006e0d0c2f985ef00a2182c26a802704c604ac207826a80a3008c0508bc507860fac2078ac3025609aa01bc9fd02de01b401a8b030782008c05c80a100122f1c2f78bc507be04ac1cd8a9b03ea01542058c40801b01b401a8b03004600da005cb05004600d458180d115f6002c5808073001a2c2401bc2550299003658080cf13fa00d45818b05004600dc0068afe806f0f0401c839c801b2c040b780d115f6033c4fe803516060294051800d15ee093c1c683a8801b014458080d1019e27f401a8b03001a00dc11c8ba3024d00de4fe803715d5003601a8b03014a028c2a885d9071a3002005c0d115f600d458183c1004602e400585510ab217642fa800d07be0334198839b04de2c22005c0d115f600d458183c10046002c313402d8f962bfa006c023006a2c0c0688afb019a2c241e080b907be0e6c0b780cf13fa029405083690c3e103c209848f158606842738af70a3e0314307846108520e5401684fb0245002e067803516060f0401180b90be617bc5e2800b0012063c006826315ce0da42078a028017034457d80a504aa093c5848af700160e5c01780808017033c4fe803516060eac0058afe807b008c01a86271605008e01a8b0305de0354067837306f22bec5328aff160e01b4011855b007a2c2412a8009160900f6582816f0079008e026808507360e7c580833d00460d642058a9a810b06d40fd8aea807b00d458183bf01a600f45804023821a008c2418aea807b033c532806d01aa2bec05c81fb15d600f411981870ab602141a38c0907362a6c0a383d8830f02e430c824f15ee12640d040d3819e299403680d515f600d458183bf017202941cf81fb15d600f40da82330ab618c4116824f15fa2bdc2948bfc806b035c4fe80d314ca00d403680d915f60284131821107260e2c0c38551045a0b2457e438b81ae27f4131812b1536039c640840b00b628420fac9fd04c604ac54d84bb081e07d2135c4bb153504361ad826b0736043454d421193fa098c09585cb1535058e0b182110cdd0b1e1638c7c86df06f4023435f875e192a19ac4f107450c3e187854c802b01cc00a430f837a30dc258842716a601d4211413996b20bc42cc8077037a0d7c1878139066a0e3c2c4433588a210d2187c9af05e2166435b80e9061e0284059864d13b211bc1f789d8860f0f041e38b3e81070cd41d081a30ba6020a17ac40b14210b562ff883080ff007403f42cb85aa2d0a141c4cd071508d643e828310e507d65e4836f1656125457f41df8966001c55641dd85d614c45aa41c78356071a0e5c1cb03ba065449441cb83ba24a402d8813112e0a4430081dd00b6204c33881cb0eaa24a40238565186e2444163862a8397072c0ee892903be) (ReplayFast.packedGroup 6 0xde40e5412f86fa072a093c3770395048e4c384cb1315047617e8b868007016c001411b937620aa087c0770645024e29b80928157177c055402d80b61e7c016410380b603aa072c0e50f6d03fe02d8503011e1e7c26e40d38356034a00cc449003101ce003805c80bf016c016400f940e01cc1158a68800f001c2988065001d00ee28185ed011d003e0ca85050c7217e427d800700b6043437f81ab03ba30dc245833f021d001e3f0803b000e14c4143800e8077001c02f800701fe00ec143830905d608545d7824a80770bac081803a800f016c27d829909ee140c00382350f12016c016850b0c7216bc63a41138532140c0168235159e1e22088c50309650046008842481c706540d481ab0646038c43840d381a61b4a087c5030fa6023c0878ac509861e3a087c5030fa6023c5628710821b140c30e808e81ff140c00884f9084901e617a807881fb0d3c24540fb85520de418140e5898622fa070c44916d5034e5f1827680d701ac0e240d180d6205204dc06b0135033e0358110819b01ac49740c580d614fa060c501084902f61338b28816f13bc4ba40b58ef202a63648946814f12fc4b840998a0e18e42d780a70546044c04c40a78a0e18e42d78be30e6e1b2444f4099832a141c31c85af17c622bc260889a810f131c4134073940e07c41178aee80e30e9c539406f8586083a011c0ef004501b66428027163901ae036806b0a160654035406d8d4a016c31c85c1047600b4035c70300d601b435881930dcd01b6035805b083e1074037806d0d0101be34580fb014e1a92036c6ab0d8a1a6c11d85c30b760ca427a868e80d701ac38181b9083e01b4340806f0cbe03dc053869a80db06e420e806d00e217dc32c4071883a06e403680fb014e196c037c2eb08b101b6036857f0b6217ec03780fd08d901be63f868480db01bc03680f902a101ae043806b0e06016c04c80710d1601cc03780a9085a10c405a84210dba2c340c68662816b106c27c86cc815318242e3823b09e21bdc054869d08361a6a054c3650d3101c65c7807101f2196417580a90cfa114462340a980e601bc1ff83410cf5026634380990d9e106c36380fb0d3e029e61a823a81331a1c29a80990d8e0634576866481330fcc34f408780d61ba436f80870da20fe4037807300b610cc41586090b8e08ec45a40878372106c415894b00e303ec5c7406b810e1c0c29a806b0e0e1b9c35280710d2a016c04c86cb0836000a04cc06f00da1a2c11d80a90b8a30c4335407180de01c414a82fd05ca170c2e385b10ca22f9436d81b908361a2c49186ca810f021c29880a9031a19aa043c05b00de01b4374882b0ac2199c27d821b0d21017e0468156803f007c227807502be13e4280805f010e0c3202fc05f010f13f420580a70ce21064227840b003e021c04c83e900ea0a14029841b018a06ba053c41b090a13f40624099811a0b9c19c405f8816106403a844f003e0a14029841b09f2140404c805d0c7a2c7c50d83771196064c48e405380d2033c0b0401f883613f4029801f02a603fc280829709f201d4114804500be031405a80b70aea029c0038b3515b229bc58c8b2905ee2cbc0b58255018102de02f80b500a6140414b84f9019a02da05ac41900a6007c0a9844f09f2140403a83e9016a320c5e58be10179033602f80c500a605b2062c133096502de02283b0816b0364173405f8816007a029c4190a02026400f8153050e01d412385010132007c0a98547050e01d42be80cd03ee07e41138671014602d402f8bf9035d007e20c839100a601d42278141003e03141a7841b0a020a5c05b40c580d2033c0b240b789660312029c1410836106428086b701a20d6c0de83e9052e01d402380b700a60aa2068c6b707da0502066cbf1049503160038302813f027c1bb82b6818713fc25940bd864e14e205bc56d087a01a2059c569145204e437140a581462fca017c02f0e5603ec389409d835e07fc0bc409980b60b6a049c44b16ad023e0168832810b0f4c5594083875e142a040cbe300ef06ac0284065837a0c3c023406186060af423540578a2a2aa2008c4f709de004202ac78d094a1e22008c011133610fc21a81430aae136a008c0550a5e0384008852b02fa043a008c99b00ae10fc1f28435028613bc02d84fb00aa18840088c1b09c209cc26d82db0086081202bc055133610fc21a805b01da1aca02ac52f087e03840aa851c807b093438b401180ae0154297843f1336004403084370a560c2c2b8836d00790186008899b087e13bc21a80e100c202c4087803d0286018c26d406180ae13dc2704011933614bc00882b50a5609a406c80b68023304c21d830905d6015c297830b002201542b881b906da2c344cd866d0d65015e02a843f016a0294059899b07a20f94049843880ab10fc5b64051986e011a021c4370882015c339403d827a303a01cc3d5155900ce18e8098805f03e407b87f2805b0654418802f0ffe00d440e803310520fd4189802d0e4604bc28386390c0a30ac25b825f09f61fda017c2d5005e20d40ca85070c6e2d2c0198829048224e4415882500ea00e2017c1950a0e18e42fc8831082a00d440e803310260b7c1a08817027212d40174039906a1ffc019894f05f2202c01c85f7070e00ba01ccb530a6e169201bc13906dd00be41a87ff006620a401a881d0e46))) (q (q (ReplayFast.packedGroup 6 0x7a013c0050dad008600286e2803f00145144015800a15a2008c0b3000b00ec02e8011010618e42d780050101004601d8011002a00d4002805b05e6007c18a849e803f00ec0418005006a016c053809b05ad005604186390b5e017c002c005030606a2002c005037a007c00a8501005a00541d7803500b600440fc81f7039606ac04186390b5e113427d80a70042103402181cf01de001c151845b104500860fb81f9005a00541d7840b058a0c0a00fc02d002a14041d78005037a2b740dd85030042009c1f3815900d208f400f8a2509d2102c09581de804f008400281bd005a00541d780350a02072c008802704ba031c20584630ada00e2010c005002a06f428180c2800b00b42268005002a14040e580110a06009c018802106a6022c06083b907ce00dc54b8118806f00b41a9801500b203bc04740318daa0d943754021805a00540028027089a008428180c1006200dc2068471067e140c2598015010618fc2f283af039600441eb84fb070202bc0958aba806f140c0028027005a12cc00a80c10042059c04284e08063140c0138005096600d40168005020e11341b08031040e016c01a810501d2039c0028107002a140c06081cb041206bc14082bf030100c601680150a06030402d8035059a009c00283af039607540eb8031009e00dc08380e701d20b440f582bb030209b2027c005022100de00a8027000a0ebc01a85010396004401b856d03d629bc556814f08c500de01b806f002900de0168035002a14040138021000a0ebc0e580110a0615d40f481e5017a08fc231840b07aa077a010c021004f13fc00a4021805a113400a8501004214640448005075e072c0088503081612cc01380c100e60c540ac803706ce09241c280af051100de10c80ab075e0abc01a8435060e018407d812b027e0b0451c89f9140a27b406589d6804f00b41a98068804300b400a802103b2123c28c8089000a00dc03180270a3200b40e5844d006a016c0ac80ed00da0ecc04e809f054e0a941cc829d02de0eec0684037805a113454b834d088215b433c4021800a0084013c0150a022b72010c0150a320ebc0e580110a060c5402280af096605641654005805a005415780350a02072c226805b0a060084032835107ba03f40028519084a02240ac8355190a18540bc809d013e0a74153804f004e03240f68b7118c60a940e483bb04a207045d380cc806b014405b87e1006e00b400a83af00b60b1c01a40b780a2004445b40b58276001a057c123130902a6178808d0631014601b802d002a0ebc02d805106a206ac03180ef123e00d2047c011075e00b402d88b718fa00d201bc157006e1bfa040c02d00b6140c047403b802a020c31c85af007600b402d850301ca02043f0405f80b6034c0d4403b802a00ec280835c80770b4c158402d805a065402f803b18fa228a01dc03b01fe00dc08140a78022262a047c0e501030204047409b8022140c3c4808f040623f2011c441000d004611082ab0a0212fc4b280110556020c31c805f0b8216bc3f38479097e22fc011853a80230aac04186390bf2072c2c5805f0b5e12fc4ab801101de026a008c05f097e0aac04186390b5e004404dcbe7117d004615583af00be00440418639014e110419f832508f606b40d884bf0b5e03cc31b8b4b0c861f9c14d854507f622fc08b82ad05d20a844bf854f030a1c0408080c50196026a008c40f014e140c0088196814f017c15580830c7216bc31b800702ba2f8c053847b02ed029e15585010b4d022604481a880db041c03640738396031c0ac842480cf15b4033842f077101562998470808f0bc450a404180aa072a011cbe317ce06ac011401f817a072a00ac01500b6007c0d581bd0219005600f8051003e011c00a81390077016c01d4015803e011c61b805b002a140c0478761159e218a00ac05b003e0654023839b0aee01cc282863f0c2618e43118503011e0a7c3c7872f0f1a1e4c14783230d4611d407884cb04e2195402080f518e6066c1fb83f5018a00542cf84c317de12f200fc05d0fc2007c0dc8112803f029c2818427003e1092053c0a701c20a6407140a7853206e4416409982f2072a043c53505d62d52003c0a712da001c04387d7027212a2043c2290fd501de1a281ca800f001c0c58778800f23ac3f580a7023a001c05b897301520ebc03b4007816e25cc00380e1035206ac05483af013101de456877501ee31f2003c96b015202dc4b980830c6e2d2c003897500ee021c3e684ff12dd01de0878467016e25cc00380bb015202dc4b983af000e25d4057835f04c201dc11480830c82185c31c85c100b620a44588779052231f44e4830107e22d9c0a480cb033a0b8a043c10f08ce02dc4b98007017501de043805b028e01dc05a41478f9e20c2043c05b010e1f5c05480b712e6020c31c85c1075e131c4568775052231f44e4814904620b8a043c0870f39047605b805f12e5043e28080a880ef02dc4b980a9075e01dc04c40b5816e02d44b940b789ea02a605b80a912e605c44b640a9816e25cc08e886d0ef2065408780a8823b016c41440b780b620a405b841d12ba047424b886c823b02dc20f8946816f13cc4ae80b7023a072c0c68365028d047602d882b0ee621ac1478c750b5a16dc08e88b4828f13c43bb414381ae09ea09ec375039504d61bd81ca8267) (ReplayFast.packedGroup 6 0x6f401d80010016009c052801c8017003c20780010842004c004803b0096035c00b800a8027002401d85771086004a007c009001e01c401185770029007600e8090804700240de808b001f007c00080330082003c01c8966802b002401d8005006a004e24685790416076c0518024801f00e4004803b00b6219c412800f09962592007c28f05f624dc0a281c706750026004819300250026000800900860194263805f098a003c036400980021084002801500121884017800116ba008c2b6802914ba29e456b814f028200da014c005005e147c000801500122d743108023003e049402b8aab03de050c014802d057200f2004c00b0012005e099805115b22ca4092840b00ad0026005801f002a00bc28f81ef040207ec0048051006215b45698a5d15962afc012801709ce2b6a018c00b077e15b4092803f162a29ac5538af1002e2a5c2738030807f05ac205802515422a5401484e7173e2b7c068401580b6282c10f8099000a007c02d8a0b043e00bc28f80010312029415c8095001a09fc2908014805f01040178001007d003e002800e808b260c1f489d10015003e000805b08a2003a01fc193130500ce0c9897a805f000402c806500fa131c262805f00862d64036401d81b2018a009c00109be25fa007c08d0486011c05440018066004c030805b003a00040e88041005e003c0048125092a2b440498ada801f15b402d8b4503c2079c00782450e110006017805b00c200740848041154a015c53c817502d6004c2b681fb040207bc0008a951542002405f8bab033601ac557401380b6018400e8012805f016c0208061003a000c084805714f2282c014c56d000207ec10081ef152a2a8409b800880070bfc01782fb000603e4037401d807e0074014802700ba018402d8a0b00f204a402780e9016a04bc0cf402980660074030805b008a02142428a0b133a00a410540458066007401d86ed00c20104022804904fd0076029801d0ada01840208b5d004a002c5cf8133164600ec026835680a701740198041011d00ce0308334803b018402e804100ce007419a80330016023c04b403380c201ec100833501aa2a5c0f3804100ce112c5ab807f0066020c1bf401d8082019c2b6844b00c2016c029862101ae02b4034804b05e200741bf8081044a003a04bc051163d00360068a1a812705d45d5403d95be002201ac03b036e00d2001c0030079023e001816880231364008408b80060bb2044c003080d021e00181c2810b2a7400840838006037a040c0030e9d01fe00183c880fb14b4008407b8a66004203bc50f002101ce27a801080e3000c471406f80062362036c00311a1019e001830c80cb000c47e406380060a3202fc0030f810166001890880ab144400840538022112c02a404d8802013400d85550ade0ed2024c0af00ee115a01fc50d0021002e02d803f144204ac6468aa90016026201fc0110006016c031805f1552012454b856d0aea028c0508a6d162e00fc277841f0216267408480e908962ba402982f10622088c5908131161d00fe031805f155201242ba8b170ada29b454b80b900722b54210840b164e00fc03281ef03f60024579819b04ea094413c833300b2033c0e6406580c6017c55480390842102c593813d165d018e00884f300ca016c0318aa9140615b40ad80ea80cb00440018a0300b6018c20f856d02b60372031c0e70216001425d80a1152d018620f801080bb1074008404380060372020c4ef002100ee2588010806b074c1594015802a04ac5114003807200d40018420807313cc008403788b611543b3403580220b64008853518d200dc0088035083e101201bc011006e102c01a81b9007212c41a880570da603dc18d4039802200d420f83da806f00442868011006a06e427a82d909e213bc01b8039064e0dc4242840d173e084c03f84468073004416c84f109ea00d40dc841f000a0a2c01c857516f207cc54b8119091a0fa402b805f023603dc020878108d22cca01cc01105b213d4002803916a2282c0088039063e085a01cc011006e13c416c84f5006a06e403d840d090a01fc109820a806f004416c82e0806b004429a8aec80632cac0288b30804300845178051146d008609a8127166d007e2788010802b2aac25d89e68023007c00a802101c200c4008818d006900b64b1845b08a5009e013812f02662882013c05d1449006600c8aa6802b004401d400d824e2c7a002c41b002a009c1a88485005a009c1a8841b03f613e40fc84fd000a011401b81e300720032013c41b004e06f4016cc370836007a001c0030042000c0164039824e2caa001c41f05b2016c01c8537000612c402b81090912095c04380e90085015e0308aac80070b64001844b065e0c8404b4019824e26da001c41f05b2016c01c8537062e04240308aad00062a9c5558c69079605bc09389b70b2208040fd81ef00022a8454a83830011000e20f805b02120b6401c8061155a0d5c224800300ae04d44db80670049000e20f801b06ae0b6402d841d16ba0064001807880c304f4553812f026626dc5ae8aa8807317dc02d80eb0bee016c20f803880bf049456a405d826a2cba02cc363039501461b981ca800f1114003404f867a01c2021c09302590016002898e807700140df4039800a036a01bc00500f900d60028790806300144c0402d81c2)) (q (ReplayFast.packedGroup 2 0x21a003c001052e002c004805b084201d400785cb01ce042410f81890b3626640038021008a115435c400f8012108403a8001052e002c021815f08a2001c1d680450d720fa422a802080170044004c001001201745bc811f024200ac05880890fc2007c0ed803b0419002649e81930115000600f80090026) (q (ReplayFast.packedGroup 1 0x1cc01c800116f2010400580090002016c002805d00c20a5c5b08b51023e006c08a801900060032002c00b001200040038005024206240138055059e) (ReplayFast.packedGroup 0 0xee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18287 : (runProg 6 (evenMask 217) (s18287,get4 s18287 0) p18287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h35 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s18287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5339 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1015 84),Z6813,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3716⟩,⟨⟨Z268,Z5508,Z268,Z268⟩,⟨(R u84 Z1209 84),(R Z7050 u111 111),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2584 u58 58),Z4275⟩,⟨⟨Z485,(R Z5643 u117 117),Z485,Z485⟩,⟨Z1569,(R Z7591 u28 28),Z1569,Z1569⟩,(R u123 (R u121 Z3060 121) 123),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5850 u56 56) u120 120),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,(R Z1844 u44 44),Z3456,(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5381,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,(R Z6843 u28 28),Z1050,Z1050⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3799⟩,⟨⟨(R u71 Z320 71),(R (R Z5547 u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7118 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2666,(R Z4402 u93 93)⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1641,(R Z7736 u28 28),Z1641,Z1641⟩,Z3231,Z4947⟩,⟨⟨(R u1 Z827 1),Z6720,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1931,Z3524,(R (R Z5205 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5426 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,Z6884,Z1119,Z1119⟩,(R u126 Z2380 126),Z3863⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z7210,Z1375,Z1375⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4542 u56 56) u120 120)⟩,⟨⟨(R Z649 u93 93),(R (R Z5750 u56 56) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1723,(R Z7846 u111 111),Z1723,Z1723⟩,Z3322,Z4983⟩,⟨⟨Z908,(R Z6745 u111 111),Z908,Z908⟩,(R u7 Z1986 7),Z3591,(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5461 u56 56) u120 120),Z141,Z141⟩,⟨(R u7 Z1149 7),Z6923,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2425,Z4086⟩,⟨⟨(R u1 Z396 1),(R Z5621 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7270,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2874 u117 117) u120 120),Z4642⟩,⟨⟨(R Z702 u80 80),(R (R Z5804 u56 56) u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u35 Z1767 35),Z3376,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u84 Z999 84),Z6767,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z2054 u56 56),Z3649,(R (R Z5300 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5347,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1019 84),Z6820,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u108 Z2175 108),Z3741⟩,⟨⟨Z289,(R Z5513 u93 93),Z289,Z289⟩,⟨(R u84 Z1220 84),Z7056,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2610 u113 113) u122 122),(R (R Z4302 u56 56) u120 120)⟩,⟨⟨(R Z489 u76 76),(R (R Z5651 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1588,(R Z7596 u28 28),Z1588,Z1588⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z4921⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R (R Z5860 u56 56) u120 120),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,Z1893,Z3471,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5394 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z6853 u111 111),Z1076,Z1076⟩,Z2295,Z3823⟩,⟨⟨(R u71 Z326 71),(R Z5558 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z7132 u28 28),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2680,(R Z4422 u100 100)⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R Z1655 u80 80),(R Z7746 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u123 Z3255 123),Z4953⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6729,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1954,Z3550,Z5216⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5431 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u118 118),Z6889,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u126 Z2388 126),Z3875⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u123 Z1386 123),Z7232,(R u123 Z1386 123),(R u123 Z1386 123)⟩,(R u62 (R u54 Z2792 54) 62),Z4566⟩,⟨⟨(R u16 Z653 16),Z5768,(R u16 Z653 16),(R u16 Z653 16)⟩,Z1734,Z3333,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z932,Z6750,Z932,Z932⟩,(R u7 Z1993 7),Z3608,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5480,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1165 71),(R Z6982 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u16 Z2463 16),(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R u65 Z418 65),Z5626,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R Z7357 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2946 57),Z4667⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5817,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,(R u35 (R Z1787 u3 3) 35),Z3384,Z5023⟩,⟨⟨(R u84 Z1003 84),Z6773,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R Z2077 u100 100) u120 120),Z3663,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5352 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z6827,Z1023,Z1023⟩,(R u35 Z2200 35),Z3756⟩,⟨⟨Z295,(R (R (R Z5518 u56 56) u93 93) u120 120),Z295,Z295⟩,⟨(R u57 Z1242 57),(R Z7065 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u35 Z2619 35),Z4343⟩,⟨⟨(R u12 Z496 12),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1603 u93 93),(R Z7650 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u108 Z3114 108),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,Z1902,Z3498,(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u54 Z1083 54),Z6861,(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R (R Z2319 u46 46) u61 61),Z3839⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,Z7143,Z1355,Z1355⟩,(R u84 Z2707 84),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨Z620,(R (R Z5722 u56 56) u120 120),Z620,Z620⟩,⟨Z1659,(R Z7762 u28 28),Z1659,Z1659⟩,(R u126 Z3294 126),Z4965⟩,⟨⟨Z884,Z6735,Z884,Z884⟩,Z1968,Z3566,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5438,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z6893,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2394 126),Z3886⟩,⟨⟨(R u71 Z363 71),(R (R Z5605 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1422 84),(R Z7248 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2840,Z4595⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5776 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1755,Z3351,(R Z4994 u100 100)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6754 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u71 Z2007 71),Z3619,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5495 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z7037,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2504 u80 80) u111 111),Z4230⟩,⟨⟨(R u12 Z443 12),Z5632,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u126 Z1546 126),(R Z7523 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u123 (R u121 Z3046 121) 123),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u35 (R Z1791 u3 3) 35),Z3390,Z5027⟩,⟨⟨(R u84 Z1007 84),Z6795,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2082 u100 100) u120 120),Z3690,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z6837,Z1038,Z1038⟩,(R u108 Z2269 108),Z3763⟩,⟨⟨(R u7 Z316 7),(R (R Z5531 u93 93) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,Z7096,Z1288,Z1288⟩,(R u123 Z2644 123),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R Z519 u3 3),(R (R (R Z5684 u56 56) u100 100) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u16 Z1614 16),(R Z7695 u28 28),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u126 Z3203 126),(R Z4940 u100 100)⟩,⟨⟨Z811,Z6714,Z811,Z811⟩,(R Z1923 u117 117),Z3505,Z5197⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5419 u93 93) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z6876,Z1108,Z1108⟩,(R (R Z2345 u111 111) u125 125),Z3859⟩,⟨⟨Z334,(R Z5576 u93 93),Z334,Z334⟩,⟨(R (R Z1365 u28 28) u59 59),Z7166,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,(R u54 Z2729 54),(R Z4490 u100 100)⟩,⟨⟨Z629,(R (R Z5740 u56 56) u120 120),Z629,Z629⟩,⟨(R u35 (R u1 Z1674 1) 35),Z7810,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,(R Z3315 u120 120),(R Z4972 u93 93)⟩,⟨⟨(R u84 Z901 84),Z6739,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1976 u118 118),Z3574,(R Z5234 u93 93)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5451 u56 56) u100 100) u120 120),Z87,Z87⟩,⟨(R u7 Z1143 7),Z6899,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2412,Z4059⟩,⟨⟨(R u71 Z370 71),(R (R Z5614 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1438 84),(R Z7255 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2850 u56 56),(R (R Z4610 u56 56) u120 120)⟩,⟨⟨Z695,(R Z5785 u117 117),Z695,Z695⟩,(R Z1760 u100 100),Z3359,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u84 Z952 84),Z6759,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2035,Z3642,Z5292⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5502,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),(R Z7043 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2560,Z4246⟩,⟨⟨(R u12 Z453 12),Z5637,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1557,Z7572,Z1557,Z1557⟩,(R u123 (R u121 Z3056 121) 123),Z4702⟩,⟨⟨(R u7 Z723 7),(R (R Z5840 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u35 Z1824 35),Z3443,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u84 Z1011 84),Z6804,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u57 Z2095 57),Z3708,Z5326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5342,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),(R Z6815 u111 111),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R (R Z2161 u46 46) u58 58),Z3733⟩,⟨⟨Z269,(R (R Z5509 u93 93) u100 100),Z269,Z269⟩,⟨Z1210,Z7051,Z1210,Z1210⟩,Z2602,Z4278⟩,⟨⟨Z486,Z5646,Z486,Z486⟩,⟨Z1574,(R Z7592 u28 28),Z1574,Z1574⟩,Z3071,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R (R Z5851 u56 56) u120 120),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,Z1871,Z3458,Z5041⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R (R Z6845 u28 28) u111 111),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3803⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7123,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2668,(R (R (R Z4410 u56 56) u93 93) u120 120)⟩,⟨⟨Z545,(R Z5696 u100 100),Z545,Z545⟩,⟨Z1643,(R Z7739 u28 28),Z1643,Z1643⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z4949 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z6721 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u54 Z1934 54),Z3545,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5427 u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u118 118),Z6885,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u126 Z2382 126),Z3864⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5586 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u123 Z1376 123),(R Z7217 u28 28),(R u123 Z1376 123),(R u123 Z1376 123)⟩,(R u62 (R u54 Z2781 54) 62),Z4546⟩,⟨⟨(R Z650 u93 93),(R (R Z5751 u56 56) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1724,Z7848,Z1724,Z1724⟩,Z3326,Z4984⟩,⟨⟨Z909,Z6746,Z909,Z909⟩,(R u7 Z1987 7),Z3593,Z5246⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5470 u56 56) u120 120),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1158 71),(R Z6949 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2426,Z4087⟩,⟨⟨(R u1 Z398 1),(R (R Z5622 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7284 u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2875 u117 117) u120 120),Z4654⟩,⟨⟨Z703,(R (R Z5808 u56 56) u120 120),Z703,Z703⟩,(R u35 Z1771 35),Z3378,Z5019⟩,⟨⟨(R u84 Z1000 84),(R Z6769 u28 28),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z2055 u56 56),Z3651,(R Z5303 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5349 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1020 84),Z6821,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u108 Z2177 108),Z3750⟩,⟨⟨Z292,(R Z5514 u93 93),Z292,Z292⟩,⟨(R u84 Z1225 84),Z7057,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R Z4303 u56 56) u120 120)⟩,⟨⟨(R Z490 u76 76),Z5652,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1589,Z7607,Z1589,Z1589⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4927⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R Z5861 u56 56) u120 120),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,Z1894,Z3472,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5400 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z6854,Z1077,Z1077⟩,Z2310,Z3830⟩,⟨⟨(R u71 Z327 71),(R Z5559 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z7134 u28 28) u111 111),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R (R Z2689 u20 20) u56 56),Z4431⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R Z1656 u80 80),(R Z7747 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z3261 u111 111) u125 125),Z4956⟩,⟨⟨Z864,Z6731,Z864,Z864⟩,Z1957,Z3551,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5433,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u118 118),Z6890,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u126 Z2390 126),Z3880⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5596 u100 100),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u123 Z1387 123),(R Z7238 u28 28),(R u123 Z1387 123),(R u123 Z1387 123)⟩,Z2836,(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u16 Z654 16),(R (R Z5771 u56 56) u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,Z1736,Z3337,Z4989⟩,⟨⟨Z935,Z6751,Z935,Z935⟩,(R u35 (R u7 Z1995 7) 35),Z3609,(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,Z5481,Z194,Z194⟩,⟨(R u71 Z1167 71),(R Z6993 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z5629 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R Z7491 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2947 57),Z4676⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5820 u56 56) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,(R u35 (R Z1788 u3 3) 35),Z3385,Z5024⟩,⟨⟨(R u84 Z1004 84),(R Z6776 u111 111),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z2078 u100 100),Z3666,(R (R Z5310 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1024,Z6831,Z1024,Z1024⟩,(R u35 Z2207 35),Z3757⟩,⟨⟨Z296,(R Z5519 u93 93),Z296,Z296⟩,⟨(R u57 Z1245 57),Z7066,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u35 Z2623 35),Z4350⟩,⟨⟨(R u12 Z499 12),(R (R Z5676 u100 100) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1604,Z7654,Z1604,Z1604⟩,(R u108 Z3116 108),Z4937⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,Z1908,Z3500,(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5415 u56 56) u120 120),Z35,Z35⟩,⟨Z1088,Z6862,Z1088,Z1088⟩,(R (R Z2320 u46 46) u61 61),Z3841⟩,⟨⟨(R u71 Z331 71),(R (R Z5568 u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z7158,Z1358,Z1358⟩,(R (R Z2713 u100 100) u120 120),(R Z4470 u100 100)⟩,⟨⟨Z621,(R (R Z5729 u56 56) u120 120),Z621,Z621⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z7766 u28 28) u111 111),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,(R u126 Z3302 126),(R Z4966 u93 93)⟩,⟨⟨(R Z887 u20 20),Z6736,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1971 u118 118),Z3569,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5439 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z6895,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2402,Z3955⟩,⟨⟨(R u71 Z364 71),Z5609,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1425 84),(R Z7249 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2842,Z4598⟩,⟨⟨Z683,Z5778,Z683,Z683⟩,Z1756,Z3352,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R Z943 u3 3),Z6755,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u71 Z2013 71),Z3620,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5496 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z7039,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2509 57),Z4234⟩,⟨⟨Z446,(R Z5634 u117 117),Z446,Z446⟩,⟨(R Z1547 u93 93),(R Z7526 u28 28),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u123 (R u121 Z3047 121) 123),(R Z4694 u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5835 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u35 Z1819 35),Z3425,Z5029⟩,⟨⟨(R u84 Z1008 84),Z6798,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2086 57),Z3691,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5377,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z6839 u28 28),Z1044,Z1044⟩,(R u108 Z2271 108),Z3776⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5534 u93 93),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1296,(R Z7097 u28 28),Z1296,Z1296⟩,Z2646,(R Z4383 u93 93)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7696 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z3209 126),Z4944⟩,⟨⟨(R u1 Z814 1),Z6715,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1924,Z3506,Z5198⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5421 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,Z6877,Z1110,Z1110⟩,(R (R Z2346 u105 105) u125 125),Z3860⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z7172,Z1372,Z1372⟩,Z2735,(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨Z632,(R (R Z5744 u56 56) u120 120),Z632,Z632⟩,⟨(R u35 (R u1 Z1675 1) 35),(R Z7815 u111 111),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,Z3318,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩,⟨⟨(R u84 Z902 84),Z6740,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1977,Z3575,Z5238⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5453 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),Z6900,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2413,(R Z4067 u93 93)⟩,⟨⟨(R Z386 u80 80),Z5615,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1443 u76 76),(R Z7256 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2868,(R (R Z4611 u56 56) u120 120)⟩,⟨⟨(R Z699 u80 80),(R (R Z5787 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,(R Z1761 u100 100),Z3372,Z5014⟩,⟨⟨Z969,(R Z6761 u111 111),Z969,Z969⟩,Z2041,Z3644,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z7044,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u54 Z2567 54),(R Z4267 u100 100)⟩,⟨⟨(R u12 Z456 12),(R Z5639 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1560,(R Z7578 u28 28),Z1560,Z1560⟩,(R u123 (R u121 Z3057 121) 123),(R (R (R Z4710 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z742 71),(R (R Z5844 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u35 Z1825 35),Z3446,Z5034⟩,⟨⟨(R u84 Z1012 84),Z6807,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u57 Z2097 57),Z3710,(R Z5327 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5344,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1017 84),Z6816,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3735⟩,⟨⟨Z270,(R Z5511 u93 93),Z270,Z270⟩,⟨(R u84 Z1213 84),Z7054,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),Z4279⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1579,(R (R Z7594 u28 28) u111 111),Z1579,Z1579⟩,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R Z4726 u56 56) u120 120)⟩,⟨⟨(R u16 Z762 16),(R (R Z5854 u56 56) u120 120),(R u16 Z762 16),(R u16 Z762 16)⟩,Z1873,Z3469,Z5042⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5387 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6846 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3818⟩,⟨⟨(R u71 Z322 71),(R Z5550 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1326,(R Z7128 u28 28),Z1326,Z1326⟩,Z2669,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1650,(R Z7740 u28 28),Z1650,Z1650⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4950⟩,⟨⟨(R u65 Z843 65),Z6723,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1937,Z3546,Z5209⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1125 u118 118),Z6887,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u126 Z2384 126),Z3866⟩,⟨⟨(R u7 Z340 7),(R Z5590 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u123 Z1377 123),Z7219,(R u123 Z1377 123),(R u123 Z1377 123)⟩,(R u62 (R u54 Z2789 54) 62),Z4555⟩,⟨⟨(R Z651 u93 93),Z5761,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1726,Z3327,Z4985⟩,⟨⟨Z915,Z6747,Z915,Z915⟩,(R u35 (R u7 Z1990 7) 35),Z3595,(R Z5249 u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5472,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1161 71),(R Z6961 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2427,Z4091⟩,⟨⟨(R u1 Z404 1),Z5624,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1473 u61 61),(R Z7290 u111 111),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2876 u120 120),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5811 u56 56) u117 117) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u35 Z1773 35),Z3380,Z5020⟩,⟨⟨(R u84 Z1001 84),Z6770,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2058,Z3656,(R (R Z5304 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5350,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1021 84),Z6823,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R (R Z2187 u105 105) u122 122),Z3752⟩,⟨⟨Z293,(R Z5515 u93 93),Z293,Z293⟩,⟨(R Z1232 u120 120),(R Z7058 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2612 u118 118) u122 122),(R Z4322 u100 100)⟩,⟨⟨Z491,(R (R (R Z5660 u56 56) u100 100) u120 120),Z491,Z491⟩,⟨(R Z1601 u93 93),(R Z7633 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u123 (R u108 Z3105 108) 123),Z4931⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,Z1897,Z3489,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5405 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z6858,Z1079,Z1079⟩,(R (R Z2316 u46 46) u61 61),Z3833⟩,⟨⟨(R u71 Z328 71),(R Z5560 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z7135 u28 28),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R Z2690 u20 20),Z4450⟩,⟨⟨Z599,Z5711,Z599,Z599⟩,⟨(R Z1657 u80 80),(R (R Z7760 u28 28) u111 111),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u126 Z3291 126),Z4959⟩,⟨⟨Z873,Z6732,Z873,Z873⟩,Z1961,Z3563,(R (R Z5219 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5434,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z6891 u28 28),Z1129,Z1129⟩,(R u126 Z2391 126),Z3881⟩,⟨⟨(R u7 Z344 7),(R Z5597 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1388 u89 89),Z7240,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2838,Z4587⟩,⟨⟨Z657,Z5774,Z657,Z657⟩,Z1743,Z3339,Z4990⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6752,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u35 (R u7 Z1996 7) 35),Z3610,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5485 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6996 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 Z2491 108),Z4214⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5630,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u126 Z1544 126),(R Z7502 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z4682 u56 56) u120 120)⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5825 u56 56) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,(R u35 (R Z1789 u3 3) 35),Z3386,(R Z5025 u117 117)⟩,⟨⟨(R u84 Z1005 84),Z6777,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R (R Z2079 u100 100) u120 120),Z3670,(R (R Z5311 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5369 u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1025,Z6834,Z1025,Z1025⟩,(R (R Z2212 u44 44) u59 59),Z3760⟩,⟨⟨Z297,(R (R Z5521 u93 93) u100 100),Z297,Z297⟩,⟨(R u57 Z1248 57),(R Z7085 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u35 Z2632 35),(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1605 u93 93),(R Z7689 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u108 Z3117 108),(R Z4938 u93 93)⟩,⟨⟨(R u16 Z778 16),(R (R Z5872 u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,Z1919,Z3501,Z5195⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5416 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z6871 u111 111),Z1103,Z1103⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3854⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z7164 u111 111),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R u54 Z2722 54),(R Z4478 u100 100)⟩,⟨⟨Z623,Z5732,Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z7768 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z3303 126),(R Z4969 u93 93)⟩,⟨⟨(R Z888 u20 20),Z6737,(R Z888 u20 20),(R Z888 u20 20)⟩,(R Z1974 u118 118),Z3570,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5440 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z6896,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2404,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u71 Z366 71),Z5610,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1431 84),(R Z7252 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2843,Z4600⟩,⟨⟨Z684,(R (R Z5780 u56 56) u120 120),Z684,Z684⟩,Z1758,Z3353,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨(R u84 Z945 84),Z6756,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2019 71),Z3633,(R (R Z5282 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5498,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z7040,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2518 57),(R (R Z4242 u56 56) u120 120)⟩,⟨⟨Z450,(R (R Z5635 u56 56) u120 120),Z450,Z450⟩,⟨Z1553,Z7541,Z1553,Z1553⟩,(R u123 (R u121 Z3048 121) 123),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),(R (R Z5836 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u35 Z1821 35),Z3427,Z5030⟩,⟨⟨(R u84 Z1009 84),Z6801,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u57 Z2089 57),Z3696,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5379 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z6840 u28 28),Z1046,Z1046⟩,(R u108 Z2274 108),Z3789⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7102,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u123 Z2657 123),(R Z4387 u93 93)⟩,⟨⟨(R Z541 u76 76),(R Z5691 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1633,Z7707,Z1633,Z1633⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4945⟩,⟨⟨(R u1 Z817 1),Z6717,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1925,Z3519,Z5200⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5422 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,(R Z6881 u111 111),Z1113,Z1113⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3861⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5580 u93 93),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1373,Z7180,Z1373,Z1373⟩,(R Z2745 u61 61),Z4514⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1692 65),Z7817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3319,(R Z4977 u93 93)⟩,⟨⟨(R u84 Z903 84),Z6742,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1981 7),Z3579,Z5241⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6907 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2418,Z4082⟩,⟨⟨Z387,Z5616,Z387,Z387⟩,⟨Z1461,Z7267,Z1461,Z1461⟩,(R (R Z2872 u117 117) u120 120),Z4619⟩,⟨⟨(R Z700 u80 80),(R (R Z5793 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,(R Z1762 u100 100),Z3373,Z5015⟩,⟨⟨(R u84 Z997 84),Z6762,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2048,Z3645,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5506 u56 56) u120 120),Z247,Z247⟩,⟨(R Z1206 u56 56),Z7045,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2570,Z4271⟩,⟨⟨Z459,(R (R Z5640 u56 56) u120 120),Z459,Z459⟩,⟨Z1566,(R Z7588 u28 28),Z1566,Z1566⟩,(R u123 (R u121 Z3058 121) 123),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z745 71),Z5846,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u35 Z1828 35),Z3447,Z5036⟩,⟨⟨(R u84 Z1013 84),(R Z6808 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2136,Z3713,(R Z5333 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5345,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1018 84),Z6818,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u108 Z2173 108),Z3737⟩,⟨⟨Z287,(R Z5512 u93 93),Z287,Z287⟩,⟨(R u84 Z1219 84),Z7055,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),Z4283⟩,⟨⟨(R Z488 u76 76),(R (R Z5650 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1585,(R Z7595 u28 28),Z1585,Z1585⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z4727 u56 56) u120 120)⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,Z1879,Z3470,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5391,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6847 u28 28),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3821⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1328,(R Z7129 u28 28),Z1328,Z1328⟩,Z2674,(R Z4414 u93 93)⟩,⟨⟨(R u12 Z548 12),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1653 u80 80),(R Z7743 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4951⟩,⟨⟨(R u65 Z849 65),(R Z6728 u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1951,Z3547,Z5211⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5429 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u118 118),Z6888,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u126 Z2386 126),Z3868⟩,⟨⟨(R u7 Z341 7),(R Z5591 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z7222,Z1384,Z1384⟩,(R u62 (R u54 Z2790 54) 62),Z4559⟩,⟨⟨Z652,(R (R Z5765 u56 56) u120 120),Z652,Z652⟩,Z1729,Z3328,(R Z4987 u117 117)⟩,⟨⟨Z917,Z6748,Z917,Z917⟩,(R u7 Z1992 7),Z3596,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5478 u56 56) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1163 71),(R Z6972 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2454,Z4095⟩,⟨⟨(R u65 Z415 65),Z5625,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1539 126),(R Z7322 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2877 u117 117),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z705,(R (R Z5815 u56 56) u120 120),Z705,Z705⟩,(R u35 Z1779 35),Z3382,Z5022⟩,⟨⟨(R u84 Z1002 84),Z6771,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2071,Z3661,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1022 84),(R Z6826 u111 111),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2189,Z3754⟩,⟨⟨Z294,(R Z5516 u93 93),Z294,Z294⟩,⟨(R u57 Z1239 57),Z7059,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2613,Z4331⟩,⟨⟨(R Z492 u76 76),(R Z5661 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1602 u93 93),(R Z7647 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u123 (R u108 Z3107 108) 123),(R Z4933 u117 117)⟩,⟨⟨(R u16 Z774 16),(R (R Z5866 u56 56) u120 120),(R u16 Z774 16),(R u16 Z774 16)⟩,Z1899,Z3491,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5409 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z6860 u111 111),Z1082,Z1082⟩,(R (R Z2318 u46 46) u61 61),Z3835⟩,⟨⟨(R u71 Z329 71),(R (R Z5562 u93 93) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z7136 u28 28),Z1341,Z1341⟩,(R u84 Z2696 84),(R (R Z4458 u56 56) u120 120)⟩,⟨⟨Z609,(R (R Z5714 u56 56) u120 120),Z609,Z609⟩,⟨(R Z1658 u80 80),(R Z7761 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u126 Z3293 126),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨Z882,Z6734,Z882,Z882⟩,Z1963,Z3564,Z5221⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z6892,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2393 126),Z3883⟩,⟨⟨(R u71 Z361 71),Z5601,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1421,Z7243,Z1421,Z1421⟩,Z2839,Z4591⟩,⟨⟨(R u16 Z663 16),(R Z5775 u117 117),(R u16 Z663 16),(R u16 Z663 16)⟩,Z1746,Z3341,(R Z4993 u100 100)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6753,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u7 Z1997 7),Z3613,Z5271⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5491 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6999 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2497 108),Z4218⟩,⟨⟨Z440,Z5631,Z440,Z440⟩,⟨(R u126 Z1545 126),(R Z7512 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u123 (R u121 Z3045 121) 123),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5829 u56 56) u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,(R u35 (R Z1790 u3 3) 35),Z3388,(R (R Z5026 u56 56) u120 120)⟩,⟨⟨(R u84 Z1006 84),Z6794,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R (R Z2081 u100 100) u120 120),Z3689,(R Z5313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5370 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z6836 u111 111),Z1032,Z1032⟩,(R u123 (R u108 Z2225 108) 123),Z3762⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1250 57),Z7090,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2635 u59 59),Z4362⟩,⟨⟨(R u12 Z503 12),(R Z5680 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1606,(R Z7692 u28 28),Z1606,Z1606⟩,(R u126 Z3202 126),Z4939⟩,⟨⟨(R u16 Z782 16),Z6713,(R u16 Z782 16),(R u16 Z782 16)⟩,(R Z1920 u117 117),Z3503,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5418 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z6875 u111 111),Z1105,Z1105⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3858⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1364 u28 28) u59 59),Z7165,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,(R u54 Z2725 54),(R Z4486 u100 100)⟩,⟨⟨Z625,(R Z5734 u117 117),Z625,Z625⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z7809 u111 111),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,(R u126 Z3306 126),(R Z4971 u93 93)⟩,⟨⟨(R u84 Z894 84),(R Z6738 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1975 u118 118),Z3572,(R (R (R Z5232 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5441,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z6898 u111 111),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2407,Z4058⟩,⟨⟨(R u71 Z367 71),Z5611,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1435 84),(R (R Z7254 u28 28) u111 111),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2848 u56 56),Z4602⟩,⟨⟨Z686,(R (R (R Z5783 u56 56) u117 117) u120 120),Z686,Z686⟩,(R Z1759 u100 100),Z3357,(R Z5008 u117 117)⟩,⟨⟨(R u84 Z948 84),Z6758,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2030,Z3641,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5500 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z7042,Z1182,Z1182⟩,(R u57 Z2524 57),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u12 Z452 12),Z5636,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1554,(R Z7568 u28 28),Z1554,Z1554⟩,(R u123 (R u121 Z3055 121) 123),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z5839 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u35 Z1822 35),Z3441,Z5031⟩,⟨⟨(R u84 Z1010 84),(R Z6803 u111 111),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u57 Z2091 57),Z3707,(R (R Z5324 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z6842 u28 28),Z1049,Z1049⟩,(R u108 Z2280 108),Z3795⟩,⟨⟨(R u71 Z319 71),(R Z5543 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7107,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2662 u99 99) u113 113),(R Z4391 u93 93)⟩,⟨⟨(R Z543 u76 76),(R Z5693 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1634,(R Z7733 u28 28),Z1634,Z1634⟩,Z3211,Z4946⟩,⟨⟨(R u1 Z823 1),Z6719,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1928,Z3521,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5425 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,Z6883,Z1116,Z1116⟩,(R u126 Z2377 126),Z3862⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u123 Z1374 123),(R Z7205 u28 28),(R u123 Z1374 123),(R u123 Z1374 123)⟩,(R u62 (R u54 Z2777 54) 62),Z4530⟩,⟨⟨Z647,(R Z5748 u117 117),Z647,Z647⟩,⟨Z1712,Z7835,Z1712,Z1712⟩,Z3321,Z4981⟩,⟨⟨(R u84 Z905 84),Z6743,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u35 (R u7 Z1984 7) 35),Z3589,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5460 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z6909,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2423,Z4083⟩,⟨⟨(R u1 Z392 1),Z5620,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7269 u111 111),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2873 u117 117) u120 120),Z4623⟩,⟨⟨(R Z701 u80 80),(R (R Z5799 u56 56) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,(R Z1764 u100 100),Z3375,Z5016⟩,⟨⟨(R u84 Z998 84),Z6763,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2052,Z3647,Z5298⟩⟩,⟨⟨⟨Z267,(R (R Z5507 u56 56) u120 120),Z267,Z267⟩,⟨(R (R Z1207 u20 20) u56 56),Z7048,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2576,Z4274⟩,⟨⟨Z484,Z5642,Z484,Z484⟩,⟨Z1568,(R Z7589 u28 28),Z1568,Z1568⟩,(R u123 (R u121 Z3059 121) 123),(R Z4714 u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1831,Z3454,(R Z5038 u117 117)⟩,⟨⟨(R u84 Z1014 84),Z6810,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3715,(R (R (R Z5337 u56 56) u93 93) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18287 ok18287)
