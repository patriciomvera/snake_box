import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s15602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371972920119112007752) (lf 57349) (lf 57349)) (lf 135802505339063) (lf 1144045712428351662) (lf 83569997578264)) (node (node (lf 1155085) (lf 1144050653250650208) (lf 1155085) (lf 1155085)) (lf 109964384813188) (lf 3195149) (lf 1026926274868150312)) (node (node (lf 10268876937) (lf 7453277323980437848090) (lf 10268876937) (lf 10268876937)) (lf 14966972615) (lf 3211591) (lf 136350985551948)) (node (node (lf 1333088032240467976) (lf 936859785516154954) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7181475939) (lf 3391869) (lf 1144014369366818870))) (node (node (node (lf 1335435) (lf 7114326092) (lf 1335435) (lf 1335435)) (lf 21072691242) (lf 2023543) (lf 900803494800850968)) (node (node (lf 1433745) (lf 828753600028393480) (lf 1433745) (lf 1433745)) (lf 48933703852103) (lf 3244315) (lf 139646433067048)) (node (node (lf 14966579355) (lf 7305658340891777351716) (lf 14966579355) (lf 14966579355)) (lf 5704933395) (lf 3473749) (lf 1035953270164340836)) (node (node (lf 3288719403) (lf 1071964470836396100) (lf 3288719403) (lf 3288719403)) (lf 1603340847750348836) (lf 9328869416) (lf 1035933474257272896))) (node (node (node (lf 10000343173) (lf 136347495694420) (lf 10000343173) (lf 10000343173)) (lf 9371810785588483047582) (lf 206716307161176) (lf 1026904284635807768)) (node (node (lf 5436088337) (lf 855758701897170952) (lf 5436088337) (lf 5436088337)) (lf 936859236700815496) (lf 3195179) (lf 139646433230888)) (node (node (lf 11476983971) (lf 828755801064947750) (lf 11476983971) (lf 11476983971)) (lf 135254830104774) (lf 3375461) (lf 900819987072614454)) (node (lf 16040452267) (lf 16577781959) (lf 1116998270033264704) (lf 1035933474525855808))) (node (node (node (lf 84122371432581) (lf 125351439925338) (lf 84122371432581) (lf 84122371432581)) (lf 13624713411) (lf 140204243140798) (lf 11543511080)) (node (node (lf 5704458261) (lf 765693306419363860) (lf 5704458261) (lf 5704458261)) (lf 5436465223) (lf 3359035) (lf 1026926279700283456)) (node (node (lf 125355869642884) (lf 882796792335859750) (lf 125355869642884) (lf 125355869642884)) (lf 1826911) (lf 3482023) (lf 1116992771199762486)) (node (lf 12282388643) (lf 13355929156955920744490) (lf 125353654517850) (lf 109958277005384)))) (node (node (node (node (lf 286727) (lf 9372062992111659581512) (lf 286727) (lf 286727)) (lf 12282388647) (lf 1712305) (lf 94568201224216)) (node (node (lf 1207006482650996740) (lf 1117018059967381604) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 125357748953220) (lf 3211535) (lf 109956263641128)) (node (node (lf 10404368998033136959498) (lf 101166075904032) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1712209) (lf 3342663) (lf 126455380754516)) (node (node (lf 95669055742090) (lf 130854232637528) (lf 95669055742090) (lf 95669055742090)) (lf 6913024067) (lf 3506557) (lf 8412616123096857378880))) (node (node (node (lf 1597603) (lf 1117018059967332428) (lf 1597603) (lf 1597603)) (lf 4362592311) (lf 8523800679) (lf 9371846792941266337816)) (node (node (lf 1695903) (lf 7674593206973476683784) (lf 1695903) (lf 1695903)) (lf 44535120437257) (lf 3244321) (lf 126450682986536)) (node (node (lf 53330676293657) (lf 7305703376888051138596) (lf 53330676293657) (lf 53330676293657)) (lf 46734814781461) (lf 3391835) (lf 1117019162968784998)) (node (lf 3154468903) (lf 125909249589412) (lf 139646432772107) (lf 105559559454784))) (node (node (node (lf 13221601413) (lf 1117018059967332436) (lf 13221601413) (lf 13221601413)) (lf 175926223028272) (lf 16712122552) (lf 1116976278525444120)) (node (node (lf 14026940557) (lf 8781532959386884407304) (lf 14026940557) (lf 14026940557)) (lf 13826089098) (lf 3244337) (lf 126450951569448)) (node (node (lf 15235113123) (lf 792724799788285990) (lf 15235113123) (lf 15235113123)) (lf 66526426865737) (lf 3506533) (lf 9150485880549023481910)) (node (lf 1450033) (lf 15504023753) (lf 109957605818375) (lf 109956800544840))) (node (node (node (lf 109960827576452) (lf 1144040757645852762) (lf 109960827576452) (lf 109960827576452)) (lf 14161600707) (lf 3293443) (lf 136350985551912)) (node (node (lf 83572884127876) (lf 855765298966937620) (lf 83572884127876) (lf 83572884127876)) (lf 6375989323) (lf 3522875) (lf 109962706124872)) (node (node (lf 88859811084653856798556166) (lf 101166478983210) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17114587343) (lf 3473779) (lf 1026920777310273590)) (node (lf 2523156) (lf 7315693645) (lf 136348770959456) (lf 1035937872303833160)))) (node (node (node (node (lf 548883) (lf 136347495596108) (lf 548883) (lf 548883)) (lf 136901614297241) (lf 811091) (lf 94568201404440)) (node (node (lf 139275) (lf 1144040757645885542) (lf 139275) (lf 139275)) (lf 12027736546106405347334) (lf 3326223) (lf 109958276907048)) (node (node (lf 1220749) (lf 1071946878649925664) (lf 1220749) (lf 1220749)) (lf 12396644407632502292496) (lf 3490125) (lf 125355869110362)) (node (node (lf 95119232770189) (lf 7674737351848366751806) (lf 95119232770189) (lf 95119232770189)) (lf 15504007363) (lf 3408255) (lf 105559156686912))) (node (node (node (lf 2483101701) (lf 139646433312844) (lf 2483101701) (lf 2483101701)) (lf 140200686117047) (lf 2040055) (lf 83569997873176)) (node (node (lf 1140957193) (lf 7305703361494888349704) (lf 1140957193) (lf 1140957193)) (lf 12101460469257547055112) (lf 3227941) (lf 6443188264)) (node (node (lf 87046201075363972919787536) (lf 999900283352629284) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1531272257522401300) (lf 3162463) (lf 1144050656337707128)) (node (lf 7449468967) (lf 61029808136231) (lf 11543863402) (lf 1116998268757950528))) (node (node (node (lf 73735) (lf 1144040757645852756) (lf 73735) (lf 73735)) (lf 12953567408) (lf 1720444884563640414) (lf 9371972893730832941080)) (node (node (lf 936845489248239752) (lf 936823495189987336) (lf 936845489248239752) (lf 936845489248239752)) (lf 59928820162635) (lf 3473717) (lf 1144050653250650152)) (node (node (lf 6778298373) (lf 909828290939273254) (lf 6778298373) (lf 6778298373)) (lf 53332287234073) (lf 3539303) (lf 1026920777310109750)) (node (lf 106114751783085) (lf 1876169) (lf 6040420363) (lf 1035937872303718472))) (node (node (node (lf 106507) (lf 125351439925344) (lf 106507) (lf 106507)) (lf 1613893) (lf 3514795) (lf 1026920777309929512)) (node (node (lf 1499289) (lf 828753601236353050) (lf 1499289) (lf 1499289)) (lf 7449862223) (lf 3440961) (lf 1026930677746794568)) (node (node (lf 126456052375714) (lf 104465953390654) (lf 126456052375714) (lf 126456052375714)) (lf 53332690018337) (lf 3408249) (lf 1144014369366736950)) (node (lf 1499191) (lf 69826438324271) (lf 136348770959466) (lf 1026930672914923592)))) (node (node (node (node (lf 1204357) (lf 7114276940) (lf 1204357) (lf 1204357)) (lf 136351858475160) (lf 1859795) (lf 864774697781821464)) (node (node (lf 647179) (lf 828752500516749320) (lf 647179) (lf 647179)) (lf 1646665) (lf 3277077) (lf 6040420392)) (node (node (lf 6375612447) (lf 12348751904) (lf 6375612447) (lf 6375612447)) (lf 114912791167120) (lf 3260753) (lf 125355869110368)) (node (node (lf 96768634470540) (lf 891820484265033796) (lf 96768634470540) (lf 96768634470540)) (lf 1603340847750594628) (lf 3539327) (lf 1116998268757835840))) (node (node (node (lf 4630618117) (lf 139646433181780) (lf 4630618117) (lf 4630618117)) (lf 140200551833759) (lf 17114783927) (lf 1026904284635758616)) (node (node (lf 2214731785) (lf 936849886690279432) (lf 2214731785) (lf 2214731785)) (lf 13490512009) (lf 3326247) (lf 125351037239336)) (node (node (lf 11208532131) (lf 7674755351953225105444) (lf 11208532131) (lf 11208532131)) (lf 16577716423) (lf 3408225) (lf 8486367065097252634678)) (node (lf 12819243183) (lf 15504007367) (lf 900825487919087680) (lf 1144019866924875840))) (node (node (node (lf 40134926082057) (lf 126450683084890) (lf 40134926082057) (lf 40134926082057)) (lf 4765294659) (lf 140204310388927) (lf 105564659515432)) (node (node (lf 1466515) (lf 7453178237092054122508) (lf 1466515) (lf 1466515)) (lf 44535388872717) (lf 3408183) (lf 100067101720630)) (node (node (lf 94569074278532) (lf 1071957877524906022) (lf 94569074278532) (lf 94569074278532)) (lf 1558297154224275530) (lf 3457387) (lf 100062001266742)) (node (lf 12953460909) (lf 59930565173291) (lf 125351037141003) (lf 109957203263560))) (node (node (node (lf 1155211) (lf 1117019159478976608) (lf 1155211) (lf 1155211)) (lf 55531042086981) (lf 3211529) (lf 105558217064488)) (node (node (lf 18143619751945) (lf 7305676349792728727578) (lf 18143619751945) (lf 18143619751945)) (lf 16040730831) (lf 3227973) (lf 11543461964)) (node (node (lf 22542605918217) (lf 909835988728627270) (lf 22542605918217) (lf 22542605918217)) (lf 1585320401457315872) (lf 3539321) (lf 9371972910223507357750)) (node (lf 170432221601830) (lf 17114718439) (lf 83568521183256) (lf 1144024264971386952))))) (node (node (node (node (node (lf 90117) (lf 1035937872572366920) (lf 90117) (lf 90117)) (lf 12416639143) (lf 1958097) (lf 1116976278524985368)) (node (node (lf 1206973497100812292) (lf 1035953265735155812) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1026930679425286276) (lf 3244301) (lf 1035933474257109032)) (node (node (lf 12416393353) (lf 101165405241370) (lf 12416393353) (lf 12416393353)) (lf 16040714439) (lf 3227975) (lf 139649520484428)) (node (node (lf 1333091880732491784) (lf 111063023157322) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 6778806339) (lf 3416479) (lf 9372062982216054931510))) (node (node (node (lf 1597579) (lf 136347495694412) (lf 1597579) (lf 1597579)) (lf 21072691226) (lf 8523817079) (lf 8486403077401597247512)) (node (node (lf 1695889) (lf 7010510420318724866056) (lf 1695889) (lf 1695889)) (lf 44535120453641) (lf 3277083) (lf 6040485928)) (node (node (lf 1564831) (lf 747687704002871332) (lf 1564831) (lf 1564831)) (lf 1728707) (lf 3490133) (lf 125355869159524)) (node (node (lf 3288719399) (lf 936857580050448454) (lf 3288719399) (lf 3288719399)) (lf 15369789637) (lf 125351036780551) (lf 105560230494272))) (node (node (node (lf 11074084997) (lf 139646433230932) (lf 11074084997) (lf 11074084997)) (lf 1144019320927797406) (lf 25233924214) (lf 83569997987864)) (node (node (lf 5436219409) (lf 7305793433487435923464) (lf 5436219409) (lf 5436219409)) (lf 58829979623499) (lf 3326251) (lf 1035953265466703912)) (node (node (lf 12013854883) (lf 765703202024013862) (lf 12013854883) (lf 12013854883)) (lf 53332287332425) (lf 3391845) (lf 900819987475267638)) (node (lf 12819226791) (lf 15503777959) (lf 109960491532360) (lf 9150620994035402981440))) (node (node (node (lf 110511187435657) (lf 1117018059967332442) (lf 110511187435657) (lf 110511187435657)) (lf 14161584323) (lf 140203706269886) (lf 125355869110312)) (node (node (lf 5704425477) (lf 936849887495585812) (lf 5704425477) (lf 5704425477)) (lf 6376005711) (lf 3391803) (lf 1035933478955040832)) (node (node (lf 1368103) (lf 891803991590617126) (lf 1368103) (lf 1368103)) (lf 69825498701915) (lf 3359091) (lf 1026920777310224438)) (node (lf 12282388627) (lf 13355938164155175485482) (lf 9329000538) (lf 1117002666804412488)))) (node (node (node (node (lf 286731) (lf 6443139148) (lf 286731) (lf 286731)) (lf 9076653869361651925158) (lf 15973613744) (lf 94568201273368)) (node (node (lf 11611021453) (lf 1144039658134257764) (lf 11611021453) (lf 11611021453)) (lf 1630279) (lf 3244303) (lf 109956800512040)) (node (node (lf 86871821664394) (lf 855774093314916384) (lf 86871821664394) (lf 86871821664394)) (lf 53331750395977) (lf 3490121) (lf 11543593044)) (node (node (lf 94569476931722) (lf 7305793463174249873470) (lf 94569476931722) (lf 94569476931722)) (lf 6913024035) (lf 3539325) (lf 900825485704495168))) (node (node (node (lf 873787397950750852) (lf 1144039658134208588) (lf 873787397950750852) (lf 873787397950750852)) (lf 8523358271) (lf 8523800631) (lf 83568924131352)) (node (node (lf 1695919) (lf 747672310840082440) (lf 1695919) (lf 1695919)) (lf 48933166948361) (lf 3277089) (lf 7114227752)) (node (node (lf 10625612834976808763408) (lf 792723700276658212) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 48933972254741) (lf 3440987) (lf 1144040760733057126)) (node (lf 4228243499) (lf 1892455) (lf 11543863372) (lf 1026926274868363328))) (node (node (node (lf 11074183301) (lf 1144039658134208596) (lf 11074183301) (lf 11074183301)) (lf 175926223028256) (lf 3113068) (lf 8486529178191163850776)) (node (node (lf 11879456905) (lf 7674737322161552801800) (lf 11879456905) (lf 11879456905)) (lf 13624688778) (lf 3375413) (lf 1117019159478976552)) (node (node (lf 1351717) (lf 855785095410728998) (lf 1351717) (lf 1351717)) (lf 48933972287513) (lf 3539301) (lf 100061195894838)) (node (lf 35737416622121) (lf 2040039) (lf 109960491696200) (lf 109957203198024))) (node (node (node (lf 109961364447364) (lf 136347495776346) (lf 109961364447364) (lf 109961364447364)) (lf 15235342531) (lf 3318163) (lf 139649520484392)) (node (node (lf 12282175635) (lf 7453223280784909303834) (lf 12282175635) (lf 12282175635)) (lf 7449731147) (lf 3350935) (lf 109962706190408)) (node (node (lf 88859811120685952352403462) (lf 101166881636400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17114587295) (lf 3506547) (lf 1035927976699232310)) (node (lf 20669825044) (lf 1957999) (lf 125351439925259) (lf 109958277054536)))) (node (node (node (node (lf 548899) (lf 139646433132620) (lf 548899) (lf 548899)) (lf 136902151184537) (lf 203417570787410) (lf 9150404799263056248856)) (node (node (lf 139271) (lf 1144050653250650218) (lf 139271) (lf 139271)) (lf 12027736546106338197510) (lf 3178773) (lf 1117002666804314152)) (node (node (lf 10335977612) (lf 101166210138144) (lf 10335977612) (lf 10335977612)) (lf 12396644407632502259728) (lf 3178833) (lf 126455380754522)) (node (node (lf 97318390243469) (lf 891817185730150462) (lf 97318390243469) (lf 97318390243469)) (lf 15504007331) (lf 3441023) (lf 1026926274868248640))) (node (node (node (lf 4630585349) (lf 1144050653250650188) (lf 4630585349) (lf 4630585349)) (lf 140200686117039) (lf 16712130743) (lf 1116976278525280280)) (node (node (lf 2214731789) (lf 792708307113869320) (lf 2214731789) (lf 2214731789)) (lf 13490512069) (lf 3309861) (lf 125351037190184)) (node (node (lf 2617548835) (lf 855774095059959844) (lf 2617548835) (lf 2617548835)) (lf 14967005383) (lf 3277151) (lf 864791189114060854)) (node (lf 7449600047) (lf 13208400242012121219142) (lf 136350985707640) (lf 1026926274868412480))) (node (node (node (lf 319495) (lf 136347495776340) (lf 319495) (lf 319495)) (lf 106115624272048) (lf 1720444884563640382) (lf 1116976278525526040)) (node (node (lf 1812111379) (lf 999873890375893000) (lf 1812111379) (lf 1812111379)) (lf 44535388921869) (lf 3506485) (lf 100067101474870)) (node (node (lf 10773348921001831055364) (lf 936849888703545382) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 66526963769369) (lf 3359083) (lf 1035927976699068470)) (node (lf 11879702701) (lf 2040009) (lf 126450682920971) (lf 109958276939848))) (node (node (node (lf 221195) (lf 1117018059967332448) (lf 221195) (lf 221195)) (lf 46734412161093) (lf 3547567) (lf 1035927976698888232)) (node (node (lf 1499283) (lf 7453232287984164061210) (lf 1499283) (lf 1499283)) (lf 14027448523) (lf 3522881) (lf 109962706370632)) (node (node (lf 126456052433063) (lf 891820490707484740) (lf 126456052433063) (lf 126456052433063)) (lf 53332689952801) (lf 3424633) (lf 8486529194683838267446)) (node (lf 170428463505446) (lf 69826438291535) (lf 94568200863768) (lf 1035937872303882312)))) (node (node (node (node (lf 1335429) (lf 136347495645260) (lf 1335429) (lf 1335429)) (lf 1116998273120780440) (lf 1859763) (lf 8412580072309605793816)) (node (node (lf 81605370723245044590002182) (lf 7010501413119470108680) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 44535120453701) (lf 3408153) (lf 125351037075496)) (node (node (lf 4228112411) (lf 104459510726688) (lf 4228112411) (lf 4228112411)) (lf 1728595) (lf 3293521) (lf 126455380754528)) (node (node (lf 95119165653132) (lf 8781541999571487998020) (lf 95119165653132) (lf 95119165653132)) (lf 1603340847750594596) (lf 1116976279800709144) (lf 105559156752448))) (node (node (node (lf 2483200005) (lf 125351037239380) (lf 2483200005) (lf 2483200005)) (lf 864796144030826654) (lf 2023655) (lf 1035911484024717336)) (node (node (lf 3288473609) (lf 101164197281800) (lf 3288473609) (lf 3288473609)) (lf 114912455598217) (lf 3408169) (lf 126450683084840)) (node (node (lf 11476967587) (lf 936838888352776228) (lf 11476967587) (lf 11476967587)) (lf 1827015) (lf 3440993) (lf 864791191127326774)) (node (lf 16040468655) (lf 15504007335) (lf 105558753935371) (lf 8486529200181396406336))) (node (node (node (lf 79790579942186610048679940) (lf 136347495694426) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 5033730115) (lf 140203773386943) (lf 11543347240)) (node (node (lf 12013756563) (lf 828753600296828940) (lf 12013756563) (lf 12013756563)) (lf 12249124497688531386436) (lf 3424567) (lf 105564659613760)) (node (node (lf 125355869642914) (lf 855775194571587622) (lf 125355869642914) (lf 125355869642914)) (lf 1558297154224275482) (lf 3285391) (lf 1026920777310175286)) (node (lf 11879686289) (lf 61030076604459) (lf 136347495596043) (lf 109957605916744))) (node (node (node (lf 1269899) (lf 1144040757645852768) (lf 1269899) (lf 1269899)) (lf 97926090784102505085681668) (lf 3227913) (lf 105558753935400)) (node (node (lf 48930482233365) (lf 7453250302382673575962) (lf 48930482233365) (lf 48930482233365)) (lf 13893198023) (lf 3260741) (lf 11543511116)) (node (node (lf 26940786663433) (lf 936857586492899398) (lf 26940786663433) (lf 26940786663433)) (lf 1585320401054597152) (lf 3187075) (lf 1035927976967716918)) (node (lf 105015777091763) (lf 17114718415) (lf 83569326489624) (lf 8486529204579442917448))))) (node (node (node (node (node (lf 548869) (lf 9150620998433449492552) (lf 548869) (lf 548869)) (lf 105015642841255) (lf 1958065) (lf 1143997876691861528)) (node (node (lf 9887797105876965343236) (lf 9150621013826612281444) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1026930679425286276) (lf 3326221) (lf 105560230330408)) (node (node (lf 101165338624136) (lf 855768597501820954) (lf 101165338624136) (lf 101165338624136)) (lf 16040845519) (lf 3260743) (lf 11543461972)) (node (node (lf 1400875) (lf 114361558040656) (lf 1400875) (lf 1400875)) (lf 6778806307) (lf 3441021) (lf 900825484228100160))) (node (node (node (lf 1335443) (lf 139646433230924) (lf 1335443) (lf 1335443)) (lf 21072527386) (lf 8121147495) (lf 900803495471939608)) (node (node (lf 1695883) (lf 7231871349203642138632) (lf 1695883) (lf 1695883)) (lf 48933166964745) (lf 3178785) (lf 6443139112)) (node (node (lf 1826975) (lf 765702102512386084) (lf 1826975) (lf 1826975)) (lf 1728659) (lf 3539285) (lf 1117018063457157220)) (node (node (lf 4228259887) (lf 1071965570348023878) (lf 4228259887) (lf 4228259887)) (lf 15369789605) (lf 126450682626055) (lf 1116998268757901376))) (node (node (node (lf 13221568645) (lf 1035953265466703956) (lf 13221568645) (lf 13221568645)) (lf 1581121) (lf 206716307161176) (lf 1116976278525394968)) (node (node (lf 9731940489) (lf 7674728314962298044424) (lf 9731940489) (lf 9731940489)) (lf 99740291179273090748661770) (lf 3178801) (lf 125351439925288)) (node (node (lf 15235080355) (lf 828759099599880230) (lf 15235080355) (lf 15235080355)) (lf 66526963769429) (lf 3424613) (lf 8412616117599299239990)) (node (lf 16040452263) (lf 9076870067985174806694) (lf 109956800512007) (lf 9371981922920320254016))) (node (node (node (lf 83572548509828) (lf 1144039658134208602) (lf 83572548509828) (lf 83572548509828)) (lf 15235326147) (lf 1148553160883421374) (lf 126455380754472)) (node (node (lf 10182981044251920580612) (lf 101165002588180) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 7449747535) (lf 3440955) (lf 105564659859520)) (node (node (lf 56628540153895) (lf 7674755353052736733222) (lf 56628540153895) (lf 56628540153895)) (lf 12913153249393756454942) (lf 3391859) (lf 100062672404534)) (node (lf 100067571941522) (lf 7315742821) (lf 136347495645195) (lf 1144024264971288648)))) (node (node (node (node (lf 548875) (lf 125351037141068) (lf 548875) (lf 548875)) (lf 106115288719513) (lf 974947) (lf 1026915283241828376)) (node (node (lf 11610988677) (lf 9372063007504822370404) (lf 11610988677) (lf 11610988677)) (lf 12027628456416746422278) (lf 3260687) (lf 1026930672914726952)) (node (node (lf 10403094669) (lf 882795691481792544) (lf 10403094669) (lf 10403094669)) (lf 101553310987325458780586000) (lf 3195211) (lf 136350985551956)) (node (node (lf 95668988559498) (lf 7674728344649111994430) (lf 95668988559498) (lf 95668988559498)) (lf 15369789635) (lf 3359103) (lf 9150485886046581620800))) (node (node (node (lf 872488965) (lf 1117019159478976588) (lf 872488965) (lf 872488965)) (lf 69823350956087) (lf 7986798647) (lf 1026904284635693080)) (node (node (lf 927837191354318986) (lf 765686709349597192) (lf 927837191354318986) (lf 927837191354318986)) (lf 48933703852041) (lf 3326241) (lf 136347495596072)) (node (node (lf 10625756950164884619280) (lf 936849888569327652) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1531272257522516036) (lf 3490139) (lf 136350985551978)) (node (lf 7449468971) (lf 61029808365607) (lf 11543461895) (lf 1035933474257322048))) (node (node (node (lf 13221666949) (lf 126450951569492) (lf 13221666949) (lf 13221666949)) (lf 106115691389105) (lf 2089087) (lf 1026904285038542872)) (node (node (lf 14026940553) (lf 891787498916200456) (lf 14026940553) (lf 14026940553)) (lf 113263322349706) (lf 3391797) (lf 1144040757645852712)) (node (node (lf 2751766563) (lf 882806693175001126) (lf 2751766563) (lf 2751766563)) (lf 66526426865689) (lf 3408231) (lf 100061598548022)) (node (lf 35737416572945) (lf 1892553) (lf 1117002668079775816) (lf 109957605851208))) (node (node (node (lf 109961364504713) (lf 1144050653250650202) (lf 109961364504713) (lf 109961364504713)) (lf 15235375299) (lf 3350935) (lf 100060658843688)) (node (node (lf 1253523) (lf 738675007189975066) (lf 1253523) (lf 1253523)) (lf 6375989319) (lf 3375425) (lf 109962706239560)) (node (node (lf 100067236438178) (lf 7674755358550294872112) (lf 100067236438178) (lf 100067236438178)) (lf 139652943691934) (lf 3252619) (lf 100062672453686)) (node (lf 20669825044) (lf 69826438324327) (lf 1144039658134208523) (lf 1117002666804461640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6443188300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105565532897432) (lf 2023651) (lf 864774696439644184)) (node (node (lf 253963) (lf 101164196823048) (lf 253963) (lf 253963)) (lf 15503777987) (lf 3195157) (lf 1144024264971190312)) (node (node (lf 2214846491) (lf 93464394285088) (lf 2214846491) (lf 2214846491)) (lf 14027448521) (lf 3211601) (lf 11543593050)) (node (node (lf 96768634470564) (lf 936853182003937342) (lf 96768634470564) (lf 96768634470564)) (lf 1876069) (lf 3473791) (lf 1035933474257207360))) (node (node (node (lf 1409392645) (lf 125351037190228) (lf 1409392645) (lf 1409392645)) (lf 140200686117023) (lf 17114783975) (lf 1143997876692156440)) (node (node (lf 3288473613) (lf 882806691161735176) (lf 3288473613) (lf 3288473613)) (lf 110514274869385) (lf 3211559) (lf 136347495645224)) (node (node (lf 2885984291) (lf 7674728330355460833316) (lf 2885984291) (lf 2885984291)) (lf 1827027) (lf 3318163) (lf 864791190053584950)) (node (lf 11879702699) (lf 13208400242012121219110) (lf 1026920777309929483) (lf 105560230592576))) (node (node (node (lf 581639) (lf 1144050653250650196) (lf 581639) (lf 581639)) (lf 12953518256) (lf 1720444884563509310) (lf 9372062965723380514840)) (node (node (lf 1220755) (lf 1071931485487562760) (lf 1220755) (lf 1220755)) (lf 59928551710789) (lf 3522869) (lf 100067101540406)) (node (node (lf 125905692565667) (lf 101166210547750) (lf 125905692565667) (lf 125905692565667)) (lf 66526426767385) (lf 3391851) (lf 100062672289846)) (node (lf 12953460911) (lf 136354878750920) (lf 136348770959436) (lf 1117002666804346952))) (node (node (node (lf 352267) (lf 1144039658134208608) (lf 352267) (lf 352267)) (lf 55530505183301) (lf 3383707) (lf 100062672109608)) (node (node (lf 100066162573458) (lf 828755800259641370) (lf 100066162573458) (lf 100066162573458)) (lf 14027448519) (lf 3547567) (lf 1117002670294368328)) (node (node (lf 1035927981531652258) (lf 936856486981271620) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 53332287299617) (lf 3449251) (lf 1026920777712959542)) (node (lf 1396180759832092710) (lf 69826438291503) (lf 900803493189976088) (lf 109958277103688)))) (node (node (node (node (lf 1597573) (lf 139646433181772) (lf 1597573) (lf 1597573)) (lf 136352328261784) (lf 1728691) (lf 900803493458673688)) (node (node (lf 1187979) (lf 7305649318299359805448) (lf 1187979) (lf 1187979)) (lf 48933166964805) (lf 3162395) (lf 7114162216)) (node (node (lf 1302683) (lf 828753601907441700) (lf 1302683) (lf 1302683)) (lf 6107603027) (lf 3342673) (lf 11543593056)) (node (node (lf 96768634421388) (lf 7674755369545411149892) (lf 96768634421388) (lf 96768634421388)) (lf 1603336999258325028) (lf 11543052299) (lf 105559559405632))) (node (node (node (lf 4630683653) (lf 126450683084884) (lf 4630683653) (lf 4630683653)) (lf 1144019871287656622) (lf 2023607) (lf 1116976278525345816)) (node (node (lf 5435957257) (lf 999900281473581064) (lf 5435957257) (lf 5435957257)) (lf 13490495625) (lf 3457321) (lf 7114326056)) (node (node (lf 12013838499) (lf 999889283538681892) (lf 12013838499) (lf 12013838499)) (lf 2023647) (lf 3490145) (lf 900819986133090358)) (node (lf 11745452199) (lf 16040911047) (lf 105559559241735) (lf 1026926275271098432))) (node (node (node (lf 79791760533807327459983364) (lf 139646433230938) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 5033746499) (lf 140204243271902) (lf 11543412776)) (node (node (lf 1220629) (lf 101165002129428) (lf 1220629) (lf 1220629)) (lf 12249124497688531337228) (lf 3473719) (lf 105564659728448)) (node (node (lf 1026915284114751620) (lf 7305793449980110340134) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1558297154224209946) (lf 3309935) (lf 1035927976699134006)) (node (lf 12953460881) (lf 13355938164705535475786) (lf 6443188231) (lf 1026930672914825288))) (node (node (node (lf 1400971) (lf 136347495776352) (lf 1400971) (lf 1400971)) (lf 97926681079912863791333380) (lf 3260681) (lf 105559156588584)) (node (node (lf 48930482233353) (lf 7674611231267590848538) (lf 48930482233353) (lf 48930482233353)) (lf 14966972619) (lf 3342661) (lf 125355869110348)) (node (node (lf 26940786647049) (lf 108863999901766) (lf 26940786647049) (lf 26940786647049)) (lf 1859683) (lf 3219847) (lf 9371981917422762115126)) (node (lf 12416639155) (lf 17114718383) (lf 1026904284635398168) (lf 1026930673317609544))))) (node (node (node (node (node (lf 155655) (lf 1117002666804592712) (lf 155655) (lf 155655)) (lf 12819292339) (lf 16040730801) (lf 900814493675225112)) (node (node (lf 1207006482650996746) (lf 9371981942711529554020) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 125357547602052) (lf 3162383) (lf 1116998268757737512)) (node (node (lf 1269787) (lf 7453376403172240179226) (lf 1269787) (lf 1269787)) (lf 8781650092566125297862) (lf 3293511) (lf 125355869110356)) (node (node (lf 10994736874783047434250) (lf 1071971072872398928) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7181492323) (lf 3473789) (lf 900825485033406528))) (node (node (node (lf 1597587) (lf 1035953265466703948) (lf 1597587) (lf 1597587)) (lf 1564735) (lf 8121147447) (lf 9150485864056349065240)) (node (node (lf 1433759) (lf 7305658325498614562824) (lf 1433759) (lf 1433759)) (lf 48933703852101) (lf 3211553) (lf 125351037141032)) (node (node (lf 14966841503) (lf 828759099465662500) (lf 14966841503) (lf 14966841503)) (lf 48933972369429) (lf 3359067) (lf 1144039661221429348)) (node (lf 7449485359) (lf 15369543845) (lf 136348770959400) (lf 1144019866924777536))) (node (node (node (lf 11074117765) (lf 125351439925332) (lf 11074117765) (lf 11074117765)) (lf 35738356162593) (lf 25233924184) (lf 1035911484024815640)) (node (node (lf 11879456909) (lf 882780299661443080) (lf 11879456909) (lf 11879456909)) (lf 113263322349706) (lf 3211569) (lf 1144039658134208552)) (node (node (lf 12013887651) (lf 7305703377987562766374) (lf 12013887651) (lf 12013887651)) (lf 53332287332377) (lf 3457381) (lf 900819988146356278)) (node (lf 16040583343) (lf 1892581) (lf 109960491597896) (lf 1116998268758081600))) (node (node (node (lf 900803498022609028) (lf 1117019159478976602) (lf 900803498022609028) (lf 900803498022609028)) (lf 13624729795) (lf 3162371) (lf 11543593000)) (node (node (lf 10268876933) (lf 999900282278887444) (lf 10268876933) (lf 10268876933)) (lf 5302214727) (lf 3506491) (lf 1116998272247857216)) (node (node (lf 88858040197222780681601030) (lf 936839987864404006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12913288357932668928030) (lf 3424627) (lf 1116992771199811638)) (node (lf 2523172) (lf 7315742797) (lf 136348770959450) (lf 1026930672914874440)))) (node (node (node (node (lf 286739) (lf 126450682986572) (lf 286739) (lf 286739)) (lf 136902151184567) (lf 974931) (lf 1035922482496585752)) (node (node (lf 774698310208405636) (lf 1117019159479009382) (lf 774698310208405636) (lf 774698310208405636)) (lf 98531217785703672605851654) (lf 3293455) (lf 1035937872303685672)) (node (node (lf 1269901) (lf 999889283538255904) (lf 1269901) (lf 1269901)) (lf 12396576851988690042896) (lf 3457357) (lf 11543511130)) (node (node (lf 97318390292621) (lf 882809986475393086) (lf 97318390292621) (lf 97318390292621)) (lf 15369789603) (lf 3383707) (lf 105558754033728))) (node (node (node (lf 1409359877) (lf 136347495776332) (lf 1409359877) (lf 1409359877)) (lf 8523341879) (lf 17114800375) (lf 1035911484024651800)) (node (node (lf 1187857) (lf 828759097586614280) (lf 1187857) (lf 1187857)) (lf 12101460473106039095364) (lf 3195173) (lf 139646433132584)) (node (node (lf 10625756967207516225552) (lf 101166076330020) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1531272257522515988) (lf 3539291) (lf 139649520484458)) (node (lf 4228243495) (lf 65428391780391) (lf 125355869110279) (lf 105560230543424))) (node (node (node (lf 13221798021) (lf 1117019159478976596) (lf 13221798021) (lf 13221798021)) (lf 12953567416) (lf 69826438225983) (lf 9150611964845915668504)) (node (node (lf 14027202705) (lf 8781541966586139164680) (lf 14027202705) (lf 14027202705)) (lf 44535388921925) (lf 3424565) (lf 136347495776296)) (node (node (lf 6778331173) (lf 891813892429758502) (lf 6778331173) (lf 6778331173)) (lf 66526963769417) (lf 3457383) (lf 100062001201206)) (node (lf 1369121227842846736) (lf 2040037) (lf 5637767179) (lf 1026930672914759752))) (node (node (node (lf 1138699) (lf 1035953265466703968) (lf 1138699) (lf 1138699)) (lf 8338874188302428700867) (lf 3449251) (lf 100061598367784)) (node (node (lf 12282224793) (lf 6272640667264605274138) (lf 12282224793) (lf 12282224793)) (lf 7449731143) (lf 3408193) (lf 109962706288712)) (node (node (lf 126455515504802) (lf 936853188446388286) (lf 126455515504802) (lf 126455515504802)) (lf 53332690018385) (lf 3375481) (lf 1116992771199860790)) (node (lf 20669825044) (lf 69826438324303) (lf 126450951569419) (lf 1144024264971337800)))) (node (node (node (node (lf 1138821) (lf 125351037190220) (lf 1138821) (lf 1138821)) (lf 136352328261814) (lf 2023603) (lf 864774697379168280)) (node (node (lf 385035) (lf 74772696530952) (lf 385035) (lf 385035)) (lf 1035941177416278210) (lf 3227925) (lf 5637767208)) (node (node (lf 4228128799) (lf 108863999754272) (lf 4228128799) (lf 4228128799)) (lf 14027399313) (lf 3244369) (lf 136350985551962)) (node (node (lf 792728653582860428) (lf 7674737355146901635140) (lf 792728653582860428) (lf 792728653582860428)) (lf 59930162274341) (lf 3506559) (lf 105560230428736))) (node (node (node (lf 2483134469) (lf 136347495645268) (lf 2483134469) (lf 2483134469)) (lf 140200551833775) (lf 2089207) (lf 83569326850072)) (node (node (lf 5435957261) (lf 891813890416492552) (lf 5435957261) (lf 5435957261)) (lf 114912455614601) (lf 3309863) (lf 139646433181736)) (node (node (lf 2886000675) (lf 882795692824231972) (lf 2886000675) (lf 2886000675)) (lf 1728711) (lf 3375457) (lf 864791190456238134)) (node (lf 11879702695) (lf 13208400238163494748198) (lf 1116992772475125814) (lf 1116998268757999680))) (node (node (node (lf 1122313) (lf 125351037239386) (lf 1122313) (lf 1122313)) (lf 1597507) (lf 1720444884026638398) (lf 100067101294632)) (node (node (lf 1269907) (lf 6272586616372495335436) (lf 1269907) (lf 1269907)) (lf 42336231399437) (lf 3359031) (lf 100067101589558)) (node (node (lf 125905692565637) (lf 999900283486847014) (lf 125905692565637) (lf 125905692565637)) (lf 52232909840411) (lf 3441003) (lf 1116992771199696950)) (node (lf 106114751766673) (lf 61030211084331) (lf 139646433067019) (lf 1144024264971223112))) (node (node (node (lf 614411) (lf 126450951569504) (lf 614411) (lf 614411)) (lf 55531042054213) (lf 3178761) (lf 1116992771199516712)) (node (node (lf 1253401) (lf 7231889373497756303386) (lf 1253401) (lf 1253401)) (lf 14966989007) (lf 3195205) (lf 11543412812)) (node (node (lf 26940786663461) (lf 107764488273988) (lf 26940786663461) (lf 26940786663461)) (lf 1585320401457315920) (lf 3506553) (lf 9150611981338590085174)) (node (lf 170432221659191) (lf 13503516619794991923246) (lf 83567984312344) (lf 1117002666804510792)))) (node (node (node (node (lf 1204363) (lf 125351037239372) (lf 1204363) (lf 1204363)) (lf 4228210715) (lf 135255098540210) (lf 900803493995544600)) (node (node (lf 1302673) (lf 738665111585325064) (lf 1302673) (lf 1302673)) (lf 40136939708425) (lf 3195163) (lf 136347495530536)) (node (node (lf 12819095707) (lf 7231871364596804927524) (lf 12819095707) (lf 12819095707)) (lf 5704933443) (lf 3391829) (lf 136350985551968)) (node (node (lf 1433647) (lf 936856480538820676) (lf 1433647) (lf 1433647)) (lf 13134568224772871192612) (lf 11543863336) (lf 1026926274868314176))) (node (node (node (lf 9463472261) (lf 7114326100) (lf 9463472261) (lf 9463472261)) (lf 1144019871287656606) (lf 2039929) (lf 83569326899224)) (node (node (lf 3288604689) (lf 1071957875511640072) (lf 3288604689) (lf 3288604689)) (lf 14027399305) (lf 3162411) (lf 136347495694376)) (node (node (lf 15235063971) (lf 1071946878650351652) (lf 15235063971) (lf 15235063971)) (lf 2023623) (lf 3514795) (lf 900819986669961270)) (node (lf 12819226795) (lf 16040911015) (lf 105559559241739) (lf 9371972915721065496640))) (node (node (node (lf 79791760605864921497911300) (lf 1035953265466703962) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 13356277955) (lf 140204243271870) (lf 11543461928)) (node (node (lf 5704425491) (lf 828753600833699860) (lf 5704425491) (lf 5704425491)) (lf 5436465227) (lf 3522871) (lf 105564659777600)) (node (node (lf 125355399856260) (lf 7674728331454972461094) (lf 125355399856260) (lf 125355399856260)) (lf 1558295504352788506) (lf 3342703) (lf 100062672355382)) (node (lf 864788446912544912) (lf 13355938164705535475754) (lf 125351037190155) (lf 1035937872303784008))) (node (node (node (lf 1663115) (lf 139646433312864) (lf 1663115) (lf 1663115)) (lf 125357748953282) (lf 3326217) (lf 105559559241768)) (node (node (lf 10330573015638421438472) (lf 765696604954247194) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16040714443) (lf 3162439) (lf 11543593036)) (node (node (lf 1333091880732508196) (lf 1071965575314260038) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 6913040483) (lf 3375485) (lf 1116992771199942710)) (node (lf 12819308727) (lf 140203773452463) (lf 1035911484024356888) (lf 9150611991234194735176))))))
set_option maxRecDepth 524288 in
private def p15602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fc28e831294bf049407a4a5d835a122a52dc0ab06312966093823a948f06e40938a4694af049c4e14a5586ea0c32529c259051929461d582969387071c4e14a4f892e120a526c145044128f616c80849477079c4f384ef049128d61ba812c94630bd418c4a2d800a0a324e0c03f018a27022c7c0c10b1d280e19580e48b1f0dd42c5c4871405161e2c3823a8b1311ec02f4587838e1172147c259051d160e21b845c8b03144c186457d8a4e0d62246c115005e12322bdc0c9011d131e0d08135098e061a2bac44b09e6092a132c26504c6107a2b6c4d70995159e2c2853d06ed020e2408082896f12dc1474561805a020a0b0c05302c106a617381a88abf02f451e455d85c628d22adc0711459017e028805e80b7014402d405d80a201720c3c075030d04260398108851f0154147408380e2020a162c07705890a3602a828c85270154149429180aa0a420b5c05302d505a60298168810b01c4042408780e2021a2a2c5750acd136e2ba84da8a7f15d42a244f58b061602258c56d0961125e2b68496890f15ec24344678af6119a279c4f509e513a627a84e889ab13d426a453d8a7e14f2296c53f0a59148e29f85228a2314fc288450b8a7e142a2acc5610ab1153e2b0854e8a1f158428745478ac2151a234c58f08d1154e2c7855289d713ac2af451d89d6147227ec4eb09f914d629a855c896714d425944ab8ab612aa27bc57d09ed12be2be84ae8897162c22545858b12112a2c0c581089515ae2c3844a8ad3161422544138ad6104a2b1c569082511a62b18412802b11a400a446788ce0052246c0b900a212324dec051022a02ec07c817b005e1232299c1bf031904de0298136811f01e404742cb80fe0b2a0c6c07d0319062603e8188831701f40c5449d808626f2246ca3100b50d9605f8a3a80cb010403240b58af6127201bc071016a00dc041409b813612342ad853306c90226169808894970bdc2054a49891a026a523c0cf147d287e01f8a1e8933156c24c4a3b848e04aa236c4ff08ed06a6028807708da28ea09bc1a9026d291607e812c8a1b15f42864a4380fa06d405642c980fe0b22520c1db015928fe17b80ac859b01fc1664a3d85520c32098ca1b026128ee16f805104ba0a8c1474a3981160672248c491013526ee1b989ba899311ec28b41cf8992073a243c487013505860b081688acb160c2b28412946f01440bc803100b528d61b983129403026c5008130940f01f450344f98ada13e2519c13b0331142627585088913122404d49bb81360c4c4dd8486944b01f45124a31943604aa517c1d9033128b602880b10106017423d8482945708fc266c5710b0613324f4c22b0491138e2c184e280cb040403241ed93d207b2514c51d09d61212513c51f09e128960a081bd0319288e2218a13889615c42c18580897b13442b084bc93d7284c0f44445863a0d3422245298b0614a22b9c4270885147e2ba857289db160c28f44e1849213b4270458d8b1e16344f54a05824607fc07a44c1830e026c50284c0897f15ec25f4a21884e285250fc0c500c9287606682bf00d927c601f89f0943712a423dc56d08f5088e0f38145044528662c784e0942f02a41214a1583ce284e4f48442898f130426381ce899b13340f344818afa1202262c4c5039d26ce209844b1366158a23ac47508a9155620985550a8128462be84c088db142404d846d0921122e245809a8a0715b42814a0f86da0d0225bc4b70a6a141a263c57d098d283603f82f30159282e1e680689413016c4fdc09b13f611da251c55b0945127e2be849e940f04ec0c644ff8af613fa502c57d0911280e252812c940327ec25249ff83fe090a4fec0d501e9129e25384958afa12522aac58f0ac50bf603f82fc88d711ac25b448f8b22059e2c1855482c312dc04d846b091d056e0ad801b02c1042e03d810a826f04dc0b3410b81ae042a262c09b098a27ee2bd848693f3048c12149f7827205ba4fac42313ca114a4f9c01d005205624dcc045137127c6062806893a7114c23ac58d08ea15fe2bf844a935b01ec08544df884626b211fc423088508f611f80a7047911ce1fc845e88e311cc26f414593a613820a1c143028a107a222c32f0a461114238857693cb163423a89e493df109422049ed865e134e291847109a607a24f5c42308a9272e4e584e093d315c44f3c583099911be2b9846f09e209224f2c56f0881278e184840a886710cc107844893c3108c22249df827a00aa276c47509d92776215845493b704a412549d989da135e2c784d693af0ddc28f85830a71133e267824b08de13c24eac58d13a7163c26549d183d204fe225813f099d273e0b281f48acf159c20949cd885e117a293c58f0a4d272e2c7856e83bb15d426741d583ba0754056453b86ee15cc2ba853a939310ac11681f485f70064013828084cf01fc17d826705990ee614b83b90782107a4e3c0a500550e861d089c58896151409fc5750b0904f609e813f083d0bf617e82cc93870c1405645318af614c24e0c2bf00d126fe2178448937b032c03449bb8af6144a163c07f04c20b1a4dcc0cd057601a2163c2f3058d26de22582490b02160c27749b585860f9c1ac844b0a4e26ce2c7857e936315c42a1c5830a8526be161835e935b110c229856f1357163c2c649a9884e11124d3c229044105d60a081bd02e9) (ReplayFast.packedGroup 6 0xd3c3c247598eb20d243a14b938c92189c1a1863c9723108c21384250ef92c26014801d071a2c225c7c08105b91cbe39783e70e0508061a88200971b1cb41f3870095d72d141168aea9717098416541ed83da111a5c4cabf15152e1e0a78660970b0e1c4424669829e19a25c1c05901fd2e06185837696ff0f943704b7d87ce0f94406446f88de110a5bdc42514452de61168a3a93630f944d88ad495932b242a44659829e19625bbc9c515a92dd61f4827908912dce1a1827706592dc62128a7496df0fb4214845096db0c742244b6b84f22a12562c0e115892da61a2876896cf2a34545433189a60cc25b2c42d08d10806094820096c710bc22e4adb87d62b6a5b0c42508852d7e18483eb08152d761a28a7496b715ac2ac8b5a8dfb0f9437e4b5b870e0fb41ee453f8ad214fc58346ff8e460fa437f46fd87ce1bf25acc0dd15892d5e1d483d105012d560e48194958b27b4562481f87ce0f9440f4b5387ce0f944144b5185e60bfc2054b4f829e2a2a53fc3e714fd2bf618e8afc969b0e041f28b4b938a0e6a5a4c0e103d12d1e0708444968b10ac1168452968710ec1e24afd870e109457e49cb845608fc4e582209683148c2a44b3f85fe2cf60e0818d00520b32598cb310b252cee4ea84529673132c0f34a7f870e29fa59bc42f14cd2cd61b1858c966721f41b1886a95432a8445d422583ae06720a2c225028a079a1f1c38707da0f8a598c51f047d2cbe0ec840a91cf13d42b8823e91c70d0c1a2880691bb238c46e837311cd07ae0f58330965b108c53a4b2b9426111a2c4c0bd0b1128f60928a3c962b02f458a4005817a0012522c0b9148906a605e81a896370f9458d49c380f2270a246c0f909191576060855c8ab700b42ad439f87ca0e7a594c22d13b92c461dd8b10964f084c0de4b25860a07040564b2384622b82590c1b702e504e609c8170963f00341464b1d860a049c22d836c963709e41cf4b1984f209dc3444b17909e09e441649c3818a270a58ac2ad06ea0c4a0aec3a702760572589c3930055279621189e492530ef45714921924205ec494424182460902588c4150832050c0db816e961f12bc25a4b0d854e0b6401c80b705c2096457385010a0613dc28b827b068e0c32585c50305192c1e1f4839895fb2bf42214ae587622b92574c31d06592a6618e8b0693cb2794228446b82662ba21bdc46f088d05a6235816884032a641bd41fb840207ec20f4b0982b20ea2583c4ed065912ce2598152960b08ac2c6492982f224a2581c03501660212250c4970941293e01a80b3149d25ce58188b7055625ca581c2a5053a22d22c6c58d047d2ba60bb8ae8960305e44964aff88822bf6234856e95f70e041f2839a927724ec0bc817d12ce10244a4493b924624ec0bd840912552be6266844692eb0a7c4ba4af78846114257ac14f03cd293e0428a4f01c92bce45b8af185460aa44b94aef88ee13fc1464a6f94de02124a3c0e106612486490817d128d22ce0bb817911652a3655f81e68a6f2a3429b4aed845a2774575c24909e61662493c17b02f2249a002c47d0a0a0a8c146800500b92ba60d1816095cf096414e828c95cb06c40b44589861a162428b4067807e031403349c7938e0a5a571c303052d2b8621c845e84db0c8c136841e8987061c26184eb07ed2b7e20f82ff15bb09b41664adb8ad615641ee4ad987f210d422e4ad7808201aa0f5c52509aa07aa56ac381073127b620789ec95a710e41188460891f0f74247845085bb15ac28782dc95a310f41a04acf928225441ed8958959b10b4565c387136511ce21a84728827104c564c52306592b1e4f381e8958b07a426a8579088116c61f385b0958701e400b807d0042057c0cd4ac180f201f40cc4abf8a8e134209fc13f03cd2af61c0839a95770d1c197c31d065d2ae626a852481d301e400f801700f603a40894ab7802e00840ac4ab58ad6151c1cc4ab3802e00840af4a2f80f201f45174ab183ee11c42bc4aaf86c60d6a556c5450b252a1e0ec825488932a1c19641bd886211220a0c1bd028205ba555c049011d2aa6353869704ea1a2a0a4c1470292107a233c0530266119a531c25f14c52a9e03b82e9090d2a96063818f011d2a8e2148452954325dc15489848b1b16342b749b19362110a1cfc381073d267613a82c3133911b612e82e7054a11b41464a9f842a112254ec30308b9022601680889537012c0744a998a7a161251bc0bd146d280e01e8a02952f01f40df80ac952b125c07240db81b626b2027c04f00552a4e0d08135030d08ee08f81bf04752a46063808e951f07742784a8d93561142545c37f07350a2629f855684ff09fc00e8288951301241308280950f148c2c24a8589da150c1cc841106592a0e1b08450950308b40fb4a7f8ad615641f04a7d89c629e253dc571088129060e98a408a5f14bc2748a7980e601d411245ef87fa02b22e9ca790ba60f9c2f74a7980e601d453bc57f1432089253aca1308810d7e18e835e88cb10dc232450780a6141c281846b0916002c0b442eb80ee0bac2434a7380320562538c04b02bd29be240850088db11b402e4a6d886e117a51ec10501e909ae05b8039147909a61358269083d29ae132828094d30bd414b452b8a8a14ac1ac4a6787f61172532c31d06b1020e041847894c70acc14b4a6185c6121a23fc2ad00ba)) (q (ReplayFast.packedGroup 6 0x206053804701020f1c0fec57b011e077e06387c3081503be3fc872a81db1e1c1688ba10dbd029e07783a901da02041e384150832029c063836d03bd029e053840b019218145348340814f2b8c05383050681029e20080a7141d046e115824a81db02040778b08810302041c781fd011a03b43c3856d0ff20e3c20a8419078e0db40c683a5084606540e4872881db02041d281fd01020e3c20a8419011a0f1c421819503a61024588811100f2098c076811b0f6103b62118241005603cc07682170e761e741b088dc84832c1401580f30482085c2cb89f484c727c403c802b01da098a421c18d06db029c055836d052e0d02040c0ef075205540a581fd011a020442187f88adb01e42b6484380f2079c26a8579047e15b60d480ed0055020607783a902aa07f4046814b010215b4421478d864a00aa2b6c079023700ac079878c8103020408d433f83ce15b454041fd83fa0e3407783a903260cfa3c6c23d042e1e322cbc44f12e10cfe1818bdd067e09a20fec38d01de0ea40c9814b078e07f4181cb51059107f6014802703ca1074045826f03fa28c420541fd93e2165c1818111021e10040e380f103fa249c3fc8a2b0351249e4728903117625ac4aa891917ce26f2421ca2b0f61046e5e8884317022be408d47438e7e1d0c1a28748915f044408248998d261afc185869e81df0f1c077487f845e0882366c6cd1132249c48e4729845611ba077c0ef00922a44394473b960a1cea40ecb9114e918860f086208e5303bc371881d08151b8e024857a891f08ac26f43078dea1c7c1a1870c85a31cac1688307160a1cb41f68728860f1b8c37242d193ca1cb43808729060e1c7c5c6838708520b44247472b8e621cac3978b70903b03bc024808f0f87028405184008c0f181c0d447678e3e0d8c38b46cd953222ba077c3a701dd18860f1802a8c0b0bdc18c4597838a05ba22bc4570c3e0d4c3ed4457869a0d14310444587ce04fa183c45108ae10a411587c285bb0f9c40342d18b2e14f44d5837705a215fa08dc89305ba2022077ca8901de01243668049050200a404589f1021e0c1c0e481d3081205bc08d4263843a111410dc955125e05e445d411b84c6097c13886050ece0d845688341047a086c210811b12de1e1c0d4836f08de08b43ac476784be1d9c21e826503fa081c08d8787160a06a65ce8b931766210208dc985130625544b8897d1176262448181b10762046c0d446058ff220741b08ad1043626144c1891906e621fa183c1950816296c0c640ef8c0a06540e981c900921b34204811100920a0412f808b13e201e45cc8361060e03bc0564b9984e22e6407887678ece1e1c39d87b08ecf2c14576876697331fe440e460580922e64055860481df03bc082487f90fe2094161885c9733063c02486cd01162e5618c840a8e7727942c6822f0e760fb439c496f930e113c4b742dd87ce0c2c16e432d87ce0cb254cc17d02ee2282366cbd90382181654c818c888b1b4435786cd0d6e1814070842508891ede21e832503c6107a3d8c7b10f6d1fe65eb87f917352e0657c8b8081df0874077821697032024139885490872be4419481d903a111c404886d10aa20cc55d8880903b15c42bb84ed0a7a207457487e510262e04421481d90ba20745dd83768f1b08ac4b8476197321d823c3c7870f1a1e941a187b68f0f2e541a483450f0d2f5e4048855068622023fcc349068a1fe24fac22b13e91ec63d88bd697cf25c44b5824712312f96115822091bb23741b1861701c21e6a457c945124e22ba5f1c1e504c91ec63d883630f6d1d9e3b387570ec21d2455d876e97c3136c2c94bdf935a044a5eec32304dd29360f3822b149927564ea8b4497b705944e44bd9880a06525ebc7990f621e9455d878c97a32be44404837906e1fb45e8881a954708ac5514bd186162f425eac34515f12f4e35f816510f12f461398343133d2cc65988af6979f022c0cc46eb8116075c0cc46078dd60d241a686068dd71bac1aa860886b70c741ad4bcd94be0d025e5c38107b92f1e13c8bc695732ae45744bc98b262d121adc35b0afd2f1e13b87d4968f09e413b87ca9627075412a47a981ba27421c8c39116251e763ce87a9168e18625e2c51d09590e7e546839e978710ac2a24bc187ca1cb25dfc3630c892bfe18e8afe96832d045744aff884e2bfa385c3e50e1515f62be8540977b053c32f4bbb86161fba29bc53706f12ee659489d593aa079a371c3ed0dc50f7e1c083de957b053c55e4bb7868609dc5744abd951a2af25dac9db151f2a3c0f44b1b82ca0ed216dc2c305b51bfe2178a9e8dfb1bf437f49c5938a2c6a0f5c0e103d52ece1a887e2976302a418c4baf87d60d845b14bad838229b25d5c3eb044e273224ac4950a010d6e293835a957709cc185834313af275c57449af81c2134c55d4201861608021aec2c3135e0d742088ba986c20f741f58b62974f1be45964ac5869a2b125d2c5290e391b661b084608a1f1bec473432d863a0b0c1a1827306160cb416d850f0a411b4e36983e70db114ee29d84408def1bdc1f3870a974709cc5b64aaf80362a6601482808e2b2a6437cc71507ce1be238ec31d155d1bee38e83e70df52e861b186dc973b2e745c94b9f868a0d241a68620973b0d1c1a587f69737210c1a787e497331dbc1a18748972f109c0fa4b958f3a) (ReplayFast.packedGroup 6 0x49c2394a5387d20f9440c485984f22c1a40ac6b1084a216452a8a5307d2205252ac42510b2216c529c3c710ad292e55f839c92370bcc164463b923618ea469c8d311aa113c4604a3f86aa0aa4466420b88361054105411f823e044a51dc0c114c10d9e1b9836680bf00cc154805e8a0f0a8c02f428f85c20a6c14742b384be0aca149c119154d0036283800d052528d628e863691a304644684a31817203f402e4187835a061a514c29b14a52856081806c829305240c642c585be096c16249bb85c2145c2818ae691a30b8c4dd48c7819602b205ec117034a121a027c265009d017e05e805e8c6f030c189429185de0a42261c1ad09850ace159892888af02b42f78a4b14cd0d561aa88c70546267a1aac29b053e23420d4c1a908ae2e7c1aa834f0c6d1c0e1f487028efb08ac35747398e7208a43be4a0f84561ce24d4c9a90ef11cde1178736898f02fc26349ff85c20dd4150831293f3007414b4855859e21541ed85150a1a0b1242ac2cf10a911fe05e847e861f28a418749f5819218124f2c3e90dd1270e065804500d126f6065806c833701e403e819a931329c40894985897a079a476c50911d9226e0a7889a83cb00a401381e493070f9455e497186760b024b7cb870e3125ae546839c8aab15541cc493f89022c0a49ec0b70fee0b4c537493386fe2ad2397c0bd0e5d249e1f28b76924b0da4533463b907a0d4c31d491b868a0d3432347b1807a1ec248ac14f145524162168b1a920708a44d38249040b06145aa416d950a29ea0a1c41f078a050c0e1820502d9216e0a7885a91ff10dc1b58460825f0dcc09747c586c62bda0fec03f03f915f618e838104f22c1c161857c8e731f14117873891db045c0608490838307040c64787885a05943c344e1934e08a427048e9805a0172470c029004e2f8a27ec4fd090905860608a34802721bc422834511090036006801302c123761508a54915b098417e488180a607e20e2c1c502e5216e50a840d1695215616f830e90872ab422a47598702151c2ac8759073520de0ec8250867f10ac19f481d91120fa441742ed85da2b9a404c0cd024e28fa3fbc2e704ba0a32084c0d3022a04223e1c371023229123d8c259053a1ea6195827a8f3b08c410c46d9844e1b6225bc2ef026612da3c6cb4517c227223c3c22903e91d9e22185710ec3279c57a416787ca150c0b38a8b0eb30f7c0a581850329001617080048e870f945e543df87ca0f7a39dc3e515a91cc609389c2896f0ec425b8ae48e5f0aa4019805c83af010c4ef41d183ae0744056472b886a0ffc22f4729809a0a022f7c3fb0bdd1c7611a823301591c56547811a8dc70d8c4ee42258116089236fc04500d5127e024804d0225100611582d083fb0314047418b893e11e2082c5710e2a1bda076c4010ec1020649981fd127d006e04080ed003606740cc813b0dbd006e371818b0036052c0e481050f6208ac51d401b803603b404081d2891b0e3c24646e381da020400d81d3029628ac3fc8af88dbf06640c680a1015607045ca41d3833606741d481d3071e063200dc0ed0102006c01483a70a51006e07680810502006c0ab8529833606740e9818c8a1f08ac59d81e6860f01fc28741fd889e24f20fdc20b01e20872077c09f176103b60c583c701de03b41158306831707ec040818b03b205540fe819886db1334220418b83161fe40fd8081004a0db42948b8d0f51181e08e80d701e9165e05080ab1729077e08f89ac831707ec0a58081004a165c54d83c70316093c11381de831708340c5873b0209062e0c586fb11ce1b7a2cbc1fb004a0204294c113023a26b2012c02514e5143e130802a86db181c287430783be0c1c3fc41df8b2e077c294836c83f702040fd87f9021e0c1e30386fb11ce0c1a303c36d068a1bdc47341fb810207ec08785978e5e2cac082c855020a2202294c58d06c62e9a246c01b00522d5a0fdc081021e077c0c5c36d03162cb408386f716b2044a0efc5970e3d062e1b6823f165a15c437b8ba50df1043e0ec819c820b224c4048833065a21b2040c08103f60f1c088810f020a01241408029099e1b8c0ef8aaa820b0f1c12289f107520e3c267818b04aa2c44082860711ca240c4aa88bb1232123449744cf83b206540fec53304a1062e4f8818b03fa0934294840b01920c6405584ce8a53098c0e384cf815227fa0fec37d048a09442048b11099e181c0fe87290e5614a43978b2b0e6114a6294836d0e3d14a62cb823f0ae214a42118a750dee1be410f871c8e771cbc40e436d8e021c5c386876706d9165e37d8b2c899f08342cb87f9099e0c1c3fc8b91047e2ac4200472b920a23044ad891b091a23a2394c8ff115a250c48a88e1091b05e424645978b2e1ca45c688370e021c345d186f48e53207437b86f915fe1b4a2cbc6fb103a1c7a267c4cf045e1d82267c22f080107f649288ed043e24ca0c3c3db030d07ee1e38081099e07f404581d9150e09441d2859703f608622cbc597150e08344fc46df9082208c3fb885b04e62ae40f345978156071c18c8b2e899f0f1c04081fd150e0f1c0fe81d904a2133c2b6c1ff043107f602381fc899f011c03c820d099e023c0aa83230f19133e050809f018e090c12844018eb20d3c3a1436d95761bd2168c4cf03cd098e0e38400827b0cf409e424186020a5a053c42b1501))) (q (q (ReplayFast.packedGroup 6 0x1f2448c83490aaa0f443e64919884e110c28f880b07ce15a23e4c79111ca0d3c1a2855507a21f22472c8e5103e2a32472c34516fa2a323c8c8e50f211e560b2885e8a130c5428447919232109c2208571126213d41f383c70f222bf43ca493195ca1e3a496c19b148228e40564919884e246457287929233109c1f28a748293105c0e0814908bd15561f38a8c87030e042aa428984f20a22413c427088615e4279857109c6279c41348e5884e11042b784d7045207da46ec6670452109c0f3846f02ee2e5a293c1c9080a149c12441c382e607140e18a6c904f079c0a589028db70f9c36d44af895e054a3f2c21f0fc915861c38b6482db0d140b640c38186209a058c0b10ac10d9e171836690a30304428412f818204ba400c21f1001236603988d890f70144504485585be215205ec0bf017921c608c8a3a86cf04641b3485185c22372097c119025d1ff653683690e39064e0c98a908feb0bdc17c824288c31054092812308c10dae1b585828fc7207c4384739941e1ce23f0c2190ed724942a2809f16251d76428834510f50c8e3b583450eb9009e013832317991f7609182508e172a9c5bf87bc8de71c2c38342638e3a098a374c6e907ce1bca0ccc0c903311f6e26584d7139106de0a081b68fb308dc1fe8ae0836f05bc0db81948fa71bec1a286f68fa322ec47280f912311f3e21f801a8f3b0f9c1618b5a8f0b00640474315862a0c5c0564509815a2904284475994de20aa39fc0470225103e39f840f0ff91cfe20783e70f9d14ee21183630a750c1656983051645093e106824e8aa71ffc3ea83e90aa604fa39ec2f10989187e1f2875888eb0d8c23a4553829e1a4a1efc5410aa60f7a2e1c2510f3a09522bec1df11fe26b22b1c4f506f115164928a728a572afc1ce4527844e29b2207c3e907ca1f4a206c449081e29d20b6c27902da10342078ac9160d0d764ff8a7a86b3053c1bf8b65167104ee09d81bf831a07040df845e843f0d6410f85270fa61f2c3e487cf06ba1cf41edc20f049d0d7618e835d07961f421aec3e507020d74216857d07d6273411383da8a4f158c3ee87e113061a2a1aec3870a55087e10f87cf0fa6260c344421f86b2158c3ec87dd0fc215143c282c307d2170c4b6861f0fb604a42b5857f14fe15d42ac8527043e0d722e1c7850e7e15a426d87870d1515161e587de8a5710b42a2852b0aae2ea22b1c3590ac6170c49887ea8b8709e41f48aff12660f2c40145638fce0c742b18ad906c226d43fe45638fce0c743fd87fd070e158c5148b628ac70b0c1f38ada86b30d642b187c887b70e042a284e50afa0f6c110457d8a8a11a42ab854107be2bec0c2814b132e1ba22b1c7cf0b861f541ea8ad908e6089c09387d307ca15fc50c892d084e088439e81850dd208dc4928a41179e02b2210ca0703310d661ac87e70fb22d1c49387ea86b32b2c1f484210fc21f8c16185850a5a2dec3ef8ad906c20d642078a228843108456c836107d215f456c8361100e2aec3fa4421863a09e41f48b03070215f439d828906c2151c1f5845d0842158a581c93310050a26161828895971f743ff831d0ffa0f9c4da836115b21fec2128aca95ff09e4161857d175e0a2257bc345165524c613c8926925b2d743e649098fc62f1c3ff424f8462093a25bc2270441096612c84b6917b242449883731259225644a88bd06e622e2579c2e105192b961f38a2282db0fa40b6453f87d20dfc29f4a7782fa22aa0a4c1bf029108e611c88fe94e729cc38e8a6c85131cec144874280830104034424388ba090a46cc07100ee2362149c3730525209e172831282bf010c0af418b87d229da02dc1090316016a2c0c2ff059901f603e8b2485270b7c06082930b01203e3e8880f04ee209a1cec37f029e0e72571c10b0225016e01780b901f2016a25ec0750342122a0f7c1ef030712f40c14ad597821c9254ec14f17122bd2514c36113691cae11b872a944f10a41b1845493b32764125494386a22e0a36cc43704be286c14b45398456250a1bcc53909de04a44ed86d906f1250e1258a27047d134e1f2885a826b04d40998942865f134c19741af8f420fb43d141ab835e06ac4a044c385e2130a0a4c417083a052250dc369153927fe1f48b6a93bf00cc50d49c5818227fa162c2cf0589268e1708a2891d302c4474499783b20652492c4371249042e08e810a91970fa44e248c584662eb2461c15b1466057a025c04b13bd0d564618355054a0a8414e88c49187268c46182ab054e232a461c997055a230a4d1c9a3133125ee579897a957b070c0b9416d84f20d140b64abb868a0b5618e858516da14b416a8358956b0fa427a4ab189b607d2556c42d139d2aae1fc8b229553089c41b450980c6022c068428f8a120a3a51fc37f1209268e51f89a2954f0f9437243938726063254dc3d10035130603a84c083cb07941344a999282087c4a54a8f86fe21624ecc9d903e92a362138a22951712ec0c04a85829e04fa27ec03904f613f4042496d842206f24b2c1d504a124e64b6893902ee2592540c0fb140529ce38e88ff0bdd0efe1df81c48d3729cc34d8aa914e609cc3464a7396322aa2538c20d049d161e2c3846085ab0b3c16a856694370aac3e18a1b1461129e07d8161094e280a537c3e907ce222a29bc3630a6d292e0a78a4b03dd2986021806a94ab) (ReplayFast.packedGroup 6 0x236c4898037129a228401682ab010628c201bc0cf128a069c06688a100a2032446d802d00e2244c057858b129e0bbc4aa82a5146211dc23c84ff017a121c240894b023204544ab88f1006e035c066809d051a28f421e8207027a013a146c0d7013a0cf419a828d04ae012a01bc0371239162e19d80cd1142244c4aa80fd019e25140d380510192236c03880af12ae0dc417881190b1503e648988a101f227f446f4659885e2d8c52c845e8caf144c58a46558fb202b21e4c3c9003513a611a88fe891b03b43e382290efd081622584e9027e052c4db820504410e7e1cf884f10f2219c41683d1100a0cb4447439f910a223c2468b17073d11d6215822f08e917ee05c858a8beb1e5c10f45f3879e087a2d8c42d08521e0a2cfc02f08fd163603a8a5c8547261c45f82a312fd15de33487248abf2efc32a4539885607d45f089dc89bf08b45da437981c20d1c563837888df08bc55641ad84561d9c29c89cb09be163423780bf023206b439e4157879e2a6a0aac15702aa00aa132c68704561b4206ac0d504ca012a29fc6590dc114ae2958af4869b14fc1a9834d0d4914fe2fc83450bf504f619a813c8a7b0b7c167855e826b087c40081350fad14ee50f882700d9149e0508a5a838b2af40e289cc871f0e3c0aa83a8896f20041b187e6891b053c36544598bee09e42fc42cb829e17ca136c26d05950c561a5894684170e544078279041507de13b82750f1d0636076813b887e0e540c6810506ee2acc0ec8251046608d409d843508b20c541ea413b83b2115c09d86ea831b12340ec810504a2052c113818d072a108c11f85710ade150c26b8afb03ee14fa246c39506ef056c082432991ce16c2182c2750741082e13a87de826b0e5409a4149828e05220dfc0c111a106de12d885483370fec4b24105820a066c118883700ce04140cd8305155608c453881b7037e08e44b241bf8dfa216c2cf41b780ce1bf438c8b2b14460d4c39b419b80ce041421f819b03b228bc1128251046a08cc2f78457062a10d41ea419b80ce06dc37e819b0dfa216a0dbc0670dfa1d0c595419b951a195a082c105031a0414033882b10ea212c5378af6831b066c0b6c16d150a1a820b6c18d0d5e05b4360419b87d21a844128813029e2f520c6c3e910b504160828997030a08fc2b884e3096e20da09bc7c516be14ea082c067020a04dc381885b0cd504de11f8571020a019c48a865b09e90416033872700ce041209ac27904ea1f92082c6fd11cd03ae476828c811b2f142ae4067878e0f440c687cf08720ca421f87d9020a12340db813507520e34046821d0416048c294892d00ce044453382f703522a8410d87d10be902360cd8529011a03ac015413581e206a4246843903e20e540db80f10dbe087445d821b125e255401881bf026a25a40a98b0f026d041619487cf031a1f6421f848d0dee06a408283a902de087420c841b071a082c49283b915a20d8422d8376820b10fc0d4827102090dde2238b2b0aee15e437d86db0a7a13cc1bb852713c51bde078818c820b111c0828b2a8db71b6c37246d392421ee444e44cf841a0952194c3d1031a1f3c194840516450df655787cc8653063421f801b046209420c6c0ed087e12341948997031a2a6a194c329078e1b4c191432981da0ca424684ce86530f1c2138443064627ac2b886f70fa613b437c827106520df20c6c8c50319209e065819c8df31bdc57486f88efb1df433d414182821b3232dc66307d2196a31dc63b1655207620183548c772dec31d44638c8a0b0c31942f985f20bdc23147b99242229c0bb88b08f6b20a443182c311110f7e1ef8afa8327011c0c9467f8d0219e433f816d0cf50c8e1918b2a8eab2d4c40e43238646288a29fc7750ebe1db40b6875487bb09e429f4315846608d418a8b2e83bf0f74484412183be26b409084628a0f00c42834737884a192a381c7030e4d0ed61bf83b48647109421383228b27164c11587368ee32dbc1f681670b2109be20e826e8e872a3422045938f7208a43b844538856114c55885928877279437843dd87ba10ec42445b1951a1de22d5c5b10b5510ee139827710510f7613a827710210f163a18b8507b90e4621d839107891d963da87648e8f1d1c36747cd871e0ea2208c97308211f26453829d11491ed63da88a90556257a3dac2ad054e22920bdc7b51166227c0bd892a8f6b252453b89228893286c22442a9927605e415489368f2f09fc1aa478b874e0d523b2c8ab12c20aa44b34753816628023a7c23308ad1d2e4558961053e258a2aac97b0aaa25d445c426f883609ba3a3c69f05861ad2208c41112ed1556578829b116911260558a16882322ec14f897c873315ac2a3827707321044224435d82fa21ea076c0ed06ba1d541ae80ed0eda1d7c1a2816d0eea15543a38273078e1dec4f7857109da2ba43b2455586ba03b43b6875f02da0f443ba40ed81da0d743a5855507ce0d745118425078e0c8a3a5c35d01da2cac1f3874b078e1d4c57e874c8aab1d2c1a2874e88832da43ad40ed86ba110421f85690a3e110c595842501da0f34191444187ca0f9c3a8437d86fa15921aec55506ba109c221857113ce15bc26b88dd0dc90d7641385550f2e109c2aa87a30f6a0d14220857109da0d743de83d10f1609cc57487ae86fb0df41d4479193e222822aac79111ca)) (q (ReplayFast.packedGroup 6 0x254c00288df006a253c15082e100ba0b4c4a8826112260b8400288df006a0a8402e82d312a202dc01b8375138a1464255812d02320bf44ab40499512012413083d1050d021e00288df01a600dc4aa8a03015d018e0168a0d05e6021c4a28a4300c5021e08a802d141a03144ac8037017e04b44aa82c7129a001446f80d3006e280c1b8849312ae13fc19d8087129d031601b81bb038e25141b2894a815f0b1c4a640a185da1254501408d85a60a0402488da81131cbc264853c806700cc518404193722282002c00500820a6401b811111b60afc2ad88a0810f0bbc5734065833e02b2002c02d00ca22844a98913011a255c043894d00820a64044800511b50226060803711d211e4240808901410016450808d12ae25544a98037021a23c408a816109560cec002894e811b25544a98041005a01944508913053202343e1408792aa00b40438957122601944ef88a0810f09c4020802d00ca25c2041c5c70b9a0d142e5404d8fb607a2020c04d129a255402088a1055606f40d488a1006e156c45788da80bf0f542048086809b255402688a10106253c1528037005a1ca4130895100be1fdc46d8505021a12ac48988f10f8604544ab816100d318144a9404d809a00b40344083809a097c140406383722a62020c02d0081017e152825d05ce2bbc4744037806e244a02ec0b7061e0212027c49b01fd00e616c84fc806f0ee4450802d12aa03ec03288de805b05f446d80c7128a00b44ab8913006e254c1b982e3010600e451a84ac807305f446d80c7128a031401689571226046401b895306e60174057809f025e04b412380f71296081c07c402d806e254c016894d009e00e4450872f08ee13fc4d180d68073035c016894d018a236c01c803712a60b644d1850109020642027c0f7005a253402e803712a60cec4a782e101b2297c4aa8207161a252c02f88da805b00dc4a9802d05ca0b840278958805b255401680631142035407e891280c700dc4a9891306ea031446d80cb008a017420b841d010600dc4a9809d040e036419d8bcd129e018c08088df006a24f44a88261060e075c0a381970ddd035602e803712a6027c45089130676253c00284ab02c2045406d88f0805b244c4a5802d1142032c022825312aa00b445080cb128a091c0d2811700be236c038805d010600dc4a9809f013a0dd406a80f701f6237c19d89fd129e188402a825701d5035603885bd0ea500b608b805f11b6020c01b8953005a25541ba80bd946211f42558a4480bf020c01b8953015e031406388a1128a244c123811712aa017c00180bc80bf0dd407e81311461017601b895300be017417282e105be25644a7895106660ce456f405d92aa0574450891301fa00dc4a9837508fe01744a6815d1142017c04e802f0062237c48e833d066a035205ec051017a195a02ec95502ba22840be88db122603f402f833b00b905f6489815d114200b44aa805f010600dc4a98a3108f212040d0894d037e05f20d0c15d114225540168083146211e4240803704d6254a0aec15d129e0cec02f415d818a236c4aa805f006e254c0ae894d034206fe16980a0834300dc4a982e11226255404188510a2e14542818481145a064606288db02fb02bc042415d9226031446d803712a60b644dd8850814322b44a84087874e1b3202ec0c51142253c04180af0066017423b803712a613fc4d1405f80be00dc4a9895706e6244a02fc95700be253c05088db02ba00dc4a982e301060ae428b85150a06120404387f712a1021e01b8953015e021c16c858104c225320aec95912260154041803712a605742ae85170a2605f429883f506cd05f60418503052105764898071006e254c04181be8143017c4a7805512ae020c01b8953018e251448980a112a201dc0ae8959034e06fa0aec95104ba244c0638945018a228402a803712a6255c04183eb02fa05744a6417d85c600cc29e82cf0b12145c28a829302fa13e428681a104fa0f7c162415d92a209744898119018e251402a803712a60b8c04180af02ba250458584bc82bb01244a880c7018a00dc4a98243051a06440ae428d91421b34283891c8487097401b895305c6020c57740a1806e254c1718083015e0c4c4898055006e254c17180830a2e144c28180a1163e21c2050c0c7128a028c0d381a112b22cf44a0405f92ae090c050803712a60b8c04183370a2e145423d84f90a1a120402f8945018e032c46d8913114200b4518895480bf00dc4a981a70342256402f88db04d60a3202fc0c511422564041803712a60acc4a68033059e017c12d82c504fa05f41ef4337810600dc4a980af061a0b4c46d80c70c6e2512121c03712a6255c171824311b6031415c88a1122600dc4a98083015e0cdc1dcc0fd12a90cde02885170a2611ec438800300b90ae6041803712a602bc18942438486244a146c2b31299090e4ab811900e200dc4a982e3010602bc12184870a260c3416980a08487020c02888a105721722041c03712a6028c14c8955054e0a844a6894f04be090c04183370771090e01b8953027b255415080d78676253a041c03712a62554153894d055a228402282a1129e097c04e862112260dd40518a6307820acc065808304a6252c23285928143099c4a84083813e028404e86210485013e159894e806f00dc2018958806f255405780cd0192) (ReplayFast.packedGroup 6 0x2da060c6270182087c03d862907ca239a060c627078e188c2128a2307ce187205ec3e9150902e61a8834b005902de05c80b7069a180a05bc3d3016e17f42fb808904ea02f205cc5f7016e17f405c83d301120fa41cc85f8817b249c30040b98c0602dc2fe85f707d217e422c840c816f0f3c301806702960d341e385ff084a0db2057c0a9015d02d60b182a8806300c41ae40b387ca0e02058c3e705b502be05587f481430d1c42c82791681023647f819a811301f434583cf079601ec34783dd0d11021e4de8250810b038438a407d80fa052c34484450d2101f6348869300ce087c03d869508461a6c4d8407b80f601f43a280870f12083c04281e703ba2a1c21d8568810f200411586f1081e081203ec801045e01f43c480890996079c0a5808709b2138c1108185132e1bc2043c087100102260f884d70111021e043807a80fb023440085910b32279c27184f303ce269c03e89e8811b200459484b70fe1022603d88010e8a021e346846f07961fea042c14b041e1a341e586f103b2043c4cb89f1028101ee40087ff1456052c03d81050f1101ee40087ff0846110c2bc84f31456052c4e5807b13d101f60a5807b830a07240ca86f080d32f4c3b74065844e2ab2031c3e709e901760c181e680b7053c35a4051829e180a024c97d122e22dc4bc80fd08c6194a022c9bd05461bd2020c49d0f1500fe165860c807b0594002402d807a00b441d403d8d4a053c5a6883e8073298429d403782ea2c840ca402d879e00b2019c3d7091d00b641f802d1082288c212883d078e00ca01ac1e702960652019c83b10b61a92017c231106d00b61f3880a80230f2c0e2400f8ffa160a003c4250b6100164898037000e0464016895301820dcc09684a9002200b44a9800f129a00bc002803512a2097c046402f805a001c4a98373018200d44a882e9023200dc1888bc5025900460168953129e00441508954802300d44a8825d0a0600b45798952801f0014016801111b6001c4a98373006a254401b80890f210016003802d12a60dcc060803512a20ba400288df0532003c4a6803d04b60b3c186851709f21ea44aa400f805e253c14c802d000e254c1b98119000a237c15a8955001e2282017c299005a001c4a98119006a254401b825d12aa2bcc28284ab02c100b601a8951005a2534003800511be255403180d306ae2a042508108805b26e4450802f11e201ec08e89550172014401a8951000e0ba408c8077006e00b41b8803900ca17ea017c8a10172001446f8051006a254400382e9023201dc01b835700b6042425180b51492129409581cb0109003e01780bc800f255c01a8951000e0b9c06b400792ae001c4ac802d0082252c007803f006606ac092807c807f255c02a80d6801f030405f800e8067001c4ac80411296255408b803512a201dc24384a5006e0d940b0800f928a101c4a9400792ae00b40038299027a01a2003c041129606cc08b8955006a254403b800511be001c4508051005e02e44fd8a30800f001c4a68041129606cc4aa8957005a0cec4a78055001e254c17b82bb0631003e08b803512a201dc01b858e800f01044a581b3022e255401a895100ee001446f8037065600cc450800f000e01544a7804511b600fc02482cf12a60adc2e24049806a254412d800511be00f401b827b09f61264072404585ae293a007c03512a201dc4aa80411296045c0d980331142001446f800f007e236c05982d7127e122201fc29913e1003e01a895100ee2554020894b022e06cc01988a1001e0304059804512a5003e01a895100ee045c0d980331142096c00288df065600f401b848b09120bac24b84f91422129413d82d711b600fc1b28a03128a003c5528187128100ce02882ab017227ec019404192aa255c01a8951000a237c016812700920bdc54b89410082253401e832b04b601744508051055602e4019847908f613dc13d82d711b601e452b89590b1a0454031405d92ae012417b802d057e0c62020c0490082255c4aa805d054a035a02ec00511be00bc4ab804912aa28c423c848100ba02c446d40858812251202ec477097e11ec05c8051024e00b417b8a971282089c01a807914ae291c4ac8acf128a16345498115044501264aa800511be00dc4a983750092167c45040498022236c4aa895306ea03044ab803512a2001446f813d00ba253c024894d059e02140434049857a0122043c2cf0f610126008804880bb00b403c8a5712b2049c01a8951060201740568a97033e06e44a089450186146c0db8535129a0fdc12f82b514a1017601a802d0e62049c54b8ace809327c446d403584ce01744ab8955129e001446f810b11e2034c01a88db006e0284024894c80bb021c4a68913000a237c4aa810b11e2034c01b8a03092e04542538953024a0172043c0350092236a042c4f90a2e214201ac03500c7042c4784035922600d44ab8011024a017424b808680bb12a4031403592aa00dc059811906e2004409682c70952253428182ed006901164e088da8073001446f802f006e0bcc17a895108da253a01ac267129d00464a980b7000a237c01a803712aa01144a682a7065609ac01c848300222a52022c95512a602dc00288df006a00b4057825f018a254416982df010a01742428299055a14744508311008a282c1b7824112ad031613380af92aa)))) (q (q (q (ReplayFast.packedGroup 6 0xf3442f407183ce13542bc8071102a110a038c06f01da2be41a983d101e21902037ca5310b6288c5958815068a1a8a036c06d10ca01bc1e887ee80df01c435b806f10da111c2b889e700f22bd4432407980de0a6400d407782ca1d840a78a8a80eb04a407080730936250a039c0e1158d01c6037886d069220e2037c3cf10ca01b641c86b700da053c4368bd510b901b61e987ef04ee1adc57a84d10a8e0f2c1ce886880d701240af405190de1ae40b28768806b061401a404787d204fa005c00b0c661914324865307ce0b0c2c2857f0a5a18f418e8a650abe0f1c00e839f0ac2184a014c469082626cc265839703cd00361158204801718cc32786530c7a0144465400380d6002c00181570bd5002e00180790016155c28f823f088617b421280f4801701e4001800b0ba6003404385ec801b01e421f83c8801701dc03a838707c60f841f385d68007020c03c806d048a03b403980750006002c085820311e9002e03c8443084a042c03c806d048a03b40f8800b012e01cc03b807511f623bc5c58267123605ac47b88f911fa0a3c25c400382162894014807900da09140768443084a174c0f8800d03120e4c0018267167e2d0a001c00b0006025c039807711b223ac479818f02d6240425a8177095d003603c806d048a03b422184250ba6024404c8095012e01cc03b80ab046e06d41ff8465008e23ac48088f302ee003419d8906808f099c56e8b42805301e4036824501da110c21285d30e56281c085807900da09140768443084a174c21c806f00e601dc038807511ae23ec023802904d901b603680c100f2020407980f900f2020c11f80c1010217b455580b481f3053c03c8083047e02042d4802f0b39030604180c100f103d61e385d281e704ec04185b5084e110c03c40c1878e02d65b085d2810f020c11f40818b7e0204041ca7d0ae1020603c8447068a16ea03cc0790bca14bc039807706be176a03cc07900d701cc03a808100d6062c2e8406b80e601dc035408180e601d40c585ce80f301cc03b83cf0bbe29e4273852d06be1762036c07300ea0512035c52f06bd012e57a86a080432494010404994660672022c5a7007a16da020c77710e6218c23a888c80530b2417f8028805700740ab402983c2078c015829504120e42010ca410339007600f82390fb224941d3892d003e0e9c033801f079e0e8c3db8b8d04e200741e884390afa1c7c37a849f14d6107456883610e1a0d0c5b685670616206a00fc3cf003e0104079801d124a0b241e880f114c21f641e38029004208e4022801f07a215540a583c70092012c0aa86e90c75012e1c68bdc8093155409f82dd0fa901160ff8965043901063ec801f078e00a4010801d047224941e8806707520f3c20c838d059a01044968ad108b6102c46380f101e628140d48045000a15540248977043609644974041887224941d4841b079e1f641e38029047225940fd402982de27dc3e640218042100c5704021803e00741e88021018a033c066843901e203cc502840308ba0cd420f8411074a1b340444021818a03240678439083a106c0f183a908060484181826f0096044a00ec01f018a0f1c49283d108721b6414b8029003a0e3413483a902b200840a480268043007c1e383d1124a0a5c014801d0db20e341d4815904722904062840b03822f3a00fc09d124a0f4418c801f079e008403585c10bd217542e6820101e2166a010c7d900420f1c0b783cf00fe2c8c5178405156e019c2f485e70be217542e685a705860c2c49c401f803e25b4074401f8b562b040e4809d002e0f4403c80210a5228bc49283190046007c21c83c7080a271c22f8227008217342dc808306f501ae033814b027d009e2048198803306f41098019016e009c01680e1079e0f4c044869b01720cc2013c3d3003201ac1e781bd042602dc0448351086609fc34d86970616267c20185270796009c4d081730d5229a44b083b1133101ae00c81bd042602dc070808906a20f3c34d833080bb01b403580a313f100661e58019037a084c1e783d304fe02d4043805d01020d5420482508103030403d87df0102053c10581ea80bb02d41e98433037a084c04383cf0796009c07c8a69052e24a4120815b015605cc02e817b0c1e020605c87f3068e1f7a02ec1bd0426021c1e581c902b609fc02e8081029e1c8205ac3cb07a6009c2188433016a112414b40b5837a09341e980b48103020405c80f501f603f40f740f584fe242c488890d121e113c09a408184fe227c040893700b204d2054c42d09ae07e200cc3d3079e09fc00c80a9016a0764204835500f610ec54240b5886606f421882130fba27f407a8325068209445718b1d13ea102a054c3ab004e06f41098433052e03e405180a901fd01760ad80c1007e1d9402e80b505560ab449a40ff8c0e27f407a8785022503e64948a69165d009e21881bd042610cc0f2802680330f4c0de8213143e021c56b806b023e00645ef4043833a010c46140eb8e961f2415582a512b9039607289a513420a7c46a40e581ca266c15288c881cb0a7415588ce81b71f8c40f83e9104102b62f780ad08be06e420540d9960222e206bc405139a06e432c40d5977208b457681770a71034e13b81ea819703844e840c7969a1db2062c92504721952060c625018201ec4c180b681830f3c06040c3829e) (ReplayFast.packedGroup 6 0x1d8a042c085001a04a4033814f08010216006812900ce02143514095845a0b42047c351003501d61ca8067009a01c601a80f90005019e001806d009200d412286fe801b182c321862b00060034036804901cd00361f3800c809b0134033808f13ce138c0f3814b00e2240c3054071815e13c2033c22d0006137c4ed80e109de279c1e780711069013611685dd005a18fc5a480e10996279c02689ab09de2d145948249049606c408c82f1017e025201ac03500b6019c00186b312da20d403a864080cf03a4001405b879e000a01ac70f000a215a00fc3d30007000c02d804500d9000e02d801f01da000c02d80130ae2279c0f3814b00ce0402001c00307ca026402d4003806a007c36e805b021200d421185ad000504262268a9b0e2200d602d80130af213cc2b884e313ce04244f481c9006a2f92084c7af003f016c00f813b002615c42a1810502962bec55a8818803f016c00f8a9b00b6007c036810180b6218411f857100c6205a02dc10110c6016c40d8101008e218a080c0050e2d03fe13b801a81fb15e4279857109c6046c4f484c717c903ee1e787aa81f30f3c3b140e987a6006a069c14f01a5039e1e7864081b329bc4158afb1061021e275808700a607ca068c0bf023201da044c2a7003501ee1de83d4804b0d8c068401b80360f2c012807b01b20222048c4f50896164404840d981b2053c5a6880281b3022400d83cf00f6103c54e40d1863a210a062c14f067d02be26d80a6815b13d4047c4d9014d00961e7801b815e01ec04780ad00f6009400d40af815a06340098571072a103c27a40ad8aa6001437a408f803a006a045c0451092022c3ad86a7079621140b2880d108e0f9c054857e81170114424896d008a21240458433019d022e3838639005a04a4353808b043e00e402c80b9112d022e02283d310910116022802480f32b0c017406181b613d202fcbcf08ad00be3ec802e808b03c40098571008a007427a86f3158a18341f28610808b1f64074802f818a249411c81db00f100ae1c5838909660052012c0ed003f007c079802a803f00ac00e802f0056019c012857d003e039c39f401f8056019c012857d003e044c0fe808f0af6064c05183d100560f1c0158067074e27cc14b840b103a011200fc02b01ba0f1c1e880670296011400f834f03d9007e0168349003d01163748322805f10fc10c802b00ce2adc3b5402b89d20ddc21b804500560414561802f00bd00ae17c802b04a1017e11980af140e1bac38e4045906e2b0c02280a30bde2cba022c1d10e3a022c068843f0b8601844618104805f00bc1bb402b9586074200fc9ed06d900160ab80f3000a0e9c015801f01d900ae0ab83cf01e600141d3814b07a20f1c1cf805f005620bc403885310d6079c4718273157100ae0f3813f0996011401583e709ae1e1c00f875680bf21f4222882280571e641f387c6800b00ac00240458d3e0f9c3674005879e03cc10b83c707a2017c0228005138627c40ce405f877e05cc5908596800b011403383d1079e0f1c056800500d2017c2d3801b033a10141b5802080bf00141cf816500be1d243ab830b01b102b6022806707a20f3c1e3800500d2006c04582fb1512044451e80ad124a0c62056c8bd112a05e444c8747130101161e881d3078e0f3c033839f071e05c407983a9042e011420a801b011611842f7845d0c0a0da405640f381e6055a07ac9f1021d03ce51781d9013615141e882510dd614cc503837c81232d1459482f1045a13cc26a84710492092c0f389c9017e046404840ef930a0602067c0cf0f3e0f3c05ac0b501da1e9205ac0b5019e00743cf40b5805a1e9c05a83630f3502d607787a50f4e02d40d78b3081df0f3c3cf80cf8f460f9405a87a1153a19ea060c4cd002502d61e3879f01820f2c3d280130ae2279c05a81e681830f1c3cf818d07961e9205ac14f0cf502ae1bf842d0ec213642a689cf1756241204dc23307fa29b204cca130027004c2238443084a08fc21f87f9079a1d72009c4470886109400e8013005a0d2410f83cd10de21dc4c186ba802700742238443084a08fc21f8345069e1f941e68013012f1aa44c1884c8007000c0d64031800600c204ac00301350246001846a811b000c23340878006124200ac003002901de00184c4806f04e401b404980ee11340248087177a01944df82110c16034c3824087889a01944df82110c160d443874077889a012432f8bbd072a056c043837f00ca0f2c0e286d70ec210b403b81650a9a0edc1528922810f0f2c02487128107295456c4081846a20da021c9f100850126024842f072a2494561807d015a2904045804301a101f609188fe80f324b4045842080931134032829901de149c03c809d019e03242108020804f0a64077829900f20324067809d164e25b40108403004e01244e6823b131101e618c8605166d01c657a86a280df006454f406580da0194037821f07a60f344358863073e1ad41f28a9c80df0f442f987ec80cb10fc037806500e20f1c3f484250dda01f45b0856f09ae00bc3a08165155207d2038c06f07a2019610f806500e216842f084d30bc50196127813b0d661d8c2b9856f09ae1c441e6883700ca217a038c071046202345914071887e1f82037c06f043e1f2c033814b027e0f9c3f5406f80de01c40a58067102e21841f38a23084a)) (q (ReplayFast.packedGroup 6 0x2c00e802d003a005c1e983cf0022022c4b6801b085e2a1405b80b90ac5007600b83cf00f2004400b842f079e008409f837912da00fa00bc00b0046007400b4023800a2b0c017800a8023008c013801101d200a4002800d010a0f7405a40298046018c013c00b04622c8c20282508047008c1ed800a80470f4c00d802303ee000c067831d0022002c0138b73062a25b430c40278a4214942a384d503ce053c3418a8f0cf1008e01480cf00060f4c1e7827f00361ecc011834304e60c2c4cf8027135e186a014c00b08660f3c370800b079e10cc29f80290e162d9a014c3cf0022009634187bb13061f02011c085079e1e4a010c96f027d002e005842f00de002c1e9801b0046000c21783cf002206f40e2802500fa161c01980430206042c01088e1093e0a12010c3cf02b6008400880eb103a039432e86650cc6198418e83ad075e0d0c014403383ca0902012c02301ae002a011c01900150086028817a80170044074800b00ae02ac010803d042e001c04d40218022070a005c021000a0194010800507a2019c00d800b065a000a010c00d07d20084073814f000e012402582290409008600683e900222d9c0744011878e00441e58017801a039c5a68032802300441e5800680230fe400883c7002e0f2c2058ad9079a1814064809d001a020c0198b4d0296008200bc0170796018200bc3cd004600441fc847315b2005c20585271011005e1e580e70196056c008847315b20fe400d800d086a005c36683bb07860cd40a14023879611cc0ff8216802f0c1402b4011879a249400b83c707960034239801b0392089c0418a4103aa032c07383a104ea004200bc01b002e008c03f809d014a0c6400183cb078e02bc00580c1001a0a0c185899c80270c2c00d4011936e0212007c14f0095001e003800f061203cc069800300360034005873b0a92144429180b1015a2edc040400f83b2001c079827f001e03cc00880f4801f102c03d8034800f002c1e680e9000e2cbc18b800f00060104012400f945e003a003c1d9106e09542b68837038e28bc003809f01461422003c3cd106e076412a820d044e03cc00683eb01d2059c2a6861f0b2a28bc13183fb000e0ed403480130006289c144805e804b01b4079800d03b20094035404181e6260c006402586c61dc2009c0f3001a004c0a781e709a2151c079800d002602b41f48b4f079a03a2005c00300ea0094019804d018e002c03b835b020e08ac005807700e215d44e8809901ba0104089837506562e3a012c04501b10036006802480d3003403440e9801a0e7a073c00d0aed036e006826481b300343aa40d3801a077a065c00d15a9031e0068b32818300342ea40af801a17a2056c00d102102ae0068756813700343804099801a20ba042c00d0f310206006882280ef00343e34075801a214a038c00d10f901b600686be80d700343684067801a1c32032c00d0e3d018e00686e680c300342d9405f801a20ca02bc00d0d3d01360068892809700343434049801a19da009c00d0d59002e0068003002600cc44980f303b221f44298755019611d400584cf0efd0116019815680830034019887d1126000c59982d4806700342f88033005e1cb2019c00d0066123402080050e59010600680330f8e01243964033801a004c2f8843703b220dc040809b0e9e017c503822480270034396401193e21274035400d808a055c008800d008a041407680130ae2012c01987bd00c61e4a019c0130ae2012c27a875904562cd40014011808a012c43a842301b6288a006c0450066015c0a5804b01da0764001800d0882109c12880410886089c026400d81da052c02580110ae215bc2a189ab0652036400680da806701141bb80ed002615c427a870b002615c4271804b0e4e1c8c0198be480970634022804b11ce05b2025c0130ae2279c02283e500c20fa4025406180c2004c2b889e7072a079c48a80fd0cfd0186082805782960302028c3cf00ca1c641e783cb00ca00b44df80b904ee0144108852b0c8d014601682770ec212ec030815b053201440e2817f0302247c0e48057054a1b64369406586860f3c04583cb017218244b6870901561b52028c051018e0594032406192de0d0c03040658e360d0c3844061829e022a021c92505322b0c5208043004e17d202dc2730035013659a80610ae101065108778804b016c078804d111a1ddc117842b10e6000c0208849004a1b8c2c884e304420f64444405b8016000c43989af109101364248003063a10dc439882911121d543da832d136a15ac00d83610ab20f3422e83eb078901263aa8204806b0d54160801a802b05a400a401f817e01da008c9e1135100360ec81370007000c1e78035001a1eac00f801b001a00d433e800300221cd4067827707961eb40b2839d0152150201ac0190005004600180190006003433e801f0036004430b80cf0696034c07d401192da000a006c01100060124036800d015a0fa40628698801b000c006896d002219bc0a780470e99004602d8857106a01c4008822d089a07c412280030d661c441e983cb0036217c01b834302ca08f44ad401180060f3c42b806d000600341e7806500e21c4400183cf106a1acc14c81f1102e009c13f8011079609cc185879512bd0036033800d000601d40268035010a00b41e9801b0d6202e40694035806a) (ReplayFast.packedGroup 5 0x19cc4c1877a8003003c00b83ed0002002433a87750ebe03fc2954009801e00cc1f683ab0022006c00e8009002e199c0ad803111361c8a00ec3ed002208ac02c401b87da0044002861080230fb40028011016e005c32680bd0c6100461f6801700221b141bf869d00061af405086aa8023006c0198010803700741f680290062006c0b1801700620fb411580ef029e01ea014c22b00c900760028038803700741d8801b1155007601983eb0036234c19d88cc803700bc1158070802300c41d58009009a2302004c0050dbe287402e8028800f0fa454e400187e60fd42148001001208b4003805302ca007a004c00100120d641f68064801301c40008011076202a42a08009151e0e74037401186fe10a400883b70aa211c411781f480230dfc0b2800f01fe0c7c190896b02a2023423b8011160e01ba008c5490a96142c26a81e916920c9c01e8a370035002600780ff00e100060f883ed07e60fd41d5844d07d600040b2806101ee002411680d517b6010426c84db0232279c27184f103ce09240a681c9039a007400b803500d6102c0088037114500d62d784c10441002600b807a8003000400b807480030fd4214822d006a0004004809311020cfc26d815309e212c40e78248806b08b41f983f50852007e053847109b61664278845504960344124400786fe08b4214804103ea14e408c84d909ba136c4f3854f09e22bd41db824900aa007a002c005000d00ce0ff8006805300a44c98995006a263a014c033132200a44c64033811200cc4c5406180c2001a02dc00b0095009603880ff00b601b200cc019004901fe00c8738800b0844002407d8862001203dc0190f7901e600c87c080ef0064399407580321a02038c019019d01be00c867880db00643c9406b803208f2034c0190f65019e00c861480cb0064342406380321eea030c0190429017e00c868280b30064372405780321efa028c57f09ae08b45568090809f003c047404d805e023c016404b8d5e001436080030d420c74007802716ea0f3c3634045800a0f3c353403f8efa006600c800480470f2c002401180220012007c3d3000900360708073009d001e0de8005800a001c0064005800a0036022804a800b0114006800b027e081406d8005007d0036022844b09aa008c006800f03cd012e09f801701cd01260b28452808b008c06c404380b6009c57440418856276201fc14f0019006e158801a807b0abc00d40358536006a019c2a1003500c602c801a805f0d2c00d4029853a006a013c3430035008e0058a9a8043022c425401d817600c200bc00b02ad004615f80cd142a06f2005c0230016005c1e786fc8017))) (q (q (ReplayFast.packedGroup 4 0x38419780028053005c2d1807500022d144ea859113ce07a401d80df000600ac18e8028806b08b40244033808a001e0198071000e10a400080350066001c0008429089a1a5c1f4803f13a500d60a7850e800f00cc00380348063003c018403580161aba003c00b000e204a019c039001600cc0708005006a0f7431a4035800210a401980050072038401a814f03ce143c26880670a8e2a3a019c00b006a00cc01e89830f0100f61ee8001085200d40a780330a1e01da01cc035001e0dfc07f8a4a806b00d405b800f006f038407f802f066100d6019800507ba19b2019c00f01fe00cc216837f006a159418e8002806b000401a842d06fe15342c883b3168a0a2c01b80b300c900de03e831b15060d0201ac7610a9a28fa019c0ff06fe002c025814f12d500a60008bc31791007e007802e803b0d8c4eb401b83d2132c26b80a6802b04cc00a400980460024000801b0d86220c0008063045a01441eb84e1149a08840bb84e509b6272200dc0090856000400d85a500be08b436483f107de007a00dc001001200741f280790036002200ec001089a2bd40a784d10996151c4d58a1913060e6c03f838513ba130c43f401b845a000457a814f01aa132c04a8b7905e2135c08c81a7017e021c4c183f680130004004801180461dca004c0010046) (ReplayFast.packedGroup 3 0x240038003029e03140008b4d0ef5000e00280010ce6169400d842b15d62d144ea878d01c6037c0d185910006005418e83830ac900360008010800f008c00c8001800e000400b800f00e2002c001805700d201b4012802700260072000c017001a001400f8007004210a4000803500061d6c3b4836308a216442768751001e010a010c007001a001400580030ef2008418e888b0eb22b32006c01f000e002c00b8029005a008443a8129068e00c4006402d88520004019802d0252013c29b8002806700040398591154500a600b800b000e194432680030f3a18b200fc0070066016c00b80290ce2001405b801f0057)) (q (ReplayFast.packedGroup 1 0x30c023862e800f00dc002c0030002192c017802a80070004001888700b6260c4484003800a001c000800900061b0c0068aeb13aa05dc3c64003800a) (ReplayFast.packedGroup 0 0x1e005c01180010006025c4224003801600040018005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15602 : (runProg 6 (evenMask 217) (s15602,get4 s15602 0) p15602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h22 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h110 h116 h117 h118 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s15602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5697,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1374,(R Z2877 u117 117),(R (R Z4764 u84 84) u117 117)⟩,⟨⟨Z247,(R Z5852 u112 112),Z247,Z247⟩,(R (R Z1760 u102 102) u106 106),Z3373,(R Z5121 u84 84)⟩,⟨⟨(R u75 Z574 75),Z7347,(R u75 Z574 75),(R u75 Z574 75)⟩,(R u71 Z2021 71),Z3644,(R (R Z5266 u22 22) u102 102)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z7754 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u57 Z2512 57),Z3874,(R Z5505 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5734 u102 102) u112 112) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z3018,(R Z4842 u112 112)⟩,⟨⟨(R u71 Z321 71),(R Z6808 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1823,Z3445,(R (R Z5147 u84 84) u102 102)⟩,⟨⟨(R u71 Z746 71),Z7494,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u57 Z2093 57),Z3712,(R Z5298 u22 22)⟩,⟨⟨(R u7 Z1132 7),(R Z7814 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2586 u52 52) u58 58),(R (R Z4160 u84 84) u109 109),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5772 u106 106) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1604,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4877 u109 109)⟩,⟨⟨(R u7 Z343 7),(R Z6852 u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1866 u108 108),Z3519,(R (R Z5177 u84 84) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z7568 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R u107 Z2236 107) u108 108),Z3775,(R Z5446 u109 109)⟩,⟨(R u71 Z1171 71),(R u116 Z2647 116),Z4464,(R Z5643 u117 117)⟩⟩,⟨⟨⟨Z178,(R (R Z5824 u109 109) u117 117),Z178,Z178⟩,(R u65 Z1692 65),(R (R Z3260 u125 125) u128 128),(R (R (R Z5066 u22 22) u84 84) u112 112)⟩,⟨⟨(R u26 Z456 26),(R Z7114 u108 108),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1984 7),Z3589,(R Z5241 u22 22)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7608 u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2401,Z3830,(R Z5471 u106 106)⟩,⟨(R u121 Z1276 121),(R Z2744 u61 61),(R Z4628 u109 109),(R (R Z5668 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5707,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u75 Z1381 75),(R u120 (R u116 Z2923 116) 120),(R (R Z4774 u22 22) u106 106)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z5858 u117 117),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,(R (R Z1764 u102 102) u106 106),Z3384,(R (R Z5127 u84 84) u102 102)⟩,⟨⟨(R Z621 u14 14),(R (R Z7401 u28 28) u80 80),(R Z621 u14 14),(R Z621 u14 14)⟩,Z2030,Z3651,(R (R Z5272 u22 22) u106 106)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z7765 u28 28) u108 108),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u57 Z2521 57),Z3878,Z5592⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5741 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u29 Z1554 29),(R u57 Z3029 57),Z4848⟩,⟨⟨(R u71 Z331 71),Z6813,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1831,Z3471,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨Z777,Z7515,Z777,Z777⟩,Z2145,Z3735,(R Z5305 u22 22)⟩,⟨(R u7 Z1141 7),(R (R Z2611 u118 118) u122 122),(R Z4187 u84 84),(R (R Z5625 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5777 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4887 u112 112)⟩,⟨⟨(R u71 Z364 71),Z6862,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1921 u102 102) u109 109) u117 117),Z3547,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z7584 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2256,Z3782,Z5452⟩,⟨Z1182,(R u116 Z2695 116),(R Z4485 u112 112),(R (R Z5653 u102 102) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5831 u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u65 Z1700 65),Z3325,(R (R Z5071 u22 22) u84 84)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z7141 u108 108),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u7 Z1992 7),Z3596,(R (R Z5247 u22 22) u102 102)⟩,⟨⟨Z940,(R (R Z7648 u28 28) u108 108),Z940,Z940⟩,(R u107 Z2444 107),Z3839,(R Z5488 u112 112)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u62 Z2789 62),(R Z4668 u112 112),(R Z5682 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5715 u102 102) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1430,(R u57 Z2945 57),(R (R Z4780 u22 22) u117 117)⟩,⟨⟨(R u7 Z302 7),(R Z5865 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1790 u43 43),Z3390,(R (R Z5134 u84 84) u117 117)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z7410 u80 80),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,(R Z2054 u56 56),Z3677,(R (R Z5286 u22 22) u109 109)⟩,⟨⟨Z1108,Z7777,Z1108,Z1108⟩,(R u121 Z2547 121),Z3882,(R (R Z5600 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5749 u102 102) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1586,(R u121 (R u107 Z3047 107) 121),(R (R Z4855 u102 102) u117 117)⟩,⟨⟨(R u7 Z335 7),Z6832,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1842 u52 52),Z3491,(R (R (R Z5165 u84 84) u109 109) u112 112)⟩,⟨⟨Z783,(R Z7528 u28 28),Z783,Z783⟩,(R (R Z2162 u46 46) u58 58),Z3750,(R Z5312 u22 22)⟩,⟨(R u7 Z1148 7),Z2632,(R (R Z4240 u22 22) u117 117),(R Z5630 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5782 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z3232 u61 61) u64 64),Z4893⟩,⟨⟨(R Z386 u80 80),(R Z6874 u108 108),(R Z386 u80 80),(R Z386 u80 80)⟩,Z1927,Z3568,(R Z5192 u84 84)⟩,⟨⟨(R u26 Z884 26),(R Z7591 u28 28),(R u26 Z884 26),(R u26 Z884 26)⟩,Z2260,Z3792,(R Z5458 u102 102)⟩,⟨Z1210,(R u120 (R u116 Z2704 116) 120),(R (R Z4523 u102 102) u109 109),(R Z5658 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5839 u112 112) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1712,Z3337,(R Z5096 u84 84)⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z7322 u28 28),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,(R u7 Z1997 7),Z3616,(R Z5252 u22 22)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z7737 u28 28) u108 108),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2461,Z3859,(R Z5493 u112 112)⟩,⟨Z1341,Z2840,(R Z4716 u117 117),(R Z5687 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1444 u84 84) u90 90),(R u121 Z2961 121),(R Z4831 u112 112)⟩,⟨⟨(R u7 Z310 7),(R Z6796 u28 28),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1818,Z3417,(R (R (R Z5140 u84 84) u102 102) u109 109)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z2078 u102 102) u112 112),Z3692,(R (R Z5292 u22 22) u112 112)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7799 u108 108),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2581 u52 52) u58 58),Z3886,(R Z5606 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5767 u106 106) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1598,(R u121 Z3057 121),(R Z4862 u106 106)⟩,⟨⟨(R u7 Z339 7),(R Z6843 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u116 Z1854 116),Z3506,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R u65 Z840 65),Z7552,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u107 Z2232 107),Z3759,Z5438⟩,⟨(R u71 Z1163 71),(R u116 Z2642 116),Z4424,(R Z5637 u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z5818 u109 109) u112 112),Z161,Z161⟩,(R u1 Z1663 1),Z3255,(R (R Z5060 u22 22) u84 84)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z6926,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,Z1937,Z3574,(R (R Z5218 u22 22) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7596 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2316 u46 46) u61 61),Z3806,(R (R Z5466 u106 106) u112 112)⟩,⟨(R u120 Z1223 120),Z2726,(R Z4567 u106 106),(R (R Z5664 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5845 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1729,Z3352,(R (R Z5116 u84 84) u102 102)⟩,⟨⟨Z557,Z7336,Z557,Z557⟩,(R u71 Z2013 71),Z3635,(R (R (R Z5260 u22 22) u102 102) u109 109)⟩,⟨⟨Z973,(R Z7748 u28 28),Z973,Z973⟩,(R (R Z2477 u46 46) u64 64),Z3864,Z5498⟩,⟨(R (R (R Z1365 u11 11) u25 25) u28 28),(R u120 Z2856 120),(R (R Z4758 u84 84) u106 106),(R Z5692 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5698 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u75 Z1375 75),(R u120 (R u116 Z2910 116) 120),(R Z4766 u84 84)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z5853 u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R Z1761 u102 102),Z3375,(R Z5122 u84 84)⟩,⟨⟨(R u75 Z580 75),(R (R Z7358 u28 28) u108 108),(R u75 Z580 75),(R u75 Z580 75)⟩,(R u71 Z2022 71),Z3645,(R (R Z5267 u22 22) u102 102)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z7755 u28 28) u108 108),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u57 Z2515 57),Z3875,Z5508⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5736 u102 102) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R u57 Z3019 57),Z4844⟩,⟨⟨(R u71 Z322 71),Z6809,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1825,Z3446,(R (R (R Z5149 u84 84) u106 106) u109 109)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z7497 u108 108),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,(R u121 (R u107 Z2123 107) 121),Z3713,(R (R Z5299 u22 22) u117 117)⟩,⟨⟨(R u7 Z1135 7),(R Z7823 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u116 Z2589 116),(R Z4165 u84 84),(R (R Z5613 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5773 u106 106) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1605 u93 93),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R u7 Z344 7),Z6856,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1879,Z3525,(R Z5178 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z7574 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2253,Z3776,(R Z5447 u112 112)⟩,⟨(R u71 Z1172 71),(R u116 Z2649 116),(R Z4472 u102 102),Z5645⟩⟩,⟨⟨⟨Z185,(R Z5826 u109 109),Z185,Z185⟩,(R u65 Z1694 65),(R (R Z3261 u125 125) u128 128),(R (R Z5067 u22 22) u84 84)⟩,⟨⟨(R u26 Z460 26),(R Z7132 u28 28),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u7 Z1986 7),Z3591,(R Z5242 u22 22)⟩,⟨⟨Z917,(R Z7614 u108 108),Z917,Z917⟩,Z2404,Z3833,(R Z5482 u109 109)⟩,⟨(R u121 Z1277 121),(R Z2745 u61 61),(R (R Z4636 u109 109) u117 117),(R Z5670 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5710 u102 102) u106 106) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1389,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4776 u22 22) u109 109)⟩,⟨⟨(R u78 Z287 78),(R Z5859 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1765,Z3385,(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z7402 u80 80),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,Z2041,Z3658,(R (R (R Z5273 u22 22) u106 106) u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z7769,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u57 Z2522 57),Z3879,(R Z5594 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5742 u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u29 Z1557 29),(R u57 Z3031 57),(R (R Z4851 u102 102) u109 109)⟩,⟨⟨(R u71 Z332 71),(R Z6814 u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1833,Z3472,(R (R (R Z5153 u84 84) u106 106) u117 117)⟩,⟨⟨(R Z779 u14 14),(R Z7518 u108 108),(R Z779 u14 14),(R Z779 u14 14)⟩,Z2151,Z3737,(R Z5306 u22 22)⟩,⟨(R u7 Z1143 7),Z2613,(R (R Z4212 u22 22) u102 102),(R Z5626 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5778 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z4889⟩,⟨⟨(R u71 Z366 71),Z6864,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1922 u102 102) u109 109) u117 117),Z3563,(R Z5185 u84 84)⟩,⟨⟨Z864,(R Z7588 u28 28),Z864,Z864⟩,Z2257,Z3783,(R (R Z5454 u102 102) u106 106)⟩,⟨Z1187,(R u120 (R u116 Z2697 116) 120),(R Z4488 u112 112),(R (R Z5655 u102 102) u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5833 u109 109) u117 117),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,(R u65 Z1701 65),Z3326,(R (R Z5072 u22 22) u84 84)⟩,⟨⟨(R u75 Z522 75),Z7314,(R u75 Z522 75),(R u75 Z522 75)⟩,(R u7 Z1993 7),Z3613,(R (R Z5248 u22 22) u106 106)⟩,⟨⟨Z943,(R (R Z7693 u28 28) u108 108),Z943,Z943⟩,(R u107 Z2446 107),Z3840,(R Z5489 u112 112)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2825,(R Z4679 u117 117),(R (R Z5683 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5716 u102 102) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1439,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4811⟩,⟨⟨(R u7 Z303 7),(R Z5871 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1791 u43 43),Z3412,(R Z5136 u84 84)⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z7413 u28 28) u80 80),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,(R Z2055 u56 56),Z3689,(R (R Z5287 u22 22) u109 109)⟩,⟨⟨Z1114,(R Z7778 u108 108),Z1114,Z1114⟩,(R u121 Z2548 121),Z3883,(R Z5602 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5752 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1588,(R u121 Z3048 121),(R Z4857 u102 102)⟩,⟨⟨(R u7 Z336 7),(R Z6835 u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u116 Z1847 116),Z3495,(R (R Z5166 u84 84) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z7535 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u107 Z2226 107),Z3754,(R Z5432 u102 102)⟩,⟨(R u7 Z1149 7),(R Z2634 u52 52),(R Z4248 u22 22),(R Z5632 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5784 u106 106) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1657 u80 80) u128 128),(R (R Z3233 u61 61) u64 64),(R Z4899 u117 117)⟩,⟨⟨(R u1 Z392 1),(R Z6878 u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1928,Z3569,(R (R Z5211 u22 22) u102 102)⟩,⟨⟨(R Z887 u22 22),(R Z7592 u28 28),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2261,Z3801,(R Z5459 u102 102)⟩,⟨(R u120 Z1212 120),(R u120 (R u116 Z2709 116) 120),(R Z4535 u102 102),(R (R Z5659 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5841 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1723,Z3339,(R Z5097 u84 84)⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z7326,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,(R u71 Z2007 71),Z3619,(R (R Z5254 u22 22) u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7741 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2463,Z3860,Z5494⟩,⟨(R (R (R Z1362 u11 11) u25 25) u28 28),Z2842,(R (R Z4751 u22 22) u84 84),(R Z5688 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5730 u102 102) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1445 u84 84),(R u121 Z2962 121),Z4832⟩,⟨⟨(R u7 Z317 7),Z6797,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1819,Z3433,(R (R Z5142 u84 84) u102 102)⟩,⟨⟨(R u7 Z719 7),(R (R Z7457 u80 80) u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2083,Z3694,(R (R Z5293 u22 22) u112 112)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7802,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2582 u52 52) u58 58),Z4044,(R (R Z5609 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5768 u106 106) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1600 u93 93),(R u121 (R u107 Z3058 107) 121),(R Z4863 u106 106)⟩,⟨⟨(R u7 Z340 7),(R (R Z6844 u28 28) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1857,Z3509,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z7557 u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u107 (R u75 Z2233 75) 107),Z3760,(R Z5439 u117 117)⟩,⟨(R u71 Z1165 71),(R u116 Z2643 116),(R Z4431 u106 106),Z5638⟩⟩,⟨⟨⟨Z162,(R (R Z5821 u109 109) u112 112),Z162,Z162⟩,(R u1 Z1666 1),Z3257,(R (R (R Z5062 u22 22) u84 84) u102 102)⟩,⟨⟨(R u65 Z430 65),(R Z6961 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1945 u46 46),Z3575,(R (R Z5236 u22 22) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7601 u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2318 u46 46) u61 61),Z3823,(R Z5467 u106 106)⟩,⟨(R u120 Z1224 120),Z2735,(R Z4583 u106 106),(R (R Z5665 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5846 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1734,Z3353,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨Z559,Z7337,Z559,Z559⟩,(R u71 Z2016 71),Z3637,(R (R (R Z5261 u22 22) u102 102) u112 112)⟩,⟨⟨Z976,(R Z7749 u28 28),Z976,Z976⟩,(R (R Z2480 u46 46) u64 64),Z3866,(R Z5499 u117 117)⟩,⟨Z1368,(R u120 Z2859 120),(R (R Z4761 u84 84) u112 112),Z5693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5700,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1378,(R u120 (R u116 Z2911 116) 120),(R Z4767 u84 84)⟩,⟨⟨(R Z269 u14 14),Z5855,(R Z269 u14 14),(R Z269 u14 14)⟩,(R Z1762 u106 106),Z3380,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z7366 u108 108),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,(R u71 Z2023 71),Z3647,(R (R (R Z5269 u22 22) u106 106) u109 109)⟩,⟨⟨Z1023,(R (R Z7759 u28 28) u108 108),Z1023,Z1023⟩,(R u57 Z2516 57),Z3876,(R Z5588 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5737 u102 102) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R u57 Z3020 57),(R Z4845 u117 117)⟩,⟨⟨(R u71 Z326 71),Z6810,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1827,Z3469,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z7508 u108 108),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,(R u121 (R u107 Z2125 107) 121),Z3715,(R Z5301 u22 22)⟩,⟨⟨(R u7 Z1137 7),(R Z7829 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u116 Z2590 116),(R Z4169 u84 84),(R Z5615 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5774 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1606,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4881 u109 109)⟩,⟨⟨(R u71 Z361 71),Z6858,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1894,Z3545,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z7578 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2254,Z3778,Z5448⟩,⟨(R u71 Z1174 71),Z2665,(R Z4473 u106 106),Z5646⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z5827 u109 109),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u65 Z1695 65),(R Z3263 u125 125),(R (R Z5068 u22 22) u84 84)⟩,⟨⟨(R Z462 u14 14),(R (R Z7133 u28 28) u108 108),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u7 Z1987 7),Z3593,(R (R Z5243 u22 22) u117 117)⟩,⟨⟨Z926,Z7618,Z926,Z926⟩,(R Z2423 u43 43),Z3835,(R (R Z5484 u109 109) u117 117)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u62 Z2777 62),(R Z4643 u109 109),(R Z5671 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5711 u102 102) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1426,(R u57 Z2939 57),(R Z4778 u22 22)⟩,⟨⟨(R u78 Z290 78),Z5862,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1787 u43 43),Z3386,(R Z5132 u84 84)⟩,⟨⟨(R u78 Z683 78),(R Z7403 u80 80),(R u78 Z683 78),(R u78 Z683 78)⟩,Z2052,Z3663,(R (R Z5275 u22 22) u106 106)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z7771,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u121 Z2541 121),Z3880,Z5596⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5745 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1560,(R u57 Z3033 57),(R Z4853 u102 102)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z6825 u108 108),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,Z1836,Z3475,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨(R Z780 u14 14),(R Z7526 u28 28),(R Z780 u14 14),(R Z780 u14 14)⟩,(R (R Z2157 u46 46) u58 58),Z3739,(R (R Z5308 u22 22) u117 117)⟩,⟨(R u7 Z1145 7),Z2626,(R (R Z4221 u22 22) u109 109),(R Z5627 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5779 u106 106) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1637,Z3211,(R Z4890 u117 117)⟩,⟨⟨(R u71 Z367 71),(R Z6865 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1923 u109 109) u117 117),Z3564,(R Z5186 u84 84)⟩,⟨⟨(R u26 Z866 26),(R Z7589 u28 28),(R u26 Z866 26),(R u26 Z866 26)⟩,Z2258,Z3786,(R (R Z5456 u102 102) u109 109)⟩,⟨Z1199,(R u120 (R u116 Z2698 116) 120),Z4508,(R (R Z5656 u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z5837 u109 109),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,(R u65 Z1704 65),Z3328,(R (R Z5091 u84 84) u102 102)⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z7316 u108 108),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,(R u7 Z1995 7),Z3614,(R (R Z5250 u22 22) u109 109)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7718,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R (R Z2451 u109 109) u112 112),Z3854,(R (R Z5490 u112 112) u117 117)⟩,⟨(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2836,Z4691,(R Z5685 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5725 u102 102) u109 109) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1441 u84 84) u90 90),(R u121 Z2955 121),(R Z4827 u102 102)⟩,⟨⟨(R u7 Z308 7),(R (R Z6783 u28 28) u80 80),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u107 Z1805 107),Z3413,(R Z5137 u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z7430 u80 80) u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u120 Z2062 120),Z3690,(R (R (R Z5288 u22 22) u109 109) u117 117)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7787 u108 108),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2560,Z3884,(R Z5603 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5762 u106 106) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1589,(R u121 Z3055 121),(R Z4858 u102 102)⟩,⟨⟨(R u7 Z337 7),(R Z6840 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1848,Z3500,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R u1 Z817 1),Z7541,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u107 (R u75 Z2228 75) 107),Z3756,(R Z5435 u109 109)⟩,⟨(R u71 Z1158 71),(R Z2635 u52 52),Z4347,(R (R Z5634 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5788 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z3234 u61 61) u64 64),Z4903⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z6880 u108 108),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,Z1930,Z3570,(R (R Z5212 u22 22) u106 106)⟩,⟨⟨Z897,(R (R Z7593 u28 28) u108 108),Z897,Z897⟩,Z2262,Z3803,(R (R Z5460 u102 102) u117 117)⟩,⟨(R u120 Z1217 120),(R u116 (R Z2716 u84 84) 116),(R Z4548 u102 102),(R Z5661 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5842 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1724,Z3341,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z7333 u28 28),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,(R u71 Z2010 71),Z3620,(R Z5256 u22 22)⟩,⟨⟨(R Z969 u67 67),(R Z7743 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2472,Z3861,(R Z5495 u117 117)⟩,⟨(R (R Z1363 u25 25) u28 28),Z2843,(R Z4756 u84 84),(R (R Z5689 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5731 u102 102) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1446 u84 84) u90 90),(R u121 Z2963 121),(R Z4838 u102 102)⟩,⟨⟨(R u71 Z318 71),Z6799,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1820,Z3441,(R (R (R Z5144 u84 84) u102 102) u117 117)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z7491 u28 28),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,(R u57 Z2089 57),Z3696,(R (R (R Z5294 u22 22) u112 112) u117 117)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7803,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4123 u22 22) u84 84),(R (R Z5610 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5769 u106 106) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1601 u93 93),(R u121 (R u107 Z3060 107) 121),(R Z4866 u106 106)⟩,⟨⟨(R u7 Z341 7),(R Z6845 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u116 Z1860 116),Z3512,(R (R (R Z5174 u84 84) u112 112) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z7561 u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u107 (R u75 Z2234 75) 107),Z3762,(R Z5443 u102 102)⟩,⟨(R u71 Z1167 71),(R u116 Z2645 116),(R Z4441 u112 112),(R Z5639 u117 117)⟩⟩,⟨⟨⟨Z163,(R (R Z5822 u109 109) u112 112),Z163,Z163⟩,(R u1 Z1672 1),(R (R Z3258 u125 125) u128 128),(R (R (R Z5063 u22 22) u84 84) u106 106)⟩,⟨⟨Z440,(R (R Z7072 u28 28) u80 80),Z440,Z440⟩,(R Z1950 u46 46),Z3577,(R (R Z5239 u22 22) u109 109)⟩,⟨⟨(R Z913 u84 84),Z7605,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2319 u46 46) u61 61),Z3824,(R Z5468 u106 106)⟩,⟨(R u120 Z1228 120),(R Z2740 u61 61),(R (R Z4621 u109 109) u112 112),(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5848 u112 112) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1735,Z3355,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨Z564,Z7338,Z564,Z564⟩,(R u71 Z2018 71),Z3641,(R (R Z5262 u22 22) u102 102)⟩,⟨⟨Z982,(R (R Z7750 u28 28) u108 108),Z982,Z982⟩,Z2507,Z3868,Z5502⟩,⟨(R u75 Z1370 75),(R u120 Z2860 120),(R Z4762 u84 84),(R Z5694 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5703 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u75 Z1379 75),(R u120 Z2914 120),(R Z4772 u22 22)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z5856,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,(R (R Z1763 u102 102) u106 106),Z3382,(R Z5125 u84 84)⟩,⟨⟨Z599,Z7377,Z599,Z599⟩,Z2024,Z3649,(R (R Z5271 u22 22) u106 106)⟩,⟨⟨(R Z1046 u22 22),(R Z7762 u28 28),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u57 Z2518 57),Z3877,(R Z5591 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5738 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1553,(R u57 Z3022 57),Z4847⟩,⟨⟨(R u71 Z330 71),Z6811,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1829,Z3470,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨(R u71 Z751 71),(R Z7512 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2140,Z3733,(R Z5302 u22 22)⟩,⟨(R u7 Z1139 7),(R u116 Z2602 116),(R Z4184 u84 84),(R Z5616 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5775 u106 106) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1614,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4884 u112 112)⟩,⟨⟨(R u71 Z363 71),(R Z6859 u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1919 u102 102) u109 109),Z3546,(R Z5182 u84 84)⟩,⟨⟨(R u65 Z854 65),Z7581,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2255,Z3780,(R Z5450 u117 117)⟩,⟨(R u71 Z1175 71),(R u120 (R u116 Z2693 116) 120),(R Z4476 u106 106),(R Z5648 u117 117)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5830 u109 109),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u65 Z1698 65),Z3317,(R (R (R Z5069 u22 22) u84 84) u117 117)⟩,⟨⟨(R u78 Z477 78),(R Z7134 u28 28),(R u78 Z477 78),(R u78 Z477 78)⟩,(R u7 Z1990 7),Z3595,(R Z5245 u22 22)⟩,⟨⟨Z938,(R Z7623 u108 108),Z938,Z938⟩,(R Z2426 u43 43),Z3837,(R Z5486 u109 109)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u62 Z2780 62),(R Z4644 u109 109),(R Z5681 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5712 u102 102) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1427,(R u57 Z2940 57),(R Z4779 u22 22)⟩,⟨⟨(R Z296 u102 102),(R Z5864 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1788,Z3388,(R Z5133 u84 84)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z7408 u80 80),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,(R Z2053 u56 56),Z3675,(R (R (R Z5285 u22 22) u109 109) u112 112)⟩,⟨⟨Z1105,(R Z7772 u108 108),Z1105,Z1105⟩,(R u121 Z2542 121),Z3881,(R (R Z5598 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5748 u102 102) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1566 29),(R u121 Z3045 121),(R Z4854 u102 102)⟩,⟨⟨Z334,(R Z6829 u28 28),Z334,Z334⟩,(R Z1839 u52 52),Z3489,(R (R Z5156 u84 84) u106 106)⟩,⟨⟨(R Z782 u14 14),(R (R Z7527 u28 28) u108 108),(R Z782 u14 14),(R Z782 u14 14)⟩,(R (R Z2159 u46 46) u58 58),Z3741,(R (R Z5309 u22 22) u117 117)⟩,⟨(R u7 Z1146 7),Z2631,(R Z4229 u22 22),(R (R Z5628 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5781 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3231,Z4892⟩,⟨⟨(R u71 Z370 71),Z6868,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1925,Z3566,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R u26 Z879 26),(R Z7590 u28 28),(R u26 Z879 26),(R u26 Z879 26)⟩,Z2259,Z3789,(R (R Z5457 u102 102) u112 112)⟩,⟨(R (R Z1205 u22 22) u56 56),(R u120 (R u116 Z2703 116) 120),(R (R Z4515 u102 102) u106 106),(R Z5657 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5838 u112 112),Z194,Z194⟩,Z1706,Z3333,(R (R Z5094 u84 84) u109 109)⟩,⟨⟨(R u75 Z525 75),Z7320,(R u75 Z525 75),(R u75 Z525 75)⟩,(R u7 Z1996 7),Z3615,(R (R Z5251 u22 22) u112 112)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7736 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2459,Z3858,(R Z5492 u112 112)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2839,(R Z4695 u117 117),(R Z5686 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5726 u102 102) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1442 u84 84) u90 90),(R u121 Z2957 121),(R Z4830 u109 109)⟩,⟨⟨(R u7 Z309 7),(R (R Z6789 u80 80) u108 108),(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1814 u67 67),Z3415,(R (R (R Z5138 u84 84) u102 102) u106 106)⟩,⟨⟨(R u7 Z713 7),(R (R Z7446 u28 28) u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u120 Z2075 120),Z3691,(R (R Z5290 u22 22) u109 109)⟩,⟨⟨(R Z1125 u118 118),Z7798,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2579,Z3885,(R (R Z5604 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5766 u106 106) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1597,(R u121 (R u107 Z3056 107) 121),(R (R Z4861 u106 106) u112 112)⟩,⟨⟨(R u7 Z338 7),(R Z6841 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1851,Z3505,(R (R Z5171 u84 84) u109 109)⟩,⟨⟨(R u1 Z823 1),(R Z7542 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u107 (R u75 Z2230 75) 107),Z3758,(R Z5436 u112 112)⟩,⟨(R u71 Z1161 71),(R Z2637 u52 52),Z4364,(R Z5636 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5817 u109 109) u112 112),Z141,Z141⟩,Z1659,(R (R Z3235 u61 61) u64 64),(R (R Z5058 u22 22) u84 84)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z6920,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,Z1931,Z3572,(R (R Z5214 u22 22) u109 109)⟩,⟨⟨Z909,(R Z7594 u28 28),Z909,Z909⟩,Z2310,Z3805,(R Z5462 u102 102)⟩,⟨Z1222,Z2723,(R Z4551 u102 102),(R Z5662 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5843 u112 112) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1726,Z3351,(R Z5100 u84 84)⟩,⟨⟨Z546,Z7335,Z546,Z546⟩,(R u71 Z2012 71),Z3633,(R (R (R Z5258 u22 22) u102 102) u106 106)⟩,⟨⟨Z971,(R (R Z7744 u28 28) u108 108),Z971,Z971⟩,(R (R Z2475 u46 46) u64 64),Z3863,Z5497⟩,⟨(R (R (R Z1364 u11 11) u25 25) u28 28),(R Z2848 u56 56),(R (R Z4757 u84 84) u102 102),(R Z5691 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5732 u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1461 29),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4839 u106 106)⟩,⟨⟨(R u71 Z320 71),(R Z6802 u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1822,Z3443,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨(R u71 Z745 71),Z7493,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u57 Z2091 57),Z3708,(R (R Z5296 u22 22) u112 112)⟩,⟨⟨Z1129,(R Z7808 u108 108),Z1129,Z1129⟩,(R Z2585 u58 58),(R (R Z4124 u22 22) u84 84),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5770 u106 106) u112 112) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1602 u93 93),Z3071,(R (R Z4876 u109 109) u112 112)⟩,⟨⟨(R u7 Z342 7),(R Z6847 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u116 Z1863 116),Z3517,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z7563 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 (R u75 Z2235 75) 107),Z3763,(R Z5444 u106 106)⟩,⟨(R u71 Z1169 71),(R u116 Z2646 116),(R Z4443 u112 112),Z5642⟩⟩,⟨⟨⟨Z164,(R Z5823 u109 109),Z164,Z164⟩,(R u65 Z1689 65),(R (R Z3259 u125 125) u128 128),(R (R (R Z5065 u22 22) u84 84) u109 109)⟩,⟨⟨(R u26 Z450 26),(R Z7097 u28 28),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u7 Z1981 7),Z3579,(R (R Z5240 u22 22) u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7607,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2320 u46 46) u61 61),Z3825,(R (R Z5469 u106 106) u117 117)⟩,⟨(R Z1229 u84 84),(R Z2741 u61 61),(R Z4627 u109 109),(R Z5667 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5849 u112 112) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1759 u102 102) u106 106),Z3359,(R (R Z5120 u84 84) u112 112)⟩,⟨⟨(R Z572 u28 28),(R Z7339 u108 108),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u71 Z2019 71),Z3642,(R (R (R Z5264 u22 22) u102 102) u117 117)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z7753 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u57 Z2509 57),Z3873,(R Z5504 u117 117)⟩,⟨(R u75 Z1373 75),Z2869,(R Z4763 u84 84),Z5696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15602 ok15602)
